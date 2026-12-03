const std = @import("std");
const ast = @import("../frontend/ast.zig");

pub const RustLiftStrategy = enum {
    bit_packed_iso,
    permuted_zero_pad,
    flat_pinned,
};

pub const RustObs = enum {
    closed_opaque,
    trait_only,
    field_projected,
    c_abi_pinned,
};

const EnumEntry = struct {
    name: []const u8,
    aethel_ty: []const u8,
};

const PendingAttr = struct {
    text: []const u8,
};

fn isWs(c: u8) bool {
    return c == ' ' or c == '\t' or c == '\n' or c == '\r';
}

fn isIdentStart(c: u8) bool {
    return (c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or c == '_';
}

fn isIdentChar(c: u8) bool {
    return isIdentStart(c) or (c >= '0' and c <= '9');
}

fn skipWsAndComments(src: []const u8, start: usize) usize {
    var i = start;
    while (i < src.len) {
        if (isWs(src[i])) {
            i += 1;
            continue;
        }
        if (i + 1 < src.len and src[i] == '/' and src[i + 1] == '/') {
            i += 2;
            while (i < src.len and src[i] != '\n') : (i += 1) {}
            continue;
        }
        if (i + 1 < src.len and src[i] == '/' and src[i + 1] == '*') {
            i += 2;
            var depth: usize = 1;
            while (i + 1 < src.len and depth > 0) {
                if (src[i] == '/' and src[i + 1] == '*') {
                    depth += 1;
                    i += 2;
                } else if (src[i] == '*' and src[i + 1] == '/') {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        break;
    }
    return i;
}

fn findMatchingDelim(src: []const u8, open_idx: usize, open_ch: u8, close_ch: u8) ?usize {
    if (open_idx >= src.len or src[open_idx] != open_ch) return null;
    var depth: usize = 0;
    var i = open_idx;
    while (i < src.len) {
        const c = src[i];
        if (c == '"') {
            i += 1;
            while (i < src.len) {
                if (src[i] == '\\' and i + 1 < src.len) {
                    i += 2;
                } else if (src[i] == '"') {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        if (i + 1 < src.len and src[i] == '/' and src[i + 1] == '/') {
            i += 2;
            while (i < src.len and src[i] != '\n') : (i += 1) {}
            continue;
        }
        if (i + 1 < src.len and src[i] == '/' and src[i + 1] == '*') {
            i += 2;
            var cdepth: usize = 1;
            while (i + 1 < src.len and cdepth > 0) {
                if (src[i] == '/' and src[i + 1] == '*') {
                    cdepth += 1;
                    i += 2;
                } else if (src[i] == '*' and src[i + 1] == '/') {
                    cdepth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        if (c == open_ch) {
            depth += 1;
        } else if (c == close_ch) {
            depth -= 1;
            if (depth == 0) return i;
        }
        i += 1;
    }
    return null;
}

fn readIdentAt(src: []const u8, start: usize) ?struct { text: []const u8, end: usize } {
    if (start >= src.len or !isIdentStart(src[start])) return null;
    var i = start + 1;
    while (i < src.len and isIdentChar(src[i])) : (i += 1) {}
    return .{ .text = src[start..i], .end = i };
}

fn isAllowedHelperAttr(inner: []const u8) bool {
    const t = std.mem.trim(u8, inner, " \t\r\n");
    return std.mem.startsWith(u8, t, "serde(") or
        std.mem.startsWith(u8, t, "bytemuck(") or
        std.mem.startsWith(u8, t, "component(") or
        std.mem.startsWith(u8, t, "reflect(") or
        std.mem.startsWith(u8, t, "bincode(");
}

fn appendEscapedAttr(alloc: std.mem.Allocator, out: *std.ArrayList(u8), raw: []const u8) !void {
    try out.appendSlice(alloc, "@rust_attr(\"");
    for (raw) |c| {
        if (c == '"') {
            try out.appendSlice(alloc, "\\\"");
        } else if (c == '\\') {
            try out.appendSlice(alloc, "\\\\");
        } else {
            try out.append(alloc, c);
        }
    }
    try out.appendSlice(alloc, "\")\n");
}

fn normalizeDeriveTrait(
    alloc: std.mem.Allocator,
    raw: []const u8,
    rs_source: []const u8,
) !?[]const u8 {
    var t = std.mem.trim(u8, raw, " \t\r\n");
    if (t.len == 0) return null;
    if (std.mem.startsWith(u8, t, "::")) t = t[2..];
    if (std.mem.eql(u8, t, "Copy") or std.mem.eql(u8, t, "Clone") or std.mem.eql(u8, t, "Debug")) {
        return null;
    }
    if (std.mem.eql(u8, t, "Serialize") and std.mem.indexOf(u8, rs_source, "serde") != null) {
        return try alloc.dupe(u8, "serde::Serialize");
    }
    if (std.mem.eql(u8, t, "Deserialize") and std.mem.indexOf(u8, rs_source, "serde") != null) {
        return try alloc.dupe(u8, "serde::Deserialize");
    }
    if (std.mem.eql(u8, t, "Pod") and std.mem.indexOf(u8, rs_source, "bytemuck") != null) {
        return try alloc.dupe(u8, "bytemuck::Pod");
    }
    if (std.mem.eql(u8, t, "Zeroable") and std.mem.indexOf(u8, rs_source, "bytemuck") != null) {
        return try alloc.dupe(u8, "bytemuck::Zeroable");
    }
    return try alloc.dupe(u8, t);
}

fn mapRustScalarOrStructType(
    alloc: std.mem.Allocator,
    raw_ty: []const u8,
    enums: []const EnumEntry,
) ![]const u8 {
    const t = std.mem.trim(u8, raw_ty, " \t\r\n");
    if (std.mem.eql(u8, t, "bool")) return "bool";
    if (std.mem.eql(u8, t, "u8")) return "u8";
    if (std.mem.eql(u8, t, "u16")) return "u16";
    if (std.mem.eql(u8, t, "u32")) return "u32";
    if (std.mem.eql(u8, t, "u64") or std.mem.eql(u8, t, "usize")) return "u64";
    if (std.mem.eql(u8, t, "i8")) return "i8";
    if (std.mem.eql(u8, t, "i16")) return "i16";
    if (std.mem.eql(u8, t, "i32")) return "i32";
    if (std.mem.eql(u8, t, "i64") or std.mem.eql(u8, t, "isize")) return "i64";
    if (std.mem.eql(u8, t, "f32")) return "f32";
    if (std.mem.eql(u8, t, "f64")) return "f64";
    if (std.mem.eql(u8, t, "Option<bool>")) return "u2";
    for (enums) |e| {
        if (std.mem.eql(u8, t, e.name)) return e.aethel_ty;
    }
    return try alloc.dupe(u8, t);
}

fn mapRustParamType(
    alloc: std.mem.Allocator,
    raw_ty: []const u8,
    enums: []const EnumEntry,
) ![]const u8 {
    const t = std.mem.trim(u8, raw_ty, " \t\r\n");
    if (std.mem.eql(u8, t, "&str") or std.mem.eql(u8, t, "&'static str")) {
        return "String";
    }
    if (std.mem.startsWith(u8, t, "&mut [") and std.mem.endsWith(u8, t, "]")) {
        const inner = std.mem.trim(u8, t["&mut [".len .. t.len - 1], " \t\r\n");
        const mapped = try mapRustScalarOrStructType(alloc, inner, enums);
        return try std.fmt.allocPrint(alloc, "[mut {s}]", .{mapped});
    }
    if (std.mem.startsWith(u8, t, "&[") and std.mem.endsWith(u8, t, "]")) {
        const inner = std.mem.trim(u8, t["&[".len .. t.len - 1], " \t\r\n");
        const mapped = try mapRustScalarOrStructType(alloc, inner, enums);
        return try std.fmt.allocPrint(alloc, "[{s}]", .{mapped});
    }
    if (std.mem.startsWith(u8, t, "&mut ")) {
        const inner = std.mem.trim(u8, t["&mut ".len..], " \t\r\n");
        const mapped = try mapRustScalarOrStructType(alloc, inner, enums);
        return try std.fmt.allocPrint(alloc, "View({s}, Exclusive)", .{mapped});
    }
    if (std.mem.startsWith(u8, t, "&")) {
        const inner = std.mem.trim(u8, t[1..], " \t\r\n");
        const mapped = try mapRustScalarOrStructType(alloc, inner, enums);
        return try std.fmt.allocPrint(alloc, "View({s}, Shared)", .{mapped});
    }
    return try mapRustScalarOrStructType(alloc, t, enums);
}

fn splitTopLevelComma(src: []const u8) std.ArrayList([]const u8) {
    var parts: std.ArrayList([]const u8) = .empty;
    var start: usize = 0;
    var paren_d: usize = 0;
    var brack_d: usize = 0;
    var angle_d: usize = 0;
    var brace_d: usize = 0;
    var i: usize = 0;
    while (i < src.len) {
        const c = src[i];
        if (c == '"') {
            i += 1;
            while (i < src.len) {
                if (src[i] == '\\' and i + 1 < src.len) {
                    i += 2;
                } else if (src[i] == '"') {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        switch (c) {
            '(' => paren_d += 1,
            ')' => {
                if (paren_d > 0) paren_d -= 1;
            },
            '[' => brack_d += 1,
            ']' => {
                if (brack_d > 0) brack_d -= 1;
            },
            '<' => angle_d += 1,
            '>' => {
                if (angle_d > 0) angle_d -= 1;
            },
            '{' => brace_d += 1,
            '}' => {
                if (brace_d > 0) brace_d -= 1;
            },
            ',' => {
                if (paren_d == 0 and brack_d == 0 and angle_d == 0 and brace_d == 0) {
                    const seg = std.mem.trim(u8, src[start..i], " \t\r\n");
                    if (seg.len > 0) parts.append(std.heap.page_allocator, seg) catch {};
                    start = i + 1;
                }
            },
            else => {},
        }
        i += 1;
    }
    const tail = std.mem.trim(u8, src[start..], " \t\r\n");
    if (tail.len > 0) parts.append(std.heap.page_allocator, tail) catch {};
    return parts;
}

fn splitTopLevelCommaAlloc(alloc: std.mem.Allocator, src: []const u8) ![]const []const u8 {
    var parts: std.ArrayList([]const u8) = .empty;
    var start: usize = 0;
    var paren_d: usize = 0;
    var brack_d: usize = 0;
    var angle_d: usize = 0;
    var brace_d: usize = 0;
    var i: usize = 0;
    while (i < src.len) {
        const c = src[i];
        if (c == '"') {
            i += 1;
            while (i < src.len) {
                if (src[i] == '\\' and i + 1 < src.len) {
                    i += 2;
                } else if (src[i] == '"') {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        switch (c) {
            '(' => paren_d += 1,
            ')' => {
                if (paren_d > 0) paren_d -= 1;
            },
            '[' => brack_d += 1,
            ']' => {
                if (brack_d > 0) brack_d -= 1;
            },
            '<' => angle_d += 1,
            '>' => {
                if (angle_d > 0) angle_d -= 1;
            },
            '{' => brace_d += 1,
            '}' => {
                if (brace_d > 0) brace_d -= 1;
            },
            ',' => {
                if (paren_d == 0 and brack_d == 0 and angle_d == 0 and brace_d == 0) {
                    const seg = std.mem.trim(u8, src[start..i], " \t\r\n");
                    if (seg.len > 0) try parts.append(alloc, seg);
                    start = i + 1;
                }
            },
            else => {},
        }
        i += 1;
    }
    const tail = std.mem.trim(u8, src[start..], " \t\r\n");
    if (tail.len > 0) try parts.append(alloc, tail);
    return try parts.toOwnedSlice(alloc);
}

/// Translate a Rust `.rs` source module containing `pub enum`, `pub struct`, and `pub fn`
/// declarations into Aethel declarations so normal `import <module>` works transparently
/// without `@rust_lift` or `@layout(flat)` ceremony.
pub fn translateRustModuleToAethel(
    out_alloc: std.mem.Allocator,
    rs_source: []const u8,
    module_key: []const u8,
) ![:0]const u8 {
    _ = module_key;
    var scratch_arena = std.heap.ArenaAllocator.init(out_alloc);
    defer scratch_arena.deinit();
    const alloc = scratch_arena.allocator();
    var out: std.ArrayList(u8) = .empty;
    var enums: std.ArrayList(EnumEntry) = .empty;
    var pending_attrs: std.ArrayList(PendingAttr) = .empty;

    var i: usize = 0;
    while (i < rs_source.len) {
        i = skipWsAndComments(rs_source, i);
        if (i >= rs_source.len) break;

        if (i + 1 < rs_source.len and rs_source[i] == '#' and rs_source[i + 1] == '[') {
            if (findMatchingDelim(rs_source, i + 1, '[', ']')) |close_idx| {
                const inner = std.mem.trim(u8, rs_source[i + 2 .. close_idx], " \t\r\n");
                try pending_attrs.append(alloc, .{ .text = inner });
                i = close_idx + 1;
                continue;
            }
        }

        if (i + 2 < rs_source.len and rs_source[i] == '#' and rs_source[i + 1] == '!') {
            if (findMatchingDelim(rs_source, i + 2, '[', ']')) |close_idx| {
                i = close_idx + 1;
                continue;
            }
        }

        const tok = readIdentAt(rs_source, i) orelse {
            i += 1;
            continue;
        };

        var is_pub = false;
        var cur = tok;
        if (std.mem.eql(u8, cur.text, "pub")) {
            is_pub = true;
            const nxt_i = skipWsAndComments(rs_source, cur.end);
            if (nxt_i < rs_source.len and rs_source[nxt_i] == '(') {
                if (findMatchingDelim(rs_source, nxt_i, '(', ')')) |close_p| {
                    const after_vis = skipWsAndComments(rs_source, close_p + 1);
                    cur = readIdentAt(rs_source, after_vis) orelse {
                        pending_attrs.clearRetainingCapacity();
                        i = after_vis;
                        continue;
                    };
                }
            } else {
                cur = readIdentAt(rs_source, nxt_i) orelse {
                    pending_attrs.clearRetainingCapacity();
                    i = nxt_i;
                    continue;
                };
            }
        }

        if (is_pub and std.mem.eql(u8, cur.text, "enum")) {
            const name_start = skipWsAndComments(rs_source, cur.end);
            const name_tok = readIdentAt(rs_source, name_start) orelse {
                pending_attrs.clearRetainingCapacity();
                i = name_start;
                continue;
            };
            const brace_open = skipWsAndComments(rs_source, name_tok.end);
            if (findMatchingDelim(rs_source, brace_open, '{', '}')) |brace_close| {
                const body = rs_source[brace_open + 1 .. brace_close];
                const variants = try splitTopLevelCommaAlloc(alloc, body);
                const k = variants.len;
                const w_ty: []const u8 = if (k <= 2) "u1" else if (k <= 4) "u2" else if (k <= 8) "u3" else if (k <= 16) "u4" else "u8";
                try enums.append(alloc, .{ .name = name_tok.text, .aethel_ty = w_ty });
                try out.appendSlice(alloc, "pub type ");
                try out.appendSlice(alloc, name_tok.text);
                try out.appendSlice(alloc, " = ");
                try out.appendSlice(alloc, w_ty);
                try out.appendSlice(alloc, "\n\n");
                pending_attrs.clearRetainingCapacity();
                i = brace_close + 1;
                continue;
            }
        }

        if (is_pub and std.mem.eql(u8, cur.text, "struct")) {
            const name_start = skipWsAndComments(rs_source, cur.end);
            const name_tok = readIdentAt(rs_source, name_start) orelse {
                pending_attrs.clearRetainingCapacity();
                i = name_start;
                continue;
            };
            const brace_open = skipWsAndComments(rs_source, name_tok.end);
            if (findMatchingDelim(rs_source, brace_open, '{', '}')) |brace_close| {
                var has_repr_c = false;
                var derives: std.ArrayList([]const u8) = .empty;
                var helper_attrs: std.ArrayList([]const u8) = .empty;

                for (pending_attrs.items) |pa| {
                    if (std.mem.eql(u8, pa.text, "repr(C)") or std.mem.eql(u8, pa.text, "repr(transparent)")) {
                        has_repr_c = true;
                    } else if (std.mem.startsWith(u8, pa.text, "derive(") and std.mem.endsWith(u8, pa.text, ")")) {
                        const inner = pa.text["derive(".len .. pa.text.len - 1];
                        const items = try splitTopLevelCommaAlloc(alloc, inner);
                        for (items) |it| {
                            if (try normalizeDeriveTrait(alloc, it, rs_source)) |norm| {
                                try derives.append(alloc, norm);
                            }
                        }
                    } else if (isAllowedHelperAttr(pa.text)) {
                        try helper_attrs.append(alloc, pa.text);
                    }
                }

                if (has_repr_c) {
                    try out.appendSlice(alloc, "@layout(flat)\n");
                }
                try out.appendSlice(alloc, "@derive(rust, \"Debug\"");
                for (derives.items) |drv| {
                    try out.appendSlice(alloc, ", \"");
                    try out.appendSlice(alloc, drv);
                    try out.appendSlice(alloc, "\"");
                }
                try out.appendSlice(alloc, ")\n");
                for (helper_attrs.items) |ha| {
                    try appendEscapedAttr(alloc, &out, ha);
                }

                try out.appendSlice(alloc, "pub type ");
                try out.appendSlice(alloc, name_tok.text);
                try out.appendSlice(alloc, " {\n");

                const body = rs_source[brace_open + 1 .. brace_close];
                var fi: usize = 0;
                var field_attrs: std.ArrayList([]const u8) = .empty;
                while (fi < body.len) {
                    fi = skipWsAndComments(body, fi);
                    if (fi >= body.len) break;
                    if (fi + 1 < body.len and body[fi] == '#' and body[fi + 1] == '[') {
                        if (findMatchingDelim(body, fi + 1, '[', ']')) |c_idx| {
                            const f_attr = std.mem.trim(u8, body[fi + 2 .. c_idx], " \t\r\n");
                            if (isAllowedHelperAttr(f_attr)) {
                                try field_attrs.append(alloc, f_attr);
                            }
                            fi = c_idx + 1;
                            continue;
                        }
                    }
                    const f_tok = readIdentAt(body, fi) orelse {
                        fi += 1;
                        continue;
                    };
                    var fname_tok = f_tok;
                    if (std.mem.eql(u8, f_tok.text, "pub")) {
                        const fn_s = skipWsAndComments(body, f_tok.end);
                        fname_tok = readIdentAt(body, fn_s) orelse {
                            fi = fn_s;
                            continue;
                        };
                    }
                    const colon_idx = skipWsAndComments(body, fname_tok.end);
                    if (colon_idx < body.len and body[colon_idx] == ':') {
                        var ty_end = colon_idx + 1;
                        var ang: usize = 0;
                        var par: usize = 0;
                        var brk: usize = 0;
                        while (ty_end < body.len) {
                            const c = body[ty_end];
                            if (c == '<') ang += 1 else if (c == '>' and ang > 0) ang -= 1 else if (c == '(') par += 1 else if (c == ')' and par > 0) par -= 1 else if (c == '[') brk += 1 else if (c == ']' and brk > 0) brk -= 1 else if (c == ',' and ang == 0 and par == 0 and brk == 0) break;
                            ty_end += 1;
                        }
                        const raw_fty = std.mem.trim(u8, body[colon_idx + 1 .. ty_end], " \t\r\n");
                        const mapped_fty = try mapRustScalarOrStructType(alloc, raw_fty, enums.items);
                        for (field_attrs.items) |fa| {
                            try out.appendSlice(alloc, "  ");
                            try appendEscapedAttr(alloc, &out, fa);
                        }
                        field_attrs.clearRetainingCapacity();
                        try out.appendSlice(alloc, "  pub ");
                        try out.appendSlice(alloc, fname_tok.text);
                        try out.appendSlice(alloc, ": ");
                        try out.appendSlice(alloc, mapped_fty);
                        try out.appendSlice(alloc, ",\n");
                        fi = if (ty_end < body.len and body[ty_end] == ',') ty_end + 1 else ty_end;
                        continue;
                    }
                    fi = fname_tok.end;
                }

                try out.appendSlice(alloc, "}\n\n");
                pending_attrs.clearRetainingCapacity();
                i = brace_close + 1;
                continue;
            }
        }

        if (is_pub and std.mem.eql(u8, cur.text, "fn")) {
            const name_start = skipWsAndComments(rs_source, cur.end);
            const name_tok = readIdentAt(rs_source, name_start) orelse {
                pending_attrs.clearRetainingCapacity();
                i = name_start;
                continue;
            };
            const paren_open = skipWsAndComments(rs_source, name_tok.end);
            if (findMatchingDelim(rs_source, paren_open, '(', ')')) |paren_close| {
                const after_p = skipWsAndComments(rs_source, paren_close + 1);
                var ret_ty: ?[]const u8 = null;
                var brace_open = after_p;
                if (after_p + 1 < rs_source.len and rs_source[after_p] == '-' and rs_source[after_p + 1] == '>') {
                    const ret_start = skipWsAndComments(rs_source, after_p + 2);
                    var b_idx = ret_start;
                    while (b_idx < rs_source.len and rs_source[b_idx] != '{') : (b_idx += 1) {}
                    const raw_ret = std.mem.trim(u8, rs_source[ret_start..b_idx], " \t\r\n");
                    if (raw_ret.len > 0 and !std.mem.eql(u8, raw_ret, "()")) {
                        ret_ty = try mapRustScalarOrStructType(alloc, raw_ret, enums.items);
                    }
                    brace_open = b_idx;
                }
                if (findMatchingDelim(rs_source, brace_open, '{', '}')) |brace_close| {
                    try out.appendSlice(alloc, "@external(rust, \"self\", \"");
                    try out.appendSlice(alloc, name_tok.text);
                    try out.appendSlice(alloc, "\")\npub fn ");
                    try out.appendSlice(alloc, name_tok.text);
                    try out.appendSlice(alloc, "(");
                    const params_raw = rs_source[paren_open + 1 .. paren_close];
                    const param_items = try splitTopLevelCommaAlloc(alloc, params_raw);
                    for (param_items, 0..) |pitem, pi| {
                        if (pi > 0) try out.appendSlice(alloc, ", ");
                        if (std.mem.indexOfScalar(u8, pitem, ':')) |col_idx| {
                            var pname = std.mem.trim(u8, pitem[0..col_idx], " \t\r\n");
                            if (std.mem.startsWith(u8, pname, "mut ")) {
                                pname = std.mem.trim(u8, pname["mut ".len..], " \t\r\n");
                            }
                            const pty = try mapRustParamType(alloc, pitem[col_idx + 1 ..], enums.items);
                            try out.appendSlice(alloc, pname);
                            try out.appendSlice(alloc, ": ");
                            try out.appendSlice(alloc, pty);
                        }
                    }
                    try out.appendSlice(alloc, ")");
                    if (ret_ty) |rt| {
                        try out.appendSlice(alloc, " -> ");
                        try out.appendSlice(alloc, rt);
                    }
                    try out.appendSlice(alloc, "\n\n");
                    pending_attrs.clearRetainingCapacity();
                    i = brace_close + 1;
                    continue;
                }
            }
        }

        // Skip statements ending at ';' or '{ ... }' so attributes don't leak across `use` / `const` / `impl`.
        pending_attrs.clearRetainingCapacity();
        var scan = cur.end;
        while (scan < rs_source.len) {
            if (rs_source[scan] == ';') {
                scan += 1;
                break;
            }
            if (rs_source[scan] == '{') {
                if (findMatchingDelim(rs_source, scan, '{', '}')) |bc| {
                    scan = bc + 1;
                    break;
                }
            }
            scan += 1;
        }
        i = scan;
    }

    const sentinel_slice = try out_alloc.allocSentinel(u8, out.items.len, 0);
    @memcpy(sentinel_slice, out.items);
    return sentinel_slice;
}

fn findFnSpan(rs_source: []const u8, fn_name: []const u8) ?struct {
    params_start: usize,
    params_end: usize,
    body_start: usize,
    body_end: usize,
} {
    var i: usize = 0;
    while (i < rs_source.len) {
        i = skipWsAndComments(rs_source, i);
        if (i >= rs_source.len) break;
        const tok = readIdentAt(rs_source, i) orelse {
            i += 1;
            continue;
        };
        if (!std.mem.eql(u8, tok.text, "fn")) {
            i = tok.end;
            continue;
        }
        const name_s = skipWsAndComments(rs_source, tok.end);
        const name_t = readIdentAt(rs_source, name_s) orelse {
            i = name_s;
            continue;
        };
        if (!std.mem.eql(u8, name_t.text, fn_name)) {
            i = name_t.end;
            continue;
        }
        const p_open = skipWsAndComments(rs_source, name_t.end);
        const p_close = findMatchingDelim(rs_source, p_open, '(', ')') orelse {
            i = name_t.end;
            continue;
        };
        var b_open = skipWsAndComments(rs_source, p_close + 1);
        while (b_open < rs_source.len and rs_source[b_open] != '{' and rs_source[b_open] != ';') : (b_open += 1) {}
        if (b_open >= rs_source.len or rs_source[b_open] != '{') {
            i = p_close + 1;
            continue;
        }
        const b_close = findMatchingDelim(rs_source, b_open, '{', '}') orelse return null;
        return .{
            .params_start = p_open + 1,
            .params_end = p_close,
            .body_start = b_open + 1,
            .body_end = b_close,
        };
    }
    return null;
}

/// Returns `true` if `param_name` is projected via `.field` (not `.method(...)`) inside `fn <fn_name>`.
pub fn fnUsesFieldSyntaxOnParam(rs_source: []const u8, fn_name: []const u8, param_name: []const u8) bool {
    const span = findFnSpan(rs_source, fn_name) orelse return false;
    const body = rs_source[span.body_start..span.body_end];
    var i: usize = 0;
    while (i + param_name.len < body.len) {
        if (!std.mem.startsWith(u8, body[i..], param_name)) {
            i += 1;
            continue;
        }
        if (i > 0 and isIdentChar(body[i - 1])) {
            i += 1;
            continue;
        }
        var j = i + param_name.len;
        if (j < body.len and isIdentChar(body[j])) {
            i += 1;
            continue;
        }
        j = skipWsAndComments(body, j);
        // Handle `param[idx].field` as well as `param.field` and `(*param).field`.
        if (j < body.len and body[j] == '[') {
            if (findMatchingDelim(body, j, '[', ']')) |c_brk| {
                j = skipWsAndComments(body, c_brk + 1);
            }
        }
        if (j < body.len and body[j] == ')') {
            j = skipWsAndComments(body, j + 1);
        }
        if (j < body.len and body[j] == '.') {
            const fld_s = skipWsAndComments(body, j + 1);
            if (readIdentAt(body, fld_s)) |fld| {
                const after_fld = skipWsAndComments(body, fld.end);
                if (after_fld >= body.len or body[after_fld] != '(') {
                    return true;
                }
            }
        }
        i += param_name.len;
    }
    return false;
}

/// Returns `true` if any Rust `fn` takes `&[type_name]` or `&mut [type_name]` and projects `.field`
/// on elements of that slice (requiring zero-copy `permuted_zero_pad` instead of `bit_packed_iso`).
pub fn anyFnProjectsSliceElemField(rs_source: []const u8, type_name: []const u8) bool {
    var i: usize = 0;
    while (i < rs_source.len) {
        i = skipWsAndComments(rs_source, i);
        if (i >= rs_source.len) break;
        const tok = readIdentAt(rs_source, i) orelse {
            i += 1;
            continue;
        };
        if (!std.mem.eql(u8, tok.text, "fn")) {
            i = tok.end;
            continue;
        }
        const name_s = skipWsAndComments(rs_source, tok.end);
        const name_t = readIdentAt(rs_source, name_s) orelse {
            i = name_s;
            continue;
        };
        const p_open = skipWsAndComments(rs_source, name_t.end);
        const p_close = findMatchingDelim(rs_source, p_open, '(', ')') orelse {
            i = name_t.end;
            continue;
        };
        const params_raw = rs_source[p_open + 1 .. p_close];
        const parts = splitTopLevelComma(params_raw);
        for (parts.items) |pitem| {
            if (std.mem.indexOfScalar(u8, pitem, ':')) |col_idx| {
                var pname = std.mem.trim(u8, pitem[0..col_idx], " \t\r\n");
                if (std.mem.startsWith(u8, pname, "mut ")) {
                    pname = std.mem.trim(u8, pname["mut ".len..], " \t\r\n");
                }
                const pty = std.mem.trim(u8, pitem[col_idx + 1 ..], " \t\r\n");
                const matches_slice =
                    (std.mem.startsWith(u8, pty, "&[") and std.mem.endsWith(u8, pty, "]") and
                        std.mem.eql(u8, std.mem.trim(u8, pty["&[".len .. pty.len - 1], " \t\r\n"), type_name)) or
                    (std.mem.startsWith(u8, pty, "&mut [") and std.mem.endsWith(u8, pty, "]") and
                        std.mem.eql(u8, std.mem.trim(u8, pty["&mut [".len .. pty.len - 1], " \t\r\n"), type_name));
                if (matches_slice and fnUsesFieldSyntaxOnParam(rs_source, name_t.text, pname)) {
                    return true;
                }
            }
        }
        i = p_close + 1;
    }
    return false;
}

/// Returns `true` when parameter `param_idx` of `fn <fn_name>` in `rs_source` is `&T` or `&mut T`
/// (and not `&str` or `&[T]`).
pub fn fnParamIsRefInRust(rs_source: []const u8, fn_name: []const u8, param_idx: usize) bool {
    const span = findFnSpan(rs_source, fn_name) orelse return false;
    const params_raw = rs_source[span.params_start..span.params_end];
    const parts = splitTopLevelComma(params_raw);
    if (param_idx >= parts.items.len) return false;
    const pitem = parts.items[param_idx];
    const col_idx = std.mem.indexOfScalar(u8, pitem, ':') orelse return false;
    const pty = std.mem.trim(u8, pitem[col_idx + 1 ..], " \t\r\n");
    if (!std.mem.startsWith(u8, pty, "&")) return false;
    if (std.mem.eql(u8, pty, "&str") or std.mem.startsWith(u8, pty, "&[") or std.mem.startsWith(u8, pty, "&mut [")) {
        return false;
    }
    return true;
}

fn containsStr(haystack: []const []const u8, needle: []const u8) bool {
    for (haystack) |h| {
        if (std.mem.eql(u8, h, needle)) return true;
    }
    return false;
}

/// Strip duplicate lifted `struct <Name> { ... }` definitions (and preceding `#[...]` attrs)
/// and rewrite `fn` parameters using `.field` projection on `bit_packed_iso` types to `<T>Unpacked`.
pub fn rewriteUserRustSource(
    alloc: std.mem.Allocator,
    rs_source: []const u8,
    bit_packed_types: []const []const u8,
    stripped_struct_types: []const []const u8,
) ![]const u8 {
    var out: std.ArrayList(u8) = .empty;
    var last_emit: usize = 0;
    var attr_block_start: ?usize = null;

    var i: usize = 0;
    while (i < rs_source.len) {
        const ws_end = skipWsAndComments(rs_source, i);
        if (ws_end >= rs_source.len) break;

        if (ws_end + 1 < rs_source.len and rs_source[ws_end] == '#' and rs_source[ws_end + 1] == '[') {
            if (findMatchingDelim(rs_source, ws_end + 1, '[', ']')) |c_idx| {
                if (attr_block_start == null) attr_block_start = ws_end;
                i = c_idx + 1;
                continue;
            }
        }

        const tok = readIdentAt(rs_source, ws_end) orelse {
            attr_block_start = null;
            i = ws_end + 1;
            continue;
        };

        var cur = tok;
        if (std.mem.eql(u8, cur.text, "pub")) {
            const nxt = skipWsAndComments(rs_source, cur.end);
            cur = readIdentAt(rs_source, nxt) orelse {
                attr_block_start = null;
                i = nxt;
                continue;
            };
        }

        if (std.mem.eql(u8, cur.text, "struct")) {
            const name_s = skipWsAndComments(rs_source, cur.end);
            if (readIdentAt(rs_source, name_s)) |name_t| {
                const brace_s = skipWsAndComments(rs_source, name_t.end);
                if (findMatchingDelim(rs_source, brace_s, '{', '}')) |brace_e| {
                    if (containsStr(stripped_struct_types, name_t.text)) {
                        const cut_start = attr_block_start orelse ws_end;
                        try out.appendSlice(alloc, rs_source[last_emit..cut_start]);
                        last_emit = brace_e + 1;
                        attr_block_start = null;
                        i = brace_e + 1;
                        continue;
                    }
                }
            }
            attr_block_start = null;
            i = cur.end;
            continue;
        }

        if (std.mem.eql(u8, cur.text, "fn") and bit_packed_types.len > 0) {
            const name_s = skipWsAndComments(rs_source, cur.end);
            if (readIdentAt(rs_source, name_s)) |name_t| {
                const p_open = skipWsAndComments(rs_source, name_t.end);
                if (findMatchingDelim(rs_source, p_open, '(', ')')) |p_close| {
                    const params_raw = rs_source[p_open + 1 .. p_close];
                    const param_items = try splitTopLevelCommaAlloc(alloc, params_raw);
                    var any_rewritten = false;
                    var new_params: std.ArrayList(u8) = .empty;
                    for (param_items, 0..) |pitem, pi| {
                        if (pi > 0) try new_params.appendSlice(alloc, ", ");
                        if (std.mem.indexOfScalar(u8, pitem, ':')) |col_idx| {
                            const lhs = std.mem.trim(u8, pitem[0..col_idx], " \t\r\n");
                            var pname = lhs;
                            if (std.mem.startsWith(u8, pname, "mut ")) {
                                pname = std.mem.trim(u8, pname["mut ".len..], " \t\r\n");
                            }
                            const pty = std.mem.trim(u8, pitem[col_idx + 1 ..], " \t\r\n");
                            var base_ty = pty;
                            var prefix: []const u8 = "";
                            if (std.mem.startsWith(u8, pty, "&mut ")) {
                                prefix = "&mut ";
                                base_ty = std.mem.trim(u8, pty["&mut ".len..], " \t\r\n");
                            } else if (std.mem.startsWith(u8, pty, "&")) {
                                prefix = "&";
                                base_ty = std.mem.trim(u8, pty[1..], " \t\r\n");
                            }
                            if (containsStr(bit_packed_types, base_ty) and fnUsesFieldSyntaxOnParam(rs_source, name_t.text, pname)) {
                                any_rewritten = true;
                                try new_params.appendSlice(alloc, lhs);
                                try new_params.appendSlice(alloc, ": ");
                                try new_params.appendSlice(alloc, prefix);
                                try new_params.appendSlice(alloc, base_ty);
                                try new_params.appendSlice(alloc, "Unpacked");
                                continue;
                            }
                        }
                        try new_params.appendSlice(alloc, pitem);
                    }
                    if (any_rewritten) {
                        try out.appendSlice(alloc, rs_source[last_emit .. p_open + 1]);
                        try out.appendSlice(alloc, new_params.items);
                        last_emit = p_close;
                    }
                    attr_block_start = null;
                    i = p_close + 1;
                    continue;
                }
            }
        }

        attr_block_start = null;
        i = cur.end;
    }

    try out.appendSlice(alloc, rs_source[last_emit..]);
    return try out.toOwnedSlice(alloc);
}

pub const InlinedCbKind = enum {
    scalar,
    slice_map,
    record_mask,
    slice_fold,
};

pub const LiftFieldInfo = struct {
    name: []const u8,
    is_bool: bool,
    is_packed: bool,
    rel_bit: usize,
};

pub const LiftRecordInfo = struct {
    name: []const u8,
    is_bit_packed_iso: bool,
    pack_len: usize,
    fields: []const LiftFieldInfo,
};

pub const Utf8VerifiedStrSpec = struct {
    ext_fn_name: []const u8,
    param_idx: usize,
};

const RecLocal = struct {
    var_name: []const u8,
    rec: *const LiftRecordInfo,
};

pub const AstFnDecl = @FieldType(ast.Decl.Kind, "fn_decl");

pub const InlinedRustCbSpec = struct {
    ext_fn_name: []const u8,
    param_idx: usize,
    cb_name: []const u8,
    cb_decl: AstFnDecl,
    kind: InlinedCbKind,
    records: []const LiftRecordInfo = &.{},
};

fn isScalarTypeExpr(source: []const u8, ty: ?*const ast.TypeExpr) bool {
    const t = ty orelse return false;
    return switch (t.*) {
        .primitive => |p| switch (p.prim) {
            .bool, .f32, .f64 => true,
            .unsigned, .signed => |bits| bits == 8 or bits == 16 or bits == 32 or bits == 64 or bits == 128,
        },
        .named => |nm| blk: {
            if (nm.path.len != 1 or nm.args.len != 0) break :blk false;
            const s = nm.path[0].slice(source);
            break :blk std.mem.eql(u8, s, "bool") or std.mem.eql(u8, s, "f32") or std.mem.eql(u8, s, "f64") or
                std.mem.eql(u8, s, "u8") or std.mem.eql(u8, s, "u16") or std.mem.eql(u8, s, "u32") or std.mem.eql(u8, s, "u64") or
                std.mem.eql(u8, s, "i8") or std.mem.eql(u8, s, "i16") or std.mem.eql(u8, s, "i32") or std.mem.eql(u8, s, "i64");
        },
        else => false,
    };
}

fn isStringTypeExpr(source: []const u8, ty: ?*const ast.TypeExpr) bool {
    const t = ty orelse return false;
    return switch (t.*) {
        .named => |nm| nm.path.len == 1 and nm.args.len == 0 and std.mem.eql(u8, nm.path[0].slice(source), "String"),
        else => false,
    };
}

fn emitRustAstScalarType(source: []const u8, ty: *const ast.TypeExpr, w: anytype) !void {
    switch (ty.*) {
        .primitive => |p| switch (p.prim) {
            .bool => try w.writeAll("bool"),
            .f32 => try w.writeAll("f32"),
            .f64 => try w.writeAll("f64"),
            .unsigned => |bits| try w.print("u{d}", .{bits}),
            .signed => |bits| try w.print("i{d}", .{bits}),
        },
        .named => |nm| {
            if (nm.path.len == 1) {
                try w.writeAll(nm.path[0].slice(source));
            } else {
                try w.writeAll("usize");
            }
        },
        else => try w.writeAll("usize"),
    }
}

fn findLiftRecord(records: []const LiftRecordInfo, name: []const u8) ?*const LiftRecordInfo {
    for (records) |*r| {
        if (std.mem.eql(u8, r.name, name)) return r;
    }
    return null;
}

fn findRecLocal(rec_locals: []const RecLocal, name: []const u8) ?*const LiftRecordInfo {
    for (rec_locals) |rl| {
        if (std.mem.eql(u8, rl.var_name, name)) return rl.rec;
    }
    return null;
}

fn findLiftField(rec: *const LiftRecordInfo, name: []const u8) ?LiftFieldInfo {
    for (rec.fields) |f| {
        if (std.mem.eql(u8, f.name, name)) return f;
    }
    return null;
}

fn recordTypeNameExpr(source: []const u8, ty: ?*const ast.TypeExpr) ?[]const u8 {
    const t = ty orelse return null;
    return switch (t.*) {
        .named => |nm| blk: {
            if (nm.path.len == 1 and nm.args.len == 0) break :blk nm.path[0].slice(source);
            if (nm.path.len == 1 and std.mem.eql(u8, nm.path[0].slice(source), "View") and nm.args.len >= 1) {
                break :blk recordTypeNameExpr(source, nm.args[0]);
            }
            break :blk null;
        },
        else => null,
    };
}

fn isInlineableScalarExpr(
    source: []const u8,
    expr: *const ast.Expr,
    locals: []const []const u8,
    rec_locals: []const RecLocal,
    slice_name: ?[]const u8,
    idx_name: ?[]const u8,
) bool {
    switch (expr.*) {
        .int_lit, .float_lit, .bool_lit => return true,
        .ident => |sp| {
            const nm = sp.slice(source);
            return containsStr(locals, nm);
        },
        .cast => |c| {
            if (!isScalarTypeExpr(source, c.ty)) return false;
            return isInlineableScalarExpr(source, c.expr, locals, rec_locals, slice_name, idx_name);
        },
        .field => |f| {
            if (f.target.* == .ident) {
                const tname = f.target.ident.slice(source);
                const fname = f.name.slice(source);
                if (std.mem.eql(u8, fname, "len")) {
                    return containsStr(locals, tname);
                }
                if (findRecLocal(rec_locals, tname)) |rec| {
                    return findLiftField(rec, fname) != null;
                }
            }
            return false;
        },
        .index => |ix| {
            if (slice_name != null and idx_name != null and ix.target.* == .ident and ix.idx.* == .ident) {
                return std.mem.eql(u8, ix.target.ident.slice(source), slice_name.?) and
                    std.mem.eql(u8, ix.idx.ident.slice(source), idx_name.?);
            }
            return false;
        },
        .unary => |u| {
            if (u.op != .neg and u.op != .not and u.op != .bit_not) return false;
            return isInlineableScalarExpr(source, u.operand, locals, rec_locals, slice_name, idx_name);
        },
        .binary => |b| {
            const ok_op = switch (b.op) {
                .add, .sub, .mul, .add_wrap, .sub_wrap, .mul_wrap, .add_sat, .sub_sat, .mul_sat,
                .bit_and, .bit_or, .bit_xor, .shl, .shr, .eq, .ne, .lt, .le, .gt, .ge, .and_op, .or_op => true,
                else => false,
            };
            if (!ok_op) return false;
            return isInlineableScalarExpr(source, b.left, locals, rec_locals, slice_name, idx_name) and
                isInlineableScalarExpr(source, b.right, locals, rec_locals, slice_name, idx_name);
        },
        .if_expr => |ie| {
            if (ie.else_branch == null or ie.then_block.stmts.len != 0 or ie.then_block.tail == null) return false;
            if (ie.else_branch.?.* != .block) return false;
            const eb = ie.else_branch.?.block;
            if (eb.stmts.len != 0 or eb.tail == null) return false;
            return isInlineableScalarExpr(source, ie.cond, locals, rec_locals, slice_name, idx_name) and
                isInlineableScalarExpr(source, ie.then_block.tail.?, locals, rec_locals, slice_name, idx_name) and
                isInlineableScalarExpr(source, eb.tail.?, locals, rec_locals, slice_name, idx_name);
        },
        else => return false,
    }
}

const MaskMatchResult = struct {
    target_var: []const u8,
    mask: u8,
    expected: u8,
    count: usize,
};

fn collectAndLeaves(expr: *const ast.Expr, out: *[32]*const ast.Expr, len: *usize) bool {
    if (expr.* == .binary and expr.binary.op == .and_op) {
        if (!collectAndLeaves(expr.binary.left, out, len)) return false;
        return collectAndLeaves(expr.binary.right, out, len);
    }
    if (len.* >= out.len) return false;
    out[len.*] = expr;
    len.* += 1;
    return true;
}

fn tryMatchPackedMask(
    source: []const u8,
    expr: *const ast.Expr,
    rec_locals: []const RecLocal,
    rest_leaves: *[32]*const ast.Expr,
    rest_len: *usize,
) ?MaskMatchResult {
    if (expr.* != .binary or expr.binary.op != .and_op) return null;
    var leaves: [32]*const ast.Expr = undefined;
    var leaves_len: usize = 0;
    if (!collectAndLeaves(expr, &leaves, &leaves_len) or leaves_len < 2) return null;

    var target_var: ?[]const u8 = null;
    var mask: u8 = 0;
    var expected: u8 = 0;
    var count: usize = 0;
    rest_len.* = 0;

    for (leaves[0..leaves_len]) |lf| {
        var neg = false;
        var inner = lf;
        if (inner.* == .unary and inner.unary.op == .not) {
            neg = true;
            inner = inner.unary.operand;
        }
        if (inner.* == .field and inner.field.target.* == .ident) {
            const vname = inner.field.target.ident.slice(source);
            const fname = inner.field.name.slice(source);
            if (findRecLocal(rec_locals, vname)) |rec| {
                if (rec.is_bit_packed_iso and rec.pack_len > 0) {
                    if (findLiftField(rec, fname)) |fld| {
                        if (fld.is_bool and fld.is_packed and fld.rel_bit < 8 and
                            (target_var == null or std.mem.eql(u8, target_var.?, vname)))
                        {
                            const bit: u8 = @as(u8, 1) << @intCast(fld.rel_bit);
                            const exp_bit: u8 = if (neg) 0 else bit;
                            if ((mask & bit) != 0 and (expected & bit) != exp_bit) return null;
                            target_var = vname;
                            mask |= bit;
                            if (!neg) expected |= bit;
                            count += 1;
                            continue;
                        }
                    }
                }
            }
        }
        rest_leaves[rest_len.*] = lf;
        rest_len.* += 1;
    }

    if (count >= 2 and target_var != null) {
        return .{ .target_var = target_var.?, .mask = mask, .expected = expected, .count = count };
    }
    return null;
}

fn emitInlinedRustExpr(
    source: []const u8,
    expr: *const ast.Expr,
    rec_locals: []const RecLocal,
    w: anytype,
) !void {
    var rest_leaves: [32]*const ast.Expr = undefined;
    var rest_len: usize = 0;
    if (tryMatchPackedMask(source, expr, rec_locals, &rest_leaves, &rest_len)) |mm| {
        try w.writeByte('(');
        try w.print("{s}.matches_mask(0x{x:0>2}, 0x{x:0>2})", .{ mm.target_var, mm.mask, mm.expected });
        for (rest_leaves[0..rest_len]) |rl| {
            try w.writeAll(" && ");
            try emitInlinedRustExpr(source, rl, rec_locals, w);
        }
        try w.writeByte(')');
        return;
    }
    switch (expr.*) {
        .int_lit => |sp| try w.writeAll(sp.slice(source)),
        .float_lit => |sp| try w.writeAll(sp.slice(source)),
        .bool_lit => |b| try w.writeAll(if (b.value) "true" else "false"),
        .ident => |sp| try w.writeAll(sp.slice(source)),
        .cast => |c| {
            try w.writeAll("((");
            try emitInlinedRustExpr(source, c.expr, rec_locals, w);
            try w.writeAll(") as ");
            try emitRustAstScalarType(source, c.ty, w);
            try w.writeByte(')');
        },
        .field => |f| {
            if (f.target.* == .ident) {
                const tname = f.target.ident.slice(source);
                const fname = f.name.slice(source);
                if (findRecLocal(rec_locals, tname)) |rec| {
                    if (findLiftField(rec, fname)) |fld| {
                        if (fld.is_packed) {
                            try w.print("{s}.{s}()", .{ tname, fname });
                        } else {
                            try w.print("{s}.{s}", .{ tname, fname });
                        }
                        return;
                    }
                }
            }
            try w.writeByte('(');
            try emitInlinedRustExpr(source, f.target, rec_locals, w);
            try w.writeAll(").len() as u64");
        },
        .index => |ix| {
            try emitInlinedRustExpr(source, ix.target, rec_locals, w);
            try w.writeByte('[');
            try emitInlinedRustExpr(source, ix.idx, rec_locals, w);
            try w.writeByte(']');
        },
        .unary => |u| {
            try w.writeByte('(');
            switch (u.op) {
                .neg => try w.writeByte('-'),
                .not, .bit_not => try w.writeByte('!'),
                else => {},
            }
            try emitInlinedRustExpr(source, u.operand, rec_locals, w);
            try w.writeByte(')');
        },
        .binary => |b| {
            switch (b.op) {
                .add_wrap, .sub_wrap, .mul_wrap, .add_sat, .sub_sat, .mul_sat => {
                    const method = switch (b.op) {
                        .add_wrap => "wrapping_add",
                        .sub_wrap => "wrapping_sub",
                        .mul_wrap => "wrapping_mul",
                        .add_sat => "saturating_add",
                        .sub_sat => "saturating_sub",
                        .mul_sat => "saturating_mul",
                        else => unreachable,
                    };
                    try w.writeByte('(');
                    try emitInlinedRustExpr(source, b.left, rec_locals, w);
                    try w.print(").{s}(", .{method});
                    try emitInlinedRustExpr(source, b.right, rec_locals, w);
                    try w.writeByte(')');
                },
                else => {
                    try w.writeByte('(');
                    try emitInlinedRustExpr(source, b.left, rec_locals, w);
                    try w.print(" {s} ", .{b.op.symbol()});
                    try emitInlinedRustExpr(source, b.right, rec_locals, w);
                    try w.writeByte(')');
                },
            }
        },
        .if_expr => |ie| {
            try w.writeAll("if ");
            try emitInlinedRustExpr(source, ie.cond, rec_locals, w);
            try w.writeAll(" { ");
            try emitInlinedRustExpr(source, ie.then_block.tail.?, rec_locals, w);
            try w.writeAll(" } else { ");
            try emitInlinedRustExpr(source, ie.else_branch.?.block.tail.?, rec_locals, w);
            try w.writeAll(" }");
        },
        else => {},
    }
}

fn isValidAccUpdateStmt(
    source: []const u8,
    st: ast.Stmt,
    acc_name: []const u8,
    locals: []const []const u8,
    rec_locals: []const RecLocal,
    slice_name: []const u8,
    idx_name: []const u8,
) bool {
    switch (st) {
        .assign_stmt => |as| {
            if (as.target.* != .ident or !std.mem.eql(u8, as.target.ident.slice(source), acc_name)) return false;
            if (as.op != .assign and as.op != .add_assign and as.op != .sub_assign) return false;
            return isInlineableScalarExpr(source, as.value, locals, rec_locals, slice_name, idx_name);
        },
        .expr_stmt => |es| {
            if (es.expr.* != .if_expr) return false;
            const ie = es.expr.if_expr;
            if (ie.then_block.tail != null or ie.then_block.stmts.len != 1) return false;
            if (!isInlineableScalarExpr(source, ie.cond, locals, rec_locals, slice_name, idx_name)) return false;
            if (!isValidAccUpdateStmt(source, ie.then_block.stmts[0], acc_name, locals, rec_locals, slice_name, idx_name)) return false;
            if (ie.else_branch) |eb| {
                if (eb.* != .block or eb.block.tail != null or eb.block.stmts.len != 1) return false;
                if (!isValidAccUpdateStmt(source, eb.block.stmts[0], acc_name, locals, rec_locals, slice_name, idx_name)) return false;
            }
            return true;
        },
        else => return false,
    }
}

fn emitAccUpdateStmt(
    source: []const u8,
    st: ast.Stmt,
    acc_name: []const u8,
    rec_locals: []const RecLocal,
    indent: []const u8,
    w: anytype,
) !void {
    switch (st) {
        .assign_stmt => |as| {
            try w.print("{s}{s} ", .{ indent, acc_name });
            switch (as.op) {
                .assign => try w.writeAll("= "),
                .add_assign => try w.writeAll("+= "),
                .sub_assign => try w.writeAll("-= "),
                else => try w.writeAll("= "),
            }
            try emitInlinedRustExpr(source, as.value, rec_locals, w);
            try w.writeAll(";\n");
        },
        .expr_stmt => |es| {
            const ie = es.expr.if_expr;
            try w.print("{s}if ", .{indent});
            try emitInlinedRustExpr(source, ie.cond, rec_locals, w);
            try w.writeAll(" {\n");
            var deeper: [64]u8 = undefined;
            const dlen = @min(indent.len + 4, deeper.len);
            @memcpy(deeper[0..indent.len], indent);
            @memset(deeper[indent.len..dlen], ' ');
            try emitAccUpdateStmt(source, ie.then_block.stmts[0], acc_name, rec_locals, deeper[0..dlen], w);
            if (ie.else_branch) |eb| {
                try w.print("{s}}} else {{\n", .{indent});
                try emitAccUpdateStmt(source, eb.block.stmts[0], acc_name, rec_locals, deeper[0..dlen], w);
            }
            try w.print("{s}}}\n", .{indent});
        },
        else => {},
    }
}

pub fn classifyInlineableCallback(
    alloc: std.mem.Allocator,
    source: []const u8,
    fd: AstFnDecl,
    records: []const LiftRecordInfo,
) ?InlinedCbKind {
    // Kind 2: `slice_map` — fn(xs: [mut T], ...) { for i in 0..xs.len { ...; xs[i] = expr } }
    if (fd.params.len >= 1 and fd.params[0].ty != null and fd.params[0].ty.?.* == .slice and
        fd.params[0].ty.?.slice.mutable and isScalarTypeExpr(source, fd.params[0].ty.?.slice.elem) and
        fd.ret == null and fd.body.tail == null and fd.body.stmts.len == 1 and fd.body.stmts[0] == .for_stmt)
    {
        var ok_rest = true;
        var locals: std.ArrayList([]const u8) = .empty;
        for (fd.params[1..]) |p| {
            if (!isScalarTypeExpr(source, p.ty)) ok_rest = false;
            locals.append(alloc, p.name.slice(source)) catch {};
        }
        const fs = fd.body.stmts[0].for_stmt;
        const slice_name = fd.params[0].name.slice(source);
        if (ok_rest and fs.pattern.* == .ident and fs.iter.* == .binary and fs.iter.binary.op == .range and
            fs.iter.binary.left.* == .int_lit and std.mem.eql(u8, fs.iter.binary.left.int_lit.slice(source), "0") and
            fs.iter.binary.right.* == .field and std.mem.eql(u8, fs.iter.binary.right.field.name.slice(source), "len") and
            fs.iter.binary.right.field.target.* == .ident and
            std.mem.eql(u8, fs.iter.binary.right.field.target.ident.slice(source), slice_name) and
            fs.body.tail == null and fs.body.stmts.len >= 1)
        {
            const idx_name = fs.pattern.ident.name.slice(source);
            locals.append(alloc, idx_name) catch {};
            var valid_loop = true;
            for (fs.body.stmts[0 .. fs.body.stmts.len - 1]) |st| {
                if (st == .let_stmt and st.let_stmt.pattern.* == .ident and
                    isInlineableScalarExpr(source, st.let_stmt.value, locals.items, &.{}, slice_name, idx_name))
                {
                    locals.append(alloc, st.let_stmt.pattern.ident.name.slice(source)) catch {};
                } else {
                    valid_loop = false;
                    break;
                }
            }
            const last_st = fs.body.stmts[fs.body.stmts.len - 1];
            if (valid_loop and last_st == .assign_stmt and last_st.assign_stmt.op == .assign and
                last_st.assign_stmt.target.* == .index and
                last_st.assign_stmt.target.index.target.* == .ident and
                std.mem.eql(u8, last_st.assign_stmt.target.index.target.ident.slice(source), slice_name) and
                last_st.assign_stmt.target.index.idx.* == .ident and
                std.mem.eql(u8, last_st.assign_stmt.target.index.idx.ident.slice(source), idx_name) and
                isInlineableScalarExpr(source, last_st.assign_stmt.value, locals.items, &.{}, slice_name, idx_name))
            {
                return .slice_map;
            }
        }
    }

    // Kind 4: `slice_fold` — fn(xs: [T], ...) -> Scalar { let mut acc = ...; for i in 0..xs.len { ...; acc update }; acc }
    if (fd.params.len >= 1 and fd.params[0].ty != null and fd.params[0].ty.?.* == .slice and
        !fd.params[0].ty.?.slice.mutable and isScalarTypeExpr(source, fd.ret) and
        fd.body.stmts.len == 2 and fd.body.stmts[0] == .let_stmt and fd.body.stmts[1] == .for_stmt and
        fd.body.tail != null and fd.body.tail.?.* == .ident)
    {
        const elem_ty = fd.params[0].ty.?.slice.elem;
        const elem_rec: ?*const LiftRecordInfo = if (recordTypeNameExpr(source, elem_ty)) |rname|
            findLiftRecord(records, rname)
        else
            null;
        const elem_ok = isScalarTypeExpr(source, elem_ty) or elem_rec != null;
        var ok_rest = elem_ok;
        var locals: std.ArrayList([]const u8) = .empty;
        for (fd.params[1..]) |p| {
            if (!isScalarTypeExpr(source, p.ty)) ok_rest = false;
            locals.append(alloc, p.name.slice(source)) catch {};
        }
        const acc_let = fd.body.stmts[0].let_stmt;
        const fs = fd.body.stmts[1].for_stmt;
        const slice_name = fd.params[0].name.slice(source);
        if (ok_rest and acc_let.mutable and acc_let.pattern.* == .ident and
            isInlineableScalarExpr(source, acc_let.value, locals.items, &.{}, null, null))
        {
            const acc_name = acc_let.pattern.ident.name.slice(source);
            if (std.mem.eql(u8, fd.body.tail.?.ident.slice(source), acc_name) and
                fs.pattern.* == .ident and fs.iter.* == .binary and fs.iter.binary.op == .range and
                fs.iter.binary.left.* == .int_lit and std.mem.eql(u8, fs.iter.binary.left.int_lit.slice(source), "0") and
                fs.iter.binary.right.* == .field and std.mem.eql(u8, fs.iter.binary.right.field.name.slice(source), "len") and
                fs.iter.binary.right.field.target.* == .ident and
                std.mem.eql(u8, fs.iter.binary.right.field.target.ident.slice(source), slice_name) and
                fs.body.stmts.len + (if (fs.body.tail != null) @as(usize, 1) else @as(usize, 0)) >= 1)
            {
                locals.append(alloc, acc_name) catch {};
                const idx_name = fs.pattern.ident.name.slice(source);
                locals.append(alloc, idx_name) catch {};
                var rec_locals: std.ArrayList(RecLocal) = .empty;
                var valid_loop = true;
                const let_count = if (fs.body.tail != null) fs.body.stmts.len else fs.body.stmts.len - 1;
                for (fs.body.stmts[0..let_count]) |st| {
                    if (st == .let_stmt and st.let_stmt.pattern.* == .ident) {
                        const vname = st.let_stmt.pattern.ident.name.slice(source);
                        const val = st.let_stmt.value;
                        if (elem_rec != null and val.* == .index and val.index.target.* == .ident and
                            val.index.idx.* == .ident and
                            std.mem.eql(u8, val.index.target.ident.slice(source), slice_name) and
                            std.mem.eql(u8, val.index.idx.ident.slice(source), idx_name))
                        {
                            rec_locals.append(alloc, .{ .var_name = vname, .rec = elem_rec.? }) catch {};
                        } else if (isInlineableScalarExpr(source, val, locals.items, rec_locals.items, slice_name, idx_name)) {
                            locals.append(alloc, vname) catch {};
                        } else {
                            valid_loop = false;
                            break;
                        }
                    } else {
                        valid_loop = false;
                        break;
                    }
                }
                const last_st: ast.Stmt = if (fs.body.tail) |t|
                    .{ .expr_stmt = .{ .span = t.getSpan(), .attrs = &.{}, .expr = t, .has_semi = false } }
                else
                    fs.body.stmts[fs.body.stmts.len - 1];
                if (valid_loop and isValidAccUpdateStmt(source, last_st, acc_name, locals.items, rec_locals.items, slice_name, idx_name)) {
                    return .slice_fold;
                }
            }
        }
    }

    // Kind 1 & 3: `scalar` or `record_mask` — pure scalar / String.len / lifted-record field & mask function
    if (fd.ret != null and !isScalarTypeExpr(source, fd.ret)) return null;
    var locals: std.ArrayList([]const u8) = .empty;
    var rec_locals: std.ArrayList(RecLocal) = .empty;
    var has_record_param = false;
    for (fd.params) |p| {
        if (isScalarTypeExpr(source, p.ty) or isStringTypeExpr(source, p.ty)) {
            locals.append(alloc, p.name.slice(source)) catch {};
        } else if (recordTypeNameExpr(source, p.ty)) |rname| {
            if (findLiftRecord(records, rname)) |rec| {
                rec_locals.append(alloc, .{ .var_name = p.name.slice(source), .rec = rec }) catch {};
                has_record_param = true;
            } else {
                return null;
            }
        } else {
            return null;
        }
    }
    for (fd.body.stmts) |st| {
        if (st == .let_stmt and st.let_stmt.pattern.* == .ident and
            isInlineableScalarExpr(source, st.let_stmt.value, locals.items, rec_locals.items, null, null))
        {
            locals.append(alloc, st.let_stmt.pattern.ident.name.slice(source)) catch {};
        } else {
            return null;
        }
    }
    if (fd.body.tail) |t| {
        if (isInlineableScalarExpr(source, t, locals.items, rec_locals.items, null, null)) {
            return if (has_record_param) .record_mask else .scalar;
        }
    }
    return null;
}

pub fn emitInlinedRustCallbackBody(
    source: []const u8,
    fd: AstFnDecl,
    kind: InlinedCbKind,
    records: []const LiftRecordInfo,
    w: anytype,
) !void {
    var rec_buf: [16]RecLocal = undefined;
    var rec_len: usize = 0;
    for (fd.params) |p| {
        if (recordTypeNameExpr(source, p.ty)) |rname| {
            if (findLiftRecord(records, rname)) |rec| {
                if (rec_len < rec_buf.len) {
                    rec_buf[rec_len] = .{ .var_name = p.name.slice(source), .rec = rec };
                    rec_len += 1;
                }
            }
        }
    }

    switch (kind) {
        .scalar, .record_mask => {
            for (fd.body.stmts) |st| {
                const ls = st.let_stmt;
                try w.print("        let {s} = ", .{ls.pattern.ident.name.slice(source)});
                try emitInlinedRustExpr(source, ls.value, rec_buf[0..rec_len], w);
                try w.writeAll(";\n");
            }
            if (fd.body.tail) |t| {
                try w.writeAll("        ");
                try emitInlinedRustExpr(source, t, rec_buf[0..rec_len], w);
                try w.writeByte('\n');
            }
        },
        .slice_map => {
            const fs = fd.body.stmts[0].for_stmt;
            const slice_name = fd.params[0].name.slice(source);
            const idx_name = fs.pattern.ident.name.slice(source);
            try w.print("        for {s} in 0..{s}.len() {{\n", .{ idx_name, slice_name });
            for (fs.body.stmts[0 .. fs.body.stmts.len - 1]) |st| {
                const ls = st.let_stmt;
                try w.print("            let {s} = ", .{ls.pattern.ident.name.slice(source)});
                try emitInlinedRustExpr(source, ls.value, rec_buf[0..rec_len], w);
                try w.writeAll(";\n");
            }
            const last_st = fs.body.stmts[fs.body.stmts.len - 1].assign_stmt;
            try w.print("            {s}[{s}] = ", .{ slice_name, idx_name });
            try emitInlinedRustExpr(source, last_st.value, rec_buf[0..rec_len], w);
            try w.writeAll(";\n        }\n");
        },
        .slice_fold => {
            const elem_ty = fd.params[0].ty.?.slice.elem;
            const elem_rec: ?*const LiftRecordInfo = if (recordTypeNameExpr(source, elem_ty)) |rname|
                findLiftRecord(records, rname)
            else
                null;
            const acc_let = fd.body.stmts[0].let_stmt;
            const acc_name = acc_let.pattern.ident.name.slice(source);
            try w.print("        let mut {s}", .{acc_name});
            if (fd.ret) |rt| {
                try w.writeAll(": ");
                try emitRustAstScalarType(source, rt, w);
            }
            try w.writeAll(" = ");
            try emitInlinedRustExpr(source, acc_let.value, rec_buf[0..rec_len], w);
            try w.writeAll(";\n");

            const fs = fd.body.stmts[1].for_stmt;
            const slice_name = fd.params[0].name.slice(source);
            const idx_name = fs.pattern.ident.name.slice(source);
            try w.print("        for {s} in 0..{s}.len() {{\n", .{ idx_name, slice_name });
            const let_count = if (fs.body.tail != null) fs.body.stmts.len else fs.body.stmts.len - 1;
            for (fs.body.stmts[0..let_count]) |st| {
                const ls = st.let_stmt;
                const vname = ls.pattern.ident.name.slice(source);
                if (elem_rec != null and ls.value.* == .index and rec_len < rec_buf.len) {
                    rec_buf[rec_len] = .{ .var_name = vname, .rec = elem_rec.? };
                    rec_len += 1;
                    try w.print("            let {s} = &{s}[{s}];\n", .{ vname, slice_name, idx_name });
                } else {
                    try w.print("            let {s} = ", .{vname});
                    try emitInlinedRustExpr(source, ls.value, rec_buf[0..rec_len], w);
                    try w.writeAll(";\n");
                }
            }
            const last_st: ast.Stmt = if (fs.body.tail) |t|
                .{ .expr_stmt = .{ .span = t.getSpan(), .attrs = &.{}, .expr = t, .has_semi = false } }
            else
                fs.body.stmts[fs.body.stmts.len - 1];
            try emitAccUpdateStmt(source, last_st, acc_name, rec_buf[0..rec_len], "            ", w);
            try w.print("        }}\n        {s}\n", .{acc_name});
        },
    }
}

fn scanExprCalls(
    alloc: std.mem.Allocator,
    source: []const u8,
    expr: *const ast.Expr,
    ext_name: []const u8,
    param_idx: usize,
    seen_cb: *?[]const u8,
    disqualified: *bool,
) void {
    if (disqualified.*) return;
    switch (expr.*) {
        .call => |c| {
            var callee_match = false;
            if (c.callee.* == .ident and std.mem.eql(u8, c.callee.ident.slice(source), ext_name)) {
                callee_match = true;
            } else if (c.callee.* == .field and std.mem.eql(u8, c.callee.field.name.slice(source), ext_name)) {
                callee_match = true;
            }
            if (callee_match) {
                if (param_idx >= c.args.len or c.args[param_idx].value.* != .ident) {
                    disqualified.* = true;
                    return;
                }
                const arg_nm = c.args[param_idx].value.ident.slice(source);
                if (seen_cb.*) |prev| {
                    if (!std.mem.eql(u8, prev, arg_nm)) {
                        disqualified.* = true;
                        return;
                    }
                } else {
                    seen_cb.* = arg_nm;
                }
            }
            scanExprCalls(alloc, source, c.callee, ext_name, param_idx, seen_cb, disqualified);
            for (c.args) |a| {
                scanExprCalls(alloc, source, a.value, ext_name, param_idx, seen_cb, disqualified);
            }
        },
        .binary => |b| {
            scanExprCalls(alloc, source, b.left, ext_name, param_idx, seen_cb, disqualified);
            scanExprCalls(alloc, source, b.right, ext_name, param_idx, seen_cb, disqualified);
        },
        .unary => |u| scanExprCalls(alloc, source, u.operand, ext_name, param_idx, seen_cb, disqualified),
        .cast => |c| scanExprCalls(alloc, source, c.expr, ext_name, param_idx, seen_cb, disqualified),
        .field => |f| scanExprCalls(alloc, source, f.target, ext_name, param_idx, seen_cb, disqualified),
        .index => |ix| {
            scanExprCalls(alloc, source, ix.target, ext_name, param_idx, seen_cb, disqualified);
            scanExprCalls(alloc, source, ix.idx, ext_name, param_idx, seen_cb, disqualified);
        },
        .if_expr => |ie| {
            scanExprCalls(alloc, source, ie.cond, ext_name, param_idx, seen_cb, disqualified);
            scanBlockCalls(alloc, source, ie.then_block, ext_name, param_idx, seen_cb, disqualified);
            if (ie.else_branch) |eb| scanExprCalls(alloc, source, eb, ext_name, param_idx, seen_cb, disqualified);
        },
        .block => |b| scanBlockCalls(alloc, source, b, ext_name, param_idx, seen_cb, disqualified),
        .case_expr => |ce| {
            for (ce.subjects) |s| scanExprCalls(alloc, source, s, ext_name, param_idx, seen_cb, disqualified);
            for (ce.arms) |arm| scanExprCalls(alloc, source, arm.body, ext_name, param_idx, seen_cb, disqualified);
        },
        .tuple => |t| for (t.elems) |e| scanExprCalls(alloc, source, e, ext_name, param_idx, seen_cb, disqualified),
        .list => |l| for (l.elems) |e| scanExprCalls(alloc, source, e, ext_name, param_idx, seen_cb, disqualified),
        else => {},
    }
}

fn scanBlockCalls(
    alloc: std.mem.Allocator,
    source: []const u8,
    blk: ast.Block,
    ext_name: []const u8,
    param_idx: usize,
    seen_cb: *?[]const u8,
    disqualified: *bool,
) void {
    for (blk.stmts) |st| {
        switch (st) {
            .let_stmt => |ls| scanExprCalls(alloc, source, ls.value, ext_name, param_idx, seen_cb, disqualified),
            .assign_stmt => |as| scanExprCalls(alloc, source, as.value, ext_name, param_idx, seen_cb, disqualified),
            .return_stmt => |rs| if (rs.value) |v| scanExprCalls(alloc, source, v, ext_name, param_idx, seen_cb, disqualified),
            .expr_stmt => |es| scanExprCalls(alloc, source, es.expr, ext_name, param_idx, seen_cb, disqualified),
            .while_stmt => |ws| {
                scanExprCalls(alloc, source, ws.cond, ext_name, param_idx, seen_cb, disqualified);
                scanBlockCalls(alloc, source, ws.body, ext_name, param_idx, seen_cb, disqualified);
            },
            .for_stmt => |fs| {
                scanExprCalls(alloc, source, fs.iter, ext_name, param_idx, seen_cb, disqualified);
                scanBlockCalls(alloc, source, fs.body, ext_name, param_idx, seen_cb, disqualified);
            },
            else => {},
        }
    }
    if (blk.tail) |t| scanExprCalls(alloc, source, t, ext_name, param_idx, seen_cb, disqualified);
}

pub fn collectInlinedRustCallbacks(
    alloc: std.mem.Allocator,
    tree: *const ast.Ast,
    records: []const LiftRecordInfo,
) ![]const InlinedRustCbSpec {
    var out: std.ArrayList(InlinedRustCbSpec) = .empty;
    for (tree.module.decls) |decl| {
        if (decl.kind != .fn_decl) continue;
        const ext_fd = decl.kind.fn_decl;
        var has_ext_rust = false;
        for (decl.attrs) |a| {
            if (std.mem.eql(u8, a.name.slice(tree.source), "external")) {
                has_ext_rust = true;
                break;
            }
        }
        if (!has_ext_rust) continue;
        const ext_name = ext_fd.name.slice(tree.source);
        for (ext_fd.params, 0..) |p, pi| {
            if (p.ty == null or p.ty.?.* != .fn_type) continue;
            var seen_cb: ?[]const u8 = null;
            var disqualified = false;
            for (tree.module.decls) |d2| {
                if (d2.kind != .fn_decl) continue;
                const fd2 = d2.kind.fn_decl;
                if (fd2.has_body) {
                    scanBlockCalls(alloc, tree.source, fd2.body, ext_name, pi, &seen_cb, &disqualified);
                }
            }
            if (disqualified or seen_cb == null) continue;
            const cb_name = seen_cb.?;
            for (tree.module.decls) |d3| {
                if (d3.kind != .fn_decl) continue;
                const cb_fd = d3.kind.fn_decl;
                if (!cb_fd.has_body) continue;
                if (!std.mem.eql(u8, cb_fd.name.slice(tree.source), cb_name)) continue;
                if (classifyInlineableCallback(alloc, tree.source, cb_fd, records)) |kind| {
                    try out.append(alloc, .{
                        .ext_fn_name = ext_name,
                        .param_idx = pi,
                        .cb_name = cb_name,
                        .cb_decl = cb_fd,
                        .kind = kind,
                        .records = records,
                    });
                }
                break;
            }
        }
    }
    return try out.toOwnedSlice(alloc);
}

fn isExprVerifiedUtf8(
    source: []const u8,
    expr: *const ast.Expr,
    verified_locals: []const []const u8,
) bool {
    switch (expr.*) {
        .string_lit => return true,
        .ident => |sp| return containsStr(verified_locals, sp.slice(source)),
        .call => |c| {
            if (c.callee.* == .field and c.callee.field.target.* == .ident and
                std.mem.eql(u8, c.callee.field.target.ident.slice(source), "str"))
            {
                const method = c.callee.field.name.slice(source);
                if (std.mem.eql(u8, method, "concat") and c.args.len == 2) {
                    return isExprVerifiedUtf8(source, c.args[0].value, verified_locals) and
                        isExprVerifiedUtf8(source, c.args[1].value, verified_locals);
                }
                if (std.mem.eql(u8, method, "repeat") and c.args.len == 2) {
                    return isExprVerifiedUtf8(source, c.args[0].value, verified_locals);
                }
            }
            return false;
        },
        else => return false,
    }
}

fn removeStr(list: *std.ArrayList([]const u8), target: []const u8) void {
    var i: usize = 0;
    while (i < list.items.len) {
        if (std.mem.eql(u8, list.items[i], target)) {
            _ = list.orderedRemove(i);
        } else {
            i += 1;
        }
    }
}

fn scanUtf8ExprCalls(
    source: []const u8,
    expr: *const ast.Expr,
    verified_locals: []const []const u8,
    ext_name: []const u8,
    param_idx: usize,
    call_count: *usize,
    all_verified: *bool,
) void {
    if (!all_verified.*) return;
    switch (expr.*) {
        .call => |c| {
            var callee_match = false;
            if (c.callee.* == .ident and std.mem.eql(u8, c.callee.ident.slice(source), ext_name)) {
                callee_match = true;
            } else if (c.callee.* == .field and std.mem.eql(u8, c.callee.field.name.slice(source), ext_name)) {
                callee_match = true;
            }
            if (callee_match) {
                call_count.* += 1;
                if (param_idx >= c.args.len or !isExprVerifiedUtf8(source, c.args[param_idx].value, verified_locals)) {
                    all_verified.* = false;
                    return;
                }
            }
            scanUtf8ExprCalls(source, c.callee, verified_locals, ext_name, param_idx, call_count, all_verified);
            for (c.args) |a| {
                scanUtf8ExprCalls(source, a.value, verified_locals, ext_name, param_idx, call_count, all_verified);
            }
        },
        .binary => |b| {
            scanUtf8ExprCalls(source, b.left, verified_locals, ext_name, param_idx, call_count, all_verified);
            scanUtf8ExprCalls(source, b.right, verified_locals, ext_name, param_idx, call_count, all_verified);
        },
        .unary => |u| scanUtf8ExprCalls(source, u.operand, verified_locals, ext_name, param_idx, call_count, all_verified),
        .cast => |c| scanUtf8ExprCalls(source, c.expr, verified_locals, ext_name, param_idx, call_count, all_verified),
        .field => |f| scanUtf8ExprCalls(source, f.target, verified_locals, ext_name, param_idx, call_count, all_verified),
        .index => |ix| {
            scanUtf8ExprCalls(source, ix.target, verified_locals, ext_name, param_idx, call_count, all_verified);
            scanUtf8ExprCalls(source, ix.idx, verified_locals, ext_name, param_idx, call_count, all_verified);
        },
        .if_expr => |ie| {
            scanUtf8ExprCalls(source, ie.cond, verified_locals, ext_name, param_idx, call_count, all_verified);
            scanUtf8BlockCalls(source, ie.then_block, verified_locals, ext_name, param_idx, call_count, all_verified);
            if (ie.else_branch) |eb| scanUtf8ExprCalls(source, eb, verified_locals, ext_name, param_idx, call_count, all_verified);
        },
        .block => |b| scanUtf8BlockCalls(source, b, verified_locals, ext_name, param_idx, call_count, all_verified),
        else => {},
    }
}

fn scanUtf8BlockCalls(
    source: []const u8,
    blk: ast.Block,
    outer_verified: []const []const u8,
    ext_name: []const u8,
    param_idx: usize,
    call_count: *usize,
    all_verified: *bool,
) void {
    var buf: [64][]const u8 = undefined;
    var local_list: std.ArrayList([]const u8) = .empty;
    var arena_buf: [4096]u8 = undefined;
    var fba = std.heap.FixedBufferAllocator.init(&arena_buf);
    const local_alloc = fba.allocator();
    _ = &buf;
    for (outer_verified) |ov| local_list.append(local_alloc, ov) catch {};

    for (blk.stmts) |st| {
        switch (st) {
            .let_stmt => |ls| {
                scanUtf8ExprCalls(source, ls.value, local_list.items, ext_name, param_idx, call_count, all_verified);
                if (ls.pattern.* == .ident and isExprVerifiedUtf8(source, ls.value, local_list.items)) {
                    local_list.append(local_alloc, ls.pattern.ident.name.slice(source)) catch {};
                }
            },
            .assign_stmt => |as| {
                scanUtf8ExprCalls(source, as.value, local_list.items, ext_name, param_idx, call_count, all_verified);
                if (as.target.* == .ident) {
                    const nm = as.target.ident.slice(source);
                    if (!isExprVerifiedUtf8(source, as.value, local_list.items)) {
                        removeStr(&local_list, nm);
                    }
                }
            },
            .return_stmt => |rs| if (rs.value) |v| scanUtf8ExprCalls(source, v, local_list.items, ext_name, param_idx, call_count, all_verified),
            .expr_stmt => |es| scanUtf8ExprCalls(source, es.expr, local_list.items, ext_name, param_idx, call_count, all_verified),
            .while_stmt => |ws| {
                scanUtf8ExprCalls(source, ws.cond, local_list.items, ext_name, param_idx, call_count, all_verified);
                scanUtf8BlockCalls(source, ws.body, local_list.items, ext_name, param_idx, call_count, all_verified);
            },
            .for_stmt => |fs| {
                scanUtf8ExprCalls(source, fs.iter, local_list.items, ext_name, param_idx, call_count, all_verified);
                scanUtf8BlockCalls(source, fs.body, local_list.items, ext_name, param_idx, call_count, all_verified);
            },
            else => {},
        }
    }
    if (blk.tail) |t| scanUtf8ExprCalls(source, t, local_list.items, ext_name, param_idx, call_count, all_verified);
}

fn isLocalBridgeExternalAttr(source: []const u8, decl: ast.Decl) bool {
    for (decl.attrs) |a| {
        if (!std.mem.eql(u8, a.name.slice(source), "external")) continue;
        if (a.payload != .args or a.payload.args.len == 0) continue;
        const args = a.payload.args;
        const lang = switch (args[0].*) {
            .ident => |sp| sp.slice(source),
            .string_lit => |sp| std.mem.trim(u8, sp.slice(source), "\""),
            else => "",
        };
        if (!std.mem.eql(u8, lang, "rust")) continue;
        if (args.len <= 2) return true;
        const tgt = switch (args[1].*) {
            .string_lit => |sp| std.mem.trim(u8, sp.slice(source), "\""),
            .ident, .upper_ident => |sp| sp.slice(source),
            else => "",
        };
        if (std.mem.eql(u8, tgt, "self") or std.mem.eql(u8, tgt, "bridge")) return true;
    }
    return false;
}

pub fn collectVerifiedUtf8RustStrs(
    alloc: std.mem.Allocator,
    tree: *const ast.Ast,
) ![]const Utf8VerifiedStrSpec {
    var out: std.ArrayList(Utf8VerifiedStrSpec) = .empty;
    for (tree.module.decls) |decl| {
        if (decl.kind != .fn_decl) continue;
        if (!isLocalBridgeExternalAttr(tree.source, decl)) continue;
        const ext_fd = decl.kind.fn_decl;
        const ext_name = ext_fd.name.slice(tree.source);
        for (ext_fd.params, 0..) |p, pi| {
            if (!isStringTypeExpr(tree.source, p.ty)) continue;
            var call_count: usize = 0;
            var all_verified = true;
            for (tree.module.decls) |d2| {
                if (d2.kind != .fn_decl) continue;
                const fd2 = d2.kind.fn_decl;
                if (fd2.has_body) {
                    scanUtf8BlockCalls(tree.source, fd2.body, &.{}, ext_name, pi, &call_count, &all_verified);
                }
            }
            if (call_count > 0 and all_verified) {
                try out.append(alloc, .{ .ext_fn_name = ext_name, .param_idx = pi });
            }
        }
    }
    return try out.toOwnedSlice(alloc);
}

