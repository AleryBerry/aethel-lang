//! Lower only the canonical typed operation tree returned by Lean. No access
//! to the frontend AST or expression text is needed here.
const std = @import("std");
const Str = []const u8;
const Writer = std.Io.Writer;
const Error = Writer.Error || error{UnsupportedEntityMIR};

const Node = struct {
    op: Str,
    ty: Str,
    name: Str,
    args: []const Node,

    fn is(self: Node, op: Str) bool {
        return std.mem.eql(u8, self.op, op);
    }
};

fn ty(w: *Writer, t: Str) Error!void {
    if (t.len == 0) return error.UnsupportedEntityMIR;
    if (std.mem.startsWith(u8, t, "?@")) return w.print("rt.OptionalIdentity(R_{s})", .{t[2..]});
    switch (t[0]) {
        ':' => try w.print("R_{s}", .{t[1..]}),
        '@' => try w.print("rt.Identity(R_{s})", .{t[1..]}),
        '?' => {
            try w.writeByte('?');
            try ty(w, t[1..]);
        },
        else => try w.writeAll(t),
    }
}

fn expr(w: *Writer, x: Node) Error!void {
    const n = x.name;
    const a = x.args;
    if (x.is("literal")) {
        try w.print("@as({s},{s})", .{ x.ty, n });
    } else if (x.is("read")) {
        try w.print("v_{s}", .{n});
    } else if (x.is("binary")) {
        const checked: ?Str = if (std.mem.eql(u8, n, "+")) "add" else if (std.mem.eql(u8, n, "*")) "mul" else if (std.mem.eql(u8, n, "-")) "sub" else null;
        if (checked) |method| {
            try w.print("(std.math.{s}({s},", .{ method, x.ty });
            try expr(w, a[0]);
            try w.writeByte(',');
            try expr(w, a[1]);
            try w.writeAll(") catch @panic(\"arithmetic overflow\"))");
            return;
        }
        try w.writeByte('(');
        try expr(w, a[0]);
        try w.print(" {s} ", .{if (std.mem.eql(u8, n, "&&")) "and" else n});
        try expr(w, a[1]);
        try w.writeByte(')');
    } else if (x.is("case") or x.is("if")) {
        try w.writeAll("(if (");
        try expr(w, a[0]);
        if (std.mem.startsWith(u8, a[0].ty, "?@")) try w.writeAll(".get()");
        try w.writeByte(')');
        if (x.is("case")) try w.print(" |v_{s}| ", .{n});
        try expr(w, a[1]);
        try w.writeAll(" else ");
        try expr(w, a[2]);
        try w.writeByte(')');
    } else if (x.is("some") or x.is("none")) {
        const packed_id = std.mem.startsWith(u8, x.ty, "?@");
        if (!packed_id) try w.writeAll("@as(");
        try ty(w, x.ty);
        if (packed_id) try w.writeAll(if (x.is("some")) ".some(" else ".none(") else try w.writeByte(',');
        if (x.is("some")) try expr(w, a[0]) else if (!packed_id) try w.writeAll("null");
        try w.writeByte(')');
    } else if (x.is("record")) {
        try w.print("R_{s}{{", .{n});
        for (a) |f| {
            try w.print(".f_{s}=", .{f.name});
            try expr(w, f.args[0]);
            try w.writeByte(',');
        }
        try w.writeByte('}');
    } else if (x.is("select")) {
        try expr(w, a[0]);
        try w.print(".f_{s}", .{n});
    } else if (x.is("project")) {
        try w.writeAll("@as(");
        try ty(w, x.ty);
        try w.writeAll(",if (");
        const optional = a[0].ty[0] == '?';
        if (optional) {
            try expr(w, a[0]);
            try w.writeAll(".get()) |target| if (");
        }
        try w.print("v_{s}.rowOf(", .{n});
        if (optional) try w.writeAll("target") else try expr(w, a[0]);
        try w.print(")) |row| v_{s}.columnView(.f_{s})[row]", .{ n, a[1].name });
        for (a[2..]) |f| try w.print(".f_{s}", .{f.name});
        if (optional) try w.writeAll(" else null");
        try w.writeAll(" else null)");
    } else if (x.is("checkedIndex")) {
        try w.print("(try checkedRead(v_{s}.items,", .{n});
        try expr(w, a[0]);
        try w.writeAll("))");
    } else if (x.is("len")) {
        try w.print("@as(u64,v_{s}.len)", .{n});
    } else if (x.is("try") or x.is("not")) {
        try w.writeAll(if (x.is("try")) "(try " else "(!");
        try expr(w, a[0]);
        try w.writeByte(')');
    } else if (x.is("call") or x.is("spawn") or x.is("despawn") or x.is("lookup") or x.is("contains")) {
        if (x.is("call")) try w.print("func_{s}(", .{n}) else try w.print("v_{s}.{s}(", .{ n, if (x.is("lookup")) "get" else x.op });
        try expr(w, a[0]);
        try w.writeByte(')');
    } else return error.UnsupportedEntityMIR;
}

fn statements(w: *Writer, ops: []const Node) Error!void {
    for (ops) |x| {
        const n = x.name;
        const a = x.args;
        if (x.is("construct")) {
            try w.print("const v_{s}=rt.Pool(R_{s}).init(alloc,{s});\n", .{ n, x.ty[2..], a[0].name });
        } else if (x.is("moveTry")) {
            try w.print("var v_{s}=try v_{s}; defer v_{s}.deinit();\n", .{ n, a[0].name, n });
        } else if (x.is("vector")) {
            try w.print("var v_{s}=try std.ArrayList(rt.Identity(R_{s})).initCapacity(alloc,{s}); defer v_{s}.deinit(alloc);\n", .{ n, x.ty[1..], a[0].name, n });
        } else if (x.is("dropPool") or x.is("dropVec")) {
            // Registered on successful acquisition to include early error exits.
            continue;
        } else if (x.is("for")) {
            try w.print("for ({s}..{s}) |", .{ a[0].name, a[1].name });
            if (std.mem.eql(u8, n, "_")) try w.writeByte('_') else try w.print("v_{s}", .{n});
            try w.writeAll("| {\n");
            try statements(w, a[2..]);
            try w.writeAll("}\n");
        } else if (x.is("push")) {
            try w.print("try v_{s}.append(alloc,", .{n});
            try expr(w, a[0]);
            try w.writeAll(");\n");
        } else if (x.is("var") or x.is("let") or x.is("assign") or x.is("ok")) {
            if (x.is("ok")) try w.writeAll("return ") else {
                if (!x.is("assign")) try w.writeAll(if (x.is("var")) "var " else "const ");
                try w.print("v_{s}=", .{n});
            }
            try expr(w, a[0]);
            try w.writeAll(";\n");
        } else if (x.is("print")) {
            // The label grammar allows only an identifier followed by '='.
            // Check it at the Zig string boundary as well.
            if (n.len < 2 or n[n.len - 1] != '=') return error.UnsupportedEntityMIR;
            for (n[0 .. n.len - 1]) |c| if (!std.ascii.isAlphanumeric(c) and c != '_') return error.UnsupportedEntityMIR;
            try w.print("{{ var output_buf:[{d}]u8=undefined; ", .{n.len + 21});
            try w.writeAll("try std.Io.File.stdout().writeStreamingAll(io,try std.fmt.bufPrint(&output_buf,\"");
            try w.writeAll(n);
            try w.writeAll("{d}\\n\",.{");
            try expr(w, a[0]);
            try w.writeAll("})); }\n");
        } else return error.UnsupportedEntityMIR;
    }
}

pub fn emit(arena: std.mem.Allocator, bytes: Str, w: *Writer) !void {
    const Plan = struct { format: Str, operations: []const Node };
    const plan = try std.json.parseFromSliceLeaky(Plan, arena, bytes, .{ .ignore_unknown_fields = true });
    if (!std.mem.eql(u8, plan.format, "aethel.entity.v1")) return error.UnsupportedEntityMIR;
    try w.writeAll(
        \\const std=@import("std");
        \\const rt=@import("aethel_pool");
        \\var alloc:std.mem.Allocator=undefined;
        \\var io:std.Io=undefined;
        \\fn checkedRead(items:anytype,index:u64) !std.meta.Child(@TypeOf(items)) {
        \\    if(index>=items.len)return error.IndexOutOfBounds;
        \\    return items[@intCast(index)];
        \\}
        \\pub fn main(init:std.process.Init) !void {
        \\    alloc=init.arena.allocator();
        \\    io=init.io;
        \\    _=try entry();
        \\}
        \\
    );
    for (plan.operations) |x| {
        if (x.is("type")) {
            try w.print("const R_{s}=struct{{", .{x.name});
            for (x.args) |f| {
                try w.print("f_{s}:", .{f.name});
                try ty(w, f.ty);
                try w.writeByte(',');
            }
            try w.writeAll("};\n");
        } else if (x.is("helper")) {
            try w.print("fn func_{s}(v_{s}:", .{ x.name, x.args[0].name });
            try ty(w, x.args[0].ty);
            try w.writeAll(") ");
            try ty(w, x.ty);
            try w.writeAll("{return ");
            try expr(w, x.args[1]);
            try w.writeAll(";}\n");
        } else if (x.is("main")) {
            try w.print("fn entry() !{s} {{\n", .{x.ty[1..]});
            try statements(w, x.args);
            try w.writeAll("}\n");
        } else return error.UnsupportedEntityMIR;
    }
}
