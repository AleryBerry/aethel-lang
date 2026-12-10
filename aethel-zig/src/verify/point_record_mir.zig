const std = @import("std");
const ast = @import("../frontend/ast.zig");
const parser = @import("../frontend/parser.zig");
const loader = @import("../frontend/module_loader.zig");
const sema = @import("../sema/sema.zig");
const package = @import("point_package.zig");
const records = @import("source_record.zig");

const Error = std.mem.Allocator.Error || error{ MissingEntryModule, UnsupportedRecordProof };

pub fn isRecordSource(source: [:0]const u8, allocator: std.mem.Allocator) std.mem.Allocator.Error!bool {
    var tree = try parser.parse(allocator, source);
    defer tree.deinit();
    var has_record_shape = false;
    var fn_count: usize = 0;
    for (tree.module.decls) |decl| {
        switch (decl.kind) {
            .type_decl => has_record_shape = true,
            .fn_decl => |f| {
                fn_count += 1;
                if (fn_count > 1 or f.params.len != 0 or f.contracts.len != 0 or f.decreases != null) {
                    return false;
                }
                if (f.body.tail) |tail| {
                    if (tail.* == .if_expr) return false;
                }
                for (f.body.stmts) |stmt| {
                    switch (stmt) {
                        .let_stmt => |ls| {
                            if (ls.value.* == .record_lit) {
                                has_record_shape = true;
                                for (ls.value.record_lit.fields) |field| {
                                    const fval = field.value orelse return false;
                                    if (fval.* != .int_lit) return false;
                                }
                            } else {
                                return false;
                            }
                        },
                        .assign_stmt => |asg| {
                            if (asg.value.* != .int_lit) return false;
                        },
                        .proof_stmt => |ps| {
                            if (ps.body == .unreachable_branch) return false;
                        },
                        else => return false,
                    }
                }
            },
            else => {},
        }
    }
    return has_record_shape;
}

const Site = struct { usize, []const u8, []const u8, []const u8, []const u8, []const u8 };

fn site(source: []const u8, writes: usize, clause: ast.LawClause) Error!Site {
    const predicate = switch (clause) {
        .always => |c| c.expr,
        .never => |c| c.expr,
        .when => |c| c.expr,
        else => return error.UnsupportedRecordProof,
    };
    if (predicate.* != .binary) return error.UnsupportedRecordProof;
    const b = predicate.binary;
    if (b.left.* != .field or b.right.* != .field) return error.UnsupportedRecordProof;
    const left = b.left.field;
    const right = b.right.field;
    if (left.target.* != .ident or right.target.* != .ident) return error.UnsupportedRecordProof;
    const op = if (clause == .never)
        if (b.op == .eq) "ne" else return error.UnsupportedRecordProof
    else switch (b.op) {
        .eq => "eq",
        .lt => "lt",
        .le => "le",
        else => return error.UnsupportedRecordProof,
    };
    return .{ writes, op, left.target.ident.slice(source), left.name.slice(source), right.target.ident.slice(source), right.name.slice(source) };
}

fn appendNamedLaw(
    allocator: std.mem.Allocator,
    source: []const u8,
    decls: []const ast.Decl,
    writes: usize,
    name: []const u8,
    actual: []const u8,
    external: bool,
    sites: *std.ArrayList(Site),
    found: *bool,
) Error!void {
    for (decls) |decl| {
        if (decl.kind != .law_decl or (external and !decl.is_pub)) continue;
        const law = decl.kind.law_decl;
        if (!std.mem.eql(u8, law.name.slice(source), name)) continue;
        if (found.* or law.params.len != 1 or law.clauses.len == 0 or law.clauses.len > 2)
            return error.UnsupportedRecordProof;
        if ((law.clauses.len == 2 and law.clauses[0] != .when) or
            law.clauses[law.clauses.len - 1] == .when)
            return error.UnsupportedRecordProof;
        found.* = true;
        const formal = law.params[0].name.slice(source);
        for (law.clauses) |clause| {
            var observation = try site(source, writes, clause);
            if (!std.mem.eql(u8, observation[2], formal) or !std.mem.eql(u8, observation[4], formal))
                return error.UnsupportedRecordProof;
            observation[2] = actual;
            observation[4] = actual;
            try sites.append(allocator, observation);
        }
    }
}

fn joinedPath(allocator: std.mem.Allocator, source: []const u8, path: []const ast.Span, sep: []const u8) ![]const u8 {
    const parts = try allocator.alloc([]const u8, path.len);
    defer allocator.free(parts);
    for (path, parts) |span, *part| part.* = span.slice(source);
    return std.mem.join(allocator, sep, parts);
}

fn appendApplication(
    allocator: std.mem.Allocator,
    loaded: *const loader.LoadedProgram,
    source: []const u8,
    decls: []const ast.Decl,
    writes: usize,
    path: []const ast.Span,
    arguments: []const *const ast.Expr,
    sites: *std.ArrayList(Site),
) Error!void {
    if (path.len == 0 or arguments.len != 1 or arguments[0].* != .ident)
        return error.UnsupportedRecordProof;
    const name = path[path.len - 1].slice(source);
    const actual = arguments[0].ident.slice(source);
    const qualified = path.len > 1;
    const qualifier = try joinedPath(allocator, source, path[0 .. path.len - 1], ".");
    var found = false;
    if (!qualified) try appendNamedLaw(allocator, source, decls, writes, name, actual, false, sites, &found);
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    defer seen.deinit(allocator);
    for (decls) |decl| {
        if (decl.kind != .import_decl) continue;
        const imp = decl.kind.import_decl;
        if (qualified) {
            if (imp.members.len != 0) continue;
            const visible = if (imp.alias) |alias| alias.slice(source) else try joinedPath(allocator, source, imp.path, ".");
            if (!std.mem.eql(u8, visible, qualifier)) continue;
        } else {
            const selected = for (imp.members) |member| {
                if (std.mem.eql(u8, member.slice(source), name)) break true;
            } else false;
            if (!selected) continue;
        }
        const key = try joinedPath(allocator, source, imp.path, "/");
        if ((try seen.getOrPut(allocator, key)).found_existing) continue;
        const imported = for (loaded.slices) |slice| {
            if (std.mem.eql(u8, slice.module_key, key)) break slice;
        } else return error.UnsupportedRecordProof;
        var tree = try parser.parse(allocator, imported.source);
        defer tree.deinit();
        if (tree.hasErrors()) return error.UnsupportedRecordProof;
        try appendNamedLaw(allocator, imported.source, tree.module.decls, writes, name, actual, true, sites, &found);
    }
    if (!found) return error.UnsupportedRecordProof;
}

fn importedRecordText(
    allocator: std.mem.Allocator,
    loaded: *const loader.LoadedProgram,
    source: []const u8,
    imports: []const ast.Decl,
    name: []const u8,
) Error![]const u8 {
    var record: ?[]const u8 = null;
    var module_key: ?[]const u8 = null;
    for (imports) |decl| {
        const imp = decl.kind.import_decl;
        const selected = for (imp.members) |member| {
            if (std.mem.eql(u8, member.slice(source), name)) break true;
        } else false;
        if (!selected) continue;
        const key = try joinedPath(allocator, source, imp.path, "/");
        if (module_key) |previous| {
            if (std.mem.eql(u8, previous, key)) continue;
            return error.UnsupportedRecordProof;
        }
        const imported = for (loaded.slices) |slice| {
            if (std.mem.eql(u8, slice.module_key, key)) break slice;
        } else return error.UnsupportedRecordProof;
        var tree = try parser.parse(allocator, imported.source);
        defer tree.deinit();
        if (tree.hasErrors()) return error.UnsupportedRecordProof;
        for (tree.module.decls) |item| {
            if (item.kind == .import_decl) continue;
            if (item.kind != .type_decl or !item.is_pub or !std.mem.eql(u8, item.kind.type_decl.name.slice(imported.source), name))
                return error.UnsupportedRecordProof;
            record = item.span.slice(imported.source);
            module_key = key;
            break;
        }
    }
    return record orelse error.UnsupportedRecordProof;
}

pub fn encode(allocator: std.mem.Allocator, loaded: *const loader.LoadedProgram) Error![]const u8 {
    const source = for (loaded.slices) |slice| {
        if (slice.module_id == loaded.entry_module_id) break slice.source;
    } else return error.MissingEntryModule;
    var tree = try parser.parse(allocator, source);
    defer tree.deinit();
    if (tree.hasErrors()) return error.UnsupportedRecordProof;
    const original = tree.module.decls;
    var first: usize = 0;
    while (first < original.len and original[first].kind == .import_decl) : (first += 1) {}
    if (original.len == first or original[original.len - 1].kind != .fn_decl)
        return error.UnsupportedRecordProof;
    const local_record = original[first].kind == .type_decl;
    for (original[first + @intFromBool(local_record) .. original.len - 1]) |decl| {
        if (decl.kind != .law_decl) return error.UnsupportedRecordProof;
    }
    const entry = original[original.len - 1];
    const body = entry.kind.fn_decl.body;
    if (body.stmts.len == 0 or body.stmts[0] != .let_stmt or body.stmts[0].let_stmt.value.* != .record_lit)
        return error.UnsupportedRecordProof;
    var erased: std.ArrayList(ast.Stmt) = .empty;
    try erased.append(allocator, body.stmts[0]);
    var sites: std.ArrayList(Site) = .empty;
    var writes: usize = 0;
    for (body.stmts[1..]) |stmt| switch (stmt) {
        .assign_stmt => {
            writes += 1;
            try erased.append(allocator, stmt);
        },
        .proof_stmt => |proof| {
            switch (proof.body) {
                .assertion => |clauses| {
                    if (clauses.len != 1 or clauses[0] == .when) return error.UnsupportedRecordProof;
                    try sites.append(allocator, try site(source, writes, clauses[0]));
                },
                .application => |app| try appendApplication(allocator, loaded, source, original, writes, app.path, app.args, &sites),
                .unreachable_branch => return error.UnsupportedRecordProof,
            }
        },
        else => return error.UnsupportedRecordProof,
    };
    if (sites.items.len == 0) return error.UnsupportedRecordProof;
    const record = if (local_record) blk: {
        const decls = try allocator.dupe(ast.Decl, &.{ original[first], entry });
        decls[1].kind.fn_decl.body.stmts = erased.items;
        tree.module.decls = decls;
        break :blk try encodeRuntime(allocator, &tree);
    } else blk: {
        const literal = body.stmts[0].let_stmt.value.record_lit;
        if (literal.path.len != 1) return error.UnsupportedRecordProof;
        const declaration = try importedRecordText(allocator, loaded, source, original[0..first], literal.path[0].slice(source));
        var stripped: std.ArrayList(u8) = .empty;
        try stripped.appendSlice(allocator, declaration);
        try stripped.append(allocator, '\n');
        var start: usize = entry.span.start;
        for (body.stmts) |stmt| {
            if (stmt != .proof_stmt) continue;
            const span = stmt.proof_stmt.span;
            try stripped.appendSlice(allocator, source[start..span.start]);
            start = span.end;
        }
        try stripped.appendSlice(allocator, source[start..entry.span.end]);
        const text = try allocator.dupeSentinel(u8, stripped.items, 0);
        var erased_tree = try parser.parse(allocator, text);
        defer erased_tree.deinit();
        break :blk try encodeRuntime(allocator, &erased_tree);
    };
    const snapshot = try package.encodeSnapshot(allocator, loaded.slices, loaded.entry_module_id);
    const record_json = std.json.parseFromSlice(std.json.Value, allocator, record, .{}) catch return error.UnsupportedRecordProof;
    const source_json = std.json.parseFromSlice(std.json.Value, allocator, snapshot, .{}) catch return error.UnsupportedRecordProof;
    return std.json.Stringify.valueAlloc(allocator, .{
        .format = "aethel-record-proof-mir",
        .version = @as(usize, 1),
        .source = source_json.value,
        .recordMIR = record_json.value,
        .sites = sites.items,
    }, .{});
}

fn encodeRuntime(allocator: std.mem.Allocator, tree: *const ast.Ast) Error![]const u8 {
    var checked = try sema.analyze(allocator, tree);
    defer checked.deinit();
    return records.encode(allocator, tree, &checked) catch |err| switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        error.UnsupportedRecord => error.UnsupportedRecordProof,
    };
}
