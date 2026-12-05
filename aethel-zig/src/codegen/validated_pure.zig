const std = @import("std");

const Value = std.json.Value;
const Writer = std.Io.Writer;
pub const Error = std.mem.Allocator.Error || Writer.Error || error{UnsupportedMIR};

/// Emit executable Zig from a previously admitted pure or recursive byte MIR.
pub fn emit(allocator: std.mem.Allocator, artifact: []const u8, writer: *Writer) Error!void {
    const parsed = std.json.parseFromSlice(Value, allocator, artifact, .{}) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.UnsupportedMIR,
    };
    defer parsed.deinit();

    const module = parsed.value;
    try writer.writeAll("const std = @import(\"std\");\n");
    switch (try natural(try field(module, "version"))) {
        15 => {
            var lower: Pure = .{ .writer = writer };
            try writer.writeAll(pure_runtime);
            const entry = try lower.expression(try field(module, "expression"));
            try writer.print(
                \\fn run() u8 {{
                \\    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
                \\    defer arena.deinit();
                \\    return expr_{d}(arena.allocator(), null).byte;
                \\}}
                \\
            , .{entry});
        },
        2 => {
            const functions = try array(try field(module, "functions"));
            var lower: Recursive = .{ .writer = writer, .function_count = functions.len };
            for (functions, 0..) |function, index| {
                const definition = try array(function);
                if (definition.len != 2 or definition[0] != .string) return error.UnsupportedMIR;
                const pair = try array(definition[1]);
                if (pair.len != 2) return error.UnsupportedMIR;
                const parameter: Local = .{ .id = lower.next_id, .parent = null };
                lower.next_id += 1;
                try writer.print("fn function_{d}(local_{d}: u8) u8 {{\n    _ = &local_{d};\n    return ", .{ index, parameter.id, parameter.id });
                try lower.expression(pair[1], &parameter);
                try writer.writeAll(";\n}\n");
            }
            try writer.writeAll("fn run() u8 {\n    return ");
            try lower.expression(try field(module, "entry"), null);
            try writer.writeAll(";\n}\n");
        },
        else => return error.UnsupportedMIR,
    }
    try writer.writeAll(
        \\pub fn main() void {
        \\    const status = run();
        \\    if (status != 0) std.process.exit(status);
        \\}
        \\
    );
}

fn field(value: Value, name: []const u8) Error!Value {
    if (value != .object) return error.UnsupportedMIR;
    return value.object.get(name) orelse error.UnsupportedMIR;
}

fn array(value: Value) Error![]const Value {
    return if (value == .array) value.array.items else error.UnsupportedMIR;
}

fn natural(value: Value) Error!usize {
    if (value != .integer) return error.UnsupportedMIR;
    return std.math.cast(usize, value.integer) orelse error.UnsupportedMIR;
}

fn boolean(value: Value) Error!bool {
    return if (value == .bool) value.bool else error.UnsupportedMIR;
}

fn byte(value: Value) Error!u8 {
    if (value != .integer) return error.UnsupportedMIR;
    return std.math.cast(u8, value.integer) orelse error.UnsupportedMIR;
}

fn tag(comptime Operation: type, value: Value) Error!Operation {
    if (value != .object or value.object.count() != 1) return error.UnsupportedMIR;
    return std.meta.stringToEnum(Operation, value.object.keys()[0]) orelse error.UnsupportedMIR;
}

// Each pure expression becomes a separate Zig function. Captured bindings and
// aggregate values live in a single arena for the lifetime of the closed entry.
const pure_runtime =
    \\const Allocator = std.mem.Allocator;
    \\const Env = ?*const Binding;
    \\const Code = *const fn (Allocator, Env) RuntimeValue;
    \\const Binding = struct { id: usize, value: RuntimeValue, parent: Env };
    \\const RuntimeValue = union(enum) {
    \\    unit,
    \\    boolean: bool,
    \\    byte: u8,
    \\    pair: *const [2]RuntimeValue,
    \\    sum: struct { left: bool, payload: *const RuntimeValue },
    \\    closure: struct { code: Code, param: usize, env: Env },
    \\};
    \\fn store(allocator: Allocator, value: anytype) *const @TypeOf(value) {
    \\    const ptr = allocator.create(@TypeOf(value)) catch @panic("out of memory");
    \\    ptr.* = value;
    \\    return ptr;
    \\}
    \\fn bind(allocator: Allocator, env: Env, id: usize, value: RuntimeValue) Env {
    \\    return store(allocator, Binding{ .id = id, .value = value, .parent = env });
    \\}
    \\fn lookup(env: Env, id: usize) RuntimeValue {
    \\    var current = env;
    \\    while (current) |binding| : (current = binding.parent) {
    \\        if (binding.id == id) return binding.value;
    \\    }
    \\    unreachable;
    \\}
    \\
;

const Pure = struct {
    writer: *Writer,
    next_id: usize = 0,

    const Operation = enum { bool, int, pair, fst, snd, inject, matchSum, matchTag, @"var", letBind, lam, app };

    fn begin(self: *Pure) Error!usize {
        const id = self.next_id;
        self.next_id += 1;
        try self.writer.print("fn expr_{d}(allocator: Allocator, env: Env) RuntimeValue {{\n", .{id});
        return id;
    }

    fn expression(self: *Pure, value: Value) Error!usize {
        const writer = self.writer;
        if (value == .string and std.mem.eql(u8, value.string, "unit")) {
            const id = try self.begin();
            try writer.writeAll("    _ = allocator;\n    _ = env;\n    return .unit;\n}\n");
            return id;
        }
        const op = try tag(Operation, value);
        const args = value.object.values()[0];
        const id = switch (op) {
            .bool => blk: {
                const literal = try boolean(try field(args, "b"));
                const id = try self.begin();
                try writer.print("    _ = allocator;\n    _ = env;\n    return .{{ .boolean = {} }};\n", .{literal});
                break :blk id;
            },
            .int => blk: {
                if (try boolean(try field(args, "signed")) or try natural(try field(args, "bits")) != 8)
                    return error.UnsupportedMIR;
                const literal = try byte(try field(args, "val"));
                const id = try self.begin();
                try writer.print("    _ = allocator;\n    _ = env;\n    return .{{ .byte = {d} }};\n", .{literal});
                break :blk id;
            },
            .@"var" => blk: {
                const binding = try natural(try field(args, "id"));
                const id = try self.begin();
                try writer.print("    _ = allocator;\n    return lookup(env, {d});\n", .{binding});
                break :blk id;
            },
            .pair => blk: {
                const first = try self.expression(try field(args, "fst"));
                const second = try self.expression(try field(args, "snd"));
                const id = try self.begin();
                try writer.print(
                    \\    const first = expr_{d}(allocator, env);
                    \\    const second = expr_{d}(allocator, env);
                    \\    return .{{ .pair = store(allocator, [2]RuntimeValue{{ first, second }}) }};
                    \\
                , .{ first, second });
                break :blk id;
            },
            .fst, .snd => blk: {
                const pair = try self.expression(try field(args, "p"));
                const id = try self.begin();
                try writer.print("    return expr_{d}(allocator, env).pair[{d}];\n", .{ pair, @intFromBool(op == .snd) });
                break :blk id;
            },
            .inject => blk: {
                const payload = try self.expression(try field(args, "payload"));
                const left = try boolean(try field(args, "left"));
                const id = try self.begin();
                try writer.print("    return .{{ .sum = .{{ .left = {}, .payload = store(allocator, expr_{d}(allocator, env)) }} }};\n", .{ left, payload });
                break :blk id;
            },
            .matchSum, .matchTag => blk: {
                const subject = try self.expression(try field(args, "scrutinee"));
                const yes = try self.expression(try field(args, if (op == .matchSum) "onLeft" else "onMatch"));
                const no = try self.expression(try field(args, if (op == .matchSum) "onRight" else "onElse"));
                const id = try self.begin();
                if (op == .matchSum) {
                    const binder = try natural(try field(args, "binder"));
                    try writer.print(
                        \\    const subject = expr_{d}(allocator, env).sum;
                        \\    const scoped = bind(allocator, env, {d}, subject.payload.*);
                        \\    return if (subject.left) expr_{d}(allocator, scoped) else expr_{d}(allocator, scoped);
                        \\
                    , .{ subject, binder, yes, no });
                } else {
                    if (try natural(try field(args, "tag")) != 1) return error.UnsupportedMIR;
                    try writer.print("    return if (expr_{d}(allocator, env).boolean) expr_{d}(allocator, env) else expr_{d}(allocator, env);\n", .{ subject, yes, no });
                }
                break :blk id;
            },
            .letBind => blk: {
                const binding = try natural(try field(args, "id"));
                const initial = try self.expression(try field(args, "val"));
                const body = try self.expression(try field(args, "body"));
                const id = try self.begin();
                try writer.print(
                    \\    const value = expr_{d}(allocator, env);
                    \\    return expr_{d}(allocator, bind(allocator, env, {d}, value));
                    \\
                , .{ initial, body, binding });
                break :blk id;
            },
            .lam => blk: {
                const param = try natural(try field(args, "param"));
                const body = try self.expression(try field(args, "body"));
                const id = try self.begin();
                try writer.print("    _ = allocator;\n    return .{{ .closure = .{{ .code = expr_{d}, .param = {d}, .env = env }} }};\n", .{ body, param });
                break :blk id;
            },
            .app => blk: {
                const callee = try self.expression(try field(args, "fn"));
                const argument = try self.expression(try field(args, "arg"));
                const id = try self.begin();
                try writer.print(
                    \\    const closure = expr_{d}(allocator, env).closure;
                    \\    const argument = expr_{d}(allocator, env);
                    \\    return closure.code(allocator, bind(allocator, closure.env, closure.param, argument));
                    \\
                , .{ callee, argument });
                break :blk id;
            },
        };
        try writer.writeAll("}\n");
        return id;
    }
};

const Local = struct {
    id: usize,
    parent: ?*const Local,

    fn resolve(scope: ?*const Local, index: usize) Error!usize {
        var current = scope;
        var remaining = index;
        while (current) |local| : (current = local.parent) {
            if (remaining == 0) return local.id;
            remaining -= 1;
        }
        return error.UnsupportedMIR;
    }
};

const Recursive = struct {
    writer: *Writer,
    function_count: usize,
    next_id: usize = 0,

    const Operation = enum { byte, bool, @"var", eq, subSat, branch, letBind, call };

    fn expression(self: *Recursive, value: Value, scope: ?*const Local) Error!void {
        const writer = self.writer;
        const op = try tag(Operation, value);
        const args = value.object.values()[0];
        switch (op) {
            .byte => try writer.print("@as(u8, {d})", .{try byte(try field(args, "value"))}),
            .bool => try writer.print("{}", .{try boolean(try field(args, "value"))}),
            .@"var" => try writer.print("local_{d}", .{try Local.resolve(scope, try natural(try field(args, "index")))}),
            .eq, .subSat => {
                try writer.writeByte('(');
                try self.expression(try field(args, "left"), scope);
                try writer.writeAll(if (op == .eq) " == " else " -| ");
                try self.expression(try field(args, "right"), scope);
                try writer.writeByte(')');
            },
            .branch => {
                try writer.writeAll("(if (");
                try self.expression(try field(args, "condition"), scope);
                try writer.writeAll(") ");
                try self.expression(try field(args, "yes"), scope);
                try writer.writeAll(" else ");
                try self.expression(try field(args, "no"), scope);
                try writer.writeByte(')');
            },
            .letBind => {
                const local: Local = .{ .id = self.next_id, .parent = scope };
                self.next_id += 1;
                try writer.print("block_{d}: {{ const local_{d} = ", .{ local.id, local.id });
                try self.expression(try field(args, "initial"), scope);
                try writer.print("; _ = &local_{d}; break :block_{d} ", .{ local.id, local.id });
                try self.expression(try field(args, "body"), &local);
                try writer.writeAll("; }");
            },
            .call => {
                const target = try natural(try field(args, "target"));
                if (target >= self.function_count) return error.UnsupportedMIR;
                try writer.print("function_{d}(", .{target});
                try self.expression(try field(args, "argument"), scope);
                try writer.writeByte(')');
            },
        }
    }
};
