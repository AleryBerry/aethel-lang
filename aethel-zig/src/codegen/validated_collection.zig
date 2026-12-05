const std = @import("std");

const Value = std.json.Value;
const Writer = std.Io.Writer;
pub const Error = std.mem.Allocator.Error || Writer.Error || error{UnsupportedMIR};

/// Lower the collection storage and operation tree from admitted source MIR v18.
pub fn emit(allocator: std.mem.Allocator, artifact: []const u8, writer: *Writer) Error!void {
    const parsed = std.json.parseFromSlice(Value, allocator, artifact, .{}) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.UnsupportedMIR,
    };
    defer parsed.deinit();
    const module = parsed.value;
    if (try natural(try field(module, "version")) != 18) return error.UnsupportedMIR;
    const init = try field(module, "initial");
    const rows = if (optional(init, "fixed")) |fixed| try array(try field(fixed, "rows")) else null;
    const capacity = if (rows) |fixed| fixed.len else try byte(try field(try field(init, "vector"), "capacity"));
    var bindings = std.heap.ArenaAllocator.init(allocator);
    defer bindings.deinit();
    var lower: Lower = .{
        .bindings = bindings.allocator(),
        .writer = writer,
        .fields = try array(try field(module, "fields")),
        .root = try string(try field(module, "root")),
    };
    const layout = try field(module, "layout");
    // The slot and extent formulas mirror CollectionLayout in Lean.
    try writer.print("const field_count = {d};\n", .{lower.fields.len});
    if (layout == .string and eql(layout.string, "aos")) {
        try writer.writeAll(
            \\fn offset(_: usize, row: usize, column: usize) usize {
            \\    return row * field_count + column;
            \\}
            \\fn extent(capacity: usize) usize { return capacity * field_count; }
            \\
        );
    } else if (layout == .string and eql(layout.string, "soa")) {
        try writer.writeAll(
            \\fn offset(capacity: usize, row: usize, column: usize) usize {
            \\    return column * capacity + row;
            \\}
            \\fn extent(capacity: usize) usize { return capacity * field_count; }
            \\
        );
    } else {
        const width = try natural(try field(try field(layout, "aosoa"), "tileWidth"));
        if (width == 0) return error.UnsupportedMIR;
        try writer.print("const tile_width: usize = {d};\n", .{width});
        try writer.writeAll(
            \\fn offset(_: usize, row: usize, column: usize) usize {
            \\    return (row / tile_width) * (field_count * tile_width) +
            \\        column * tile_width + row % tile_width;
            \\}
            \\fn extent(capacity: usize) usize {
            \\    const tiles = std.math.divCeil(usize, capacity, tile_width) catch unreachable;
            \\    return tiles * tile_width * field_count;
            \\}
            \\
        );
    }
    try writer.writeAll(
        \\const std = @import("std");
        \\const allocator = std.heap.page_allocator;
        \\
        \\fn allocate(capacity: usize) ![]u8 {
        \\    const slots = try allocator.alloc(u8, extent(capacity));
        \\    @memset(slots, 0);
        \\    return slots;
        \\}
        \\
        \\const Collection = struct {
        \\    slots: []u8,
        \\    len: usize,
        \\    capacity: usize,
        \\
        \\    fn index(self: Collection, row: usize, column: usize) usize {
        \\        std.debug.assert(row < self.len);
        \\        return offset(self.capacity, row, column);
        \\    }
        \\
        \\    fn push(self: *Collection, row: [field_count]u8) !void {
        \\        if (self.len == self.capacity) {
        \\            const capacity = if (self.capacity == 0) 8 else self.capacity * 2;
        \\            const slots = try allocate(capacity);
        \\            for (0..self.len) |r| {
        \\                for (0..field_count) |c| {
        \\                    slots[offset(capacity, r, c)] = self.slots[self.index(r, c)];
        \\                }
        \\            }
        \\            allocator.free(self.slots);
        \\            self.slots = slots;
        \\            self.capacity = capacity;
        \\        }
        \\        for (row, 0..) |value, c| self.slots[offset(self.capacity, self.len, c)] = value;
        \\        self.len += 1;
        \\    }
        \\};
        \\
        \\fn sliceRow(first: usize, stop: usize, index: usize) usize {
        \\    std.debug.assert(index < stop - first);
        \\    return first + index;
        \\}
        \\
        \\fn run() !u8 {
        \\
    );
    try writer.print("    var collection: Collection = .{{ .slots = try allocate({d}), .len = {d}, .capacity = {d} }};\n", .{
        capacity, if (rows != null) capacity else 0, capacity,
    });
    try writer.writeAll("    _ = &collection;\n    defer allocator.free(collection.slots);\n");
    if (rows) |fixed| {
        for (fixed, 0..) |row, r| {
            const values = try array(row);
            if (values.len != lower.fields.len) return error.UnsupportedMIR;
            for (values, 0..) |value, c| {
                try writer.print("    collection.slots[collection.index({d}, {d})] = {d};\n", .{ r, c, try byte(value) });
            }
        }
    }
    const scope = try lower.operations(try field(module, "body"), null, 1);
    try writer.writeAll("    return collection.slots[");
    try lower.place(try field(module, "result"), scope);
    try writer.writeAll(
        \\];
        \\}
        \\
        \\pub fn main() !void {
        \\    const status = try run();
        \\    if (status != 0) std.process.exit(status);
        \\}
        \\
    );
}

fn eql(a: []const u8, b: []const u8) bool {
    return std.mem.eql(u8, a, b);
}

fn optional(value: Value, name: []const u8) ?Value {
    return if (value == .object) value.object.get(name) else null;
}

fn field(value: Value, name: []const u8) Error!Value {
    return optional(value, name) orelse error.UnsupportedMIR;
}

fn array(value: Value) Error![]const Value {
    return if (value == .array) value.array.items else error.UnsupportedMIR;
}

fn string(value: Value) Error![]const u8 {
    return if (value == .string) value.string else error.UnsupportedMIR;
}

fn natural(value: Value) Error!usize {
    return switch (value) {
        .integer => std.math.cast(usize, value.integer) orelse error.UnsupportedMIR,
        .number_string => std.fmt.parseInt(usize, value.number_string, 10) catch error.UnsupportedMIR,
        else => error.UnsupportedMIR,
    };
}

fn byte(value: Value) Error!u8 {
    return std.math.cast(u8, try natural(value)) orelse error.UnsupportedMIR;
}

const Binding = struct {
    parent: ?*const Binding,
    name: []const u8,
    kind: enum { value, view, slice, suspended },
    id: usize,

    fn lookup(scope: ?*const Binding, name: []const u8) ?Binding {
        var current = scope;
        while (current) |entry| : (current = entry.parent) {
            if (eql(entry.name, name)) return entry.*;
        }
        return null;
    }
};

const Operation = enum { letByte, assign, branch, callback, push, view };
const Comparison = enum { equal, unequal, less, lessEqual, greater, greaterEqual };

const Lower = struct {
    writer: *Writer,
    bindings: std.mem.Allocator,
    fields: []const Value,
    root: []const u8,
    next_id: usize = 0,

    fn indent(self: Lower, level: usize) Error!void {
        try self.writer.splatByteAll(' ', level * 4);
    }

    fn line(self: Lower, level: usize, comptime format: []const u8, args: anytype) Error!void {
        try self.indent(level);
        try self.writer.print(format ++ "\n", args);
    }

    fn bindingName(value: Value) Error![]const u8 {
        return string(try field(try field(value, "binding"), "name"));
    }

    /// Emit the physical slot of a scalar place. Views capture the slot on entry.
    fn place(self: Lower, value: Value, scope: ?*const Binding) Error!void {
        if (optional(value, "binding") != null) {
            const binding = Binding.lookup(scope, try bindingName(value)) orelse return error.UnsupportedMIR;
            if (binding.kind != .view) return error.UnsupportedMIR;
            return self.writer.print("view_{d}", .{binding.id});
        }
        const cell = try field(value, "cell");
        const root = try string(try field(cell, "root"));
        const name = try string(try field(cell, "field"));
        const index = try field(cell, "index");
        for (self.fields, 0..) |column, c| {
            if (!eql(try string(column), name)) continue;
            try self.writer.writeAll("collection.index(");
            const binding = Binding.lookup(scope, root);
            if (binding != null and binding.?.kind == .slice) {
                try self.writer.print("sliceRow(first_{d}, stop_{d}, ", .{ binding.?.id, binding.?.id });
                try self.operand(index, scope, .index);
                try self.writer.writeByte(')');
            } else {
                if (!eql(root, self.root)) return error.UnsupportedMIR;
                try self.operand(index, scope, .index);
            }
            return self.writer.print(", {d})", .{c});
        }
        return error.UnsupportedMIR;
    }

    fn operand(self: Lower, value: Value, scope: ?*const Binding, kind: enum { index, scalar }) Error!void {
        if (optional(value, "literal")) |literal| {
            return self.writer.print("@as(u8, {d})", .{try byte(try field(literal, "value"))});
        }
        const target = try field(try field(value, "place"), "target");
        const name = if (kind == .index) try string(target) else if (optional(target, "binding") != null) try bindingName(target) else null;
        if (name) |named| {
            const binding = Binding.lookup(scope, named) orelse return error.UnsupportedMIR;
            if (binding.kind == .value) return self.writer.print("value_{d}", .{binding.id});
        }
        if (kind == .index) return error.UnsupportedMIR;
        try self.writer.writeAll("collection.slots[");
        try self.place(target, scope);
        try self.writer.writeByte(']');
    }

    fn endpoint(self: Lower, value: Value, scope: ?*const Binding) Error!void {
        if (optional(value, "base")) |base| {
            try self.writer.writeAll("@as(usize, ");
            try self.operand(base, scope, .index);
            try self.writer.writeByte(')');
            const offset = try field(value, "offset");
            if (offset != .null) try self.writer.print(" + {d}", .{try byte(offset)});
        } else {
            try self.summand(try field(value, "first"), scope);
            for (try array(try field(value, "rest"))) |term| {
                try self.writer.writeAll(" + ");
                try self.summand(term, scope);
            }
        }
    }

    fn summand(self: Lower, term: Value, scope: ?*const Binding) Error!void {
        try self.writer.writeAll("@as(usize, ");
        try self.operand(try field(term, "operand"), scope, .index);
        try self.writer.writeByte(')');
        const scale = try field(term, "scale");
        if (scale != .null) try self.writer.print(" * {d}", .{try byte(scale)});
    }

    fn scoped(self: *Lower, data: Value, scope: ?*const Binding, level: usize) Error!void {
        const target = try field(data, "place");
        const name = try string(try field(data, "name"));
        const id = self.next_id;
        self.next_id += 1;
        var binding: Binding = .{ .parent = scope, .name = name, .kind = .view, .id = id };
        var suspended: Binding = undefined;
        try self.line(level, "{{", .{});
        if (optional(target, "binding") != null) {
            const parent = Binding.lookup(scope, try bindingName(target)) orelse return error.UnsupportedMIR;
            if (parent.kind != .view) return error.UnsupportedMIR;
            suspended = .{ .parent = scope, .name = parent.name, .kind = .suspended, .id = parent.id };
            binding.parent = &suspended;
            binding.id = parent.id;
        } else if (optional(target, "slice")) |slice| {
            if (!eql(try string(try field(slice, "root")), self.root)) return error.UnsupportedMIR;
            binding.kind = .slice;
            inline for (.{ "first", "stop" }) |key| {
                try self.indent(level + 1);
                try self.writer.print("const {s}_{d} = ", .{ key, id });
                try self.endpoint(try field(slice, key), scope);
                try self.writer.writeAll(";\n");
            }
            try self.line(level + 1, "std.debug.assert(first_{d} <= stop_{d} and stop_{d} <= collection.len);", .{ id, id, id });
        } else {
            try self.indent(level + 1);
            try self.writer.print("const view_{d} = ", .{id});
            try self.place(target, scope);
            try self.writer.writeAll(";\n");
            try self.line(level + 1, "_ = &view_{d};", .{id});
        }
        _ = try self.operations(try field(data, "body"), &binding, level + 1);
        try self.line(level, "}}", .{});
    }

    fn operations(self: *Lower, first: Value, outer: ?*const Binding, level: usize) Error!?*const Binding {
        var scope = outer;
        var current = first;
        while (current != .string) {
            if (current != .object or current.object.count() != 1) return error.UnsupportedMIR;
            const key = current.object.keys()[0];
            const op = std.meta.stringToEnum(Operation, key) orelse return error.UnsupportedMIR;
            const data = current.object.values()[0];
            switch (op) {
                .letByte, .assign => {
                    const id = self.next_id;
                    self.next_id += 1;
                    try self.indent(level);
                    try self.writer.print("const value_{d}: u8 = ", .{id});
                    try self.operand(try field(data, "value"), scope, .scalar);
                    try self.writer.writeAll(";\n");
                    if (op == .letByte) {
                        try self.line(level, "_ = &value_{d};", .{id});
                        const entry = try self.bindings.create(Binding);
                        entry.* = .{ .parent = scope, .name = try string(try field(data, "name")), .kind = .value, .id = id };
                        scope = entry;
                    } else {
                        try self.indent(level);
                        try self.writer.writeAll("collection.slots[");
                        try self.place(try field(data, "place"), scope);
                        try self.writer.print("] = value_{d};\n", .{id});
                    }
                },
                .branch => {
                    const comparison = std.meta.stringToEnum(Comparison, try string(try field(data, "comparison"))) orelse return error.UnsupportedMIR;
                    try self.indent(level);
                    try self.writer.writeAll("if (");
                    try self.operand(try field(data, "left"), scope, .index);
                    try self.writer.print(" {s} ", .{switch (comparison) {
                        .equal => "==",
                        .unequal => "!=",
                        .less => "<",
                        .lessEqual => "<=",
                        .greater => ">",
                        .greaterEqual => ">=",
                    }});
                    try self.operand(try field(data, "right"), scope, .index);
                    try self.writer.writeAll(") {\n");
                    _ = try self.operations(try field(data, "yes"), scope, level + 1);
                    try self.line(level, "}} else {{", .{});
                    _ = try self.operations(try field(data, "no"), scope, level + 1);
                    try self.line(level, "}}", .{});
                },
                .callback => {
                    try self.line(level, "{{", .{});
                    _ = try self.operations(try field(data, "body"), scope, level + 1);
                    try self.line(level, "}}", .{});
                },
                .push => {
                    if (!eql(try string(try field(data, "root")), self.root)) return error.UnsupportedMIR;
                    const row = try array(try field(data, "row"));
                    if (row.len != self.fields.len) return error.UnsupportedMIR;
                    try self.indent(level);
                    try self.writer.writeAll("try collection.push(.{");
                    for (row) |value| try self.writer.print("{d},", .{try byte(value)});
                    try self.writer.writeAll("});\n");
                },
                .view => try self.scoped(data, scope, level),
            }
            current = try field(data, "next");
        }
        if (!eql(current.string, "done")) return error.UnsupportedMIR;
        return scope;
    }
};
