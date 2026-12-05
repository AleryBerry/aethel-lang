const std = @import("std");
const ast = @import("../frontend/ast.zig");
const Analyzer = @import("analyzer.zig").Analyzer;
const law = @import("../verify/law_verifier.zig");

pub const Edge = struct {
    target: usize,
    span: ast.Span,
    result: law.DecreasesResult,
};

/// Forward recursion currently shares the first-order byte fragment with the
/// reference source checker. Parameters and local bindings are immutable.
fn isMeasuredBody(self: *Analyzer, index: usize, require_measured_targets: bool) std.mem.Allocator.Error!bool {
    const sig = self.fn_sigs.items[index];
    if (sig.is_extern or sig.params.len != 1 or !Analyzer.isLawByte(sig.params[0]) or !Analyzer.isLawByte(sig.ret) or
        sig.constraints.len != 0 or sig.hkt_params.len != 0 or sig.type_params.len != 0) return false;
    const decl = self.module.decls[sig.decl_index orelse return false].kind.fn_decl;
    const measure = decl.decreases orelse return false;
    const parameter = decl.params[0];
    const name = parameter.name.slice(self.source);
    if (!decl.has_body or parameter.mutable or measure.* != .ident or
        !std.mem.eql(u8, name, measure.ident.slice(self.source))) return false;

    var fragment: Fragment = .{
        .analyzer = self,
        .module_id = sig.module_id,
        .require_measured_targets = require_measured_targets,
    };
    defer fragment.locals.deinit(self.alloc);
    try fragment.locals.append(self.alloc, name);
    const supported = try fragment.block(decl.body);
    self.fn_sigs.items[index].recursive_byte_needs_finite = fragment.shadows_local;
    return supported;
}

pub fn identifyGroups(self: *Analyzer) std.mem.Allocator.Error!void {
    for (0..self.fn_sigs.items.len) |index| {
        self.fn_sigs.items[index].measured_byte_body = try isMeasuredBody(self, index, false);
    }
    // A group member may call only other group members. Pruning keeps the
    // legacy checker in charge of recursion that calls ordinary helpers.
    var changed = true;
    while (changed) {
        changed = false;
        for (0..self.fn_sigs.items.len) |index| {
            if (self.fn_sigs.items[index].measured_byte_body and !try isMeasuredBody(self, index, true)) {
                self.fn_sigs.items[index].measured_byte_body = false;
                changed = true;
            }
        }
    }
}

const Fragment = struct {
    analyzer: *Analyzer,
    module_id: usize,
    require_measured_targets: bool,
    locals: std.ArrayList([]const u8) = .empty,
    shadows_local: bool = false,

    fn block(self: *Fragment, body: ast.Block) std.mem.Allocator.Error!bool {
        const mark = self.locals.items.len;
        defer self.locals.shrinkRetainingCapacity(mark);
        for (body.stmts) |stmt| {
            if (stmt != .let_stmt) return false;
            const binding = stmt.let_stmt;
            if (binding.mutable or binding.pattern.* != .ident or !try self.expr(binding.value)) return false;
            if (binding.ty) |annotation| {
                if (annotation.* != .primitive) return false;
                switch (annotation.primitive.prim) {
                    .bool => {},
                    .unsigned => |bits| if (bits != 8) return false,
                    else => return false,
                }
            }
            const name = binding.pattern.ident.name.slice(self.analyzer.source);
            self.shadows_local = self.shadows_local or self.hasLocal(name);
            try self.locals.append(self.analyzer.alloc, name);
        }
        return self.expr(body.tail orelse return false);
    }

    fn hasLocal(self: *const Fragment, name: []const u8) bool {
        for (self.locals.items) |local| {
            if (std.mem.eql(u8, name, local)) return true;
        }
        return false;
    }

    fn expr(self: *Fragment, value: *const ast.Expr) std.mem.Allocator.Error!bool {
        return switch (value.*) {
            .int_lit, .bool_lit => true,
            .ident => |ident| self.hasLocal(ident.slice(self.analyzer.source)),
            .binary => |binary| switch (binary.op) {
                .eq, .ne, .lt, .le, .gt, .ge, .sub_sat => try self.expr(binary.left) and try self.expr(binary.right),
                else => false,
            },
            .block => |body| self.block(body),
            .if_expr => |branch| try self.expr(branch.cond) and try self.block(branch.then_block) and
                try self.expr(branch.else_branch orelse return false),
            .call => |call| blk: {
                if (call.callee.* != .ident or call.args.len != 1) break :blk false;
                const name = call.callee.ident.slice(self.analyzer.source);
                if (self.hasLocal(name)) break :blk false;
                const called = self.analyzer.findFnInModule(self.module_id, name) orelse break :blk false;
                if (self.require_measured_targets and !self.analyzer.fn_sigs.items[called].measured_byte_body)
                    break :blk false;
                break :blk try self.expr(call.args[0].value);
            },
            else => false,
        };
    }
};

fn isNatExpr(self: *const Analyzer, value: *const ast.Expr) bool {
    return switch (value.*) {
        .ident, .int_lit => true,
        .binary => |binary| blk: {
            if (binary.op != .sub_sat) break :blk false;
            const ty = self.expr_types.get(value) orelse break :blk false;
            break :blk ty.* == .int and !ty.int.signed and
                isNatExpr(self, binary.left) and isNatExpr(self, binary.right);
        },
        else => false,
    };
}

fn isNatGuard(self: *const Analyzer, value: *const ast.Expr) bool {
    return switch (value.*) {
        .bool_lit => true,
        .unary => |unary| unary.op == .not and isNatGuard(self, unary.operand),
        .binary => |binary| switch (binary.op) {
            .eq, .ne, .lt, .le, .gt, .ge => isNatExpr(self, binary.left) and isNatExpr(self, binary.right),
            else => false,
        },
        else => false,
    };
}

pub fn verifyEdge(self: *Analyzer, caller: usize, target: usize, span: ast.Span, args: []const ast.CallArg) std.mem.Allocator.Error!void {
    const result: law.DecreasesResult = result: {
        if (self.fn_sigs.items[caller].recursive_byte_needs_finite) {
            break :result .{ .failed = "shadowed recursion bindings require the finite byte check" };
        }
        if (!self.fn_sigs.items[target].measured_byte_body) {
            break :result .{ .failed = "call from measured byte recursion requires a measured first-order byte target" };
        }
        if (args.len != 1) {
            break :result .{ .failed = "recursive call arity mismatch for 'decreases' termination check" };
        }
        if (!isNatExpr(self, args[0].value)) {
            break :result .{ .failed = "recursive call argument is outside decidable Nat termination fragment" };
        }
        var guards: std.ArrayList(*const ast.Expr) = .empty;
        defer guards.deinit(self.alloc);
        for (self.current_sym_guards.items) |guard| {
            if (isNatGuard(self, guard)) try guards.append(self.alloc, guard);
        }
        // The target measure is its sole parameter, regardless of its name.
        // Disable inlining so a call result cannot serve as unchecked evidence.
        break :result law.verifyRecursiveCallDecreases(
            self.alloc,
            self.source,
            &.{},
            guards.items,
            self.current_fn_decreases.?,
            self.current_fn_params,
            &.{args[0].value},
            try self.collectSymBindingsFromScopes(),
        );
    };
    try self.fn_sigs.items[caller].recursive_byte_edges.append(self.alloc, .{
        .target = target,
        .span = span,
        .result = result,
    });
}

const Value = union(enum) { byte: u8, boolean: bool };
const Binding = struct {
    parent: ?*const Binding,
    name: []const u8,
    value: Value,
};

const DomainError = error{ NeedReturn, NonDecreasing, Unsupported };

/// A call suspends the local evaluation. Replaying a prefix with each
/// possible return value checks the continuation without executing the callee.
const DomainCheck = struct {
    analyzer: *const Analyzer,
    input: u8,
    choices: []const u8,
    next_choice: usize = 0,
    failed_at: ?ast.Span = null,

    fn block(self: *DomainCheck, body: ast.Block, scope: ?*const Binding, needed: bool) DomainError!Value {
        return self.statements(body.stmts, body.tail orelse return error.Unsupported, scope, needed);
    }

    fn statements(self: *DomainCheck, stmts: []const ast.Stmt, tail: *const ast.Expr, scope: ?*const Binding, needed: bool) DomainError!Value {
        if (stmts.len == 0) return self.expr(tail, scope, needed);
        const first = stmts[0];
        if (first != .let_stmt or first.let_stmt.pattern.* != .ident) return error.Unsupported;
        const name = first.let_stmt.pattern.ident.name.slice(self.analyzer.source);
        var used = self.analyzer.exprMentionsIdent(tail, name);
        for (stmts[1..]) |*stmt| {
            if (self.analyzer.stmtMentionsIdent(stmt, name)) {
                used = true;
                break;
            }
        }
        const binding: Binding = .{
            .parent = scope,
            .name = name,
            .value = try self.expr(first.let_stmt.value, scope, used),
        };
        return self.statements(stmts[1..], tail, &binding, needed);
    }

    fn expr(self: *DomainCheck, value: *const ast.Expr, scope: ?*const Binding, needed: bool) DomainError!Value {
        return switch (value.*) {
            .int_lit => .{ .byte = std.math.cast(u8, Analyzer.evalConstInt(self.analyzer.source, value) orelse
                return error.Unsupported) orelse return error.Unsupported },
            .bool_lit => |literal| .{ .boolean = literal.value },
            .ident => |ident| blk: {
                var current = scope;
                while (current) |binding| : (current = binding.parent) {
                    if (std.mem.eql(u8, binding.name, ident.slice(self.analyzer.source))) break :blk binding.value;
                }
                return error.Unsupported;
            },
            .block => |body| self.block(body, scope, needed),
            .if_expr => |branch| blk: {
                const condition = try self.expr(branch.cond, scope, true);
                if (condition != .boolean) return error.Unsupported;
                break :blk if (condition.boolean)
                    self.block(branch.then_block, scope, needed)
                else
                    self.expr(branch.else_branch orelse return error.Unsupported, scope, needed);
            },
            .binary => |binary| blk: {
                const left = try self.expr(binary.left, scope, needed);
                const right = try self.expr(binary.right, scope, needed);
                if (left != .byte or right != .byte) return error.Unsupported;
                if (binary.op == .sub_sat) {
                    const ty = self.analyzer.expr_types.get(value) orelse return error.Unsupported;
                    if (ty.* != .int or ty.int.signed) return error.Unsupported;
                    break :blk .{ .byte = left.byte -| right.byte };
                }
                break :blk .{ .boolean = switch (binary.op) {
                    .eq => left.byte == right.byte,
                    .ne => left.byte != right.byte,
                    .lt => left.byte < right.byte,
                    .le => left.byte <= right.byte,
                    .gt => left.byte > right.byte,
                    .ge => left.byte >= right.byte,
                    else => return error.Unsupported,
                } };
            },
            .call => |call| blk: {
                if (call.args.len != 1) return error.Unsupported;
                const name = self.analyzer.resolved_fn_calls.get(call.callee) orelse return error.Unsupported;
                const callee = self.analyzer.findFnIndex(name) orelse return error.Unsupported;
                if (!self.analyzer.fn_sigs.items[callee].measured_byte_body) return error.Unsupported;
                const argument = try self.expr(call.args[0].value, scope, true);
                if (argument != .byte) return error.Unsupported;
                if (argument.byte >= self.input) {
                    self.failed_at = call.span;
                    return error.NonDecreasing;
                }
                if (!needed) break :blk .{ .byte = 0 };
                if (self.next_choice == self.choices.len) return error.NeedReturn;
                const returned = self.choices[self.next_choice];
                self.next_choice += 1;
                break :blk .{ .byte = returned };
            },
            else => error.Unsupported,
        };
    }
};

fn checkByteDomain(self: *Analyzer, index: usize, diagnostic: Edge) std.mem.Allocator.Error!void {
    const sig = self.fn_sigs.items[index];
    const declaration = self.module.decls[sig.decl_index.?].kind.fn_decl;
    var choices: std.ArrayList(u8) = .empty;
    defer choices.deinit(self.alloc);
    for (0..256) |input| {
        const parameter: Binding = .{
            .parent = null,
            .name = declaration.params[0].name.slice(self.source),
            .value = .{ .byte = @intCast(input) },
        };
        while (true) {
            var evaluation: DomainCheck = .{ .analyzer = self, .input = @intCast(input), .choices = choices.items };
            _ = evaluation.block(declaration.body, &parameter, false) catch |err| switch (err) {
                error.NeedReturn => {
                    try choices.append(self.alloc, 0);
                    continue;
                },
                error.NonDecreasing => {
                    self.addError(.termination_error, evaluation.failed_at orelse diagnostic.span, "recursive call does not decrease for every reachable byte continuation");
                    return;
                },
                error.Unsupported => {
                    self.addError(.termination_error, diagnostic.span, diagnostic.result.failed);
                    return;
                },
            };
            // Advance the deepest call result that still has an unchecked
            // value. Shorter paths do not retain choices from longer paths.
            choices.shrinkRetainingCapacity(evaluation.next_choice);
            while (choices.getLastOrNull() == 255) _ = choices.pop();
            if (choices.items.len == 0) break;
            choices.items[choices.items.len - 1] += 1;
        }
    }
}

/// Check the closure of measured self-recursion and newly enabled forward
/// calls. The symbolic checks remain the fast path.
pub fn validateGroups(self: *Analyzer) std.mem.Allocator.Error!void {
    const visited = try self.alloc.alloc(bool, self.fn_sigs.items.len);
    @memset(visited, false);
    var work: std.ArrayList(usize) = .empty;
    defer work.deinit(self.alloc);
    for (self.fn_sigs.items, 0..) |sig, index| {
        var recursive = sig.has_recursive_forward_call;
        for (sig.recursive_byte_edges.items) |edge| recursive = recursive or edge.target == index;
        if (recursive) try work.append(self.alloc, index);
    }
    while (work.pop()) |index| {
        if (visited[index]) continue;
        visited[index] = true;
        const signature = self.fn_sigs.items[index];
        var certificates: std.ArrayList(law.DecreasesCertEmit) = .empty;
        var fallback: ?Edge = null;
        for (signature.recursive_byte_edges.items) |edge| {
            if (self.fn_sigs.items[edge.target].measured_byte_body) try work.append(self.alloc, edge.target);
            switch (edge.result) {
                .failed => if (fallback == null) {
                    fallback = edge;
                },
                .proved => |certificate| try certificates.append(self.alloc, certificate),
            }
        }
        if (fallback) |diagnostic| try checkByteDomain(self, index, diagnostic);
        if (certificates.items.len != 0) {
            for (self.checked_functions.items) |*function| {
                if (!std.mem.eql(u8, function.name, signature.name)) continue;
                try certificates.appendSlice(self.alloc, function.decreases_certs);
                function.decreases_certs = try certificates.toOwnedSlice(self.alloc);
                break;
            }
        }
    }
}
