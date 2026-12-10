const std = @import("std");
const Io = std.Io;
const ast = @import("../frontend/ast.zig");
const sema = @import("../sema/sema.zig");
const Emitter = @import("emitter.zig").Emitter;

/// Emit a self-contained Zig 0.17.0 source file implementing a typechecked Aethel module.
/// Intended for compilation via Zig's built-in compiler (`zig build-exe -fno-llvm -fno-lld`).
pub fn emitZig(
    tree: *const ast.Ast,
    checked: *const sema.CheckedModule,
    writer: *Io.Writer,
) Io.Writer.Error!void {
    return emitZigWithContainerTrace(tree, checked, writer, false);
}

pub fn emitZigWithContainerTrace(
    tree: *const ast.Ast,
    checked: *const sema.CheckedModule,
    writer: *Io.Writer,
    container_trace: bool,
) Io.Writer.Error!void {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var em = Emitter{
        .alloc = arena.allocator(),
        .tree = tree,
        .checked = checked,
        .w = writer,
        .container_trace = container_trace,
    };
    try em.emitModule();
}
