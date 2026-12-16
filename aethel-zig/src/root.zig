//! Root module for the Aethel compiler (Lexer, Parser/AST, Sema, MIR emitter, and Zig backend).
pub const lexer = @import("frontend/lexer.zig");
pub const ast = @import("frontend/ast.zig");
pub const parser = @import("frontend/parser.zig");
pub const trait_comparison = @import("verify/trait_comparison.zig");
pub const int_range = @import("sema/int_range.zig");
pub const layout = @import("sema/layout.zig");
pub const law_verifier = @import("verify/law_verifier.zig");
pub const stdlib = @import("frontend/stdlib.zig");
pub const manifest = @import("frontend/manifest.zig");
pub const module_loader = @import("frontend/module_loader.zig");
pub const point_mir = @import("verify/point_mir.zig");
pub const point_record_mir = @import("verify/point_record_mir.zig");
pub const point_package = @import("verify/point_package.zig");
pub const sema = @import("sema/sema.zig");
pub const mir = @import("verify/mir.zig");
pub const rust_ffi = @import("interop/rust_ffi.zig");
pub const rust_lift = @import("interop/rust_lift.zig");
pub const codegen_zig = @import("codegen/codegen_zig.zig");
pub const pool = @import("runtime/pool.zig");

pub const Lexer = lexer.Lexer;
pub const Token = lexer.Token;
pub const Loc = lexer.Loc;
pub const LineCol = lexer.LineCol;
pub const computeLineCol = lexer.computeLineCol;
pub const ContextualKeyword = lexer.ContextualKeyword;
pub const IntWidth = lexer.IntWidth;
pub const parseIntWidth = lexer.parseIntWidth;
pub const PrimitiveType = lexer.PrimitiveType;
pub const Ast = ast.Ast;
pub const parse = parser.parse;
pub const CheckedModule = sema.CheckedModule;
pub const check = sema.analyze;
pub const checkWithModules = sema.analyzeWithModules;
pub const checkWithModulesAndManifest = sema.analyzeWithModulesAndManifest;
pub const emitMir = mir.emitMir;
pub const emitZig = codegen_zig.emitZig;
pub const emitZigWithContainerTrace = @import("codegen/codegen_zig.zig").emitZigWithContainerTrace;

test {
    _ = point_mir;
    _ = validated_llvm;
    _ = pool;
    _ = @import("runtime/pool_layout_test.zig");
    _ = @import("verify/source_rust.zig");
    _ = @import("tests/lexer_test.zig");
    _ = @import("tests/parser_test.zig");
    _ = @import("tests/sema_test.zig");
    _ = @import("tests/law_test.zig");
    _ = @import("tests/ffi_borrow_test.zig");
    _ = @import("tests/trait_bridge_test.zig");
    _ = @import("tests/dyn_containers_test.zig");
    _ = @import("tests/cargo_interop_test.zig");
    _ = @import("tests/proc_macro_interop_test.zig");
    _ = @import("tests/rust_lift_test.zig");
    _ = @import("tests/codegen_test.zig");
    _ = @import("tests/bitwise_native_test.zig");
    _ = @import("tests/div_shift_native_test.zig");
    _ = @import("tests/strict_float_test.zig");
}

pub const encodeSourceRecord = @import("verify/source_record.zig").encode;

pub const encodeSourceMIR = @import("verify/source.zig").encode;

pub const validated_source = @import("codegen/validated_source.zig");
pub const validated_llvm = @import("codegen/validated_llvm.zig");
