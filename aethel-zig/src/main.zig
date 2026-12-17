const std = @import("std");
const Io = std.Io;
const budget = @import("verify/budget.zig");
const build_options = @import("build_options");
const aethel = @import("aethel");

pub fn main(init: std.process.Init) void {
    const io = init.io;
    const arena: std.mem.Allocator = init.arena.allocator();

    var stderr_buf: [4096]u8 = undefined;
    var stderr_writer: Io.File.Writer = .init(.stderr(), io, &stderr_buf);
    const stderr = &stderr_writer.interface;

    const exit_code = runCli(init, io, arena, stderr) catch |err| blk: {
        stderr.print("fatal: compiler internal error ({s})\n", .{@errorName(err)}) catch {};
        stderr.flush() catch {};
        break :blk @as(u8, 1);
    };
    if (exit_code != 0) {
        std.process.exit(exit_code);
    }
}

fn runCli(
    init: std.process.Init,
    io: Io,
    arena: std.mem.Allocator,
    stderr: *Io.Writer,
) !u8 {
    const args = try init.minimal.args.toSlice(arena);

    var stdout_buf: [4096]u8 = undefined;
    var stdout_writer: Io.File.Writer = .init(.stdout(), io, &stdout_buf);
    const stdout = &stdout_writer.interface;

    if (args.len <= 1 or std.mem.eql(u8, args[1], "--help") or std.mem.eql(u8, args[1], "-h")) {
        try printUsage(stdout);
        try stdout.flush();
        return 0;
    }

    if (std.mem.eql(u8, args[1], "lex")) {
        if (args.len != 3) {
            try stderr.print("usage: aethel lex <file.aethel>\n", .{});
            try stderr.flush();
            return 2;
        }
        const path = args[2];
        const source = readSourceFile(io, arena, path, stderr) orelse return 1;

        const tokens = try aethel.Lexer.tokenizeAll(arena, source);
        var error_count: usize = 0;
        for (tokens) |tok| {
            const lc = aethel.computeLineCol(source, tok.loc.start);
            const lexeme = tok.loc.slice(source);
            try stdout.print("{d}:{d} {s}", .{ lc.line, lc.column, @tagName(tok.tag) });
            if (tok.tag != .eof) {
                try stdout.print(" \"{f}\"", .{std.zig.fmtString(lexeme)});
            }
            try stdout.print("\n", .{});
            if (tok.tag.isError()) error_count += 1;
        }
        try stdout.flush();
        if (error_count > 0) {
            try stderr.print("lexer reported {d} error token(s)\n", .{error_count});
            try stderr.flush();
            return 1;
        }
        return 0;
    }

    if (std.mem.eql(u8, args[1], "parse")) {
        if (args.len != 3) {
            try stderr.print("usage: aethel parse <file.aethel>\n", .{});
            try stderr.flush();
            return 2;
        }
        const path = args[2];
        const source = readSourceFile(io, arena, path, stderr) orelse return 1;

        var tree = try aethel.parse(arena, source);
        defer tree.deinit();
        if (tree.hasErrors()) {
            for (tree.diagnostics) |diag| {
                try printCaretDiagnostic(stderr, path, source, diag.span, diag.message);
            }
            try stderr.flush();
            return 1;
        }

        try aethel.ast.formatAst(&tree, stdout);
        try stdout.flush();
        return 0;
    }

    if (std.mem.eql(u8, args[1], "new")) {
        return try handleNew(io, arena, args[2..], stdout, stderr);
    }

    if (std.mem.eql(u8, args[1], "add")) {
        return try handleAdd(io, arena, args[2..], stdout, stderr);
    }

    const goals = std.mem.eql(u8, args[1], "emit-law-goals");
    if (goals or std.mem.eql(u8, args[1], "check") or
        std.mem.eql(u8, args[1], "emit-mir") or
        std.mem.eql(u8, args[1], "emit-zig") or
        std.mem.eql(u8, args[1], "emit-rust-adapter"))
    {
        const is_check = std.mem.eql(u8, args[1], "check");
        const emit_mir = std.mem.eql(u8, args[1], "emit-mir");
        const emit_zig = std.mem.eql(u8, args[1], "emit-zig");
        const emit_rust = std.mem.eql(u8, args[1], "emit-rust-adapter");
        var explain_layout = false;
        var source_record = false;
        var container_trace = false;
        var source_mir = false;
        var package_source = false;
        var proof_mir = false;
        var all_goals = false;
        var typed_goals = false;
        var path_opt: ?[]const u8 = null;
        for (args[2..]) |arg| {
            if (goals and std.mem.eql(u8, arg, "--all")) {
                all_goals = true;
            } else if (goals and std.mem.eql(u8, arg, "--typed")) {
                typed_goals = true;
            } else if (emit_mir and std.mem.eql(u8, arg, "--proof")) {
                proof_mir = true;
            } else if (emit_mir and std.mem.eql(u8, arg, "--package-source")) {
                package_source = true;
            } else if (emit_mir and std.mem.eql(u8, arg, "--source-record")) {
                source_record = true;
            } else if (emit_mir and std.mem.eql(u8, arg, "--source")) {
                source_mir = true;
            } else if (emit_zig and std.mem.eql(u8, arg, "--container-trace")) {
                container_trace = true;
            } else if (is_check and std.mem.eql(u8, arg, "--explain-layout")) {
                explain_layout = true;
            } else if (std.mem.startsWith(u8, arg, "--")) {
                try stderr.print("error: unknown flag '{s}'\n", .{arg});
                try stderr.flush();
                return 2;
            } else if (path_opt == null) {
                path_opt = arg;
            } else {
                const flag_hint = if (is_check) "[--explain-layout] " else "";
                try stderr.print("usage: aethel {s} {s}[<file.aethel|dir>]\n", .{ args[1], flag_hint });
                try stderr.flush();
                return 2;
            }
        }
        if (typed_goals and all_goals) {
            try stderr.writeAll("error: --typed cannot be combined with --all\n");
            try stderr.flush();
            return 2;
        }
        if (typed_goals) {
            if (path_opt == null) {
                try stderr.writeAll("usage: aethel emit-law-goals --typed <file.aethel>\n");
                try stderr.flush();
                return 2;
            }
            var loaded = try aethel.module_loader.loadProgram(arena, io, path_opt.?, null);
            defer loaded.deinit();
            if (loaded.hasErrors()) {
                for (loaded.errors) |lerr| try printLoadedError(stderr, lerr);
                try stderr.flush();
                return 1;
            }
            if (hasTypedImports(&loaded)) {
                try stderr.writeAll("error: typed verification does not support imported modules yet\n");
                try stderr.flush();
                return 2;
            }
            const entry_source = typedEntrySource(&loaded) orelse return error.MissingEntrySource;
            try Io.Dir.cwd().createDirPath(io, ".aethel-build");
            var random: [16]u8 = undefined;
            try io.randomSecure(&random);
            const token = std.fmt.bytesToHex(random, .lower);
            const dir = try std.fmt.allocPrint(arena, ".aethel-build/typed-goals-{s}", .{&token});
            try Io.Dir.cwd().createDir(io, dir, .fromMode(0o700));
            defer Io.Dir.cwd().deleteTree(io, dir) catch {};
            const source_path = try std.fmt.allocPrint(arena, "{s}/source.aethel", .{dir});
            try Io.Dir.cwd().writeFile(io, .{ .sub_path = source_path, .data = entry_source });
            const checker = try std.fmt.allocPrint(arena, "{s}/.lake/build/bin/aethel-check", .{build_options.lean_dir});
            const output = (try invokePointChecker((budget.Options{}).deadline(io), io, arena, &.{ checker, "--emit-typed-law-goals", source_path }, stderr)) orelse return 1;
            try stdout.writeAll(output);
            try stdout.flush();
            return 0;
        }
        if (source_mir and (source_record or path_opt == null)) {
            try stderr.writeAll("usage: aethel emit-mir --source <file.aethel>\n");
            try stderr.flush();
            return 2;
        }
        const resolved = (try resolveCliTarget(io, arena, path_opt, stderr)) orelse return 1;
        const path = resolved.entry_path;

        var loaded = try aethel.module_loader.loadProgram(arena, io, path, null);
        defer loaded.deinit();
        if (loaded.hasErrors()) {
            for (loaded.errors) |lerr| {
                try printLoadedError(stderr, lerr);
            }
            try stderr.flush();
            return 1;
        }

        if (fixedEntry(&loaded)) |entry| {
            if (proof_mir or package_source or goals or explain_layout or emit_rust or container_trace) {
                try stderr.writeAll("error: unsupported option for closed fix64 source\n");
                try stderr.flush();
                return 2;
            }
            const has_rust = resolved.hasRust(&loaded);
            return handleFixedEntry((budget.Options{}).deadline(io), io, arena, entry, has_rust, if (emit_mir) .mir else if (emit_zig) .zig else .check, stdout, stderr);
        }

        if (proof_mir) {
            if (source_record or source_mir or package_source) {
                try stderr.writeAll("error: --proof cannot be combined with other MIR formats\n");
                try stderr.flush();
                return 2;
            }
            const artifact = (try emitPointMIR(arena, &loaded, true, stderr)) orelse return 1;
            try stdout.print("{s}\n", .{artifact});
            try stdout.flush();
            return 0;
        }

        if (goals) return verifyPointPackage((budget.Options{}).deadline(io), null, true, all_goals, io, arena, &loaded, true, stdout, stderr);
        if (package_source) {
            if (source_record or source_mir) {
                try stderr.writeAll("error: --package-source cannot be combined with --source or --source-record\n");
                try stderr.flush();
                return 2;
            }
            const artifact = try aethel.point_package.encodeSnapshot(
                arena,
                loaded.slices,
                loaded.entry_module_id,
            );
            try stdout.print("{s}\n", .{artifact});
            try stdout.flush();
            return 0;
        }

        var tree = try aethel.parse(arena, loaded.combined_source);
        defer tree.deinit();
        if (tree.hasErrors()) {
            for (tree.diagnostics) |diag| {
                try printLocatedCaretDiagnostic(stderr, loaded.slices, path, loaded.combined_source, diag.span, diag.message);
            }
            try stderr.flush();
            return 1;
        }

        const mod_infos = try slicesToModuleInfos(arena, loaded.slices);
        const merged_rust_src = try mergeRustSources(io, arena, resolved.user_rust_bridge, loaded.imported_rust_sources);
        var checked = try aethel.sema.analyzeWithModulesManifestAndRust(
            arena,
            &tree,
            mod_infos,
            loaded.entry_module_id,
            resolved.pkg_name,
            resolved.declared_crates,
            merged_rust_src,
        );
        defer checked.deinit();
        if (source_mir and isEntityPackage(&loaded) and !checked.hasErrors()) {
            const admitted = (try entityPlan((budget.Options{}).deadline(io), io, arena, &loaded, null, stderr)) orelse return 1;
            try stdout.writeAll(admitted);
            try stdout.flush();
            return 0;
        }
        if (source_mir) {
            const original = readSourceFile(io, arena, path, stderr) orelse return 1;
            var source_tree = try aethel.parse(arena, original);
            defer source_tree.deinit();
            const artifact = aethel.encodeSourceMIR(arena, &source_tree, &checked) catch |err| switch (err) {
                error.UnsupportedRecord => {
                    for (checked.diagnostics) |diag| {
                        try printLocatedCaretDiagnostic(stderr, loaded.slices, path, loaded.combined_source, diag.span, diag.message);
                    }
                    try stderr.print("{s}: unsupported source MIR program\n", .{path});
                    try stderr.flush();
                    return 1;
                },
                else => return err,
            };
            try stdout.print("{s}\n", .{artifact});
            try stdout.flush();
            return 0;
        }
        if (checked.hasErrors()) {
            for (checked.diagnostics) |diag| {
                try printLocatedCaretDiagnostic(stderr, loaded.slices, path, loaded.combined_source, diag.span, diag.message);
            }
            try stderr.flush();
            return 1;
        }

        if (source_record) {
            const artifact = aethel.encodeSourceRecord(arena, &tree, &checked) catch |err| switch (err) {
                error.UnsupportedRecord => {
                    try stderr.print("{s}: unsupported source-record MIR program\n", .{path});
                    try stderr.flush();
                    return 1;
                },
                else => return err,
            };
            try stdout.print("{s}\n", .{artifact});
            try stdout.flush();
            return 0;
        }
        if (emit_mir) {
            try aethel.emitMir(&checked, stdout);
            try stdout.flush();
            return 0;
        }
        if (emit_zig) {
            try aethel.emitZigWithContainerTrace(&tree, &checked, stdout, container_trace);
            try stdout.flush();
            return 0;
        }
        if (emit_rust) {
            if (resolved.manifest != null) {
                try aethel.rust_ffi.emitCargoProjectAdapter(&tree, &checked, merged_rust_src, resolved.pkg_name, stdout);
            } else {
                try aethel.rust_ffi.emitRustAdapter(&tree, &checked, merged_rust_src, stdout);
            }
            try stdout.flush();
            return 0;
        }

        try stdout.print("Aethel check passed: records={d}, adts={d}, collections={d}, functions={d}, laws={d}\n", .{
            checked.records.len,
            checked.adts.len,
            checked.collections.len,
            checked.functions.len,
            checked.laws.len,
        });
        for (checked.records) |rec| {
            try stdout.print("  record {s}: size={d} align={d} conflicts={d}\n", .{
                rec.name,
                rec.record_layout.size,
                rec.record_layout.alignment,
                rec.conflicts.len,
            });
            if (explain_layout) {
                var flat_cursor: usize = 0;
                var flat_align: usize = 1;
                for (rec.fields) |cf| {
                    const slot = aethel.layout.naturalSlot(@max(@as(u16, 1), cf.bits));
                    flat_align = @max(flat_align, slot.alignment);
                    flat_cursor = aethel.layout.alignUp(flat_cursor, slot.alignment) + slot.size;
                }
                const naive_bytes = aethel.layout.alignUp(flat_cursor, flat_align);
                const saved_bytes: isize = @as(isize, @intCast(naive_bytes)) - @as(isize, @intCast(rec.record_layout.size));
                try stdout.print("    naive_size={d} saved={d}B", .{ naive_bytes, saved_bytes });
                if (rec.collection_layout) |cl| {
                    switch (cl) {
                        .aos => try stdout.writeAll(" collection=aos"),
                        .soa => try stdout.writeAll(" collection=soa"),
                        .aosoa => |w| try stdout.print(" collection=aosoa({d})", .{w}),
                    }
                } else {
                    try stdout.writeAll(" collection=scalar");
                }
                if (rec.auto_layout_decision) |dec| {
                    try stdout.print(" auto_policy(hot_ratio={d}%: {s})", .{ dec.hot_ratio_pct, dec.reason });
                }
                try stdout.writeAll("\n");
                for (rec.fields, 0..) |cf, fi| {
                    const fp = rec.record_layout.fields[fi];
                    const is_hot = fi < rec.hot_fields.len and rec.hot_fields[fi];
                    const temp_label: []const u8 = if (is_hot) "hot" else "cold";
                    if (fp.bit_offset) |boff| {
                        try stdout.print("    field {s}: bits={d} byte={d} bit={d} span={d}B ({s}, bit_packed)\n", .{
                            cf.name,
                            cf.bits,
                            fp.byte_offset,
                            boff,
                            fp.size,
                            temp_label,
                        });
                    } else {
                        try stdout.print("    field {s}: bits={d} byte={d} size={d} align={d} ({s}, addressable)\n", .{
                            cf.name,
                            cf.bits,
                            fp.byte_offset,
                            fp.size,
                            fp.alignment,
                            temp_label,
                        });
                    }
                }
            }
        }
        if (explain_layout) {
            for (checked.adts) |adt_def| {
                const mode_str: []const u8 = if (adt_def.adt_layout.tag_bits >= 1 and adt_def.adt_layout.max_payload_bits >= 1 and adt_def.adt_layout.total_bits <= 8)
                    "compact_packed_byte"
                else if (adt_def.adt_layout.max_payload_bits == 0)
                    "compact_enum"
                else
                    "tagged_union";
                try stdout.print("  adt {s}: tag_bits={d} max_payload_bits={d} total_bits={d} total_bytes={d} mode={s}\n", .{
                    adt_def.name,
                    adt_def.adt_layout.tag_bits,
                    adt_def.adt_layout.max_payload_bits,
                    adt_def.adt_layout.total_bits,
                    adt_def.adt_layout.total_bytes,
                    mode_str,
                });
            }
        }
        for (checked.laws) |law| {
            try stdout.print("  law {s}: {s}\n", .{ law.name, @tagName(law.verdict) });
        }
        try stdout.flush();
        return 0;
    }

    if (std.mem.eql(u8, args[1], "verify")) {
        return try handleVerify(io, arena, args[2..], stdout, stderr);
    }

    if (std.mem.eql(u8, args[1], "build") or std.mem.eql(u8, args[1], "run")) {
        const is_run = std.mem.eql(u8, args[1], "run");
        return try handleBuildOrRun(io, arena, args[2..], is_run, stdout, stderr);
    }

    try stderr.print("unknown command '{s}'; run 'aethel --help'\n", .{args[1]});
    try stderr.flush();
    return 2;
}

const OptLevel = enum {
    debug,
    safe,
    fast,
    small,
};

const BackendKind = enum {
    zig,
    llvm,
};

fn handleBuildOrRun(
    io: Io,
    arena: std.mem.Allocator,
    rest: []const []const u8,
    is_run: bool,
    stdout: *Io.Writer,
    stderr: *Io.Writer,
) !u8 {
    var input_path: ?[]const u8 = null;
    var out_path_opt: ?[]const u8 = null;
    var rust_path_opt: ?[]const u8 = null;
    var rust_model_opt: ?[]const u8 = null;
    var opt_level: OptLevel = .debug;
    var backend_opt: ?BackendKind = null;
    var arm_linux = false;
    var keep_zig = false;
    var lib_mode = false;
    var no_fold_laws = false;
    var offline = false;
    var release_flag = false;
    var validation: enum { default, checked, unchecked } = .default;
    var candidate_path: ?[]const u8 = null;

    var proof_options: budget.Options = .{};
    var i: usize = 0;
    while (i < rest.len) : (i += 1) {
        const arg = rest[i];
        if (proof_options.parse(rest, &i) catch {
            try stderr.writeAll("error: invalid proof option (expected positive --proof-timeout-ms or --proofs FILE)\n");
            try stderr.flush();
            return 2;
        }) continue;
        if (!is_run and std.mem.eql(u8, arg, "-o")) {
            i += 1;
            if (i >= rest.len) {
                try stderr.print("error: missing output path after '-o'\n", .{});
                try stderr.flush();
                return 2;
            }
            out_path_opt = rest[i];
        } else if (std.mem.eql(u8, arg, "--validated") or std.mem.eql(u8, arg, "--unchecked")) {
            const requested: @TypeOf(validation) = if (std.mem.eql(u8, arg, "--unchecked")) .unchecked else .checked;
            if (validation != .default and validation != requested) {
                try stderr.writeAll("error: conflicting validation modes\n");
                try stderr.flush();
                return 2;
            }
            validation = requested;
        } else if (std.mem.eql(u8, arg, "--validated-mir")) {
            i += 1;
            if (i >= rest.len or candidate_path != null or validation == .unchecked) {
                try stderr.writeAll("usage: --validated-mir <file.mir>\n");
                try stderr.flush();
                return 2;
            }
            validation = .checked;
            candidate_path = rest[i];
        } else if (std.mem.eql(u8, arg, "--rust-model")) {
            i += 1;
            if (i >= rest.len or rust_model_opt != null) {
                try stderr.writeAll("usage: --rust-model <file.json>\n");
                try stderr.flush();
                return 2;
            }
            rust_model_opt = rest[i];
        } else if (std.mem.eql(u8, arg, "--rust")) {
            i += 1;
            if (i >= rest.len) {
                try stderr.print("error: missing Rust source path after '--rust'\n", .{});
                try stderr.flush();
                return 2;
            }
            rust_path_opt = rest[i];
        } else if (std.mem.eql(u8, arg, "-O")) {
            i += 1;
            if (i >= rest.len) {
                try stderr.print("error: missing optimization mode after '-O' (debug|safe|fast|small)\n", .{});
                try stderr.flush();
                return 2;
            }
            const m = rest[i];
            if (std.mem.eql(u8, m, "debug")) {
                opt_level = .debug;
            } else if (std.mem.eql(u8, m, "safe")) {
                opt_level = .safe;
            } else if (std.mem.eql(u8, m, "fast")) {
                opt_level = .fast;
            } else if (std.mem.eql(u8, m, "small")) {
                opt_level = .small;
            } else {
                try stderr.print("error: invalid -O mode '{s}' (expected debug, safe, fast, or small)\n", .{m});
                try stderr.flush();
                return 2;
            }
        } else if (std.mem.eql(u8, arg, "--target")) {
            i += 1;
            if (i >= rest.len or arm_linux or !std.mem.eql(u8, rest[i], "aarch64-linux")) {
                try stderr.writeAll("usage: aethel build --backend llvm --target aarch64-linux <file.aethel>\n");
                try stderr.flush();
                return 2;
            }
            arm_linux = true;
        } else if (std.mem.eql(u8, arg, "--backend")) {
            i += 1;
            if (i >= rest.len) {
                try stderr.print("error: missing backend after '--backend' (zig|llvm)\n", .{});
                try stderr.flush();
                return 2;
            }
            const b = rest[i];
            if (std.mem.eql(u8, b, "zig")) {
                backend_opt = .zig;
            } else if (std.mem.eql(u8, b, "llvm")) {
                backend_opt = .llvm;
            } else {
                try stderr.print("error: invalid --backend '{s}' (expected zig or llvm)\n", .{b});
                try stderr.flush();
                return 2;
            }
        } else if (std.mem.eql(u8, arg, "--keep-zig")) {
            keep_zig = true;
        } else if (std.mem.eql(u8, arg, "--lib")) {
            lib_mode = true;
        } else if (std.mem.eql(u8, arg, "--no-fold-laws")) {
            no_fold_laws = true;
        } else if (std.mem.eql(u8, arg, "--offline")) {
            offline = true;
        } else if (std.mem.eql(u8, arg, "--release")) {
            release_flag = true;
        } else if (std.mem.startsWith(u8, arg, "-")) {
            try stderr.print("error: unknown flag '{s}'\n", .{arg});
            try stderr.flush();
            return 2;
        } else if (input_path == null) {
            input_path = arg;
        } else {
            try stderr.print("error: unexpected argument '{s}'\n", .{arg});
            try stderr.flush();
            return 2;
        }
    }

    const validated = validation != .unchecked;
    const direct_llvm = backend_opt == .llvm;
    if (arm_linux and (is_run or !direct_llvm or rust_path_opt != null or rust_model_opt != null)) {
        try stderr.writeAll("error: --target aarch64-linux requires build --backend llvm without Rust\n");
        try stderr.flush();
        return 2;
    }
    if ((rust_model_opt != null and !direct_llvm) or
        (direct_llvm and ((rust_path_opt != null) != (rust_model_opt != null))) or
        (direct_llvm and rust_path_opt != null and !std.mem.endsWith(u8, rust_path_opt.?, ".rs")))
    {
        try stderr.writeAll("error: llvm foreign calls require --rust <file.rs> and --rust-model <file.json> together\n");
        try stderr.flush();
        return 2;
    }
    if (direct_llvm and (!validated or keep_zig)) {
        try stderr.writeAll("error: --backend llvm requires validation and does not emit Zig source\n");
        try stderr.flush();
        return 2;
    }
    if (lib_mode and (is_run or direct_llvm or arm_linux or !validated)) {
        try stderr.writeAll("error: --lib requires build with the validated Zig backend\n");
        try stderr.flush();
        return 2;
    }
    const deadline = proof_options.deadline(io);
    const resolved = (try resolveCliTarget(io, arena, input_path, stderr)) orelse return 1;
    const path = resolved.entry_path;

    var loaded = try aethel.module_loader.loadProgram(arena, io, path, null);
    defer loaded.deinit();
    if (loaded.hasErrors()) {
        for (loaded.errors) |lerr| {
            try printLoadedError(stderr, lerr);
        }
        try stderr.flush();
        return 1;
    }

    var tree = try aethel.parse(arena, loaded.combined_source);
    defer tree.deinit();
    if (tree.hasErrors()) {
        for (tree.diagnostics) |diag| {
            try printLocatedCaretDiagnostic(stderr, loaded.slices, path, loaded.combined_source, diag.span, diag.message);
        }
        try stderr.flush();
        return 1;
    }

    const mod_infos = try slicesToModuleInfos(arena, loaded.slices);
    const merged_rust_src = try mergeRustSources(io, arena, resolved.user_rust_bridge, loaded.imported_rust_sources);
    var checked = try aethel.sema.analyzeWithModulesManifestAndRust(
        arena,
        &tree,
        mod_infos,
        loaded.entry_module_id,
        resolved.pkg_name,
        resolved.declared_crates,
        merged_rust_src,
    );
    defer checked.deinit();
    const fixed = fixedEntry(&loaded) != null;
    if (arm_linux and !fixed) {
        try stderr.writeAll("error: --target aarch64-linux requires closed fix64 source\n");
        try stderr.flush();
        return 2;
    }
    if (fixed and (lib_mode or !validated or proof_options.proofs != null or hasNamedLaw(&tree) or isEntityPackage(&loaded))) {
        try stderr.writeAll("error: closed fix64 programs require validation and do not support laws or entity packages\n");
        try stderr.flush();
        return 2;
    }
    const needs_proof_admission = !fixed and (lib_mode or proof_options.proofs != null or hasNamedLaw(&tree) or (direct_llvm and hasStrictFloatFunction(&checked)) or for (checked.diagnostics) |diag| {
        if (diag.kind == .proof_admission_required) break true;
    } else false);
    if (needs_proof_admission and !validated) {
        try stderr.writeAll("error: proof-bearing source requires validation\n");
        try stderr.flush();
        return 2;
    }
    if (!validated and checked.hasErrors()) {
        for (checked.diagnostics) |diag| {
            try printLocatedCaretDiagnostic(stderr, loaded.slices, path, loaded.combined_source, diag.span, diag.message);
        }
        try stderr.flush();
        return 1;
    }

    var has_main = false;
    for (checked.functions) |f| {
        if (std.mem.eql(u8, f.name, "main")) {
            has_main = true;
            break;
        }
    }
    if (!has_main and !validated) {
        try stderr.print("{s}: error: no 'fn main()' entry point found in module\n", .{path});
        try stderr.flush();
        return 1;
    }

    const base_name = std.fs.path.basename(path);
    const raw_stem = if (resolved.pkg_name) |pn|
        pn
    else if (std.mem.endsWith(u8, base_name, ".aethel") and base_name.len > 7)
        base_name[0 .. base_name.len - 7]
    else if (base_name.len > 0)
        base_name
    else
        "aethel_prog";

    const build_root = try aethel.manifest.resolveFromDir(arena, resolved.project_root, ".aethel-build");
    const cache_dir = try std.fmt.allocPrint(arena, "{s}/cache", .{build_root});
    Io.Dir.cwd().createDirPath(io, cache_dir) catch |err| {
        try stderr.print("error: failed to create .aethel-build directory: {s}\n", .{@errorName(err)});
        try stderr.flush();
        return 1;
    };

    const private_dir = if (validated) blk: {
        var random: [16]u8 = undefined;
        try io.randomSecure(&random);
        const token = std.fmt.bytesToHex(random, .lower);
        const directory = try std.fmt.allocPrint(arena, "{s}/validated-{s}", .{ build_root, &token });
        const permissions: Io.Dir.Permissions = if (@hasDecl(Io.Dir.Permissions, "fromMode"))
            .fromMode(0o700)
        else
            .default_dir;
        try Io.Dir.cwd().createDir(io, directory, permissions);
        break :blk directory;
    } else null;
    var preserve_private_dir = false;
    defer if (private_dir) |directory| {
        if (!preserve_private_dir) Io.Dir.cwd().deleteTree(io, directory) catch {};
    };

    var zig_buf: Io.Writer.Allocating = .init(arena);
    if (private_dir) |directory| {
        const entry = for (loaded.slices) |slice| {
            if (slice.module_id == loaded.entry_module_id) break slice.source;
        } else return error.MissingEntrySource;
        const has_rust = rust_path_opt != null or resolved.hasRust(&loaded);
        if (direct_llvm and has_rust and rust_path_opt == null) {
            try stderr.writeAll("error: llvm foreign calls require an explicit Rust source and model\n");
            try stderr.flush();
            return 1;
        }
        if (needs_proof_admission) {
            if (has_rust) {
                try stderr.writeAll("error: Rust calls are unsupported in proof-bearing scalar source\n");
                try stderr.flush();
                return 2;
            }
            if (!try lowerPointPackage(deadline, proof_options.proofs, direct_llvm, lib_mode, no_fold_laws, io, arena, &loaded, candidate_path, directory, &zig_buf.writer, stderr))
                return 1;
        } else if (isEntityPackage(&loaded)) {
            if (has_rust or direct_llvm or checked.hasErrors()) {
                for (checked.diagnostics) |diag| try printLocatedCaretDiagnostic(stderr, loaded.slices, path, loaded.combined_source, diag.span, diag.message);
                try stderr.writeAll("error: entity admission requires a well-typed package and the Zig backend without Rust\n");
                try stderr.flush();
                return 1;
            }
            const admitted = (try entityPlan(deadline, io, arena, &loaded, candidate_path, stderr)) orelse return 1;
            const snapshot_path = try std.fmt.allocPrint(arena, "{s}/input.aethel", .{directory});
            const mir_path = try std.fmt.allocPrint(arena, "{s}/input.mir", .{directory});
            try Io.Dir.cwd().writeFile(io, .{ .sub_path = snapshot_path, .data = try aethel.point_package.encodeSnapshot(arena, loaded.slices, loaded.entry_module_id) });
            try Io.Dir.cwd().writeFile(io, .{ .sub_path = mir_path, .data = admitted });
            try @import("verify/entity_mir.zig").emit(arena, admitted, &zig_buf.writer);
        } else if (!try lowerValidatedSource(deadline, io, arena, path, entry, candidate_path, directory, has_rust, direct_llvm, arm_linux, &checked, &zig_buf.writer, stderr)) {
            return 1;
        }
    } else {
        try aethel.emitZig(&tree, &checked, &zig_buf.writer);
    }
    const zig_src = zig_buf.written();
    if (lib_mode) {
        const lib_out = out_path_opt orelse try std.fmt.allocPrint(arena, "{s}/{s}.zig", .{ build_root, raw_stem });
        if (std.fs.path.dirname(lib_out)) |parent| {
            if (parent.len != 0) {
                Io.Dir.cwd().createDirPath(io, parent) catch |err| {
                    try stderr.print("error: failed to create output directory '{s}': {s}\n", .{ parent, @errorName(err) });
                    try stderr.flush();
                    return 1;
                };
            }
        }
        Io.Dir.cwd().writeFile(io, .{ .sub_path = lib_out, .data = zig_src }) catch |err| {
            try stderr.print("error: failed to write verified Zig module '{s}': {s}\n", .{ lib_out, @errorName(err) });
            try stderr.flush();
            return 1;
        };
        try stdout.print("Built {s} (verified Zig module)\n", .{lib_out});
        try stdout.flush();
        return 0;
    }
    const zig_path = try std.fmt.allocPrint(arena, "{s}/{s}.zig", .{ private_dir orelse build_root, raw_stem });
    const output_directory = if (is_run) private_dir orelse build_root else build_root;
    const out_path = out_path_opt orelse try std.fmt.allocPrint(arena, "{s}/{s}", .{ output_directory, raw_stem });

    if (direct_llvm) {
        return buildLlvmIR(deadline, io, arena, private_dir.?, zig_src, out_path, is_run, arm_linux, rust_path_opt, rust_model_opt, stdout, stderr);
    }

    if (std.fs.path.dirname(out_path)) |parent| {
        if (parent.len > 0) {
            Io.Dir.cwd().createDirPath(io, parent) catch |err| {
                try stderr.print("error: failed to create output directory '{s}': {s}\n", .{ parent, @errorName(err) });
                try stderr.flush();
                return 1;
            };
        }
    }

    Io.Dir.cwd().writeFile(io, .{ .sub_path = zig_path, .data = zig_src }) catch |err| {
        try stderr.print("error: failed to write generated Zig source '{s}': {s}\n", .{ zig_path, @errorName(err) });
        try stderr.flush();
        return 1;
    };
    defer if (!keep_zig) {
        Io.Dir.cwd().deleteFile(io, zig_path) catch {};
    };

    if (validated and keep_zig) {
        preserve_private_dir = true;
        try stdout.print("Generated Zig source: {s}\n", .{zig_path});
        try stdout.flush();
    }

    const backend: BackendKind = if (validated) .zig else backend_opt orelse if (release_flag or opt_level != .debug) .llvm else .zig;
    const candidate_binary = if (private_dir) |directory|
        try std.fmt.allocPrint(arena, "{s}/program", .{directory})
    else out_path;
    const emit_bin_flag = try std.fmt.allocPrint(arena, "-femit-bin={s}", .{candidate_binary});

    var rust_lib_opt: ?[]const u8 = null;
    var link_flags: []const []const u8 = &.{ "-lc", "-lgcc_s" };
    var cargo_pm_opt: ?*const aethel.manifest.ProjectManifest = null;
    var tried_cross_lto = false;

    if (validated and checked.foreign_contracts.len != 0) {
        const functions = try arena.dupe(aethel.sema.CheckedFunction, checked.functions);
        for (functions) |*function| {
            if (function.has_extern_abi) {
                function.rust_sym = try aethel.rust_ffi.validatedSymbol(arena, function.name);
            }
        }
        checked.functions = functions;
    }
    const rust_output_dir = private_dir orelse ".aethel-build";
    if (rust_path_opt) |rp| {
        rust_lib_opt = (try aethel.rust_ffi.compileRustStaticlibIn(io, arena, &tree, &checked, rp, raw_stem, rust_output_dir, stderr)) orelse return 1;
    } else if (resolved.manifest) |*pm| {
        if (pm.rust_deps.len > 0 or resolved.user_rust_bridge != null or loaded.imported_rust_sources.len > 0) {
            cargo_pm_opt = pm;
            const cargo_release = release_flag or opt_level != .debug;
            const want_cross_lto = (backend == .llvm) and (release_flag or opt_level == .fast or opt_level == .small);
            if (want_cross_lto) {
                if (try aethel.rust_ffi.compileCargoProjectStaticlibOpts(
                    io,
                    arena,
                    &tree,
                    &checked,
                    resolved.project_root,
                    pm,
                    resolved.user_rust_bridge,
                    cargo_release,
                    offline,
                    .{ .use_cross_lto = true, .quiet_on_fail = true, .extra_rust_sources = loaded.imported_rust_sources },
                    stderr,
                )) |cargo_out| {
                    rust_lib_opt = cargo_out.staticlib_path;
                    link_flags = cargo_out.link_flags;
                    tried_cross_lto = true;
                }
            }
            if (!tried_cross_lto) {
                const cargo_out = (try aethel.rust_ffi.compileCargoProjectStaticlibOpts(
                    io,
                    arena,
                    &tree,
                    &checked,
                    resolved.project_root,
                    pm,
                    resolved.user_rust_bridge,
                    cargo_release,
                    offline,
                    .{ .use_cross_lto = false, .quiet_on_fail = false, .extra_rust_sources = loaded.imported_rust_sources, .output_directory = private_dir },
                    stderr,
                )) orelse return 1;
                rust_lib_opt = cargo_out.staticlib_path;
                link_flags = cargo_out.link_flags;
            }
        }
    } else if (loaded.imported_rust_sources.len > 0) {
        try Io.Dir.cwd().createDirPath(io, rust_output_dir);
        const imported_rs_path = try std.fmt.allocPrint(arena, "{s}/{s}_imported.rs", .{ rust_output_dir, raw_stem });
        Io.Dir.cwd().writeFile(io, .{ .sub_path = imported_rs_path, .data = merged_rust_src orelse "" }) catch |err| {
            try stderr.print("error: failed to write merged imported Rust source '{s}': {s}\n", .{ imported_rs_path, @errorName(err) });
            try stderr.flush();
            return 1;
        };
        rust_lib_opt = (try aethel.rust_ffi.compileRustStaticlibIn(io, arena, &tree, &checked, imported_rs_path, raw_stem, rust_output_dir, stderr)) orelse return 1;
    }

    const closed_entry = validated and !isEntityPackage(&loaded);
    var build_res = try runZigBuildExe(io, arena, zig_path, emit_bin_flag, cache_dir, opt_level, backend, release_flag, rust_lib_opt, link_flags, true, tried_cross_lto, closed_entry, stderr) orelse return 1;
    if (!build_res.term.success() and tried_cross_lto) {
        if (cargo_pm_opt) |pm| {
            // Fall back cleanly from Cross-Language ThinLTO bitcode to native staticlib `.a` linking
            // (preserving `#[inline(never)]` `noalias` SoA boundaries) when linker bitcode versions differ.
            const cargo_out = (try aethel.rust_ffi.compileCargoProjectStaticlibOpts(
                io,
                arena,
                &tree,
                &checked,
                resolved.project_root,
                pm,
                resolved.user_rust_bridge,
                release_flag or opt_level != .debug,
                offline,
                .{ .use_cross_lto = false, .quiet_on_fail = false, .extra_rust_sources = loaded.imported_rust_sources },
                stderr,
            )) orelse return 1;
            rust_lib_opt = cargo_out.staticlib_path;
            link_flags = cargo_out.link_flags;
            build_res = try runZigBuildExe(io, arena, zig_path, emit_bin_flag, cache_dir, opt_level, backend, release_flag, rust_lib_opt, link_flags, true, false, closed_entry, stderr) orelse return 1;
        }
    }
    if (!validated and !build_res.term.success() and rust_lib_opt != null and backend == .zig) {
        // Retry without `-fno-lld` (still strictly `-fno-llvm`) for large external Cargo archives.
        build_res = try runZigBuildExe(io, arena, zig_path, emit_bin_flag, cache_dir, opt_level, backend, release_flag, rust_lib_opt, link_flags, false, false, false, stderr) orelse return 1;
    }
    if (!build_res.term.success()) {
        try stderr.print("error: Zig compiler failed to build '{s}' ({f})\n{s}\n", .{
            path,
            build_res.term,
            build_res.stderr,
        });
        try stderr.flush();
        return 1;
    }

    if (private_dir) |directory| {
        const checker = try std.fmt.allocPrint(arena, "{s}/.lake/build/bin/aethel-check", .{build_options.lean_dir});
        const snapshot = try std.fmt.allocPrint(arena, "{s}/input.aethel", .{directory});
        const mir = try std.fmt.allocPrint(arena, "{s}/input.mir", .{directory});
        const check_args: []const []const u8 = if (needs_proof_admission)
            &.{ checker, "--check-native", snapshot, mir, candidate_binary, "--zig-point" }
        else
            &.{ checker, "--check-native", snapshot, mir, candidate_binary };
        const checked_image = (try budget.run(io, arena, check_args, deadline, stderr)) orelse return 1;
        if (!checked_image.term.success() or checked_image.stderr.len != 0) {
            try stderr.print("[MACHINE_MISMATCH] linked Zig executable rejected\n{s}", .{checked_image.stderr});
            try stderr.flush();
            return 1;
        }
        if (!is_run) try Io.Dir.cwd().rename(candidate_binary, Io.Dir.cwd(), out_path, io);
    }

    if (!is_run) {
        try stdout.print("Built {s} ({s})\n", .{
            out_path,
            if (backend == .llvm) "LLVM backend" else "Zig built-in compiler, no LLVM",
        });
        try stdout.flush();
        return 0;
    }

    const exec_path = if (validated) candidate_binary else if (!std.mem.startsWith(u8, out_path, "/") and std.mem.indexOfScalar(u8, out_path, '/') == null)
        try std.fmt.allocPrint(arena, "./{s}", .{out_path})
    else
        out_path;

    var child = std.process.spawn(io, .{
        .argv = &.{exec_path},
        .stdin = .inherit,
        .stdout = .inherit,
        .stderr = .inherit,
    }) catch |err| {
        try stderr.print("error: failed to execute '{s}': {s}\n", .{ exec_path, @errorName(err) });
        try stderr.flush();
        return 1;
    };
    const term = child.wait(io) catch |err| {
        try stderr.print("error: failed waiting for '{s}': {s}\n", .{ exec_path, @errorName(err) });
        try stderr.flush();
        return 1;
    };
    return switch (term) {
        .exited => |code| code,
        else => 1,
    };
}

fn buildLlvmIR(
    deadline: Io.Timeout,
    io: Io,
    arena: std.mem.Allocator,
    directory: []const u8,
    ir: []const u8,
    output: []const u8,
    is_run: bool,
    arm_linux: bool,
    rust_path: ?[]const u8,
    rust_model: ?[]const u8,
    stdout: *Io.Writer,
    stderr: *Io.Writer,
) !u8 {
    const target = @import("builtin").target;
    if (is_run and (target.cpu.arch != .x86_64 or target.os.tag != .linux)) {
        try stderr.writeAll("error: running llvm binaries requires x86-64 Linux\n");
        try stderr.flush();
        return 2;
    }
    const dir = Io.Dir.cwd();
    const ir_path = try std.fmt.allocPrint(arena, "{s}/main.ll", .{directory});
    const object = try std.fmt.allocPrint(arena, "{s}/main.o", .{directory});
    const binary = try std.fmt.allocPrint(arena, "{s}/program", .{directory});
    const source = try std.fmt.allocPrint(arena, "{s}/input.aethel", .{directory});
    const mir = try std.fmt.allocPrint(arena, "{s}/input.mir", .{directory});
    const checker = try std.fmt.allocPrint(arena, "{s}/.lake/build/bin/aethel-check", .{build_options.lean_dir});
    const tools = [_]struct { name: []const u8, version: []const u8 }{
        .{ .name = "clang", .version = "clang version 17.0.0" },
        .{ .name = "ld.lld", .version = "LLD 17.0.0" },
    };
    for (tools) |tool| {
        const version = std.process.run(arena, io, .{ .argv = &.{ tool.name, "--version" } }) catch |err| {
            try stderr.print("error: llvm requires {s} 17.0.0 on PATH: {s}\n", .{ tool.name, @errorName(err) });
            try stderr.flush();
            return 1;
        };
        var lines = std.mem.tokenizeAny(u8, version.stdout, "\r\n");
        const line = lines.next() orelse "";
        const matches = std.mem.startsWith(u8, line, tool.version) and
            (line.len == tool.version.len or line[tool.version.len] == ' ');
        if (!version.term.success() or !matches) {
            try stderr.print("error: llvm requires {s} 17.0.0\n", .{tool.name});
            try stderr.flush();
            return 1;
        }
    }
    try dir.writeFile(io, .{ .sub_path = ir_path, .data = ir });
    var commands: std.ArrayList([]const []const u8) = .empty;
    const triple = if (arm_linux) "aarch64-unknown-linux-gnu" else "x86_64-unknown-linux-gnu";
    try commands.append(arena, &.{ "clang", "-target", triple, "-O2", "-x", "ir", "-c", ir_path, "-o", object });
    if (arm_linux) {
        try commands.append(arena, &.{ "ld.lld", "-static", "-z", "max-page-size=4096", "-z", "noexecstack", "-e", "_start", "-o", binary, object });
        try commands.append(arena, &.{ checker, "--check-native-arm", source, mir, binary });
    } else if (rust_path) |path| {
        const rust_source = try std.fmt.allocPrint(arena, "{s}/foreign.rs", .{directory});
        const rust_object = try std.fmt.allocPrint(arena, "{s}/foreign.o", .{directory});
        const model_snapshot = try std.fmt.allocPrint(arena, "{s}/foreign.json", .{directory});
        const source_bytes = readSourceFile(io, arena, path, stderr) orelse return 1;
        const model_bytes = readSourceFile(io, arena, rust_model.?, stderr) orelse return 1;
        try dir.writeFile(io, .{ .sub_path = rust_source, .data = source_bytes });
        try dir.writeFile(io, .{ .sub_path = model_snapshot, .data = model_bytes });
        try commands.append(arena, &.{ "rustc", "--target", "x86_64-unknown-linux-gnu", "--crate-type=lib", "--emit=obj", "-C", "opt-level=3", "-C", "panic=abort", "-C", "relocation-model=static", "-o", rust_object, rust_source });
        try commands.append(arena, &.{ "ld.lld", "-static", "-e", "_start", "-o", binary, object, rust_object });
        try commands.append(arena, &.{ checker, "--check-native", source, mir, binary, "--model", model_snapshot });
    } else {
        try commands.append(arena, &.{ "ld.lld", "-static", "-e", "_start", "-o", binary, object });
        try commands.append(arena, &.{ checker, "--check-native", source, mir, binary });
    }
    for (commands.items) |argv| {
        const checking = std.mem.eql(u8, argv[0], checker);
        const result = if (checking)
            (try budget.run(io, arena, argv, deadline, stderr)) orelse return 1
        else std.process.run(arena, io, .{ .argv = argv }) catch |err| {
            try stderr.print("error: could not invoke {s}: {s}\n", .{ argv[0], @errorName(err) });
            try stderr.flush();
            return 1;
        };
        if (!result.term.success() or (checking and result.stderr.len != 0)) {
            try stderr.print("error: {s} failed\n{s}{s}", .{ argv[0], result.stderr, result.stdout });
            try stderr.flush();
            return 1;
        }
    }

    if (!is_run) {
        if (std.fs.path.dirname(output)) |parent| if (parent.len != 0) try dir.createDirPath(io, parent);
        try dir.rename(binary, dir, output, io);
        try stdout.print("Built {s} (validated direct LLVM IR)\n", .{output});
        try stdout.flush();
        return 0;
    }
    var child = try std.process.spawn(io, .{
        .argv = &.{binary},
        .stdin = .inherit,
        .stdout = .inherit,
        .stderr = .inherit,
    });
    return switch (try child.wait(io)) {
        .exited => |code| code,
        else => 1,
    };
}

fn isEntityPackage(loaded: *const aethel.module_loader.LoadedProgram) bool {
    for (loaded.slices) |slice| {
        if (std.mem.eql(u8, slice.module_key, "std/pool")) return true;
    }
    return false;
}

fn entityPlan(deadline: Io.Timeout, io: Io, arena: std.mem.Allocator, loaded: *const aethel.module_loader.LoadedProgram, candidate_path: ?[]const u8, stderr: *Io.Writer) !?[]const u8 {
    var random: [16]u8 = undefined;
    try io.randomSecure(&random);
    const dir = try std.fmt.allocPrint(arena, ".aethel-build/entity-{s}", .{&std.fmt.bytesToHex(random, .lower)});
    const cwd = Io.Dir.cwd();
    try cwd.createDirPath(io, ".aethel-build");
    try cwd.createDir(io, dir, if (@hasDecl(Io.Dir.Permissions, "fromMode")) .fromMode(0o700) else .default_dir);
    defer cwd.deleteTree(io, dir) catch {};
    const snapshot = try std.fmt.allocPrint(arena, "{s}/source.json", .{dir});
    const mir = try std.fmt.allocPrint(arena, "{s}/candidate.json", .{dir});
    try cwd.writeFile(io, .{ .sub_path = snapshot, .data = try aethel.point_package.encodeSnapshot(arena, loaded.slices, loaded.entry_module_id) });
    const checker = try std.fmt.allocPrint(arena, "{s}/.lake/build/bin/aethel-check", .{build_options.lean_dir});
    const bytes = if (candidate_path) |path| readSourceFile(io, arena, path, stderr) orelse return null else (try invokePointChecker(deadline, io, arena, &.{ checker, "--emit-entity-mir", snapshot }, stderr)) orelse return null;
    try cwd.writeFile(io, .{ .sub_path = mir, .data = bytes });
    return invokePointChecker(deadline, io, arena, &.{ checker, "--admit-entity-mir", snapshot, mir }, stderr);
}

// Only select the closed fixed-point frontend for a real type annotation.
// Lean independently parses and evaluates the entire entry snapshot.
fn hasFixedAnnotation(source: [:0]const u8) bool {
    var lexer = aethel.Lexer.init(source);
    var after_colon = false;
    while (true) {
        const token = lexer.next();
        if (token.tag == .eof) return false;
        if (after_colon and token.tag == .ident and std.mem.eql(u8, token.loc.slice(source), "fix64")) return true;
        after_colon = token.tag == .colon;
    }
}

test "AArch64 lowering accepts a constant fix64 result and rejects ordinary record MIR" {
    const allocator = std.testing.allocator;
    var ir: Io.Writer.Allocating = .init(allocator);
    defer ir.deinit();
    try aethel.validated_llvm.emitFixedArm(allocator,
        \\{"version":16,"contract":"aethel-fix64-v1","fields":[["answer",255]],"result":0,"body":"done"}
    , &ir.writer);
    try std.testing.expect(std.mem.indexOf(u8, ir.written(), "movz w0, #255") != null);
    try std.testing.expectError(error.UnsupportedMIR, aethel.validated_llvm.emitFixedArm(allocator,
        \\{"version":16,"fields":[["answer",0]],"result":0,"body":"done"}
    , &ir.writer));
}

test "fixed-point frontend requires a fix64 type token" {
    try std.testing.expect(hasFixedAnnotation("let a: // skip\n fix64 = 3.5"));
    try std.testing.expect(!hasFixedAnnotation("// let a: fix64\nlet fix64: fix64_other = \": fix64\""));
}

fn fixedEntry(loaded: *const aethel.module_loader.LoadedProgram) ?[:0]const u8 {
    for (loaded.slices) |slice| {
        if (slice.module_id == loaded.entry_module_id and hasFixedAnnotation(slice.source)) return slice.source;
    }
    return null;
}

fn handleFixedEntry(
    deadline: Io.Timeout,
    io: Io,
    arena: std.mem.Allocator,
    source: [:0]const u8,
    has_rust: bool,
    output: enum { check, mir, zig },
    stdout: *Io.Writer,
    stderr: *Io.Writer,
) !u8 {
    if (has_rust) {
        try stderr.writeAll("error: closed fix64 programs cannot use Rust calls\n");
        try stderr.flush();
        return 1;
    }
    var random: [16]u8 = undefined;
    try io.randomSecure(&random);
    const dir = try std.fmt.allocPrint(arena, ".aethel-build/fixed-{s}", .{&std.fmt.bytesToHex(random, .lower)});
    const cwd = Io.Dir.cwd();
    try cwd.createDirPath(io, ".aethel-build");
    try cwd.createDir(io, dir, if (@hasDecl(Io.Dir.Permissions, "fromMode")) .fromMode(0o700) else .default_dir);
    defer cwd.deleteTree(io, dir) catch {};
    const snapshot = try std.fmt.allocPrint(arena, "{s}/input.aethel", .{dir});
    const mir = try std.fmt.allocPrint(arena, "{s}/input.mir", .{dir});
    const checker = try std.fmt.allocPrint(arena, "{s}/.lake/build/bin/aethel-check", .{build_options.lean_dir});
    try cwd.writeFile(io, .{ .sub_path = snapshot, .data = source });
    const artifact = (try invokePointChecker(deadline, io, arena, &.{ checker, "--emit-fixed-mir", snapshot }, stderr)) orelse return 1;
    try cwd.writeFile(io, .{ .sub_path = mir, .data = artifact });
    _ = (try invokePointChecker(deadline, io, arena, &.{ checker, "--admit-source-mir", snapshot, mir }, stderr)) orelse return 1;
    switch (output) {
        .check => try stdout.writeAll("Lean admitted closed fix64 source and exit byte\n"),
        .mir => try stdout.writeAll(artifact),
        .zig => try aethel.validated_source.emit(.record, arena, artifact, stdout),
    }
    try stdout.flush();
    return 0;
}

fn lowerValidatedSource(
    deadline: Io.Timeout,
    io: Io,
    arena: std.mem.Allocator,
    path: []const u8,
    source: [:0]const u8,
    candidate_path: ?[]const u8,
    directory: []const u8,
    has_rust: bool,
    direct_llvm: bool,
    arm_linux: bool,
    checked: *const aethel.CheckedModule,
    writer: *Io.Writer,
    stderr: *Io.Writer,
) !bool {
    const backend = aethel.validated_source;
    // The source snapshot is the original entry slice from the production
    // loader. The same candidate bytes go to Lean and native lowering.
    const snapshot = try std.fmt.allocPrint(arena, "{s}/input.aethel", .{directory});
    const mir = try std.fmt.allocPrint(arena, "{s}/input.mir", .{directory});
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = snapshot, .data = source });

    const checker = try std.fmt.allocPrint(arena, "{s}/.lake/build/bin/aethel-check", .{build_options.lean_dir});
    const fixed = hasFixedAnnotation(source);
    if (fixed and has_rust) {
        try stderr.writeAll("error: closed fix64 programs cannot use Rust calls\n");
        try stderr.flush();
        return false;
    }
    const artifact = if (candidate_path) |candidate|
        readSourceFile(io, arena, candidate, stderr) orelse return false
    else if (fixed)
        (try invokePointChecker(deadline, io, arena, &.{ checker, "--emit-fixed-mir", snapshot }, stderr)) orelse return false
    else blk: {
        var tree = try aethel.parse(arena, source);
        defer tree.deinit();
        break :blk aethel.encodeSourceMIR(arena, &tree, checked) catch |err| switch (err) {
            error.UnsupportedRecord => fallback: {
                // Standalone packed source has its own typed MIR frontend.
                const emitted = std.process.run(arena, io, .{ .argv = &.{ checker, "--emit-packed-mir", snapshot } }) catch |failure| {
                    try stderr.print("error: failed to invoke Lean packed MIR emitter '{s}': {s}\n", .{ checker, @errorName(failure) });
                    try stderr.flush();
                    return false;
                };
                if (!emitted.term.success() or emitted.stderr.len != 0) {
                    try stderr.print("error: no admitted source MIR for '{s}'\n{s}", .{ path, emitted.stderr });
                    try stderr.flush();
                    return false;
                }
                break :fallback emitted.stdout;
            },
            else => return err,
        };
    };
    const format = backend.classify(arena, artifact) catch |err| switch (err) {
        error.UnsupportedMIR => {
            try stderr.writeAll("error: unsupported source MIR format\n");
            try stderr.flush();
            return false;
        },
        else => return err,
    };
    if (fixed and format != .record) {
        try stderr.writeAll("error: closed fix64 programs require byte-record MIR\n");
        try stderr.flush();
        return false;
    }
    if (!fixed and format != .@"packed" and checked.hasErrors()) {
        for (checked.diagnostics) |diagnostic| {
            try stderr.print("{s}: error: {s}\n", .{ path, diagnostic.message });
        }
        try stderr.flush();
        return false;
    }
    if ((format == .rust) != has_rust) {
        try stderr.writeAll("error: pass --rust for a validated Rust-call source and only for that source format\n");
        try stderr.flush();
        return false;
    }

    try Io.Dir.cwd().writeFile(io, .{ .sub_path = mir, .data = artifact });
    const mode = switch (format) {
        .mixed => "--lower-mixed-source-mir",
        .@"packed" => "--lower-packed-source-mir",
        else => "--admit-source-mir",
    };
    const result = std.process.run(arena, io, .{ .argv = &.{ checker, mode, snapshot, mir } }) catch |err| {
        try stderr.print("error: failed to invoke Lean source MIR validator '{s}': {s}\n", .{ checker, @errorName(err) });
        try stderr.flush();
        return false;
    };
    if (!result.term.success() or result.stderr.len != 0) {
        try stderr.print("error: Lean rejected the source MIR for '{s}'\n{s}", .{ path, result.stderr });
        try stderr.flush();
        return false;
    }

    // Mixed validation returns a physical plan derived from the admitted
    // envelope at the handoff. Other formats lower the input artifact itself.
    const admitted = if (format == .mixed or format == .@"packed") result.stdout else artifact;
    if (direct_llvm and format != .record and format != .rust and format != .@"packed" and format != .mixed) {
        try stderr.writeAll("error: unsupported source MIR format for the llvm backend\n");
        try stderr.flush();
        return false;
    }
    if (!direct_llvm and format != .mixed and format != .@"packed" and format != .record) {
        try stderr.print("[MACHINE_UNSUPPORTED] no Zig machine checker for {s} MIR\n", .{@tagName(format)});
        try stderr.flush();
        return false;
    }
    const lowering = if (arm_linux)
        aethel.validated_llvm.emitFixedArm(arena, admitted, writer)
    else if (format == .mixed)
        aethel.validated_llvm.emitMixed(!direct_llvm, arena, artifact, admitted, writer)
    else if (format == .@"packed")
        aethel.validated_llvm.emitPacked(!direct_llvm, arena, artifact, admitted, writer)
    else if (direct_llvm)
        aethel.validated_llvm.emit(arena, admitted, writer)
    else
        aethel.validated_llvm.emitZigRecord(arena, admitted, writer);
    lowering catch |err| switch (err) {
        error.UnsupportedMIR => {
            try stderr.writeAll("[MACHINE_UNSUPPORTED] unsupported native operation in admitted source MIR\n");
            try stderr.flush();
            return false;
        },
        else => return err,
    };
    return true;
}

fn readSourceFile(
    io: Io,
    arena: std.mem.Allocator,
    path: []const u8,
    stderr: *Io.Writer,
) ?[:0]const u8 {
    return Io.Dir.cwd().readFileAllocOptions(
        io,
        path,
        arena,
        .limited(16 * 1024 * 1024),
        .of(u8),
        0,
    ) catch |err| {
        stderr.print("error: failed to read '{s}': {s}\n", .{ path, @errorName(err) }) catch {};
        stderr.flush() catch {};
        return null;
    };
}

fn isPointRecord(arena: std.mem.Allocator, loaded: *const aethel.module_loader.LoadedProgram) !bool {
    for (loaded.slices) |slice| {
        if (slice.module_id == loaded.entry_module_id)
            return aethel.point_record_mir.isRecordSource(slice.source, arena);
    }
    return false;
}

fn emitPointMIR(arena: std.mem.Allocator, loaded: *const aethel.module_loader.LoadedProgram, report_error: bool, stderr: *Io.Writer) !?[]const u8 {
    if (try isPointRecord(arena, loaded)) {
        return aethel.point_record_mir.encode(arena, loaded) catch |err| switch (err) {
            error.OutOfMemory => return err,
            else => {
                if (report_error) {
                    try stderr.writeAll("error: unsupported record proof MIR source\n");
                    try stderr.flush();
                }
                return null;
            },
        };
    }
    return aethel.point_mir.encode(arena, loaded) catch |err| switch (err) {
        error.OutOfMemory => return err,
        error.CollectionProofSource => return error.CollectionProofSource,
        else => {
            if (report_error) {
                try stderr.writeAll("error: source is outside the Zig proof MIR emitter's scalar fragment\n");
                try stderr.flush();
            }
            return null;
        },
    };
}

fn hasNamedLaw(tree: anytype) bool {
    for (tree.module.decls) |decl| {
        if (decl.kind == .law_decl and decl.kind.law_decl.params.len != 0) return true;
    }
    return false;
}

fn hasStrictFloatFunction(checked: *const aethel.CheckedModule) bool {
    for (checked.functions) |function| {
        if (function.ret_type.* == .f32 or function.ret_type.* == .f64) return true;
        for (function.param_types) |param_ty| {
            if (param_ty.* == .f32 or param_ty.* == .f64) return true;
        }
    }
    return false;
}

fn companion(deadline: Io.Timeout, io: Io, arena: std.mem.Allocator, checker: []const u8, snapshot: []const u8, proofs: []const u8, mode: []const u8, mir: ?[]const u8, stderr: *Io.Writer) !?[]const u8 {
    const driver = (try invokePointChecker(deadline, io, arena, &.{ checker, "--proof-driver", snapshot }, stderr)) orelse return null;
    const evidence = readSourceFile(io, arena, proofs, stderr) orelse return null;
    const script = try std.mem.concat(arena, u8, &.{ snapshot, ".lean" });
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = script, .data = try std.mem.concat(arena, u8, &.{ evidence, "\n", driver }) });
    const env = try std.fmt.allocPrint(arena, "LEAN_PATH={s}/.lake/build/lib/lean", .{build_options.lean_dir});
    const argv = [_][]const u8{ "env", env, "ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0", "lean", "-M2048", "--run", script, mode, snapshot, mir orelse "" };
    return invokePointChecker(deadline, io, arena, argv[0..if (mir == null) @as(usize, 9) else 10], stderr);
}

fn lowerPointPackage(
    deadline: Io.Timeout,
    proofs: ?[]const u8,
    direct_llvm: bool,
    lib_mode: bool,
    no_fold_laws: bool,
    io: Io,
    arena: std.mem.Allocator,
    loaded: *const aethel.module_loader.LoadedProgram,
    candidate_path: ?[]const u8,
    directory: []const u8,
    writer: *Io.Writer,
    stderr: *Io.Writer,
) !bool {
    const source = try aethel.point_package.encodeSnapshot(arena, loaded.slices, loaded.entry_module_id);
    const snapshot_path = try std.fmt.allocPrint(arena, "{s}/input.aethel", .{directory});
    const mir_path = try std.fmt.allocPrint(arena, "{s}/input.mir", .{directory});
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = snapshot_path, .data = source });
    const checker = try std.fmt.allocPrint(arena, "{s}/.lake/build/bin/aethel-check", .{build_options.lean_dir});
    if (proofs) |file| {
        if (direct_llvm) {
            try stderr.writeAll("error: --proofs is not yet supported with --backend llvm\n");
            try stderr.flush();
            return false;
        }
        const artifact = if (candidate_path) |path|
            readSourceFile(io, arena, path, stderr) orelse return false
        else
            (try companion(deadline, io, arena, checker, snapshot_path, file, "emit", null, stderr)) orelse return false;
        try Io.Dir.cwd().writeFile(io, .{ .sub_path = mir_path, .data = artifact });
        const mode: []const u8 = if (lib_mode)
            (if (no_fold_laws) "lib-raw" else "lib")
        else if (no_fold_laws) "lower-raw" else "lower";
        const code = (try companion(deadline, io, arena, checker, snapshot_path, file, mode, mir_path, stderr)) orelse return false;
        try writer.writeAll(code);
        return true;
    }
    const candidate = if (candidate_path) |path|
        readSourceFile(io, arena, path, stderr) orelse return false
    else blk: {
        const emitted = emitPointMIR(arena, loaded, false, stderr) catch |err| switch (err) {
            error.OutOfMemory => return err,
            error.CollectionProofSource => {
                const canonical = (try invokePointChecker(deadline, io, arena, &.{ checker, "--emit-proof-mir", snapshot_path }, stderr)) orelse return false;
                break :blk canonical;
            },
            else => return false,
        };
        if (emitted) |candidate_mir| break :blk candidate_mir;
        const canonical = (try invokePointChecker(deadline, io, arena, &.{ checker, "--emit-proof-mir", snapshot_path }, stderr)) orelse return false;
        break :blk canonical;
    };
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = mir_path, .data = candidate });
    if (try isPointRecord(arena, loaded)) {
        if (lib_mode) {
            try stderr.writeAll("error: record proof packages require an executable entry point\n");
            try stderr.flush();
            return false;
        }
        if (direct_llvm) {
            try stderr.writeAll("error: record proof packages require the Zig backend\n");
            try stderr.flush();
            return false;
        }
        const admitted = (try invokePointChecker(deadline, io, arena, &.{ checker, "--lower-record-proof-mir", snapshot_path, mir_path }, stderr)) orelse return false;
        try writer.writeAll(admitted);
        return true;
    }
    var lower_argv: std.ArrayList([]const u8) = .empty;
    try lower_argv.append(arena, checker);
    try lower_argv.append(arena, if (lib_mode) "--lower-proof-mir-lib" else if (direct_llvm) "--lower-proof-mir-llvm" else "--lower-proof-mir");
    try lower_argv.append(arena, snapshot_path);
    try lower_argv.append(arena, mir_path);
    if (no_fold_laws) try lower_argv.append(arena, "--no-fold-laws");
    const zig = (try invokePointChecker(deadline, io, arena, lower_argv.items, stderr)) orelse return false;
    if (direct_llvm) {
        aethel.validated_llvm.emitPointScalar(arena, zig, writer) catch |err| switch (err) {
            error.UnsupportedMIR => {
                try stderr.writeAll("[MACHINE_UNSUPPORTED] unsupported native operation in admitted proof MIR\n");
                try stderr.flush();
                return false;
            },
            else => return err,
        };
        return true;
    }
    try writer.writeAll(zig);
    return true;
}

fn invokePointChecker(
    deadline: Io.Timeout,
    io: Io,
    arena: std.mem.Allocator,
    argv: []const []const u8,
    stderr: *Io.Writer,
) !?[]const u8 {
    const result = (try budget.run(io, arena, argv, deadline, stderr)) orelse return null;
    if (!result.term.success() or result.stderr.len != 0) {
        try stderr.print("error: Lean proof checker failed\n{s}{s}", .{ result.stderr, result.stdout });
        try stderr.flush();
        return null;
    }
    return result.stdout;
}

fn verifyPointPackage(
    deadline: Io.Timeout,
    proofs: ?[]const u8,
    goals: bool,
    all_goals: bool,
    io: Io,
    arena: std.mem.Allocator,
    loaded: *const aethel.module_loader.LoadedProgram,
    run_lean: bool,
    stdout: *Io.Writer,
    stderr: *Io.Writer,
) !u8 {
    if (!run_lean) {
        try stderr.writeAll("error: proof statements require Lean verification\n");
        try stderr.flush();
        return 2;
    }
    const snapshot = try aethel.point_package.encodeSnapshot(arena, loaded.slices, loaded.entry_module_id);
    var random: [16]u8 = undefined;
    try io.randomSecure(&random);
    const token = std.fmt.bytesToHex(random, .lower);
    try Io.Dir.cwd().createDirPath(io, ".aethel-build");
    const dir = try std.fmt.allocPrint(arena, ".aethel-build/proof-{s}", .{&token});
    try Io.Dir.cwd().createDir(io, dir, .fromMode(0o700));
    defer Io.Dir.cwd().deleteTree(io, dir) catch {};
    const path = try std.fmt.allocPrint(arena, "{s}/source.json", .{dir});
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = path, .data = snapshot });
    const checker = try std.fmt.allocPrint(arena, "{s}/.lake/build/bin/aethel-check", .{build_options.lean_dir});
    if (proofs) |file| {
        const output = (try companion(deadline, io, arena, checker, path, file, "verify", null, stderr)) orelse return 1;
        try stdout.writeAll(output);
        try stdout.flush();
        return 0;
    }
    const mode: []const u8 = if (goals) "--emit-law-goals" else if (try isPointRecord(arena, loaded)) "--verify-record-proof-source" else "--verify-proof-source";
    const result = (try budget.run(io, arena, if (all_goals) &.{ checker, mode, path, "--all" } else &.{ checker, mode, path }, deadline, stderr)) orelse return 1;
    if (!result.term.success() or result.stderr.len != 0) {
        try stderr.print("error: Lean proof source verification failed\n{s}", .{result.stderr});
        try stderr.flush();
        return 1;
    }
    try stdout.writeAll(result.stdout);
    try stdout.flush();
    return 0;
}

fn hasTypedImports(loaded: *const aethel.module_loader.LoadedProgram) bool {
    for (loaded.slices) |slice| {
        if (slice.module_id != loaded.entry_module_id) return true;
    }
    return false;
}

fn typedEntrySource(loaded: *const aethel.module_loader.LoadedProgram) ?[:0]const u8 {
    for (loaded.slices) |slice| {
        if (slice.module_id == loaded.entry_module_id) return slice.source;
    }
    return null;
}

fn verifyTypedSource(
    deadline: Io.Timeout,
    io: Io,
    arena: std.mem.Allocator,
    path: []const u8,
    proofs: ?[]const u8,
    stdout: *Io.Writer,
    stderr: *Io.Writer,
) !u8 {
    var loaded = try aethel.module_loader.loadProgram(arena, io, path, null);
    defer loaded.deinit();
    if (loaded.hasErrors()) {
        for (loaded.errors) |lerr| try printLoadedError(stderr, lerr);
        try stderr.flush();
        return 1;
    }
    if (hasTypedImports(&loaded)) {
        try stderr.writeAll("error: typed verification does not support imported modules yet\n");
        try stderr.flush();
        return 2;
    }

    var tree = try aethel.parse(arena, loaded.combined_source);
    defer tree.deinit();
    if (tree.hasErrors()) {
        for (tree.diagnostics) |diag| {
            try printLocatedCaretDiagnostic(stderr, loaded.slices, path, loaded.combined_source, diag.span, diag.message);
        }
        try stderr.flush();
        return 1;
    }
    const mod_infos = try slicesToModuleInfos(arena, loaded.slices);
    const merged_rust_src = try mergeRustSources(io, arena, null, loaded.imported_rust_sources);
    var checked = try aethel.sema.analyzeWithModulesManifestAndRust(
        arena,
        &tree,
        mod_infos,
        loaded.entry_module_id,
        null,
        &.{},
        merged_rust_src,
    );
    defer checked.deinit();
    var has_source_error = false;
    for (checked.diagnostics) |diag| {
        if (diag.kind != .proof_admission_required and diag.kind != .law_violation and diag.kind != .termination_error) {
            has_source_error = true;
            break;
        }
    }
    if (has_source_error) {
        for (checked.diagnostics) |diag| {
            try printLocatedCaretDiagnostic(stderr, loaded.slices, path, loaded.combined_source, diag.span, diag.message);
        }
        try stderr.flush();
        return 1;
    }

    const checker = try std.fmt.allocPrint(arena, "{s}/.lake/build/bin/aethel-check", .{build_options.lean_dir});
    if (proofs) |proof_path| {
        var random: [16]u8 = undefined;
        try io.randomSecure(&random);
        const token = std.fmt.bytesToHex(random, .lower);
        try Io.Dir.cwd().createDirPath(io, ".aethel-build");
        const dir = try std.fmt.allocPrint(arena, ".aethel-build/typed-proof-{s}", .{&token});
        try Io.Dir.cwd().createDir(io, dir, .fromMode(0o700));
        defer Io.Dir.cwd().deleteTree(io, dir) catch {};
        const entry_source = typedEntrySource(&loaded) orelse return error.MissingEntrySource;
        const source_path = try std.fmt.allocPrint(arena, "{s}/source.aethel", .{dir});
        try Io.Dir.cwd().writeFile(io, .{ .sub_path = source_path, .data = entry_source });
        const driver = (try invokePointChecker(deadline, io, arena, &.{ checker, "--typed-proof-driver", source_path, proof_path }, stderr)) orelse return 1;
        const driver_path = try std.fmt.allocPrint(arena, "{s}/driver.lean", .{dir});
        try Io.Dir.cwd().writeFile(io, .{ .sub_path = driver_path, .data = driver });
        const lean_path = try std.fmt.allocPrint(arena, "{s}/.lake/build/lib/lean", .{build_options.lean_dir});
        const env_lean_path = try std.fmt.allocPrint(arena, "LEAN_PATH={s}", .{lean_path});
        const env_toolchain = "ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0";
        const run = (try budget.run(io, arena, &.{ "env", env_lean_path, env_toolchain, "lean", "-M2048", "--run", driver_path }, deadline, stderr)) orelse return 1;
        if (!run.term.success() or run.stderr.len != 0) {
            try stderr.print("error: typed companion proof verification failed\n{s}{s}", .{ run.stderr, run.stdout });
            try stderr.flush();
            return 1;
        }
        try stdout.writeAll(run.stdout);
        try stdout.flush();
        return 0;
    }

    const snapshot = try aethel.point_package.encodeSnapshot(arena, loaded.slices, loaded.entry_module_id);
    try Io.Dir.cwd().createDirPath(io, ".aethel-build");
    var random: [16]u8 = undefined;
    try io.randomSecure(&random);
    const token = std.fmt.bytesToHex(random, .lower);
    const snapshot_path = try std.fmt.allocPrint(arena, ".aethel-build/typed-verify-{s}.json", .{&token});
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = snapshot_path, .data = snapshot });
    defer Io.Dir.cwd().deleteFile(io, snapshot_path) catch {};
    const result = (try budget.run(io, arena, &.{ checker, "--verify-typed-proof-source", snapshot_path }, deadline, stderr)) orelse return 1;
    if (!result.term.success() or result.stderr.len != 0) {
        try stderr.print("error: typed proof source verification failed\n{s}{s}", .{ result.stderr, result.stdout });
        try stderr.flush();
        return 1;
    }
    try stdout.writeAll(result.stdout);
    try stdout.flush();
    return 0;
}

fn hasCollectionSourceLaws(arena: std.mem.Allocator, source: [:0]const u8, laws: [:0]const u8) !bool {
    var program = try aethel.parse(arena, source);
    defer program.deinit();
    if (program.hasErrors()) return false;
    const collection = for (program.module.decls) |decl| {
        if (decl.kind != .fn_decl) continue;
        const function = decl.kind.fn_decl;
        if (!std.mem.eql(u8, function.name.slice(source), "main")) continue;
        if (function.body.stmts.len == 0 or function.body.stmts[0] != .let_stmt) break false;
        const binding = function.body.stmts[0].let_stmt;
        const ty = binding.ty orelse break false;
        if (ty.* != .named or ty.named.path.len != 1) break false;
        break std.mem.eql(u8, ty.named.path[0].slice(source), "Collection");
    } else false;
    if (!collection) return false;

    var declarations = try aethel.parse(arena, laws);
    defer declarations.deinit();
    if (declarations.hasErrors()) return false;
    for (declarations.module.decls) |decl| {
        if (decl.kind != .law_decl or decl.kind.law_decl.params.len != 0) continue;
        for (decl.kind.law_decl.clauses) |clause| {
            const predicate = switch (clause) {
                .always => |value| value.expr,
                else => continue,
            };
            if (predicate.* != .call or predicate.call.callee.* != .ident) continue;
            const name = predicate.call.callee.ident.slice(laws);
            if (std.mem.eql(u8, name, "sorted") or std.mem.eql(u8, name, "perm")) return true;
        }
    }
    return false;
}

fn verifyCollectionSourceLaws(
    deadline: Io.Timeout,
    io: Io,
    arena: std.mem.Allocator,
    source: []const u8,
    laws: []const u8,
    run_lean: bool,
    stdout: *Io.Writer,
    stderr: *Io.Writer,
) !u8 {
    if (!run_lean) {
        try stderr.writeAll("error: collection source laws require Lean verification\n");
        try stderr.flush();
        return 2;
    }
    var random: [16]u8 = undefined;
    try io.randomSecure(&random);
    const token = std.fmt.bytesToHex(random, .lower);
    try Io.Dir.cwd().createDirPath(io, ".aethel-build");
    const dir = try std.fmt.allocPrint(arena, ".aethel-build/collection-laws-{s}", .{&token});
    try Io.Dir.cwd().createDir(io, dir, .fromMode(0o700));
    defer Io.Dir.cwd().deleteTree(io, dir) catch {};
    const source_path = try std.fmt.allocPrint(arena, "{s}/source.aethel", .{dir});
    const laws_path = try std.fmt.allocPrint(arena, "{s}/LAWS.aethel", .{dir});
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = source_path, .data = source });
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = laws_path, .data = laws });
    const checker = try std.fmt.allocPrint(arena, "{s}/.lake/build/bin/aethel-check", .{build_options.lean_dir});
    const output = (try invokePointChecker(deadline, io, arena, &.{ checker, "--source-law", source_path, laws_path }, stderr)) orelse return 1;
    try stdout.writeAll(output);
    try stdout.flush();
    return 0;
}

fn verifyTraitComparison(
    io: Io,
    arena: std.mem.Allocator,
    path: []const u8,
    stdout: *Io.Writer,
    stderr: *Io.Writer,
) !u8 {
    const deadline = (budget.Options{}).deadline(io);
    const source = readSourceFile(io, arena, path, stderr) orelse return 1;
    var tree = try aethel.parse(arena, source);
    defer tree.deinit();
    if (tree.hasErrors()) {
        for (tree.diagnostics) |diag| {
            try printCaretDiagnostic(stderr, path, source, diag.span, diag.message);
        }
        try stderr.flush();
        return 1;
    }
    const candidate = aethel.trait_comparison.encode(arena, &tree) catch |err| switch (err) {
        error.UnsupportedTraitComparison => {
            try stderr.writeAll("error: unsupported trait comparison source\n");
            try stderr.flush();
            return 1;
        },
        error.OutOfMemory => return err,
    };

    var random: [16]u8 = undefined;
    try io.randomSecure(&random);
    const token = std.fmt.bytesToHex(random, .lower);
    try Io.Dir.cwd().createDirPath(io, ".aethel-build");
    const dir = try std.fmt.allocPrint(arena, ".aethel-build/trait-comparison-{s}", .{&token});
    try Io.Dir.cwd().createDir(io, dir, .fromMode(0o700));
    defer Io.Dir.cwd().deleteTree(io, dir) catch {};
    const snapshot = try std.fmt.allocPrint(arena, "{s}/source.aethel", .{dir});
    const artifact = try std.fmt.allocPrint(arena, "{s}/comparison.json", .{dir});
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = snapshot, .data = source });
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = artifact, .data = candidate });
    const checker = try std.fmt.allocPrint(arena, "{s}/.lake/build/bin/aethel-check", .{build_options.lean_dir});
    const result = (try invokePointChecker(deadline, io, arena, &.{ checker, "--check-trait-comparison", snapshot, artifact }, stderr)) orelse return 1;
    try stdout.writeAll(result);
    try stdout.flush();
    return 0;
}

fn verifyContainerStorage(
    io: Io,
    arena: std.mem.Allocator,
    path: []const u8,
    stdout: *Io.Writer,
    stderr: *Io.Writer,
) !u8 {
    const deadline = (budget.Options{}).deadline(io);
    const source = readSourceFile(io, arena, path, stderr) orelse return 1;
    var random: [16]u8 = undefined;
    try io.randomSecure(&random);
    const token = std.fmt.bytesToHex(random, .lower);
    try Io.Dir.cwd().createDirPath(io, ".aethel-build");
    const dir = try std.fmt.allocPrint(arena, ".aethel-build/container-storage-{s}", .{&token});
    try Io.Dir.cwd().createDir(io, dir, .fromMode(0o700));
    defer Io.Dir.cwd().deleteTree(io, dir) catch {};

    const snapshot = try std.fmt.allocPrint(arena, "{s}/source.aethel", .{dir});
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = snapshot, .data = source });
    const checker = try std.fmt.allocPrint(arena, "{s}/.lake/build/bin/aethel-container-check", .{build_options.lean_dir});
    _ = (try invokePointChecker(deadline, io, arena, &.{ checker, "--preflight", snapshot }, stderr)) orelse return 1;

    var loaded = try aethel.module_loader.loadFromMemory(arena, "main", &.{
        .{ .module_key = "main", .path = path, .source = source },
    });
    defer loaded.deinit();
    if (loaded.hasErrors()) {
        for (loaded.errors) |err| try printLoadedError(stderr, err);
        try stderr.flush();
        return 1;
    }
    var tree = try aethel.parse(arena, loaded.combined_source);
    defer tree.deinit();
    if (tree.hasErrors()) {
        for (tree.diagnostics) |err| {
            try printLocatedCaretDiagnostic(stderr, loaded.slices, path, loaded.combined_source, err.span, err.message);
        }
        try stderr.flush();
        return 1;
    }
    const modules = try slicesToModuleInfos(arena, loaded.slices);
    var checked = try aethel.sema.analyzeWithModules(arena, &tree, modules, loaded.entry_module_id);
    defer checked.deinit();
    if (checked.hasErrors()) {
        for (checked.diagnostics) |err| {
            try printLocatedCaretDiagnostic(stderr, loaded.slices, path, loaded.combined_source, err.span, err.message);
        }
        try stderr.flush();
        return 1;
    }
    var generated = Io.Writer.Allocating.init(arena);
    defer generated.deinit();
    try aethel.emitZigWithContainerTrace(&tree, &checked, &generated.writer, true);
    const zig_path = try std.fmt.allocPrint(arena, "{s}/native.zig", .{dir});
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = zig_path, .data = generated.written() });
    const executable = try std.fmt.allocPrint(arena, "{s}/native", .{dir});
    const emit_bin = try std.fmt.allocPrint(arena, "-femit-bin={s}", .{executable});
    const built = (try runZigBuildExe(io, arena, zig_path, emit_bin, ".aethel-build/cache", .debug, .zig, false, null, &.{}, true, false, false, stderr)) orelse return 1;
    if (!built.term.success()) {
        try stderr.print("error: failed to build the instrumented container program\n{s}", .{built.stderr});
        try stderr.flush();
        return 1;
    }
    const captured = std.process.run(arena, io, .{
        .argv = &.{executable},
        .stdout_limit = .limited(64 * 1024 * 1024),
        .stderr_limit = .limited(1024 * 1024),
    }) catch |err| {
        try stderr.print("error: failed to capture container storage: {s}\n", .{@errorName(err)});
        try stderr.flush();
        return 1;
    };
    if (!captured.term.success() or captured.stderr.len != 0) {
        try stderr.print("error: instrumented container program failed\n{s}", .{captured.stderr});
        try stderr.flush();
        return 1;
    }
    const observations = try std.fmt.allocPrint(arena, "{s}/trace.jsonl", .{dir});
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = observations, .data = captured.stdout });
    const result = (try invokePointChecker(deadline, io, arena, &.{ checker, "--source", snapshot, observations }, stderr)) orelse return 1;
    try stdout.writeAll(result);
    try stdout.flush();
    return 0;
}

fn handleVerify(
    io: Io,
    arena: std.mem.Allocator,
    rest: []const []const u8,
    stdout: *Io.Writer,
    stderr: *Io.Writer,
) !u8 {
    if (rest.len > 0 and std.mem.eql(u8, rest[0], "--container-storage")) {
        if (rest.len != 2) {
            try stderr.writeAll("usage: aethel verify --container-storage <file.aethel>\n");
            try stderr.flush();
            return 2;
        }
        return verifyContainerStorage(io, arena, rest[1], stdout, stderr);
    }

    if (rest.len > 0 and std.mem.eql(u8, rest[0], "--trait-comparison")) {
        if (rest.len != 2) {
            try stderr.writeAll("usage: aethel verify --trait-comparison <file.aethel>\n");
            try stderr.flush();
            return 2;
        }
        return verifyTraitComparison(io, arena, rest[1], stdout, stderr);
    }

    var input_path: ?[]const u8 = null;
    var explicit_laws: ?[]const u8 = null;
    var run_lean = true;
    var typed = false;

    var proof_options: budget.Options = .{};
    var i: usize = 0;
    while (i < rest.len) : (i += 1) {
        const arg = rest[i];
        if (proof_options.parse(rest, &i) catch {
            try stderr.writeAll("error: invalid proof option (expected positive --proof-timeout-ms or --proofs FILE)\n");
            try stderr.flush();
            return 2;
        }) continue;
        if (std.mem.eql(u8, arg, "--laws")) {
            i += 1;
            if (i >= rest.len) {
                try stderr.print("error: missing file path after '--laws'\n", .{});
                try stderr.flush();
                return 2;
            }
            explicit_laws = rest[i];
        } else if (std.mem.eql(u8, arg, "--typed")) {
            typed = true;
        } else if (std.mem.eql(u8, arg, "--lean")) {
            run_lean = true;
        } else if (std.mem.eql(u8, arg, "--no-lean")) {
            run_lean = false;
        } else if (std.mem.startsWith(u8, arg, "-")) {
            try stderr.print("error: unknown flag '{s}'\n", .{arg});
            try stderr.flush();
            return 2;
        } else if (input_path == null) {
            input_path = arg;
        } else {
            try stderr.print("error: unexpected argument '{s}'\n", .{arg});
            try stderr.flush();
            return 2;
        }
    }

    const deadline = proof_options.deadline(io);
    if (typed and input_path == null) {
        try stderr.writeAll("usage: aethel verify --typed <file.aethel> [--proofs <file.lean>]\n");
        try stderr.flush();
        return 2;
    }
    const resolved = (try resolveCliTarget(io, arena, input_path, stderr)) orelse return 1;
    const path = resolved.entry_path;

    if (typed) {
        if (explicit_laws != null or !run_lean) {
            try stderr.writeAll("error: --typed requires Lean and does not support companion laws or --no-lean\n");
            try stderr.flush();
            return 2;
        }
        return verifyTypedSource(deadline, io, arena, path, proof_options.proofs, stdout, stderr);
    }

    var companion_path: ?[]const u8 = null;
    if (explicit_laws) |lp| {
        companion_path = lp;
    } else {
        const bname = std.fs.path.basename(path);
        if (!std.mem.eql(u8, bname, "LAWS.aethel") and !std.mem.eql(u8, bname, "laws.aethel")) {
            const dir_opt = std.fs.path.dirname(path);
            const cands = [_][]const u8{ "LAWS.aethel", "laws.aethel" };
            for (cands) |cand_name| {
                const cand_path = if (dir_opt) |d|
                    if (d.len > 0) try std.fmt.allocPrint(arena, "{s}/{s}", .{ d, cand_name }) else cand_name
                else
                    cand_name;
                if (Io.Dir.cwd().readFileAllocOptions(
                    io,
                    cand_path,
                    arena,
                    .limited(16 * 1024 * 1024),
                    .of(u8),
                    0,
                )) |_| {
                    companion_path = cand_path;
                    break;
                } else |_| {}
            }
        }
    }

    if (companion_path) |laws_path| {
        const source = readSourceFile(io, arena, path, stderr) orelse return 1;
        const laws = readSourceFile(io, arena, laws_path, stderr) orelse return 1;
        if (try hasCollectionSourceLaws(arena, source, laws))
            return verifyCollectionSourceLaws(deadline, io, arena, source, laws, run_lean, stdout, stderr);
    }

    var loaded = try aethel.module_loader.loadProgram(arena, io, path, companion_path);
    defer loaded.deinit();
    if (loaded.hasErrors()) {
        for (loaded.errors) |lerr| {
            try printLoadedError(stderr, lerr);
        }
        try stderr.flush();
        return 1;
    }

    if (fixedEntry(&loaded)) |entry| {
        if (!run_lean or companion_path != null or proof_options.proofs != null) {
            try stderr.writeAll("error: closed fix64 verification requires Lean and does not support companion laws or proofs\n");
            try stderr.flush();
            return 2;
        }
        const has_rust = resolved.hasRust(&loaded);
        return handleFixedEntry(deadline, io, arena, entry, has_rust, .check, stdout, stderr);
    }

    var tree = try aethel.parse(arena, loaded.combined_source);
    defer tree.deinit();
    if (tree.hasErrors()) {
        for (tree.diagnostics) |diag| {
            try printLocatedCaretDiagnostic(stderr, loaded.slices, path, loaded.combined_source, diag.span, diag.message);
        }
        try stderr.flush();
        return 1;
    }

    const mod_infos = try slicesToModuleInfos(arena, loaded.slices);
    const merged_rust_src = try mergeRustSources(io, arena, resolved.user_rust_bridge, loaded.imported_rust_sources);
    var checked = try aethel.sema.analyzeWithModulesManifestAndRust(
        arena,
        &tree,
        mod_infos,
        loaded.entry_module_id,
        resolved.pkg_name,
        resolved.declared_crates,
        merged_rust_src,
    );
    defer checked.deinit();

    if (proof_options.proofs != null or hasNamedLaw(&tree) or for (checked.diagnostics) |diag| {
        if (diag.kind == .proof_admission_required) break true;
    } else false) return verifyPointPackage(deadline, proof_options.proofs, false, false, io, arena, &loaded, run_lean, stdout, stderr);

    var has_non_law_error = false;
    for (checked.diagnostics) |diag| {
        if (diag.kind != .law_violation and diag.kind != .termination_error) {
            has_non_law_error = true;
            break;
        }
    }
    if (has_non_law_error) {
        for (checked.diagnostics) |diag| {
            try printLocatedCaretDiagnostic(stderr, loaded.slices, path, loaded.combined_source, diag.span, diag.message);
        }
        try stderr.flush();
        return 1;
    }

    var any_blocked = checked.hasErrors();
    var total_decreases_certs: usize = 0;
    for (checked.functions) |cf| {
        total_decreases_certs += cf.decreases_certs.len;
    }

    var lean_summary: ?[]const u8 = null;
    if (run_lean and !checked.hasErrors() and isEntityPackage(&loaded)) {
        _ = (try entityPlan(deadline, io, arena, &loaded, null, stderr)) orelse return 1;
        lean_summary = "Lean admitted aethel.entity.v1 typed package and operations";
    } else if (run_lean and !checked.hasErrors()) {
        var mir_buf: Io.Writer.Allocating = .init(arena);
        try aethel.emitMir(&checked, &mir_buf.writer);

        Io.Dir.cwd().createDirPath(io, ".aethel-build") catch |err| {
            try stderr.print("error: failed to create .aethel-build directory: {s}\n", .{@errorName(err)});
            try stderr.flush();
            return 1;
        };
        const stem = std.fs.path.basename(path);
        const mir_path = try std.fmt.allocPrint(arena, ".aethel-build/{s}.verify.mir", .{stem});
        Io.Dir.cwd().writeFile(io, .{ .sub_path = mir_path, .data = mir_buf.written() }) catch |err| {
            try stderr.print("error: failed to write MIR '{s}': {s}\n", .{ mir_path, @errorName(err) });
            try stderr.flush();
            return 1;
        };
        defer Io.Dir.cwd().deleteFile(io, mir_path) catch {};

        const checker_bin = try std.fmt.allocPrint(arena, "{s}/.lake/build/bin/aethel-check", .{build_options.lean_dir});
        const lean_res = (try budget.run(io, arena, &.{ checker_bin, mir_path }, deadline, stderr)) orelse return 1;
        if (!lean_res.term.success()) {
            any_blocked = true;
            try stderr.print("error: Lean Tier 3 verifier rejected '{s}':\n{s}\n", .{ path, lean_res.stderr });
            try stderr.flush();
        } else {
            lean_summary = std.mem.trim(u8, lean_res.stdout, " \r\n\t");
        }
    }

    try stdout.print("Aethel Constitutional Verification: {s}\n", .{path});
    if (companion_path) |cp| {
        try stdout.print("  companion laws: {s}\n", .{cp});
    }
    for (checked.laws) |law| {
        switch (law.verdict) {
            .proved_tier0, .proved_tier1_exhaustive, .proved_tier2_symbolic, .proved_interval, .proved_tier3_lean => {
                try stdout.print("  [PROVED]    {s} -- {s}\n", .{ law.name, law.tier_detail });
            },
            .falsified => {
                any_blocked = true;
                try stdout.print("  [FALSIFIED] {s} -- {s}\n", .{ law.name, law.counterexample orelse law.tier_detail });
            },
            .violated => {
                any_blocked = true;
                try stdout.print("  [VIOLATED]  {s} -- {s}\n", .{ law.name, law.tier_detail });
            },
            .unverified_symbolic => {
                any_blocked = true;
                try stdout.print("  [UNPROVED]  {s} -- {s}\n", .{ law.name, law.tier_detail });
            },
        }
        for (law.clauses, 1..) |clause, clause_number| {
            try stdout.print("              clause {d} ({s}): {s}", .{ clause_number, @tagName(clause.kind), clause.detail });
            if (clause.certificate) |name| {
                try stdout.print(" -- MIR certificate {s}", .{name});
                if (lean_summary != null) try stdout.writeAll(" accepted by Lean");
            }
            try stdout.writeByte('\n');
        }
    }
    for (checked.functions) |cf| {
        if (cf.decreases_certs.len > 0) {
            const lean_note: []const u8 = if (lean_summary != null) " (MIR certificates accepted by Lean)" else "";
            try stdout.print("  [DECREASES] fn {s} -- {d} termination measure(s) proved{s}\n", .{
                cf.name,
                cf.decreases_certs.len,
                lean_note,
            });
        }
    }
    if (lean_summary) |ls| {
        try stdout.print("  [LEAN MIR]  {s}\n", .{ls});
    }
    if (checked.foreign_contracts.len > 0) {
        try stdout.print("  [FOREIGN]   Foreign contracts assumed: {d}\n", .{checked.foreign_contracts.len});
        for (checked.foreign_contracts) |fc| {
            if (fc.trait_name) |tn| {
                try stdout.print("              - instance {s}: {s} -> rust \"{s}\"\n", .{ fc.aethel_name, tn, fc.rust_sym });
            } else if (fc.rust_target) |rt| {
                try stdout.print("              - fn {s} -> rust crate \"{s}::{s}\"\n", .{ fc.aethel_name, rt, fc.rust_sym });
            } else {
                try stdout.print("              - fn {s} -> rust \"{s}\"\n", .{ fc.aethel_name, fc.rust_sym });
            }
        }
    }

    if (checked.hasErrors()) {
        for (checked.diagnostics) |diag| {
            try printLocatedCaretDiagnostic(stderr, loaded.slices, path, loaded.combined_source, diag.span, diag.message);
        }
        try stderr.flush();
    }

    if (any_blocked) {
        try stdout.print("Verdict: BLOCKED ({d} law(s), {d} decreases cert(s))\n", .{ checked.laws.len, total_decreases_certs });
        try stdout.flush();
        return 1;
    }

    if (checked.laws.len == 0) {
        try stdout.print("Verdict: NO LAWS CHECKED ({d} decreases cert(s))\n", .{total_decreases_certs});
        try stdout.flush();
        return 0;
    }
    try stdout.print("Verdict: ALL LAWS PROVED ({d} law(s), {d} decreases cert(s))\n", .{ checked.laws.len, total_decreases_certs });
    try stdout.flush();
    return 0;
}

fn slicesToModuleInfos(
    arena: std.mem.Allocator,
    slices: []const aethel.module_loader.SourceSlice,
) ![]const aethel.sema.ModuleSliceInfo {
    const out = try arena.alloc(aethel.sema.ModuleSliceInfo, slices.len);
    for (slices, 0..) |sl, i| {
        out[i] = .{
            .module_id = sl.module_id,
            .module_key = sl.module_key,
            .start = sl.start,
            .end = sl.end,
        };
    }
    return out;
}

fn printLoadedError(stderr: *Io.Writer, lerr: aethel.module_loader.LoadError) Io.Writer.Error!void {
    if (lerr.source.len == 0) {
        try stderr.print("{s}: error: {s}\n", .{ lerr.path, lerr.message });
    } else {
        try printCaretDiagnostic(stderr, lerr.path, lerr.source, lerr.span, lerr.message);
    }
}

fn printLocatedCaretDiagnostic(
    stderr: *Io.Writer,
    slices: []const aethel.module_loader.SourceSlice,
    fallback_path: []const u8,
    fallback_src: [:0]const u8,
    span: aethel.ast.Span,
    message: []const u8,
) Io.Writer.Error!void {
    if (aethel.module_loader.locateSpan(slices, span)) |loc| {
        try printCaretDiagnostic(stderr, loc.slice.path, loc.slice.source, loc.local_span, message);
    } else {
        try printCaretDiagnostic(stderr, fallback_path, fallback_src, span, message);
    }
}

fn printCaretDiagnostic(
    stderr: *Io.Writer,
    path: []const u8,
    source: [:0]const u8,
    span: aethel.ast.Span,
    message: []const u8,
) Io.Writer.Error!void {
    const lc = aethel.computeLineCol(source, span.start);
    const line_text = source[lc.line_start..lc.line_end];
    try stderr.print("{s}:{d}:{d}: error: {s}\n  {s}\n  ", .{
        path,
        lc.line,
        lc.column,
        message,
        line_text,
    });
    var col_i: usize = 1;
    while (col_i < lc.column) : (col_i += 1) {
        try stderr.writeByte(' ');
    }
    try stderr.writeAll("^\n");
}

fn printUsage(writer: *Io.Writer) Io.Writer.Error!void {
    try writer.print(
        \\Aethel compiler (Zig 0.17.0 built-in backend — no LLVM)
        \\
        \\Usage:
        \\  aethel --help
        \\  aethel new <name> [--rust]
        \\  aethel add --rust <crate>[@<version>] [--features f1,f2] [--no-default-features] [--path <dir>]
        \\  aethel lex <file.aethel>
        \\  aethel parse <file.aethel>
        \\  aethel check [--explain-layout] [<file.aethel|dir>]
        \\  aethel verify [<file.aethel|dir>] [--laws <LAWS.aethel>] [--lean|--no-lean]
        \\  aethel verify --typed <file.aethel> [--proofs <file.lean>]
        \\  Proof options for verify/build/run: [--proof-timeout-ms N] [--extended] [--proofs FILE]
        \\  aethel verify --trait-comparison <file.aethel>
        \\  aethel verify --container-storage <file.aethel>
        \\  aethel emit-mir [--source-record] [<file.aethel|dir>]
        \\  aethel emit-mir --source <file.aethel>
        \\  aethel emit-mir --proof <file.aethel>
        \\  aethel emit-law-goals [--all] <file.aethel>
        \\  aethel emit-law-goals --typed <file.aethel>
        \\  aethel build [--lib] [--no-fold-laws] <file.aethel>
        \\  aethel emit-mir --package-source <file.aethel>
        \\  aethel emit-zig [--container-trace] [<file.aethel|dir>]
        \\  aethel emit-rust-adapter [<file.aethel|dir>]
        \\  aethel build [--validated-mir <file.mir>|--unchecked] [<file.aethel|dir>] [--rust <lib.rs|crate_dir>] [--rust-model <file.json>] [-o <out>] [-O debug|safe|fast|small] [--backend zig|llvm] [--target aarch64-linux] [--release] [--offline] [--keep-zig]
        \\  aethel run [--validated-mir <file.mir>|--unchecked] [<file.aethel|dir>] [--rust <lib.rs|crate_dir>] [--rust-model <file.json>] [-O debug|safe|fast|small] [--backend zig|llvm] [--release] [--offline] [--keep-zig]
        \\
    , .{});
}

const CliTarget = struct {
    entry_path: []const u8,
    project_root: []const u8,
    manifest: ?aethel.manifest.ProjectManifest,
    pkg_name: ?[]const u8,
    declared_crates: ?[]const []const u8,
    user_rust_bridge: ?[]const u8,

    fn hasRust(self: *const CliTarget, loaded: *const aethel.module_loader.LoadedProgram) bool {
        return self.user_rust_bridge != null or loaded.imported_rust_sources.len != 0 or
            (self.manifest != null and self.manifest.?.rust_deps.len != 0);
    }
};

fn resolveCliTarget(
    io: Io,
    arena: std.mem.Allocator,
    input_path: ?[]const u8,
    stderr: *Io.Writer,
) !?CliTarget {
    const is_dir_or_omitted = if (input_path) |ip|
        (aethel.manifest.isDirectory(io, ip) or std.mem.eql(u8, std.fs.path.basename(ip), "aethel.toml"))
    else
        true;

    const manifest_path_opt = try aethel.manifest.discoverManifestPath(io, arena, input_path);
    if (is_dir_or_omitted and manifest_path_opt == null) {
        try stderr.print("error: no aethel.toml found in target directory or ancestors (pass a .aethel file or run 'aethel new <name>')\n", .{});
        try stderr.flush();
        return null;
    }

    if (manifest_path_opt) |mp| {
        const toml_src = Io.Dir.cwd().readFileAllocOptions(io, mp, arena, .limited(2 * 1024 * 1024), .of(u8), 0) catch |err| {
            try stderr.print("error: failed to read manifest '{s}': {s}\n", .{ mp, @errorName(err) });
            try stderr.flush();
            return null;
        };
        const pm = aethel.manifest.parseManifest(arena, toml_src) catch |err| {
            try stderr.print("error: invalid aethel.toml '{s}' ({s})\n", .{ mp, @errorName(err) });
            try stderr.flush();
            return null;
        };
        const project_root = std.fs.path.dirname(mp) orelse ".";
        const entry_path = if (!is_dir_or_omitted and input_path != null)
            input_path.?
        else
            try aethel.manifest.resolveFromDir(arena, project_root, pm.entry);

        const declared = try arena.alloc([]const u8, pm.rust_deps.len);
        for (pm.rust_deps, 0..) |rd, di| declared[di] = rd.name;

        var bridge_path: ?[]const u8 = null;
        const bridge_cand = if (pm.rust_bridge) |rb|
            try aethel.manifest.resolveFromDir(arena, project_root, rb)
        else
            try aethel.manifest.resolveFromDir(arena, project_root, "rust/src/lib.rs");
        if (Io.Dir.cwd().access(io, bridge_cand, .{})) |_| {
            bridge_path = bridge_cand;
        } else |_| {
            if (pm.rust_bridge != null) {
                try stderr.print("error: configured [rust].bridge '{s}' not found\n", .{bridge_cand});
                try stderr.flush();
                return null;
            }
        }

        return .{
            .entry_path = entry_path,
            .project_root = project_root,
            .manifest = pm,
            .pkg_name = pm.pkg_name,
            .declared_crates = declared,
            .user_rust_bridge = bridge_path,
        };
    }

    return .{
        .entry_path = input_path.?,
        .project_root = ".",
        .manifest = null,
        .pkg_name = null,
        .declared_crates = null,
        .user_rust_bridge = null,
    };
}

fn mergeRustSources(
    io: Io,
    arena: std.mem.Allocator,
    user_rust_bridge: ?[]const u8,
    imported_rust_sources: []const []const u8,
) !?[]const u8 {
    var bridge_src: ?[]const u8 = null;
    if (user_rust_bridge) |bp| {
        bridge_src = Io.Dir.cwd().readFileAllocOptions(io, bp, arena, .limited(16 * 1024 * 1024), .of(u8), 0) catch null;
    }
    if (bridge_src == null and imported_rust_sources.len == 0) return null;
    var buf: std.ArrayList(u8) = .empty;
    for (imported_rust_sources) |rs| {
        try buf.appendSlice(arena, rs);
        if (rs.len > 0 and rs[rs.len - 1] != '\n') try buf.append(arena, '\n');
    }
    if (bridge_src) |bs| {
        try buf.appendSlice(arena, bs);
        if (bs.len > 0 and bs[bs.len - 1] != '\n') try buf.append(arena, '\n');
    }
    return try buf.toOwnedSlice(arena);
}

fn runZigBuildExe(
    io: Io,
    arena: std.mem.Allocator,
    zig_path: []const u8,
    emit_bin_flag: []const u8,
    cache_dir: []const u8,
    opt_level: OptLevel,
    backend: BackendKind,
    strip_symbols: bool,
    rust_lib_opt: ?[]const u8,
    link_flags: []const []const u8,
    use_fno_lld: bool,
    use_flto: bool,
    closed_entry: bool,
    stderr: *Io.Writer,
) !?std.process.RunResult {
    var argv_list: std.ArrayList([]const u8) = .empty;
    try argv_list.appendSlice(arena, &.{
        build_options.zig_exe,
        "build-exe",
        "--dep",
        "aethel_pool",
    });
    try argv_list.append(arena, try std.fmt.allocPrint(arena, "-Mroot={s}", .{zig_path}));
    try argv_list.append(arena, try std.fmt.allocPrint(arena, "-Maethel_pool={s}/pool.zig", .{build_options.runtime_dir}));
    if (backend == .llvm) {
        try argv_list.append(arena, "-fllvm");
        if (use_flto) {
            try argv_list.append(arena, "-flto");
        }
        try argv_list.append(arena, if (strip_symbols) "-fstrip" else "-fno-strip");
    } else {
        try argv_list.append(arena, "-fno-llvm");
        if (use_fno_lld) {
            try argv_list.append(arena, "-fno-lld");
        }
    }
    if (closed_entry) try argv_list.appendSlice(arena, &.{ "-fno-unwind-tables", "-fno-compiler-rt", "-fno-ubsan-rt", "-fno-stack-check" });
    if (rust_lib_opt) |rlib| {
        try argv_list.append(arena, rlib);
        for (link_flags) |lf| {
            try argv_list.append(arena, lf);
        }
    }
    switch (opt_level) {
        .debug => {},
        .safe => try argv_list.appendSlice(arena, &.{ "-O", "ReleaseSafe" }),
        .fast => try argv_list.appendSlice(arena, &.{ "-O", "ReleaseFast" }),
        .small => try argv_list.appendSlice(arena, &.{ "-O", "ReleaseSmall" }),
    }
    try argv_list.appendSlice(arena, &.{
        emit_bin_flag,
        "--cache-dir",
        cache_dir,
    });

    return std.process.run(arena, io, .{ .argv = argv_list.items }) catch |err| {
        try stderr.print("error: failed to invoke Zig compiler '{s}': {s}\n", .{ build_options.zig_exe, @errorName(err) });
        try stderr.flush();
        return null;
    };
}

fn handleNew(
    io: Io,
    arena: std.mem.Allocator,
    rest: []const []const u8,
    stdout: *Io.Writer,
    stderr: *Io.Writer,
) !u8 {
    var dir_opt: ?[]const u8 = null;
    var create_rust = false;
    for (rest) |arg| {
        if (std.mem.eql(u8, arg, "--rust")) {
            create_rust = true;
        } else if (std.mem.startsWith(u8, arg, "-")) {
            try stderr.print("error: unknown flag '{s}' for 'aethel new'\n", .{arg});
            try stderr.flush();
            return 2;
        } else if (dir_opt == null) {
            dir_opt = arg;
        } else {
            try stderr.print("usage: aethel new <name> [--rust]\n", .{});
            try stderr.flush();
            return 2;
        }
    }
    const dir = dir_opt orelse {
        try stderr.print("usage: aethel new <name> [--rust]\n", .{});
        try stderr.flush();
        return 2;
    };

    const pkg_name = try aethel.manifest.normalizePkgName(arena, dir);
    if (!aethel.manifest.isValidCrateIdent(pkg_name)) {
        try stderr.print("error: invalid package name '{s}' (must start with ASCII lowercase letter)\n", .{pkg_name});
        try stderr.flush();
        return 1;
    }

    const src_dir = try aethel.manifest.resolveFromDir(arena, dir, "src");
    try Io.Dir.cwd().createDirPath(io, src_dir);

    const toml_path = try aethel.manifest.resolveFromDir(arena, dir, "aethel.toml");
    if (Io.Dir.cwd().access(io, toml_path, .{})) |_| {
        try stderr.print("error: '{s}' already exists\n", .{toml_path});
        try stderr.flush();
        return 1;
    } else |_| {}

    const pm = aethel.manifest.ProjectManifest{ .pkg_name = pkg_name };
    const rendered_toml = try aethel.manifest.renderManifest(arena, &pm);
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = toml_path, .data = rendered_toml });

    const gitignore_path = try aethel.manifest.resolveFromDir(arena, dir, ".gitignore");
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = gitignore_path, .data = ".aethel-build/\nzig-out/\n" });

    const main_path = try aethel.manifest.resolveFromDir(arena, dir, "src/main.aethel");
    const main_src = try std.fmt.allocPrint(arena,
        \\pub fn main() {{
        \\  println("Hello from {s}!")
        \\}}
        \\
    , .{pkg_name});
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = main_path, .data = main_src });

    if (create_rust) {
        const rust_dir = try aethel.manifest.resolveFromDir(arena, dir, "rust/src");
        try Io.Dir.cwd().createDirPath(io, rust_dir);
        const rust_lib = try aethel.manifest.resolveFromDir(arena, dir, "rust/src/lib.rs");
        try Io.Dir.cwd().writeFile(io, .{ .sub_path = rust_lib, .data = "// Optional Rust/Cargo bridge functions called via @external(rust, \"...\")\n" });
    }

    try stdout.print("Created Aethel project '{s}' at {s}\n", .{ pkg_name, dir });
    try stdout.flush();
    return 0;
}

fn handleAdd(
    io: Io,
    arena: std.mem.Allocator,
    rest: []const []const u8,
    stdout: *Io.Writer,
    stderr: *Io.Writer,
) !u8 {
    var is_rust = false;
    var spec_opt: ?[]const u8 = null;
    var path_opt: ?[]const u8 = null;
    var manifest_opt: ?[]const u8 = null;
    var default_features = true;
    var features_list: std.ArrayList([]const u8) = .empty;

    var i: usize = 0;
    while (i < rest.len) : (i += 1) {
        const arg = rest[i];
        if (std.mem.eql(u8, arg, "--rust")) {
            is_rust = true;
        } else if (std.mem.eql(u8, arg, "--no-default-features")) {
            default_features = false;
        } else if (std.mem.eql(u8, arg, "--features")) {
            i += 1;
            if (i >= rest.len) {
                try stderr.print("error: missing comma-separated features after '--features'\n", .{});
                try stderr.flush();
                return 2;
            }
            var it = std.mem.tokenizeAny(u8, rest[i], ", ");
            while (it.next()) |feat| try features_list.append(arena, feat);
        } else if (std.mem.eql(u8, arg, "--path")) {
            i += 1;
            if (i >= rest.len) {
                try stderr.print("error: missing crate path after '--path'\n", .{});
                try stderr.flush();
                return 2;
            }
            path_opt = rest[i];
        } else if (std.mem.eql(u8, arg, "--manifest-path")) {
            i += 1;
            if (i >= rest.len) {
                try stderr.print("error: missing path after '--manifest-path'\n", .{});
                try stderr.flush();
                return 2;
            }
            manifest_opt = rest[i];
        } else if (std.mem.startsWith(u8, arg, "-")) {
            try stderr.print("error: unknown flag '{s}' for 'aethel add'\n", .{arg});
            try stderr.flush();
            return 2;
        } else if (spec_opt == null) {
            spec_opt = arg;
        } else {
            try stderr.print("usage: aethel add --rust <crate>[@<version>] [--features f1,f2] [--no-default-features] [--path <dir>]\n", .{});
            try stderr.flush();
            return 2;
        }
    }

    const spec = spec_opt orelse {
        try stderr.print("usage: aethel add --rust <crate>[@<version>] [--features f1,f2] [--no-default-features] [--path <dir>]\n", .{});
        try stderr.flush();
        return 2;
    };

    if (!is_rust) {
        try stderr.print(
            \\error: native Aethel package registry ([dependencies]) is reserved for a future release;
            \\to add a Rust/Cargo crate to [rust-dependencies], run:
            \\  aethel add --rust {s}
            \\
        , .{spec});
        try stderr.flush();
        return 1;
    }

    const mp = manifest_opt orelse (try aethel.manifest.discoverManifestPath(io, arena, null)) orelse {
        try stderr.print("error: no aethel.toml found in current directory or ancestors (run 'aethel new <name>' first)\n", .{});
        try stderr.flush();
        return 1;
    };

    const toml_src = Io.Dir.cwd().readFileAllocOptions(io, mp, arena, .limited(2 * 1024 * 1024), .of(u8), 0) catch |err| {
        try stderr.print("error: failed to read '{s}': {s}\n", .{ mp, @errorName(err) });
        try stderr.flush();
        return 1;
    };
    const existing = aethel.manifest.parseManifest(arena, toml_src) catch |err| {
        try stderr.print("error: failed to parse '{s}': {s}\n", .{ mp, @errorName(err) });
        try stderr.flush();
        return 1;
    };

    const parsed = aethel.manifest.parseAddCrateSpec(spec);
    const ver_opt: ?[]const u8 = if (parsed.version != null)
        parsed.version
    else if (path_opt == null)
        "*"
    else
        null;

    const dep = aethel.manifest.RustDepSpec{
        .name = parsed.name,
        .version = ver_opt,
        .path = path_opt,
        .default_features = default_features,
        .features = try features_list.toOwnedSlice(arena),
    };
    const updated = aethel.manifest.upsertRustDependency(arena, &existing, dep) catch |err| {
        try stderr.print("error: invalid Rust dependency '{s}': {s}\n", .{ spec, @errorName(err) });
        try stderr.flush();
        return 1;
    };
    const rendered = try aethel.manifest.renderManifest(arena, &updated);
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = mp, .data = rendered });

    try stdout.print("Added Rust crate '{s}' to [rust-dependencies] in {s}\n", .{ dep.name, mp });
    try stdout.flush();
    return 0;
}

test "main CLI module sanity check" {
    var tree = try aethel.parse(std.testing.allocator, "fn ok(x: u8) -> u8 { x }");
    defer tree.deinit();
    try std.testing.expect(!tree.hasErrors());
    var checked = try aethel.check(std.testing.allocator, &tree);
    defer checked.deinit();
    try std.testing.expect(!checked.hasErrors());
}
