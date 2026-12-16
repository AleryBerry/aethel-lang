//! A single monotonic deadline shared by every proof subprocess for a package.
const std = @import("std");

pub const Options = struct {
    extended: bool = false,
    timeout_ms: ?u32 = null,
    proofs: ?[]const u8 = null,

    pub fn parse(self: *Options, args: []const []const u8, i: *usize) error{InvalidProofOption}!bool {
        const arg = args[i.*];
        if (std.mem.eql(u8, arg, "--extended")) {
            self.extended = true;
        } else if (std.mem.eql(u8, arg, "--proof-timeout-ms")) {
            i.* += 1;
            if (i.* >= args.len or self.timeout_ms != null) return error.InvalidProofOption;
            const value = std.fmt.parseInt(u32, args[i.*], 10) catch return error.InvalidProofOption;
            if (value == 0) return error.InvalidProofOption;
            self.timeout_ms = value;
        } else if (std.mem.eql(u8, arg, "--proofs")) {
            i.* += 1;
            if (i.* >= args.len or self.proofs != null) return error.InvalidProofOption;
            self.proofs = args[i.*];
        } else return false;
        return true;
    }

    pub fn deadline(self: Options, io: std.Io) std.Io.Timeout {
        const ms = self.timeout_ms orelse if (self.extended) @as(u32, 600000) else 30000;
        return .{ .deadline = .fromNow(io, .{ .clock = .awake, .raw = .fromMilliseconds(ms) }) };
    }
};

pub fn run(io: std.Io, alloc: std.mem.Allocator, argv: []const []const u8, timeout: std.Io.Timeout, stderr: *std.Io.Writer) !?std.process.RunResult {
    const result = std.process.run(alloc, io, .{ .argv = argv, .timeout = timeout }) catch |err| {
        if (err == error.Timeout) {
            try stderr.writeAll("[BUDGET_EXHAUSTED] package proof deadline exceeded\n");
        } else {
            try stderr.print("error: failed to invoke Lean checker: {s}\n", .{@errorName(err)});
        }
        try stderr.flush();
        return null;
    };
    return result;
}
