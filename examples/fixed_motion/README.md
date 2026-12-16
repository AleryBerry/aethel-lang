# A checked two-dimensional motion step

Run from the project root after building the Lean checker and Zig driver.

```sh
aethel-zig/zig-out/bin/aethel verify examples/fixed_motion/main.aethel
aethel-zig/zig-out/bin/aethel build --backend llvm -o /tmp/fixed-motion examples/fixed_motion/main.aethel
/tmp/fixed-motion
echo "$?"
```

The expected exit status is **14**. The particle starts at (10, 4) with
velocity (3, −1). Acceleration (2, −10) acts for a quarter second.
Semi-implicit Euler updates velocity first to (3.5, −3.5). Using that
velocity gives position (10.875, 3.125). The sum of the coordinates is 14.

## What you can write

Use a single `fn main() -> u8` with immutable `let name: fix64 = ...;`
bindings. Each right-hand side can use a signed decimal, an earlier name,
one binary operation, or one function call with atomic arguments. Use
intermediate bindings to make each rounding point explicit.

| Expression | Meaning |
|---|---|
| `a + b`, `a - b`, `a * b`, `a / b` | Checked Q32.32 arithmetic |
| `a +\| b`, `a -\| b`, `a *\| b` | Saturate after rounding |
| `Fixed.raw(n)` | Signed integer raw bits |
| `Fixed.ratio(n, d)` | Exact signed integer ratio rounded once |
| `Fixed.abs(a)`, `Fixed.neg(a)`, `Fixed.sqrt(a)` | Checked scalar operations |
| `Fixed.floor(a)`, `Fixed.ceil(a)`, `Fixed.trunc(a)`, `Fixed.round(a)` | Integral fix64 result |
| `Fixed.dot(ax, ay, bx, by)` | Round each product before adding |
| `Fixed.length(x, y)` | Square root of the checked self-dot product |

Rounding uses nearest with even ties unless a function specifies another
direction. Every intermediate must fit, including the squared length.
A failed operation rejects the whole program even if its binding is unused.

End with `return Fixed.byte(name, index);`. Index 0 selects the least
significant byte and index 7 selects the most significant. Change the
example to `return Fixed.byte(x, 3);` to observe the fractional byte 224.

This profile has no runtime inputs. Lean evaluates the expressions during
admission. The LLVM checker verifies the final executable returns the
specified byte on x86-64 Linux. The default Zig backend also accepts the
program. See the [verification boundaries](../../docs/VERIFICATION_STATUS.md).
