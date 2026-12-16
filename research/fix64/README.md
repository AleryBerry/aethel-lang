# Q32.32 native conformance probe

Run from the repository root with Python 3 and a C11 compiler supporting
`__int128`.

```sh
python3 research/fix64/conformance.py
python3 research/fix64/conformance.py --cc clang
python3 research/fix64/conformance.py --lean
```

The Python driver checks GCC-compatible debug and optimized builds against
exact rational arithmetic and integer square roots. The optional Lean mode
also builds the arithmetic model and checks its answers on the same vectors.
Each vector supplies an operation and two signed decimal raw integers, with
zero in the unused operand for unary operations. The answer is a signed raw
integer or one of `overflow`, `divisionByZero`, or `domainError`.

The replay starts at position 13 with velocity 3. Each tick adds a fixed
velocity change (rounded gravity −9.81 times rounded timestep 1/60), advances
position using the new velocity, then reflects negative positions and applies
7/8 restitution. Every multiplication rounds to nearest with even ties.
Each post-tick state occupies 16 bytes, position followed by velocity in
little-endian two's complement. The driver compares every state with the
Python model, then restores the midpoint and checks the remaining ticks
again. The default million-tick trajectory has a pinned SHA-256 digest.
Use `--ticks 1000` for a shorter check without the digest requirement.

The probe consumes trusted test vectors. It supplies empirical evidence for
these integer algorithms on each tested host. It does not execute generated
Aethel programs or certify a compiler, CPU, or operating system.
