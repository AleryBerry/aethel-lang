// Q32.32 research probe. Requires a C compiler with 128-bit integer support.
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

typedef __int128 Wide;
static const Wide scale = (Wide)1 << 32;

typedef struct {
    int64_t raw;
    const char *error;
} Result;

static Result pack(Wide x) {
    if (x < INT64_MIN || x > INT64_MAX) return (Result){0, "overflow"};
    return (Result){(int64_t)x, NULL};
}

// Inputs here are products of i64 operands or i64 values scaled by 2^32.
// Thus negating them and doubling the remainder both fit in Wide.
static Result quantize(Wide numerator, Wide denominator) {
    if (!denominator) return (Result){0, "divisionByZero"};
    int negative = (numerator < 0) != (denominator < 0);
    Wide n = numerator < 0 ? -numerator : numerator;
    Wide d = denominator < 0 ? -denominator : denominator;
    Wide q = n / d, twice = 2 * (n % d);
    if (twice > d || (twice == d && (q & 1))) ++q;
    return pack(negative ? -q : q);
}

static Result root(int64_t x) {
    if (x < 0) return (Result){0, "domainError"};
    Wide n = (Wide)x * scale;
    // Restore two bits per iteration. n is less than 2^95.
    Wide r = 0, rem = 0;
    for (int i = 94; i >= 0; i -= 2) {
        rem = 4 * rem + ((n >> i) & 3);
        r *= 2;
        if (rem >= 2 * r + 1) {
            rem -= 2 * r + 1;
            ++r;
        }
    }
    // n exceeds (r + 1/2)^2 iff its integral remainder exceeds r.
    return pack(r + (rem > r));
}

static Result eval(const char *op, int64_t a, int64_t b) {
    Wide x = a, y = b;
    if (!strcmp(op, "add")) return pack(x + y);
    if (!strcmp(op, "sub")) return pack(x - y);
    if (!strcmp(op, "mul")) return quantize(x * y, scale);
    if (!strcmp(op, "div")) return quantize(x * scale, y);
    if (!strcmp(op, "neg")) return pack(-x);
    if (!strcmp(op, "abs")) return pack(x < 0 ? -x : x);
    if (!strcmp(op, "sqrt")) return root(a);
    return (Result){0, "unknownOperation"};
}

static void write_le(int64_t x) {
    uint64_t bits = (uint64_t)x;
    for (unsigned i = 0; i < 8; ++i) {
        putchar((int)(bits & 255));
        bits >>= 8;
    }
}

// Bouncing particle with fixed acceleration and 7/8 restitution.
// This entry point receives only bounded states from the test driver.
static int replay(unsigned ticks, int64_t position, int64_t velocity) {
    const int64_t dt = quantize(scale, 60).raw;
    const int64_t gravity = quantize(-981 * scale, 100).raw;
    const int64_t dv = quantize((Wide)gravity * dt, scale).raw;
    for (unsigned i = 0; i < ticks; ++i) {
        Result v = pack((Wide)velocity + dv);
        Result dx = quantize((Wide)v.raw * dt, scale);
        Result x = pack((Wide)position + dx.raw);
        if (v.error || dx.error || x.error) return 1;
        if (x.raw < 0) {
            x = pack(-(Wide)x.raw);
            v = quantize(-7 * (Wide)v.raw, 8);
            if (v.error || x.error) return 1;
        }
        position = x.raw;
        velocity = v.raw;
        write_le(position);
        write_le(velocity);
    }
    return fflush(stdout) == EOF || ferror(stdout);
}

int main(int argc, char **argv) {
    int64_t a, b;
    if (argc == 2 && !strcmp(argv[1], "replay")) {
        unsigned ticks;
        if (scanf("%u %" SCNd64 " %" SCNd64, &ticks, &a, &b) != 3) return 1;
        return replay(ticks, a, b);
    }
    char op[16];
    int count;
    while ((count = scanf("%15s %" SCNd64 " %" SCNd64, op, &a, &b)) == 3) {
        Result r = eval(op, a, b);
        if (r.error) puts(r.error);
        else printf("%" PRId64 "\n", r.raw);
    }
    return count != EOF || ferror(stdin) || fflush(stdout) == EOF || ferror(stdout);
}
