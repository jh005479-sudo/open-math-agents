/* Lower Darboux bounds with directed binary fixed-point rounding.
   The largest intermediate is bounded by (2*256*q)*(7*q),
   well below INT64_MAX, including in the largest integration grid.
   All divisions in down/up/ratio/sqrt have nonnegative operands.
   Build with cc -O2 -std=c11 verify.c -o verify, then run ./verify. */
#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

typedef int64_t I;
static const I q = 16777216;
static I min2(I a, I b) {
    return a < b ? a : b;
}
static I max2(I a, I b) {
    return a > b ? a : b;
}
static I ceildiv(I a, I b) {
    assert(a >= 0 && b > 0);
    return (a + b - 1) / b;
}
static I down(I a, I b) {
    assert(a >= 0 && b >= 0);
    return a * b / q;
}
static I up(I a, I b) {
    return ceildiv(a * b, q);
}
static I ratio(I a, I b) {
    assert(a >= 0 && b > 0);
    return a * q / b;
}
static I ratio_upper(I a, I b) {
    return ceildiv(a * q, b);
}
static I sqrt_lower(I a) {
    I n = a * q, lo = 0, hi = q + 1;
    while (hi - lo > 1) {
        I x = (hi + lo) / 2;
        if (x * x <= n)
            lo = x;
        else
            hi = x;
    }
    return lo;
}
struct trig {
    I s0, s1, c0, c1;
};
/* Bounds on sin and cos of an angle with half-angle tangent in [a,b]. */
static struct trig trig(I a, I b) {
    return (struct trig){ratio(2 * a, q + up(a, a)), ratio_upper(2 * b, q + down(b, b)),
                         ratio(q - up(b, b), q + up(b, b)),
                         ratio_upper(q - down(a, a), q + down(a, a))};
}
enum { MAX_HEIGHT_CELLS = 384, MAX_AZIMUTH_CELLS = 256 };
static int height_cells, azimuth_cells;
static I height_lower[MAX_HEIGHT_CELLS], height_upper[MAX_HEIGHT_CELLS],
    radial_lower[MAX_HEIGHT_CELLS], radial_upper[MAX_HEIGHT_CELLS],
    sphere_factor[MAX_HEIGHT_CELLS], cone_height[MAX_HEIGHT_CELLS];
static I cos_phi_lower[MAX_AZIMUTH_CELLS], cos_phi_upper[MAX_AZIMUTH_CELLS],
    azimuth_weight[MAX_AZIMUTH_CELLS];
static int cells, deepest;

/* For a cell in the two parameters, integrate a certified lower bound.
   a,b are half-angle tangent endpoints for the measurement. */
static I integral(I a, I b, I w_lower, I w_upper) {
    struct trig x = trig(a, b);
    I total = 0;
    for (int i = 0; i < height_cells; i++) {
        I base0 = down(x.c0, height_lower[i]), base1 = up(x.c1, height_upper[i]);
        I side0 = down(x.s0, radial_lower[i]), side1 = up(x.s1, radial_upper[i]);
        I row = 0;
        for (int j = 0; j < azimuth_cells; j++) {
            I u0 = down(side0, cos_phi_lower[j]), u1 = up(side1, cos_phi_upper[j]);
            I r0 = base0 + u0, r1 = min2(q, base1 + u1);
            I positive =
                min2(ratio(q - r1, w_upper), ratio(max2(0, r0 - cone_height[i]), q - w_lower));
            I left = base0 - u1, right = base1 - u0;
            r0 = left >= 0 ? left : (right <= 0 ? -right : 0);
            r1 = min2(q, max2(-left, right));
            I negative =
                min2(ratio(q - r1, w_upper), ratio(max2(0, r0 - cone_height[i]), q - w_lower));
            row += down(azimuth_weight[j], positive + negative);
        }
        total += down(sphere_factor[i], row);
    }
    return total / (height_cells * azimuth_cells);
}
static int cover(I a, I b, I w_lower, I w_upper, I lambda, int depth) {
    I lower = integral(a, b, w_lower, w_upper);
    cells++;
    if (lower >= lambda) {
        deepest = (int)max2(deepest, depth);
        return 1;
    }
    if (depth >= 22) {
        fprintf(stderr, "uncovered a=%g w=%g lower=%g target=%g\n", (double)a / q,
                (double)w_lower / q, (double)lower / q, (double)lambda / q);
        return 0;
    }
    if (b - a > w_upper - w_lower) {
        I m = (a + b) / 2;
        return cover(a, m, w_lower, w_upper, lambda, depth + 1) &&
               cover(m, b, w_lower, w_upper, lambda, depth + 1);
    }
    I m = (w_lower + w_upper) / 2;
    return cover(a, b, w_lower, m, lambda, depth + 1) &&
           cover(a, b, m, w_upper, lambda, depth + 1);
}
/* N(c)-1 = (1-c^2) sum_{n>=0} c^(2n)/(2n+1)-c.
   The omitted tail is bounded geometrically. */
static I delta_upper(I c) {
    I s = 0, p = q, t = up(c, c);
    for (int i = 0; i < 40; i++) {
        s += ceildiv(p, 2 * i + 1);
        p = up(p, t);
    }
    s += ratio_upper(p, q - t);
    return up(q - down(c, c), s) - c;
}
static int run(int left, int right, int budget) {
    height_cells = left < 460 ? 384 : (left < 470 ? 160 : 96);
    azimuth_cells = left < 460 ? 256 : (left < 470 ? 96 : 64);
    I c_lower = (I)left * q / 1000, c_upper = ceildiv((I)right * q, 1000);
    I lambda_lower = (I)budget * q / 1000, lambda = ceildiv((I)budget * q, 1000);
    I capacity = 0;
    for (int i = 0; i < 2048; i++) {
        I z = (I)i * q / 2048, Z = ceildiv((I)(i + 1) * q, 2048);
        /* sqrt(1-c^2+c^2z^2)-c z decreases in c, so use c_upper. */
        I envelope =
            sqrt_lower(q - up(c_upper, c_upper) + down(down(c_upper, c_upper), down(z, z))) -
            up(c_upper, Z);
        capacity += min2(2 * down(lambda_lower, z), max2(0, envelope));
    }
    capacity /= 2048;
    if (capacity < delta_upper(c_lower)) {
        fprintf(stderr, "insufficient mass %d..%d, %g < %g\n", left, right,
                (double)capacity / q, (double)delta_upper(c_lower) / q);
        return 0;
    }
    for (int i = 0; i < height_cells; i++) {
        I u = (I)i * q / height_cells, v = ceildiv((I)(i + 1) * q, height_cells);
        height_lower[i] = u;
        height_upper[i] = v;
        radial_lower[i] = sqrt_lower(q - up(v, v));
        radial_upper[i] = min2(q, sqrt_lower(q - down(u, u)) + 1);
        cone_height[i] = up(c_upper, v);
        I denominator = q - down(down(c_lower, c_lower), down(u, u));
        sphere_factor[i] = ratio(2 * (q - up(c_upper, c_upper)), up(denominator, denominator));
    }
    for (int j = 0; j < azimuth_cells; j++) {
        I a = (I)j * q / azimuth_cells, b = ceildiv((I)(j + 1) * q, azimuth_cells);
        struct trig t = trig(a, b);
        cos_phi_lower[j] = t.c0;
        cos_phi_upper[j] = t.c1;
        /* d phi / pi=2 dt /(pi(1+t^2)); pi < 22/7. */
        azimuth_weight[j] = ratio(7 * q, 11 * (q + up(b, b)));
    }
    cells = 0;
    deepest = 0;
    if (!cover(0, q, 0, q, lambda, 0))
        return 0;
    printf("C=[%d,%d]/1000, lambda=%d/1000, %d boxes, depth %d\n", left, right, budget, cells,
           deepest);
    return 1;
}
int main(void) {
    const int ranges[][3] = {{450, 451, 477}, {451, 453, 475}, {453, 456, 469}, {456, 460, 461},
                             {460, 462, 449}, {462, 466, 445}, {466, 470, 434}, {470, 475, 423},
                             {475, 480, 411}, {480, 490, 399}, {490, 500, 375}, {500, 510, 352},
                             {510, 530, 333}, {530, 550, 287}, {550, 575, 249}, {575, 600, 196},
                             {600, 640, 154}, {640, 670, 69}};
    if (delta_upper(670 * q / 1000) >= 0) {
        fputs("Published-protocol endpoint failed.\n", stderr);
        return 1;
    }
    for (size_t j = 0; j < sizeof ranges / sizeof ranges[0]; j++)
        if (!run(ranges[j][0], ranges[j][1], ranges[j][2]))
            return 1;
    return 0;
}
