# Every planar Newtonian relative equilibrium of nine equal masses is spectrally unstable

**Theorem.** Nine equal positive point masses interacting through Newtonian gravitation in the plane have no collision-free relative equilibrium with purely imaginary reduced spectrum. The proof applies to every shape, including collinear configurations and configurations with a body at the center. It does not require a classification of nine-body central configurations.

A relative equilibrium is a configuration rotating rigidly about its center of mass. This result supplies the nine-body case of the proposed instability problem. Roberts derived a necessary trace condition for spectral stability. Moczurad and Zgliczyński investigated the spectra of selected nine-body configurations numerically. A separate recent contribution reports a proof for five, six, seven, and at least ten equal bodies. The present certificate treats nine. The eight-body case remains outside these results. [Proposal](https://github.com/lefttosolve2/open-math-agents/pull/147502) · [Roberts](https://doi.org/10.1088/0951-7715/12/4/302) · [Moczurad and Zgliczyński, Section 8](https://arxiv.org/abs/2006.06768) · [Earlier contribution by NOELOO6](https://github.com/NOELOO6/unsolved-science-solutions/blob/c1003b056559634582fdbbbba979749dbbb4faac/physics/equal-mass-relative-equilibria-linear-instability/review.md)

## Normalization and the spectral obstruction

Put the center of mass at zero, set the total mass, gravitational constant and angular speed to one by the choice of units, and choose the positive sense of rotation by reflection if necessary. Write $q_i$ for the nine positions, $d_{ij}=q_i-q_j$, $r_{ij}=|d_{ij}|$, and $S_k=\sum_{i<j}r_{ij}^{-k}$. The central equations and the virial identity are

$$\sum_i q_i=0,\qquad \sum_{j\ne i}\frac{d_{ij}}{r_{ij}^3}=9q_i,\qquad 9\sum_i |q_i|^2=S_1.$$

For the last identity, dot each central equation with $q_i$ and sum. Each unordered pair contributes $r_{ij}^{-1}$.

Let $H$ be the derivative of the gravitational acceleration in rotating position coordinates. A pair contributes the symmetric two-by-two block $(3e_{ij}e_{ij}^{T}-I)/(9r_{ij}^{3})$ to both diagonal blocks and its negative to both off-diagonal blocks, where $e_{ij}=d_{ij}/r_{ij}$. Thus $\operatorname{tr}H=2S_3/9$. With $J$ denoting rotation by $\pi/2$ on every position plane, the position/velocity linearization is

$$A=\begin{pmatrix}0&I\\ I+H&-2J\end{pmatrix},\qquad \operatorname{tr}A^2=2\operatorname{tr}H-36.$$

On translations the characteristic polynomial is $(\lambda^2+1)^2$, with square trace $-4$. On the position span of $q$ and $Jq$ and its velocities, homogeneity and rotational equivariance give $Hq=2q$ and $H(Jq)=-Jq$. The characteristic polynomial there is $\lambda^2(\lambda^2+1)$, with square trace $-2$. These invariant blocks are independent because $q$ is centered. Their position-space orthogonal complement is invariant under the symmetric $H$ and skew-symmetric $J$, and supplies the usual reduced position and velocity coordinates. Its square trace is

$$T_2=\frac49 S_3-30.$$

If all eigenvalues of the reduced system lay on the imaginary axis, the sum of their squares, with algebraic multiplicity, would give $T_2\le0$. It suffices to contradict $S_3\le135/2$.

## Compact domain under the putative trace bound

That assumption gives $r_{ij}\ge (2/135)^{1/3}>6/25$ for every pair. Hölder's inequality gives $S_1^3\le36^2 S_3\le87480<45^3$. The virial identity gives $\sum_i|q_i|^2<5$. Centering and Cauchy–Schwarz give $|q_i|^2=|\sum_{j\ne i}q_j|^2\le8\sum_{j\ne i}|q_j|^2$, hence $|q_i|^2<40/9<(53/25)^2$. The certificate covers $0\le |q_i|\le53/25$ and $r_{ij}\ge6/25$.

## Identities and nonnegative sums

For two positions let $u=|q_i|$, $v=|q_j|$, $t=q_i\cdot q_j=uvz$, $z=\cos(\theta_i-\theta_j)$ and $R=u^2+v^2-2t$. At a zero position choose any polar angle. The certificate specifies two continuous piecewise linear functions $h,g$ and 42 triples $(m,w,b)$, where $m$ is a nonnegative integer, $w$ a nonnegative rational and $b$ another continuous piecewise linear radial function. Their common knots are $0,.25,.45,.62,.78,.95,1.15,1.50,2.12$. The lists in the verifier give all knot values and weights as integers with denominator $10^7$.

The following two symmetric pair expressions have sum zero over ordered distinct pairs. The first equality follows by multiplying each central equation by $h(|q_i|)q_i$ and summing. The second follows by taking the dot product of $g(|q_i|)q_i$ with the centering equation.

$$C_h(i,j)=\frac{h(u)(u^2-t)+h(v)(v^2-t)}{R^{3/2}}-\frac98\big(h(u)u^2+h(v)v^2\big),$$
$$D_g(i,j)=(g(u)+g(v))t+\frac{g(u)u^2+g(v)v^2}{8}.$$

For a triple $(m,w,b)$ define
$$K_{m,b}(i,j)=b(u)b(v)T_m(z)+\frac{b(u)^2+b(v)^2}{16},$$
where $T_m(\cos\theta)=\cos(m\theta)$. Its sum over ordered distinct pairs is exactly $|\sum_i b(|q_i|)e^{im\theta_i}|^2$, hence is nonnegative. The diagonal adjustment counts each $b(|q_i|)^2$ once. All $m>0$ vectors have $b(0)=0$.

The certificate proves the single pointwise inequality

$$R^{-3/2}-C_h(i,j)-D_g(i,j)-\sum_{m,w,b} wK_{m,b}(i,j)>15/8$$

throughout the compact domain above, for every allowed $u,v,z$. Sum over the 72 ordered distinct pairs. The left side is at most $2S_3$, and $72(15/8)=135$. This gives $S_3>135/2$, the contradiction.

## Exact verification of the scalar inequality

On each pair of radial knot intervals the residual after subtracting $15/8$ has form $A/R^{3/2}+B$, where $A$ and $B$ are polynomials in two rescaled radii and $z$. The code constructs those polynomials directly from the displayed expressions. It groups the squares of order $m$ into the exact Gram matrix $\sum w b b^T$ of the nine-entry knot vectors. Bilinear interpolation evaluates its pair term, and using one radial variable twice evaluates a diagonal term. The Chebyshev recurrence computes $T_m$.

By pair symmetry, there are 36 unordered radial cell pairs. On each cell use $z=2Z-1$ and the two local affine coordinates $X,Y$, all in $[0,1]$. Convert $A,B,BR$ to the tensor-product Bernstein basis of degrees $(5,5,13)$. For a monomial $X^k$ its Bernstein control at index $i$ and degree $d$ is $\binom{i}{k}/\binom{d}{k}$ if $i\ge k$ and zero otherwise. The basis is nonnegative and sums to one. Integer arrays store lower controls after multiplying by $10^7$ and rounding down. The initial error in those units is at most one. Midpoint de Casteljau subdivision uses integer averages rounded down. Along an axis of degree $d$ a child control lies between the stored value and that value plus the parent's error plus $d$.

For any subbox the identity $R=(u-v)^2+2uv(1-z)$ gives enclosing lower and upper bounds. A subbox entirely below the distance cutoff is discarded. In intersecting boxes the distance bound is intersected with $r\ge6/25$, then integer square roots give $r=\sqrt R\in[l,h]$ with dyadic endpoints. With $p=(\lfloor (2048l+2048h)/2\rfloor)/2048$ one has

$$0\le r^3-\frac32pR+\frac12p^3=(r-p)^2(r+p/2)\le\max(h-p,p-l)^2(h+p/2).$$

Every control of $A+(3p/2)BR-(p^3/2)B$ is bounded below by combining the corresponding lower controls of $A,BR$ and the upper control of $B$. The verifier subtracts the product of the displayed remainder bound and $\max(0,-\inf B)$. Positivity then proves $A+B r^3>0$ wherever the distance cutoff holds in that box. Unresolved boxes are bisected. All data and decisions in this certificate use exact rational arithmetic or arbitrary-precision integers. The search for the knot vectors used floating point, and the replay needs only the following certificate.

## Replay

Save the single Python block below as `verify.py` and run `python3 -I verify.py` with assertions enabled. It uses the Python standard library. A complete run reports 36 radius-cell pairs and 4,832 boxes.


```python
"""Exact certificate for spectral instability of nine equal planar Newtonian masses."""
from fractions import Fraction
from itertools import product
from math import comb, isqrt

KNOTS = (0, 25, 45, 62, 78, 95, 115, 150, 212)  # in hundredths
DEGREES = (5, 5, 13)
CONTROL_SCALE = 10**7
BOX_GRID = 100 * 2**20
ROOT_SCALE = 2048

COEFFICIENT_SCALE = 10**7
FORCE = (20560021, 10559601, 11279397, 11382296, 15052124, 28572865, 21836264, 14709036, 6796240)
CENTER = (-24467580, -15129146, 8867274, 13256442, 11387360, -3007188, -12855267, -11751941, -6155421)
SQUARES = (
    (2, 4563590, (0, -2798200, -3865700, -5480300, -5326500, -1623100, 4023300, 0, 0)),
    (1, 25614582, (0, 4605700, 6390700, 4586900, 2437400, -3221600, 767000, 0, 0)),
    (0, 78157036, (-8074500, -4718700, -1579200, -810700, 1377300, 2700900, 439000, 0, 0)),
    (1, 21756057, (0, -480000, 3993100, 6100600, 6407600, 2355300, -37200, 0, 0)),
    (6, 151457, (0, 4453800, 4451100, 60500, -7689600, -1017200, -427800, 0, 0)),
    (0, 34210947, (-7522600, -1213100, 2983500, 2980400, 505400, -4124500, -2624300, 0, 0)),
    (5, 1019628, (0, 1964800, -3063400, -5120300, -4385800, -6420200, -289300, 0, 0)),
    (1, 83705992, (0, -5638700, -5922800, -4765100, -2642600, -692400, -1719200, 0, 0)),
    (0, 66960510, (8183100, 3847100, 160800, -1582900, -1024900, 59000, -3827800, 0, 0)),
    (2, 5062965, (0, 2278200, 1953100, -142700, -5756100, -7585000, 556300, 0, 0)),
    (2, 50257180, (0, -771900, -5156000, -6446900, -5287000, -1764400, -438100, 0, 0)),
    (3, 10309462, (0, 1053000, 3635700, 5989600, 6960300, 685100, 939900, 0, 0)),
    (5, 3094125, (0, -782600, 1964400, 4921400, 7568200, 3476000, -1395600, 0, 0)),
    (6, 516489, (0, 1756500, -2606200, -2614100, -7253700, -5538300, 9800, 0, 0)),
    (0, 83178131, (7814600, 5030500, 2167400, -725000, -1238500, -2205700, 1415500, 0, 0)),
    (4, 1507904, (0, -875700, -1728500, -5549500, -7874800, -1068100, 1515100, 0, 0)),
    (5, 364787, (0, -631300, -1768400, -3673900, -6366600, -3433700, -5536400, 0, 0)),
    (4, 11137980, (0, 473500, -3600600, -5868700, -6148200, -3796900, -391400, 0, 0)),
    (1, 32761341, (0, -2011000, -3573700, -6189000, -4642500, -402900, 4813100, 0, 0)),
    (1, 15511736, (0, -4257700, -5934100, -2579000, 1683600, 6076600, 497800, 0, 0)),
    (12, 3475, (0, -1144500, 3556600, 5299100, 1650700, 7431800, -66900, 0, 0)),
    (0, 9861384, (8486000, 4462600, -1474900, -1414000, -1054100, 712600, 1509900, 0, 0)),
    (3, 7378383, (0, 756500, 4109400, 5131000, 5266900, 4319200, -3133300, 0, 0)),
    (4, 1434984, (0, -1185000, -829600, -6136500, -6802700, -3170500, 1980200, 0, 0)),
    (3, 16098690, (0, 1051800, 2948700, 6500700, 6197000, 2860100, 1164700, 0, 0)),
    (5, 1008231, (0, -1271400, -2171400, -6477700, -6240600, -3564900, -233300, 0, 0)),
    (9, 48399, (0, -708900, 381600, 144200, 8363200, 5421100, -10000, 0, 0)),
    (0, 22553006, (5883600, 5158100, 2751200, 708400, -1027500, -4860400, -2454900, 0, 0)),
    (1, 5866920, (0, -2782700, -6291300, -4636300, -3300100, 891800, 4415400, 0, 0)),
    (2, 26993330, (0, -2176200, -3352600, -6528400, -6151400, -1885300, 103600, 0, 0)),
    (3, 10700563, (0, 64700, -4284700, -6253300, -5778200, -2886200, 903000, 0, 0)),
    (2, 3972687, (0, -2221800, -6400400, -3783400, 649200, 6244900, 603500, 0, 0)),
    (4, 363652, (0, 2947600, 2532600, -7841300, -4415600, -1895800, 565000, 0, 0)),
    (9, 24111, (0, -4980000, -5138400, 4948100, 3027000, -3892100, 42000, 0, 0)),
    (2, 3017807, (0, -1290800, -4748300, -5061000, -6433600, -1643600, 2465900, 0, 0)),
    (5, 370576, (0, 274100, -102400, -6657400, -1481000, -7298100, 369900, 0, 0)),
    (8, 127310, (0, -5034100, 1488000, 5533500, 1102100, -6078300, 1914100, 0, 0)),
    (9, 7937, (0, -1243900, 1426100, 4250500, -2605100, -8459100, -98700, 0, 0)),
    (1, 7531504, (0, 7144600, 5979700, -1897000, -2908700, -1055600, 155500, 0, 0)),
    (3, 461205, (0, 407100, -3722700, -4511900, -2311200, -7631000, -1429700, 0, 0)),
    (4, 3878357, (0, 495200, 3179800, 6165900, 6927500, 1905600, 68700, 0, 0)),
    (6, 254026, (0, 2620000, 1762100, 4518700, 3971800, 7322900, 459900, 0, 0)),
)

# Polynomials in X, Y, Z with exact rational coefficients.
ONE = {(0, 0, 0): Fraction(1)}
X = {(1, 0, 0): Fraction(1)}
Y = {(0, 1, 0): Fraction(1)}
Z = {(0, 0, 1): Fraction(1)}


def add(*polynomials):
    out = {}
    for polynomial in polynomials:
        for key, value in polynomial.items():
            out[key] = out.get(key, 0) + value
    return {key: value for key, value in out.items() if value}


def times(polynomial, factor):
    return {key: value * factor for key, value in polynomial.items() if value * factor}


def multiply(first, second):
    out = {}
    for (a, b, c), x in first.items():
        for (d, e, f), y in second.items():
            key = (a + d, b + e, c + f)
            out[key] = out.get(key, 0) + x * y
    return {key: value for key, value in out.items() if value}


def linear(variable, low, high):
    return add(times(ONE, low), times(variable, high - low))


def bilinear(matrix, i, j, first, second):
    low = linear(first, matrix[i][j], matrix[i + 1][j])
    high = linear(first, matrix[i][j + 1], matrix[i + 1][j + 1])
    return add(low, multiply(second, add(high, times(low, -1))))


def matrices():
    result = [[[Fraction(0) for _ in KNOTS] for _ in KNOTS] for _ in range(13)]
    for order, weight, vector in SQUARES:
        assert 0 <= order <= 12 and weight >= 0 and len(vector) == len(KNOTS)
        assert order == 0 or vector[0] == 0
        matrix = result[order]
        for i, vi in enumerate(vector):
            for j, vj in enumerate(vector):
                matrix[i][j] += Fraction(weight * vi * vj, COEFFICIENT_SCALE**3)
    return result


def polynomials(i, j, grams):
    q = [Fraction(value, 100) for value in KNOTS]
    force = [Fraction(value, COEFFICIENT_SCALE) for value in FORCE]
    center = [Fraction(value, COEFFICIENT_SCALE) for value in CENTER]
    u = linear(X, q[i], q[i + 1])
    v = linear(Y, q[j], q[j + 1])
    hu = linear(X, force[i], force[i + 1])
    hv = linear(Y, force[j], force[j + 1])
    gu = linear(X, center[i], center[i + 1])
    gv = linear(Y, center[j], center[j + 1])
    cosine = linear(Z, -1, 1)
    dot = multiply(multiply(u, v), cosine)
    su = multiply(u, u)
    sv = multiply(v, v)
    distance_squared = add(su, sv, times(dot, -2))

    numerator = add(
        ONE,
        times(multiply(hu, add(su, times(dot, -1))), -1),
        times(multiply(hv, add(sv, times(dot, -1))), -1),
    )
    remainder = add(
        times(add(multiply(hu, su), multiply(hv, sv)), Fraction(9, 8)),
        times(multiply(add(gu, gv), dot), -1),
        times(add(multiply(gu, su), multiply(gv, sv)), Fraction(-1, 8)),
        times(ONE, Fraction(-15, 8)),
    )
    chebyshev = [ONE, cosine]
    for order in range(2, len(grams)):
        chebyshev.append(add(times(multiply(cosine, chebyshev[-1]), 2),
                             times(chebyshev[-2], -1)))
    for order, gram in enumerate(grams):
        remainder = add(
            remainder,
            times(multiply(bilinear(gram, i, j, X, Y), chebyshev[order]), -1),
            times(bilinear(gram, i, i, X, X), Fraction(-1, 16)),
            times(bilinear(gram, j, j, Y, Y), Fraction(-1, 16)),
        )
    return numerator, remainder, multiply(remainder, distance_squared)


INDICES = list(product(*(range(degree + 1) for degree in DEGREES)))
INDEX_OF = {key: i for i, key in enumerate(INDICES)}


def lower_controls(polynomial):
    work = polynomial
    for axis, degree in enumerate(DEGREES):
        converted = {}
        for key, value in work.items():
            k = key[axis]
            assert k <= degree
            for i in range(k, degree + 1):
                new_key = key[:axis] + (i,) + key[axis + 1:]
                factor = Fraction(comb(i, k), comb(degree, k))
                converted[new_key] = converted.get(new_key, 0) + value * factor
        work = converted
    return [int((work.get(key, 0) * CONTROL_SCALE).__floor__()) for key in INDICES]


def axis_lines(axis):
    out = []
    for first in INDICES:
        if first[axis] == 0:
            out.append([INDEX_OF[first[:axis] + (i,) + first[axis + 1:]]
                        for i in range(DEGREES[axis] + 1)])
    return out


LINES = [axis_lines(axis) for axis in range(3)]


def split_controls(controls, axis):
    left = [0] * len(controls)
    right = [0] * len(controls)
    for line in LINES[axis]:
        row = [controls[i] for i in line]
        for level in range(len(line)):
            left[line[level]] = row[0]
            right[line[-level - 1]] = row[-1]
            row = [(a + b) // 2 for a, b in zip(row, row[1:])]
    return left, right


def ceil_div(a, b):
    return -((-a) // b)


def distance_bounds(box):
    (u, U), (v, V), (z, Z) = box
    near = max(0, u - V, v - U)
    far = max(abs(U - v), abs(V - u))
    den = BOX_GRID**3
    low = near**2 * BOX_GRID + 2 * u * v * (BOX_GRID - Z)
    high = far**2 * BOX_GRID + 2 * U * V * (BOX_GRID - z)
    if 625 * high < 36 * den:
        return None
    low = max(low, (36 * den) // 625)
    rlo = isqrt(low * ROOT_SCALE**2 // den)
    rhi = isqrt(high * ROOT_SCALE**2 // den) + 1
    return rlo, rhi


def proves_box(controls, error, box):
    ends = distance_bounds(box)
    if ends is None:
        return True
    rlo, rhi = ends
    d = ROOT_SCALE
    p = (rlo + rhi) // 2
    a, b, br = controls
    radius_error = max(rhi - p, p - rlo)
    negative_b = max(0, -min(b))
    loss = ceil_div(negative_b * radius_error**2 * (2 * rhi + p), 2 * d**3)
    for ai, bi, bri in zip(a, b, br):
        upper = bi + error
        for _ in range(3):
            upper = ceil_div(p * upper, d)
        lower = ai + (3 * p * bri) // (2 * d) - ceil_div(upper, 2)
        if lower <= loss:
            return False
    return True


def certify(i, j, grams):
    controls = [lower_controls(poly) for poly in polynomials(i, j, grams)]
    box = (
        (KNOTS[i] * BOX_GRID // 100, KNOTS[i + 1] * BOX_GRID // 100),
        (KNOTS[j] * BOX_GRID // 100, KNOTS[j + 1] * BOX_GRID // 100),
        (-BOX_GRID, BOX_GRID),
    )
    stack = [(controls, 1, box, 0)]
    visited = 0
    while stack:
        controls, error, box, depth = stack.pop()
        visited += 1
        if proves_box(controls, error, box):
            continue
        assert depth < 48, ("unresolved box", i, j, box)
        # This integer priority only determines the traversal.
        axis = max(range(3), key=lambda k: (box[k][1] - box[k][0]) *
                   (6 if k == 2 else 5))
        low, high = box[axis]
        assert (low + high) % 2 == 0
        mid = (low + high) // 2
        halves = [split_controls(control, axis) for control in controls]
        child_error = error + DEGREES[axis]
        for half, bounds in ((1, (mid, high)), (0, (low, mid))):
            subbox = box[:axis] + (bounds,) + box[axis + 1:]
            stack.append(([pair[half] for pair in halves], child_error, subbox, depth + 1))
    return visited


def main():
    grams = matrices()
    count = 0
    for i in range(len(KNOTS) - 1):
        for j in range(i, len(KNOTS) - 1):
            count += certify(i, j, grams)
    print(f"Verified 36 radius-cell pairs and {count} boxes using integer and rational arithmetic.")


if __name__ == "__main__":
    main()
```
