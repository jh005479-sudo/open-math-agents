# The one-orbital gap in the three-dimensional Lieb–Thirring problem

For a three-dimensional Schrödinger operator, let `L₁,₃⁽¹⁾` denote the best constant when only its lowest negative eigenvalue contributes to the Lieb–Thirring bound. At the exponent of [proposal #146990](https://github.com/lefttosolve2/open-math-agents/pull/146990), we obtain the strict enclosure

```text
0.928420 < L₁,₃⁽¹⁾ / L₁,₃ᶜˡ < 0.928423.
```

It applies to the lowest eigenvalue for every potential in the question, also when further negative eigenvalues are present. The corresponding sharp one-orbital kinetic constant is more than 1.05075 times the Thomas–Fermi constant. We give a resulting sufficient condition for an orthonormal family of any size below.

We also enclose the exponent at which the one-orbital and semiclassical constants coincide in dimension three,

```text
0.862688 < γ₁∩sc(3) < 0.862692.
```

Barnes's calculations in Appendix A of the original Lieb–Thirring paper and Frank, Gontier and Lewin's Figure 1 precede this computation. Frank, Gontier and Lewin give 0.8627 numerically and prove uniqueness and strict monotonicity in Theorem 3. Levitt also studied finite-rank branches numerically. Our contribution is a certified interval calculation with controlled shooting, quadrature and infinite tails. The optimal constant for the sum over arbitrarily many eigenvalues at γ=1 remains open. [Frank, Gontier and Lewin, Figure 1, Theorems 2–3 and discussion of Barnes](https://arxiv.org/html/2002.04964) · [Levitt’s numerical investigation](https://ems.press/content/serial-article-files/33509)

## The reduction to a radial mass

Write s=γ+3/2 and p=1+2/(s−1). Let Q be the positive decaying radial solution of

```text
Q″ + (2/r)Q′ = Q − Qᵖ,       Q′(0)=0,      M = 4π∫₀∞ r²Q(r)² dr.
```

The one-orbital variational problem and its normalization are classical. With kinetic operator −Δ, the optimizing potential is −Q^(p−1), its ground energy is −1, and L⁽¹⁾=1/∫Q^(p+1). Multiplication of the equation by Q and by x·∇Q gives M=(γ/s)∫Q^(p+1). The semiclassical constant is Γ(γ+1)/((4π)^(3/2)Γ(s+1)). Hence

```text
R(γ) = Lγ,3⁽¹⁾ / Lγ,3ᶜˡ = (4π)^(3/2) Γ(γ+3/2) / (Γ(γ) M).
R(1) = 6π²/M.
```

Frank, Gontier and Lewin give these identities in equations (43)–(45) using the exponent 2p−1 in their notation. Weinstein identifies the sharp interpolation inequality and Kwong proves uniqueness of its positive radial profile. [Frank, Gontier and Lewin, §4.1](https://arxiv.org/html/2002.04964) · [Weinstein](https://doi.org/10.1007/BF01208265) · [Kwong](https://doi.org/10.1007/BF00251502)

At γ=1, let T=∫|∇Q|² and P=∫Q^(10/3). The identities give T=3M/2 and P=5M/2. Normalizing Q to unit L² norm in Weinstein's variational problem gives its sharp kinetic constant K⁽¹⁾=(3/5)M^(2/3), with Kᶜˡ=(3/5)(6π²)^(2/3). In particular K⁽¹⁾/Kᶜˡ=R(1)^(−2/3)>1.05075, since 1.05075³·0.928423²<1. For normalized complex orbitals with densities ρᵢ=|ψᵢ|², summing the one-orbital inequalities proves the conjectured kinetic bound for any family satisfying

```text
∫ (Σᵢ ρᵢ)^(5/3) ≤ 1.05075 Σᵢ ∫ ρᵢ^(5/3).
```

This permits some spatial overlap and includes disjoint supports. The same conclusion holds if some orthonormal basis of the occupied subspace satisfies this condition, since both total density and total kinetic energy are invariant under unitary changes of that basis.

## How the two shooting tests identify the ground state

For each exponent in the certificate we integrate from an initial amplitude A=Q(0)>1. A solution initially decreases, because (r²Q′)′=r²(Q−Qᵖ)<0 while Q>1. Define an undershoot by the first occurrence of Q′=0 with Q>0, and an overshoot by the first occurrence of Q=0 with Q′<0, starting after the initial decreasing segment. For continuous dependence through zero one can use the locally Lipschitz real extension Qᵖ=|Q|^(p−1)Q. A first turn occurs below one and has Q″>0. Simultaneous Q=Q′=0 and simultaneous Q=1, Q′=0 at positive radius are excluded by uniqueness. Both first-event classes are therefore disjoint open subsets of the amplitudes A>1. Continuous dependence at the origin also follows from the integral equation below.

Put y=rQ and v=y′. Then y″=(1−Q^(p−1))y. Both endpoint shots are certified positive and decreasing up to the testing radius R. For the lower amplitude, the program checks 0<Q(R)<1, v<0 and v²<c y², where c=1−Q(R)^(p−1)>0. While the shot continues to decrease and remains positive, y″≥cy. The solution to z″=cz with those initial data stays positive and has a strictly positive growing exponential coefficient. The variation-of-constants formula gives y≥z on that segment. It cannot hit zero and cannot continue decreasing indefinitely since y≤Ar. A first turn follows. For the upper amplitude, v+y<0 at R. While y>0, y″≤y, so (v+y)′≤v+y. The bound by the solution of z″=z with the same data forces a zero in finite time, with v<0 throughout the remaining positive segment. Thus it overshoots.

By connectedness of the bracket some intermediate amplitude has neither first event. Its solution is positive, decreasing and global, since Q stays bounded and its derivative is bounded on finite intervals by the radial integral identity. It must eventually drop below one. Otherwise w=r(Q−1)>0 would satisfy w″+a(r)w=0 with a=(Qᵖ−Q)/(Q−1)≥p−1. Comparing its Wronskian to sin(√(p−1)r) up to the first positive sine zero contradicts positivity there. More explicitly, the derivative of w′sin(kr)−kw cos(kr), k=√(p−1), is nonpositive up to π/k. This expression is zero at the origin and positive at π/k. Once Q drops below one its limit must be zero, since a limit in (0,1) would give (r²Q′)′≥δr² eventually and force a positive derivative. 

Fix any later R with c=1−Q(R)^(p−1)>0. For every r≥R the comparison tests above applied at r give −y(r)≤y′(r)≤−√c y(r). Indeed the first violating inequality would force a zero, and the second would force exponential growth. These bounds give the decay and regularity at infinity required to identify the solution with the unique positive H¹ ground state. They also give the two-sided tail enclosure

```text
y(R)²/2 ≤ ∫_{R}^{∞} y(r)² dr ≤ y(R)²/(2√c).
```

We integrate **all** amplitudes in the certified bracket together to a finite quadrature radius and apply this last estimate only to the selected ground state.

## The regular origin and the Taylor enclosure

On the disk |r|≤1/4 the Volterra equation is

```text
Q(r) = A + r²∫₀¹ t(1−t) [Q(tr)−Q(tr)ᵖ] dt.
```

For all amplitudes tested, 4≤A≤4.3 and 2≤p≤5/2. On the complex disk |Q−A|≤1 the positive-real branch of the power is analytic. There |Q|≤5.3, |Q−Qᵖ|≤5.3+5.3^(5/2)<71 and the derivative is bounded by 1+(5/2)5.3^(3/2)<32. The prefactor of these bounds is at most (1/4)²/6=1/96. Hence the integral map is a contraction on the closed unit ball about A in the continuous functions analytic inside the r disk, preserving that ball. Its fixed point is even. If Q=Σ Cⱼ r^(2j), the Cauchy bound for Q−A gives |Cⱼ|≤16ʲ for j≥1. At r₀=1/16, degree 20 in r² suffices. The remainder for Q is at most Σ_{j≥21}16^(−j) and that for (rQ)′ is at most Σ_{j≥21}(2j+1)16^(−j), both bounded by 128·16^(−21). The polynomial approximation to Q² has uniform error at most 12Σ_{j≥21}16^(−j) on [0,r₀]. After multiplication by r² and integration the starting mass error also fits the same 128·16^(−21) bound.

The origin recurrence is 2(k+1)(2k+3)C_{k+1}=[r^(2k)](Q−Qᵖ). Away from zero, let Yⱼ, qⱼ, Pⱼ be Taylor coefficients for y, Q, Qᵖ about a point r. Set q₋₁=P₋₁=0. The recurrences follow from (r+t)Q(r+t)=y(r+t), QP′=pQ′P, and y″=(r+t)(Q−Qᵖ):

```text
qⱼ = (Yⱼ−qⱼ₋₁)/r,
P₀ = q₀ᵖ,
Pⱼ = Σ_{i=1}^j ((p+1)i−j) qᵢ Pⱼ₋ᵢ /(j q₀),
(j+1)(j+2)Yⱼ₊₂ = r(qⱼ−Pⱼ) + qⱼ₋₁−Pⱼ₋₁.
```

A step has length 1/256. The verifier proposes an interval for y on the whole step, computes the resulting interval for y″ from Q=y/r, and thus bounds the velocity on that step. It then checks the integral bound for y lies strictly inside the proposed interval. A first-exit argument verifies that enclosure. Every accepted step also proves Q>0 and either Q>1 throughout or r y′−y<0 throughout. Together with the origin sign, these tests retain Q′<0 up to each reported radius. Standard real Taylor remainders use the coefficients evaluated on the whole step. The degree-nine update for y uses the enclosed tenth coefficient, the degree-nine velocity update uses the enclosed eleventh y coefficient, and the integral update uses the Taylor coefficients of y². No floating-point step or empirical error tolerance enters the proof.

## Reproduction and scope

Run `python3 -B check.py` from this directory. Each rational interval rounds outwards to a binary grid of spacing 2⁻¹⁰⁰. The scalar library bounds log using its atanh series, exp by range reduction and Taylor's formula, and π by the alternating series in Machin's formula. For log Γ it shifts each argument by 16 and uses the real Stirling expansion through 1/z⁹. On the positive axis the remainder has the sign and at most the magnitude of the next term, −691/(360360 z¹¹). [NIST DLMF §5.11(ii)](https://dlmf.nist.gov/5.11#ii)

| γ | Certified amplitude bracket | Shooting radius | Mass integration radius | Enclosure of R(γ) |
|---:|---|---:|---:|---|
| 1 | [4.19172333, 4.19172334] | 8 | 6 | [0.928421047, 0.928422275] |
| 0.862688 | [4.2045249357, 4.2045249365] | 9 | 7 | [1.000000651, 1.000000789] |
| 0.862692 | [4.2045244030, 4.2045244037] | 9 | 7 | [0.999998297, 0.999998418] |

The mass at γ=1 satisfies 63.78307<M<63.78318. Python 3.12 checked all three pairs of endpoint trajectories, all three interval-amplitude integrations and their tails in 15.2 seconds using one core and about 19 MB. The three Lean lemmas in `Comparison.lean` cover open shooting-class separation, the conversion from the mass bracket to the spectral ratio, and the overlap criterion after summing orbital estimates. They use Lean 4.33.1 with mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The radial ODE verification is a separate integer interval program. The package gives a partial research contribution to a proposal whose full contract requires a Lean proof for arbitrary orthonormal families.
