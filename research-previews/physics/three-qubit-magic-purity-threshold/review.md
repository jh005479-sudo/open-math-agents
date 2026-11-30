# A spectral restriction on three-qubit magic at purity 2/15

Let ρ be a three-qubit density matrix with p=Tr(ρ²)≤2/15, and write its eigenvalues in increasing order r₁≤⋯≤r₈. If any state with this spectrum lies outside the convex hull of pure stabilizer projectors, then all of the following strict inequalities hold:

    0.0411 < r₁ < 0.0483,       r₂ > 0.106,
    r₂−r₁ > 0.060,               r₈ < 0.164.

Moreover, no two-level spectrum in the proposed ball gives magic, including the case of one simple smallest eigenvalue. Every violating witness must have at least two positive and two negative eigenvalues. With normalized Euclidean volume in the 63-dimensional Hilbert–Schmidt ball of radius 1/√120 centered at I/8, the set of states whose spectrum is still eligible for a counterexample has volume fraction less than 10⁻⁹. The corresponding fraction of directions at the outer sphere is less than 7×10⁻⁹. These are upper bounds on an exceptional set. Existence of even one counterexample and the full inclusion of the ball remain undecided.

The question is [Left to Solve proposal #155499](https://github.com/lefttosolve2/open-math-agents/pull/155499), the three-qubit case of [Liu, Haug, Ye, Liu and Roth's purity conjecture](https://arxiv.org/abs/2512.16777). We use the dual stabilizer-positive operators and spectral viewpoint of [Zurel and Davis](https://arxiv.org/abs/2602.22336). The second- and third-moment relation comes from [Liu and Liu](https://arxiv.org/abs/2609.03944). Ximing Wang's [29 November research release](https://github.com/vexpaer/justsomepaper/releases/tag/e29-magic-purity-threshold-v1.0.0) provides the two extremal eigenvalue compression inequalities and the initial three-qubit bound. Wang also reports Q₈≤2.008199 numerically with a finite-dimensional refinement. We provide an independent rational certificate of that numerical bound and use it for the spectral and volume statements above.

## 1. Dual witnesses and a sharp seven-eigenvalue inequality

The trace-one Hermitian witnesses A obey Tr(A S)≥0 for every pure stabilizer projector S. By separation/polarity, any nonstabilizer state admits such a witness with Tr(Aρ)<0. Write q=Tr(A²), t=Tr(A³), and x=λₘₐₓ(A). For q≤2, centered Cauchy–Schwarz gives Tr(Aρ)≥1/8−√[(2−1/8)(2/15−1/8)]=0. We need only witnesses with q>2.

Zurel and Davis, Appendix A, enumerate the two-qubit witness spectra. They give Q₄=2, the maximum λₘₐₓ equal to L=(1+√3)/2, and the maximum −λₘᵢₙ equal to m=(√3−1)/2. Liu–Liu's compression recursion in dimension eight and Wang's eigenvalue compression inequality and its minimum-eigenvalue companion give

    t ≥ 5q−15/2,
    8(x−L) ≤ 2x²−Lq−1,
    8(ν−m) ≤ 1−mq−2ν²,                    ν=−λₘᵢₙ(A).

Wang's Theorem 4.2 (Main Uniform Purity Thresholds, exact two-qubit input) gives q≤2.014999. As t≤xq, q>2 implies x>5/4. Since x≤√q, one has x+L<4. Subtract the equality at (x,q)=(L,2) from the upper compression inequality: if x≥L the difference would require (x−L)[8−2(x+L)]≤−L(q−2)<0. Thus x<L. The minimum compression similarly implies ν<m when ν≥0, using 1−2m−2m²=0.

If there were only one positive eigenvalue x, the magnitudes of the negative eigenvalues would sum to x−1. Hence q≤x²+(x−1)²<L²+(L−1)²=2. If there were only one negative eigenvalue −ν, the positive ones would sum to 1+ν, so q≤ν²+(1+ν)²<m²+(1+m)²=2. Positive semidefinite witnesses have q≤1. These exclusions prove the sign and rank restrictions.

For the seven eigenvalues other than x write s=1−x, and subtract their mean s/7 to obtain centered values vⱼ with h=Σvⱼ²=q−x²−s²/7. Set b=√(6h/7). Each vⱼ≤b by Cauchy–Schwarz on the other six. Summing the nonnegative terms (b−vⱼ)(vⱼ+b/6)² yields

    Σvⱼ³ ≤ (5b/6)h = (5/√42)h^(3/2).

Equality is possible with one centered value b and six equal to −b/6. This proves the fixed-trace estimate

    t ≤ x³ + s³/49 + 3sh/7 + (5/√42)h^(3/2).                    (1)

The second-largest eigenvalue x₂ of A is at most s/7+√(6h/7).

## 2. Necessary inequalities for the state spectrum

Put B=2I−15ρ. Its trace is one. For any detecting A a completed square gives

    ‖A−B‖²_HS = q + 225p − 32 + 30 Tr(Aρ) < q−2.                (2)

For any traceless 8×8 Hermitian matrix E of Hilbert–Schmidt norm e, its operator norm is at most √(7/8)e by centered Cauchy–Schwarz. Its eigenvalue spread is at most √2 e, since any two distinct rank-one spectral projections are orthogonal in the Hilbert–Schmidt inner product. By the eigenvalue variational principle applied to E=A−B, corresponding ordered eigenvalues of A and B differ by at most √(7/8)e, and the differences between their first spectral gaps have magnitude at most the spread of E. Thus

    15 r₁ < 2−x + √[7(q−2)/8],
    15 r₂ > 2−x₂ − √[7(q−2)/8],
    15(r₂−r₁) > x−x₂ − √[2(q−2)],
    15 r₈ < 2+m + √[7(q−2)/8].

The standalone arithmetic checker starts with 2≤q≤2.014999 and 5/4≤x≤1.366025403785, divides rational rectangles, and discards any which violate (1), the lower bound on t, or the upper compression inequality. It proves q≤Q=2.008199, x≥1.353, x₂≤0.32 and the three displayed spectral conclusions r₁<0.0483, r₂>0.106, r₂−r₁>0.060. The upper bound on r₈ follows directly from the last inequality. For h near zero the checker intersects its lower bound with zero, as h is a sum of squares. All square roots are enclosed by integer-square-root bounds at denominator 10¹²; every deciding comparison is rational.

For the complementary lower bound on r₁ write X=A−I/8, H=I/8−ρ. Their norms are at most R=√(Q−1/8), r=1/√120. Let e be the normalized traceless matrix (P−I/8)/√(7/8), with P a minimum-eigenvalue projector of ρ of rank one. Then ⟨X,e⟩≤(L−1/8)/√(7/8)<u₀=1.327. If r₁≤0.0411, then ⟨H,e⟩≥(1/8−0.0411)/√(7/8)>a₀=0.08969. Orthogonal projection and Cauchy–Schwarz give

    ⟨X,H⟩ ≤ u₀ a₀ + √[(R²−u₀²)(r²−a₀²)] < 1/8.

Indeed for actual axial components u,a the bound is ua+√[(R²−u²)(r²−a²)]. On writing u/R=cos θ and a/r=cos φ, this equals Rr cos(θ−φ); u₀/R<a₀/r ensures that the maximum over u≤u₀, a≥a₀ is at u₀,a₀. The final strict rational comparison is checked in the program. Since Tr(Aρ)=1/8−⟨X,H⟩, r₁≤0.0411 is excluded from a counterexample.

Repeated minimum eigenvalues now give stabilizer mixtures. To cover the other possible two-level spectra, suppose the minimum z is simple and the seven other eigenvalues equal (1−z)/7. Purity gives z≥(1−√(7/15))/8; this exceeds (L−1)/(8L−1). The smallest possible overlap with a witness having q>2 is at least [(1−z)−L(1−8z)]/7≥0. This lower bound follows by expressing ρ as (1−z)I/7−(1−8z)P/7 and using ⟨P,A⟩≤x<L. This proof is uniform over eigenbases.

## 3. Hilbert–Schmidt volume of the remaining set

The 63-dimensional trace-one ball is contained in the positive cone, since the least eigenvalue is at least 1/8−√(7/8)/√120>0. At any nonzero radius s≤1/√120, the direction Y=(I/8−ρ)/s of a uniform point on the corresponding sphere is uniform on the unit sphere in the real space of traceless Hermitian matrices. If r₁<0.0483, then

    λₘₐₓ(Y) > d₀=(1/8−0.0483)√120.

Let ψ be an independent, Haar-uniform unit vector in ℂ⁸. For any fixed unit vector v, the squared overlap |⟨v,ψ⟩|² has Beta(1,7) distribution. This follows by normalizing eight independent standard complex Gaussians, whose squared magnitudes are independent equal-rate exponentials. The probability of overlap at least 39/40 is 40⁻⁷. Apply this to a top eigenvector of Y. The other eigenvalues of Y have magnitudes at most √(1−d₀²) since ‖Y‖_HS=1. For those ψ,

    ⟨Y, (|ψ⟩⟨ψ|−I/8)/√(7/8)⟩
       ≥ [39 d₀−√(1−d₀²)]/[40√(7/8)] > 0.861.

For each fixed ψ the centered projector in this display is a unit vector in the real 63-dimensional space. Its inner product with uniformly random Y has density C(1−u²)³⁰ on (−1,1), with C=31 binom(62,31)/4³¹. This is the usual coordinate density on S⁶² obtained by integrating the cross-sectional sphere area, or by normalizing a 63-vector of real Gaussians. At z=0.861 its right tail is at most C(1−z²)³¹/(62z), by integration of u(1−u²)³⁰/z. Averaging over ψ and dividing by 40⁻⁷ bounds the fraction of eligible directions by less than 7×10⁻⁹, at every radius. This integrates over all possible eigenvectors.

Centered Cauchy–Schwarz and q≤Q give unconditional inclusion up to radius 1/[8√(Q−1/8)]. The remaining shell occupies a fraction 1−[15/(8Q−1)]^(63/2)<0.129 of the ball. Uniform directions are independent of radius, so the fraction still eligible throughout the conjectured ball is less than 0.129×7×10⁻⁹<10⁻⁹. The measure here is flat Hilbert–Schmidt volume restricted to the stated ball. A set of arbitrarily small positive volume could still disprove the conjecture.

## Replay and scope

Run `python3 -B check.py` (Python 3.8 or newer). The checker uses Python's standard library, with exact rational arithmetic and directed integer square roots. There are 180 discarded boxes, 11 certified boxes and 189 divisions. No random samples enter the spectral or volume bounds. `Spectrum.lean` in Lean 4.33.1 with mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` checks the seven-value centered cubic bound and the conditional compression ceiling. The full witness, spectral projection and volume proofs are analytical. We have used the stated compression bounds from Wang's research release and Liu–Liu's preprint; our finite recheck begins from those inequalities. The full three-qubit stabilizer ball requested by the proposal remains open.
