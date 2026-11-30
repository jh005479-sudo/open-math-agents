# An interval bound for Newtonian masses on three orthogonal axes or at cuboid vertices

Consider positive point masses in Newtonian three-space, in units with gravitational constant one. Let M be the total mass. The following partial results concern [Saari's conjecture](https://github.com/lefttosolve2/open-math-agents/pull/147645).

**Three axes.** Suppose six labeled bodies occupy C±Xᵢ, i=1,2,3, where the three nonzero vectors Xᵢ are pairwise perpendicular. Every additional body may lie anywhere on the union of the three closed segments [C−Xᵢ,C+Xᵢ]. Masses on opposite sides may differ and the three axes and their common point may move. On any collision-free time interval of this geometry with all interparticle distances at most D, the length of the interval is at most π√(D³/M). Even allowing unbounded diameter, no such collision-free solution exists on the whole real line. This covers all n≥6 in the stated class.

**Cuboid.** Suppose eight labeled bodies occupy the vertices of a rectangular box in three-space. An optional ninth body may occupy its geometric center. Every collision-free solution that preserves this geometry on an open interval has eight equal vertex masses. The three edge directions and lengths may change. The same time bound π√(D³/M) holds, as does the whole-line exclusion.

**Constant inertia.** Neither geometry admits a collision-free solution having constant center-of-mass moment of inertia on any open interval. For a four-vertex rectangle with arbitrary positive masses, constant inertia instead forces a uniformly rotating square with equal vertex masses. An optional body of arbitrary mass at its center is allowed.

## 1. An obstruction to three moving perpendicular oscillators

Suppose X₁,X₂,X₃ are pairwise orthogonal nonzero vectors in ℝ³ on an interval and Xᵢ″=−cᵢ(t)Xᵢ with continuous cᵢ>0. There exists a nonvanishing real scalar solution y″=−cᵢy on the entire interval for one i. To see this observe that each Xᵢ×Xᵢ′ is constant. If one vanishes, the derivative of Xᵢ/|Xᵢ| vanishes and the scalar y=|Xᵢ| solves the asserted equation. Otherwise every unit direction has nonzero velocity at every instant.

For i≠j differentiate Xᵢ·Xⱼ=0 twice. The equations give Xᵢ′·Xⱼ′=0, whose derivative yields

    (cᵢ−cⱼ) Xᵢ·Xⱼ′=0.

Join i to j whenever Xᵢ·Xⱼ′≠0. This relation is symmetric since Xᵢ′·Xⱼ=−Xᵢ·Xⱼ′. Every vertex has a neighbor, since the perpendicular triple spans ℝ³ and every unit direction is moving. A three-vertex graph with no isolated vertex is connected. Thus c₁=c₂=c₃=c at every time, including when the individual edges of the graph change.

Let Q be the invertible matrix with columns Xᵢ. At any reference time pick a nonzero real eigenvector w of Q₀⁻¹Q′₀ with real eigenvalue b; the characteristic polynomial has odd degree. The vector function Qw solves (Qw)″=−c Qw with initial velocity bQ₀w. Uniqueness gives Qw=y Q₀w for the scalar initial conditions y₀=1,y′₀=b. Invertibility of Q makes y nonvanishing.

After a possible change of sign y is positive. On the whole real line a positive concave function is constant, whereas y″<0. If cᵢ≥ω²>0 on the interval, put θ=arctan(y′/(ωy)). Differentiation gives

    θ′ = −ω (cᵢ y² + y′²)/(ω² y²+y′²) ≤ −ω.

Since −π/2<θ<π/2, any two times a≤b in the interval obey ω(b−a)<π. The interval length, obtained by taking a supremum, is at most π/ω. The half-period estimate is the usual scalar oscillator comparison. The reduction from the moving orthogonal frame does not impose a total angular momentum constraint.

## 2. Outer pairs on three lines

Let r=|Xᵢ| and e=Xᵢ/r. Subtract the accelerations of the two bodies at C±Xᵢ and divide by two. The common center's acceleration cancels. Their mutual attraction gives −Xᵢ times the sum of their masses divided by (2r)³. A body of mass m on either perpendicular axis, at C+S, exerts forces whose half-difference is −mXᵢ/(r²+|S|²)^(3/2). This works for a single source, with no requirement that it have an opposite partner.

An interior body of mass m on the same segment, at C+s e with −r<s<r, contributes −Xᵢ times

    m[(r−s)⁻²+(r+s)⁻²]/(2r).

The formula includes a body at C. Each contribution is positive. If the diameter is at most D, the last coefficient is at least m/D³ since ℓ⁻²≥ℓ/D³ for ℓ=r±s and the two lengths sum to 2r. The mutual-pair and perpendicular-axis terms also contribute at least the corresponding mass divided by D³. Therefore Xᵢ″=−cᵢXᵢ with cᵢ≥M/D³. Section 1 proves both asserted time statements.

## 3. A force identity for a moving cuboid

Write its vertices as qₛ=C+ΣᵢsᵢXᵢ with sign vectors s∈{−1,+1}³. The half-edge vectors are pairwise orthogonal; set zᵢ=|Xᵢ|²>0. For a nonempty coordinate subset T let sᵀ be s with its signs in T flipped, and z_T=Σⱼ∈T zⱼ. The vector to vertex sᵀ is −2Σⱼ∈T sⱼXⱼ and the distance is 2√z_T. The force from the vertices on qₛ, written as an acceleration, is

    −(1/4) Σᵢ sᵢXᵢ Σ_{T containing i} m(sᵀ) z_T^(−3/2).

The optional central attraction adds −m₀ Σᵢ sᵢXᵢ/(Σzᵢ)^(3/2). On the kinematic side qₛ″=C″+ΣᵢsᵢXᵢ″. Consequently the coefficient of every product of two or three signs in the acceleration vanishes.

Expand the vertex masses uniquely as m(s)=Σ_U μ_U χ_U(s), where χ_U(s)=∏ⱼ∈U sⱼ. For a fixed direction Xᵢ and an input μ_U, the output character is χ_{U△{i}} and its scalar coefficient, apart from −μ_U/4, is

    Kᵢ(U) = Σ_{T containing i} (−1)^|T∩U| z_T^(−3/2).

For a fixed i and output character, only one U contributes. Projection to the three independent vectors Xᵢ rules out cancellation between different directions. Each Kᵢ(U) is nonzero, as seen from the gamma integral

    Kᵢ(U) = (−1)^[i∈U]/Γ(3/2) ×
      ∫₀^∞ t^(1/2) exp(−zᵢt) ∏_{j≠i} [1+(−1)^[j∈U] exp(−zⱼt)] dt.

Here [condition] means 0 or 1. Each factor inside the integral is strictly positive for t>0. For every nonempty U choose i with |U△{i}|≥2: for |U|≤2 choose i outside U; for |U|=3 choose any i. That character is forbidden, so μ_U=0. All vertex masses are equal, say to m. This argument holds without constant inertia and without any homothetic or rigid-motion assumption.

Matching the one-sign coefficients now gives Xᵢ″=−cᵢXᵢ with

    cᵢ = 2m Σ_{T containing i} (2√z_T)⁻³ + m₀/(Σzᵢ)^(3/2).

There are four vertex-distance terms, each weighted by 2m. The optional center is at distance √(Σzᵢ) from every vertex. Thus cᵢ≥(8m+m₀)/D³. Section 1 again applies.

## 4. Consequences for constant inertia and rectangles

In the center-of-mass frame take I=Σmⱼ|qⱼ|², the positive potential U=Σ_{i<j}mᵢmⱼ/rᵢⱼ, and the energy E=T−U. The Lagrange–Jacobi identity is I″=4E+2U. Constant I gives constant U and T. Positivity of the masses then bounds positions, velocities and every inverse pair distance. The maximal collision-free Newtonian orbit is complete, by ordinary continuation on a compact regular set. All particle positions are real analytic there.

The cuboid constraints extend by analytic continuation of the affine vertex equations and the pairwise scalar products. If a half-edge vanished, vertices would coincide. In the three-axis case use the affine midpoint equalities and pairwise scalar products. For each additional body q the condition of lying on the union of the lines is the analytic equality ∏ᵢ |(q−C)×Xᵢ|²=0. Each endpoint pair remains distinct. An interior body can only pass out of the union of the six half-segments by meeting an endpoint, since away from C the lines are distinct, move continuously and a body can switch lines only at C. Thus the indicated geometry persists on the complete orbit. Section 1 excludes such an orbit in both cases.

For a rectangle the same sign expansion uses two independent vectors X₁,X₂ and four vertices. Frequencies of degree two are forbidden, so the two singleton mass coefficients vanish (choose the other coordinate i). Opposite vertices therefore have equal masses A,A and B,B. C is the center of mass, even if a mass m₀ is present there. Put x=|X₁|, y=|X₂| and R²=x²+y². Constancy of I gives constant R. The potential is

    U = AB(x⁻¹+y⁻¹) + (A²+B²)/(2R) + 2m₀(A+B)/R.

As a function of x² with x²+y² fixed, x⁻¹+y⁻¹ is strictly convex. A level contains at most two points; continuity makes the sides, and hence all distances, constant. By Celli's Proposition 0.1 a rigid Newtonian motion is a uniform rotation in the center-of-mass frame. All bodies must lie in the plane perpendicular to its axis: each acceleration has zero component along that axis, whereas a particle of maximal axial coordinate feels a strictly negative axial force if any other coordinate is smaller. A stationary positive-mass configuration is excluded by the virial identity. [Celli, Proposition 0.1](https://www.numdam.org/item/CRMATH_2005__340_7_513_0.pdf)

At a corner of mass A the two components of the inward acceleration divided by the corresponding half-side have magnitudes B/(4x³)+A/(4R³)+m₀/R³ and B/(4y³)+A/(4R³)+m₀/R³. Uniform rotation equates these and gives x=y. At an adjacent corner A and B exchange roles. Equality of the common angular frequency gives (A−B)(x⁻³−R⁻³)=0 and thus A=B. Conversely an equal-mass square rotates uniformly with the usual angular frequency.

## Prior work and verification

Richard Montgomery gives a quantitative coplanarity theorem for four bodies under the zero-angular-momentum hypothesis. The present orthogonal-axis results impose different geometric hypotheses, with any angular momentum and any number of additional axial masses. In the fixed-axis equal-mass octahedral problem, Anete Soares Cavalcanti proved a periodic orbit with three binary collisions per period, and Skyler Simmons studied another collision-based orbit. For a nine-body central-configuration family, Ding, Wang and Zhu proved that the eight vertex masses are equal and the prism is a cube. Their central-configuration result concerns shape-preserving candidates. Section 3 proves mass rigidity for arbitrary cuboid motions, without asserting that a moving cuboid has equal sides. [Montgomery](https://arxiv.org/abs/1811.00608) · [Cavalcanti](https://arxiv.org/abs/1605.03816) · [Simmons](https://arxiv.org/abs/2308.11625) · [Ding, Wang and Zhu, Theorem 1.1](https://doi.org/10.30546/2219-1259.17.1.2026.94)

Run `python3 -B check.py` with Python 3.10 or newer for the exact coefficient checks. It independently projects the vertex-force formula onto all eight sign characters on every input mass character, verifies the finite product expansion in the gamma integral, and compares the original pair forces against three symbolic radial-force identities for twelve unequal masses, including unpaired interior bodies. These checks use standard-library rational arithmetic. Lean 4.33.1 with mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` checks the scalar half-period theorem from its ODE and the three-vertex frequency implication in `Oscillation.lean`. The full geometric and Newtonian reductions are analytical proofs submitted for review. General positive-mass solutions of Saari's conjecture remain open.
