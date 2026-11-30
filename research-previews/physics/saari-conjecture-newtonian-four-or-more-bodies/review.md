# Constant inertia forces a rotating square for an equal-mass disphenoid

**Theorem.** Consider four equal positive Newtonian masses in three-space. Suppose that at every instant each of the three pairs of opposite edges between the masses has equal lengths. Planar configurations are allowed, and the symmetry axes can move. If a collision-free solution has constant moment of inertia on a nonempty open time interval, then it is a uniformly rotating planar square. The same conclusion holds with a fifth body of any positive mass at the common center of the four satellites throughout the interval.

A disphenoid is a tetrahedron with these three opposite-edge equalities. The theorem excludes every genuinely spatial member of this class at constant inertia and classifies its planar members. This is a subcase of [Saari's conjecture, proposal #147645](https://github.com/lefttosolve2/open-math-agents/pull/147645). General tetrahedra and general four-body motions remain open. Ferrario and Portaluri studied the classical model with four equal masses forming an orbit of a *fixed* dihedral rotation group. Their paper analyzes collision dynamics. We use its Newtonian inverse-distance potential and give the moving-axis reduction below. [Ferrario and Portaluri, *Dynamics of the the dihedral four-body problem*](https://arxiv.org/abs/1112.4623) · [Earlier dihedral model](https://arxiv.org/abs/0707.3598)

## 1. Orthogonal vectors for the opposite edges

Work in the center-of-mass frame, with satellite mass m and optional central mass m₀ (set m₀=0 for four bodies). The center of the four satellites is zero, including when the fifth body occupies that center. Invert the following linear change of variables by signed averaging:

```text
q₁ =  X₁ + X₂ + X₃,       q₂ =  X₁ − X₂ − X₃,
q₃ = −X₁ + X₂ − X₃,       q₄ = −X₁ − X₂ + X₃.
```

For example q₁−q₂=2(X₂+X₃) and q₃−q₄=2(X₂−X₃). Their equal lengths give X₂·X₃=0. The other pairs give pairwise orthogonality of all three Xᵢ. Set zᵢ=|Xᵢ|² and R²=z₁+z₂+z₃. The inertia is 4mR² and each satellite is at distance R from the origin. The six edges have lengths 2√(zᵢ+zⱼ), one opposite pair for each i<j. Define the satellite potential without its mass factor by

```text
W = Σ_{i<j} (zᵢ+zⱼ)^(−1/2).
```

In the time variable τ=√m t/2 the vector equations are

```text
Xᵢ″ = −cᵢ Xᵢ,
cᵢ = Σ_{j≠i} (zᵢ+zⱼ)^(−3/2) + λ,       λ = 4m₀/(mR³) ≥ 0.
```

Indeed each difference vector to a satellite obtained by flipping the signs on coordinates i and j is −2 times those signed coordinates, divided in the force law by 8(zᵢ+zⱼ)^(3/2). Signed averaging cancels the other components. The central force adds −m₀ q/R³ before time rescaling. The force on the central mass vanishes by the sum of the four satellite vectors. Along a putative constant-R solution, λ is constant. These equations have potential W−λR²/2 with the sign convention X″=∇(W−λR²/2). Differentiating R² twice gives

```text
Σᵢ |Xᵢ′|² = W + λR².
```

Here Σᵢ zᵢ Σ_{j≠i}(zᵢ+zⱼ)^(−3/2)=W. Conservation of (1/2)Σ|Xᵢ′|²−W+λR²/2 now makes W constant as well.

The Newtonian vector field is real analytic away from collisions. The equalities of squared edges, centering of the optional fifth body and constancy of R² therefore extend from the open interval to the entire connected maximal collision-free solution. The constant W bounds each edge away from zero, R is fixed and positive, and the displayed speed identity bounds velocities. The solution stays in a compact subset of the regular phase space, so the maximal interval is all of ℝ.

## 2. Moving axes reduce to a fixed basis or to constant lengths

Twice differentiating Xᵢ·Xⱼ=0 gives Xᵢ′·Xⱼ′=0 for i≠j. Differentiating this last identity gives

```text
(cᵢ−cⱼ) Xᵢ·Xⱼ′ = 0.
```

For distinct i,j,k the sign of cᵢ−cⱼ is the sign of (zᵢ+zₖ)^(−3/2)−(zⱼ+zₖ)^(−3/2). Hence cᵢ=cⱼ exactly when zᵢ=zⱼ. If all three zᵢ are positive and pairwise distinct at some time, this persists on a small interval. There Xᵢ′ is parallel to Xᵢ for every i since the other two modes complete an orthogonal basis. Thus each Xᵢ has a fixed spatial direction there. Analytic continuation of the transverse components gives Xᵢ=xᵢeᵢ for three fixed orthonormal vectors eᵢ throughout the trajectory. The scalar coordinates xᵢ may change sign.

If there is no such time, the product of the three zᵢ and the three differences zᵢ−zⱼ vanishes identically. Each factor is analytic, so one of these finitely many factors vanishes identically. If, for instance, z₁=0, then z₂+z₃=R² and constancy of W fixes z₂^(−1/2)+z₃^(−1/2). This strictly convex function of z₂ has at most two points in each level. Continuity makes the two lengths constant. If z₁=z₂ instead, put a=z₁/R² and f(x)=(1−x)^(−1/2). Then RW=2f(a)+f(1−2a), strictly convex on the collision-free range. Its constant level again forces all three zᵢ to be constant. We will classify the resulting rigid shapes in Section 5.

## 3. A fixed basis forces passage through a square

In a fixed orthonormal basis put aᵢ=xᵢ²/R², with Σ aᵢ=1. Then RW=Σ f(aᵢ). Any nonzero coordinate must vanish at some time. If it stayed positive for all real times it would satisfy xᵢ″=−cᵢxᵢ<0, whereas a positive concave function on all of ℝ must be constant. For a negative coordinate apply the argument to −xᵢ.

If one coordinate vanishes, convexity of f gives RW≥f(0)+2f(1/2)=1+2√2, with equality only when the two remaining aᵢ equal 1/2. Thus a level strictly below 1+2√2 is impossible. If two *largest* aᵢ are tied, they have value a∈[1/3,1/2]. Then 2f(a)+f(1−2a)≤2f(1/2)+f(0), since its derivative is 2(f′(a)−f′(1−2a))≥0 there. A level strictly above 1+2√2 consequently has a unique largest coordinate square. Its index is locally constant and hence fixed over ℝ. That coordinate never vanishes, again impossible. The only remaining level is the equality level. The coordinate-zero property then forces a square.

Choose units of length and Newtonian time, permute coordinates, and change their signs so the square occurs at x=(0,1,1). Specifically rescaling x by a length b and time by b^(3/2) preserves the coefficient of ∇W. The new central restoring coefficient is still a constant λ≥0. Write s=√2. Now R²=2, W=2+s/2. Tangency to the sphere makes the velocity (u,v,−v). Let A=u² and B=v². Its squared speed gives

```text
A + 2B = 2 + s/2 + 2λ.                                             (1)
```

## 4. The fourth Taylor coefficient excludes this square passage

Put τ=0 at the square. Write Wⱼ=[τʲ]W, so W₄ is one twenty-fourth of the fourth derivative. The Newtonian equation xᵢ″=−λxᵢ−Σ_{k≠i}xᵢ(xᵢ²+xₖ²)^(−3/2) gives

```text
W₂ = 9/8 + s/2 + (1+s/4)λ − A + (2−s/4)B.                         (2)
```

Constancy demands W₂=0. Equations (1) and (2) give

```text
A = (198+60s+(192+12s)λ)/127,
B = (112+7s)/508 + (31−6s)λ/127.
```

Substitution into the fourth coefficient gives

```text
W₄ = (−19973−110254s)/516128
    + (−108944−27891s)λ/129032
    + (−68617+18246s)λ²/64516.
```

All three coefficients are strictly negative since 0<s<2. This contradicts W₄=0 at every λ≥0. It excludes every constant-inertia solution in a fixed basis.

For reproducibility, `check.py` computes the Taylor coefficients *symbolically* in ℚ[√2,λ,u,v], reducing (√2)² to 2. For a pair set g=xᵢ²+xₖ² and h=gᵉ, e=−1/2 or −3/2. The identity gh′=eg′h gives

```text
hₙ = Σ_{j=1}^n ((e+1)j−n) gⱼ hₙ₋ⱼ /(n g₀).
```

At the square g₀ is 1 or 2. Construct xᵢ through degree four by dividing the force coefficient at degree n by (n+1)(n+2) for n=0,1,2. Summing the three pair powers at e=−1/2 yields W₀,…,W₄. The script verifies (2), both linear constraints after insertion of A,B, the complete reduced quartic, and its coefficient signs. Before insertion the general fourth polynomial is given explicitly in `Square.lean` as `fourth`.

## 5. The rigid configurations

Only the branch with all zᵢ constant remains. Each nonzero unit-length mode Eᵢ=Xᵢ/√zᵢ obeys Eᵢ″=−cᵢEᵢ, where cᵢ>0 is constant, and |Eᵢ′|²=cᵢ. If all three are nonzero, form the orthogonal 3×3 matrix E with these columns and let Ω=EᵀE′ be skew-symmetric. Differentiating E′=EΩ gives Ω′+Ω²=−diag(cᵢ). The right-hand side and Ω² are symmetric while Ω′ is skew-symmetric, so Ω′=0. A skew-symmetric real matrix of odd size is singular, in contradiction with Ω²=−diag(cᵢ). There cannot be only one nonzero mode, because two vanishing modes give a binary collision. Exactly two modes remain.

Call their unit vectors E₁,E₂ and put n=E₁×E₂. Write E₁′=aE₂+b n and E₂′=−aE₁+c n. The velocity orthogonality from Section 2 gives bc=0. If c₁≠c₂, the mixing identity gives a=0. Both velocities would then have to be nonzero multiples of n while remaining orthogonal. Thus c₁=c₂ and z₁=z₂. Equality of their squared speeds gives b²=c², so b=c=0. It follows that n is constant, |a|=√c₁>0 and a has constant sign. The modes rotate uniformly in a fixed plane. Their four sign combinations form a square.

Conversely, for a square of circumradius R the force on each satellite is radial with angular frequency squared `[m(1/4+1/√2)+m₀]/R³`. The corresponding uniform rotation is collision-free and supplies every solution described in the theorem, up to the usual Euclidean and Galilean symmetries.

## Verification and scope

Run `python3 -B check.py` from this directory. It uses the Python standard library and exact rational arithmetic. Lean 4.33.1 with mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` checks three supporting declarations in `Square.lean`, covering elimination of off-diagonal modal velocities, the strictly negative fourth coefficient under the two necessary equations, and the final normal-velocity elimination. The full dynamical argument is in this manuscript. The attached Lean lemmas do not formalize the full four-body theorem.

The general positive-mass conjecture and other known subcases are described by [Albouy, Cabral and Santos](https://arxiv.org/abs/1305.3191). Zhou's 2026 theorem considers a planar test particle moving among uniformly rotating centers, a different dynamical restriction. [Zhou](https://arxiv.org/abs/2611.33570)
