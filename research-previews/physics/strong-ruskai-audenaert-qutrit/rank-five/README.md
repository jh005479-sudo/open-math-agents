# Three equally weighted channels at Choi rank five

Every qutrit channel of Choi rank at most five is the equal-weight average of three channels of Choi rank at most three. The argument gives a dimension-independent statement about the output space. For input dimension $d\ge3$, **every channel of Choi rank at most $d+2$ is the average of three channels of Choi rank at most $d$**, for any finite output dimension. In particular, the exact number requested by the qutrit proposal holds through rank five. Ranks six through nine in the general qutrit problem remain outside this result. [Open proposal](https://github.com/lefttosolve2/open-math-agents/pull/153395) · [Five-term upper bound for arbitrary qutrit channels](https://github.com/jh005479-sudo/open-math-agents/tree/f6a1985cb26a2e301aa57dd859df83ca8c829383/research-previews/physics/strong-ruskai-audenaert-qutrit)

The geometric background is Dobbins's barycenter theorem for points constrained to polytope skeleta and the configuration-space distance test of Blagojević, Frick and Ziegler. Here the feasible sets are spectrahedra. We select exposing functionals on a three-sphere, regularize their maximizers and use the dimensions of rank-preserving perturbations to handle curved boundaries. The qutrit decomposition result of Kumar and Wolf allows variable weights in general. [Dobbins](https://arxiv.org/abs/1312.4411) · [Blagojević, Frick and Ziegler](https://arxiv.org/abs/1411.4417) · [Kumar and Wolf](https://arxiv.org/html/2607.23066v1)

## The feasible triples

Let $J$ be the unnormalized positive Choi matrix, with output partial trace $I_d$, support $S$, and rank $r\le d+2$. If $r\le d$, use $J$ three times. Otherwise work in the real vector space of Hermitian endomorphisms of $S$, embedding each back in the original tensor product by zero extension. Write $\Gamma$ for the output partial trace restricted to that space, $q=\operatorname{rank}_{\mathbb R}\Gamma\le d^2$, and $L=\ker\Gamma$, of dimension $D=r^2-q$. In particular $D\ge(d+1)^2-d^2\ge7$.

Let $C$ consist of triples $(A_1,A_2,A_3)$ of positive operators supported on $S$, each with marginal $I_d$, whose sum is $3J$. It is a compact semialgebraic convex set. Its center for coordinate purposes is $x_0=(J,J,J)$. After subtracting $x_0$ the ambient space is

$$ E=\{(H_1,H_2,H_3)\in L^3:H_1+H_2+H_3=0\},\qquad \dim_{\mathbb R}E=2D. $$

Since $J$ is strictly positive on $S$, sufficiently small perturbations in every direction of $E$ are feasible. Use the product Hilbert–Schmidt inner product to identify $E$ with its dual. Cyclic permutation acts orthogonally on $E$. On each real coordinate of $L$ the cyclic action is a rotation through $120$ degrees on a plane. Choosing its orientation consistently gives an isometric identification $E=\mathbb C^D$ in which the action is multiplication by $\zeta=e^{2\pi\mathrm i/3}$.

## A triple of high ranks needs a large face

Suppose $x=(A_1,A_2,A_3)\in C$ and all three ranks $r_i$ are at least $d+1$. Put $S_i=\operatorname{supp}A_i$. The space of Hermitian perturbations on $S_i$ with zero marginal has real dimension at least $r_i^2-q$, since its marginal map is a restriction of $\Gamma$. The sum of the three perturbations takes values in $L$. Imposing that this sum vanish therefore leaves a space of dimension at least

$$ \sum_{i=1}^3(r_i^2-q)-D\ge3(d+1)^2-2q-r^2\ge2d-1\ge5. \tag{1} $$

The last bound uses $q\le d^2$ and $r\le d+2$. Positive definiteness on each $S_i$ allows small perturbations of both signs throughout this subspace. Hence any linear functional attaining its maximum on $C$ at $x$ is constant on this translated neighborhood. Its exposed face has dimension at least five.

## Choose an equivariant sphere of functionals with smaller faces

For $c\in E$, let $C_c$ be the maximizer face of $x\mapsto\langle c,x-x_0\rangle$ on $C$. The exceptional cone $B=\{c:\dim C_c\ge5\}$ is semialgebraic and has dimension at most $2D-5$. Indeed the incidence set $\{(c,x):x\in C_c\}$ is semialgebraic by quantifier elimination. It is semialgebraically homeomorphic to $E$ via $(c,x)\mapsto c+x-x_0$. Its inverse sends $z$ to $x=x_0+P_{C-x_0}(z)$ and $c=z-(x-x_0)$, by the characterization of Euclidean metric projection onto a closed convex set. The dimension-of-fibers theorem for its projection to $c$ bounds the base locus with fiber dimension at least five by $2D-5$. This is the standard semialgebraic dimension estimate following Hardt triviality. [Coste, Theorem 4.1 and Corollary 4.2](https://arxiv.org/abs/2611.31550) · [Plaumann, Sinn and Wesner on convex semialgebraic normal cycles](https://arxiv.org/abs/2104.13306)

The angular part $B\cap S^{2D-1}$ has dimension at most $2D-6$ because $B$ is invariant under positive scalings. Take a fixed unit $S^3$ in a complex two-plane. Some $U\in U(D)$ rotates this entire three-sphere away from $B$. To see this, for each fixed point $s$ on the three-sphere, $U\mapsto Us$ surjects onto $S^{2D-1}$ and all its fibers are copies of $U(D-1)$. The subset of $U(D)$ giving $Us\in B$ has dimension at most $\dim U(D)-5$. Allowing $s$ to vary adds only three dimensions. Thus the projection of the exceptional pairs $(s,U)$ cannot fill $U(D)$. The resulting rotated sphere $\Sigma$ is still invariant under multiplication by $\zeta$. Every $c\in\Sigma$ exposes a face of dimension at most four.

## Equalizing the three rank deficits

For $\epsilon>0$ define $x_\epsilon(c)\in C$ as the unique maximizer of

$$ \langle c,x-x_0\rangle-\epsilon\|x-x_0\|^2. $$

Strict concavity gives uniqueness, and equivalently $x_\epsilon(c)=x_0+P_{C-x_0}(c/(2\epsilon))$. It depends continuously on $c$ and commutes with cyclic permutation. Write $h(A)$ for the Hilbert–Schmidt distance to the closed set of Hermitian matrices on $S$ of rank at most $d$. This is continuous, nonnegative, and vanishes exactly at the desired ranks. Apply $h$ to each of the three components of $x_\epsilon(c)$ and subtract their mean. The resulting continuous map $\Sigma\to\{(v_1,v_2,v_3)\in\mathbb R^3:\sum v_i=0\}$ is equivariant under cyclic permutation.

This map has a zero. Otherwise normalization would give an equivariant map from $S^3$ to $S^1$, with multiplication by $\zeta$ on both spheres after orienting the target. Every map $S^3\to S^1$ lifts to a continuous real angle $a$, measured in turns, since $S^3$ is simply connected. Equivariance makes $a(\zeta x)-a(x)=1/3+k$ for a continuous integer $k$, hence the same integer everywhere. Three applications would give $0=1+3k$, which is impossible.

Take $\epsilon\downarrow0$ along a sequence, choosing a zero $c_\epsilon$ each time. Compactness of $\Sigma\times C$ gives a convergent subsequence $(c_\epsilon,x_\epsilon(c_\epsilon))\to(c,x)$. The three limiting deficits agree by continuity. For every $y\in C$ the defining maximality inequality passes to the limit, giving $\langle c,x-x_0\rangle\ge\langle c,y-x_0\rangle$. Thus $x$ belongs to $C_c$, whose dimension is at most four. Positive common deficit would force all three ranks to exceed $d$ and contradict (1). All three deficits therefore vanish, and their channel matrices sum to $3J$.

## Independent checks

At $d=3,r=5$ the dimension five in (1) is attained. The standard-library program constructs five complex-linearly independent qutrit unitary matrices over $\mathbb Q(\mathrm i)$. Each of three channels is an equal mixture of four of them, with a different omission. Their barycenter has rank five. On each four-dimensional support the marginal has all nine independent real coordinates. The three supports together give 48 real unknowns for Hermitian perturbations. Exact row reduction gives 43 independent equations when the three partial traces and the sum must vanish, leaving exactly five dimensions.

Run `python3 -I -S verify.py` for this check. The example verifies the tight tangent dimension, not the universal decomposition, which follows from the argument above. `lake env lean RankFive.lean` verifies the general integer dimension margin and the lifted three-turn contradiction with the project's Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The semialgebraic geometry and equivariant selection are in the manuscript.
