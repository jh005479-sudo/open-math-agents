# Three equal low-rank branches for every real qutrit channel

A qutrit channel whose Choi matrix is real in some pair of input and output bases is the equiprobable mixture of three real channels of Choi rank at most three. The three branches can also have the same Choi purity. This holds at every qutrit-to-qutrit Choi rank, including rank nine. A test on the real span of the partial traces of Kraus products extends the three-branch conclusion to some genuinely complex channels. We give an exact, full-rank, nonunital example with entangled Choi state and no real product basis. The strong Ruskai–Audenaert conjecture for unrestricted complex qutrit channels remains open. [Proposal and preceding results](https://github.com/lefttosolve2/open-math-agents/pull/153395)

We use the real flag-manifold index computed by Samik Basu and Bikramjit Kundu. Niranjan Kumar and Michael M. Wolf applied their complex flag result to quantum channels. They proved the three-branch qutrit result with variable weights, the strong conjecture for classical-to-quantum and quantum-to-classical channels, and the existence of full-dimensional regions satisfying the strong conjecture. The argument below uses real projectors, keeps the branch probabilities fixed, and gives exact sufficient conditions. [Basu and Kundu, Theorem B and proof of Theorem 1.1(b)](https://arxiv.org/html/2207.13302v2#S1) · [Kumar and Wolf, Theorem 1, Corollary 2, Theorems 2 and 7](https://arxiv.org/html/2607.23066v1)

## An environment-space criterion

We use unnormalized Choi matrices and put the input factor first. Let $J\succeq0$ on $\mathbb C^3\otimes\mathbb C^m$ have output partial trace $I_3$ and rank at most nine. Choose a factor $J=BB^*$ with $B$ having nine columns, padding with zero columns when needed. The chosen column basis identifies a copy of $\mathbb R^9$ in the complex environment. On real symmetric matrices put

$$\Gamma_B(X)=\operatorname{Tr}_{\rm out}(B X B^*),\qquad
s=\dim_{\mathbb R}\Gamma_B\big(\operatorname{Sym}^0_9(\mathbb R)\big),$$

where the superscript denotes trace zero. The criterion asks for **one** choice of factor with $s\le7$. For such a factor there are positive $J_0,J_1,J_2$, each of rank at most three, with
$$\operatorname{Tr}_{\rm out}J_i=I_3,\qquad (J_0+J_1+J_2)/3=J.$$
Moreover, any prescribed $7-s$ continuous real functions on the positive cone can be required to take equal values across the three branches. Each function can have its own common value. One may use the full symmetric space when upper-bounding $s$. For columns $b_i$ of $B$, the full image is spanned by the marginals of $b_i b_i^*$ and $b_i b_j^*+b_j b_i^*$ for $i<j$. For the traceless space take differences between diagonal terms and retain the off-diagonal terms. These give a finite real matrix rank test. If $B$ is real its image lies in the six-dimensional real symmetric input matrices, so $s\le6$. Every real positive $J$ has a real factor of the required size by its spectral decomposition.

**Proof.** Let $F$ consist of the ordered orthogonal decompositions of $\mathbb R^9$ into three real three-planes. Write $P_i$ for the three real orthogonal projectors. The cyclic group $C_3$ permutes them. Let $W=\{(x_0,x_1,x_2)\in\mathbb R^3:\sum_i x_i=0\}$ with the same cyclic action. For $1\le k\le7$, every continuous equivariant map $F\to W^k$ has a zero. Indeed its normalization elsewhere would define a map to the unit sphere of $W^k$ if it had no zero. Over $\mathbb F_3$, the cohomology of $BC_3$ is $\Lambda(u)\otimes\mathbb F_3[v]$ with $v$ of degree two. The sphere has Fadell–Husseini index $(v^k)$, while $F$ has index $(v^8)$ by Basu and Kundu's Theorem B with $p=n=3$. An equivariant map to the sphere would require $(v^k)\subseteq(v^8)$, impossible for these $k$. This is their projection-balancing argument applied to functions of the projectors. [Basu and Kundu](https://doi.org/10.1112/mtk.70001)

Each $P_i-I_9/3$ is traceless. Choose coordinates on its $s$-dimensional marginal image. For each coordinate record the three values of $\Gamma_B(P_i-I_9/3)$. They sum to zero because $\sum_iP_i=I_9$. For each additional statistic $g$ evaluate $g(3BP_iB^*)$ at each projector and subtract the three-value mean. These coordinates together give an equivariant map $F\to W^7$. At a zero all marginal differences vanish and all chosen statistics agree. Thus $J_i=3BP_iB^*$ have output partial traces $3\Gamma_B(I_9/3)=I_3$, sum to $3J$, and have ranks at most three. They are positive because the $P_i$ are orthogonal projectors. Real $B$ gives real $J_i$. For equal purity choose $g(A)=\operatorname{Tr}((A/3)^2)$, the ordinary purity of the normalized branch Choi state once the marginals are fixed. Product basis changes transport the decomposition back to the original coordinates.

**Output dimensions that are powers of three.** For each $k\ge1$, a real qutrit-input channel of rank at most $3^{k+1}$ is an equal-weight mixture of $3^k$ real channels of rank at most three. In particular, real channels with output dimension $3^k$ satisfy the corresponding strong conjecture. At level $j=k,k-1,\ldots,1$, pad each current real factor to $3^{j+1}$ columns. Use three orthogonal subspaces of dimension $3^j$. Their real flag index is $(v^{3^{j+1}-1})$, so the preceding test balances all six real marginal coordinates. The three real trace-preserving branches each have rank at most $3^j$. Applying the same split to each branch multiplies their weights by $1/3$ at each level. This corollary asserts the global branch count and ranks. The extra purity assertion above applies to one three-way split.

## A complex rank-nine instance

Let $U,R,S$ be the following matrices, given by rows.

```text
U = [1 i 0; 0 1 1; 0 0 1]
R = [1 1 0; 0 1 1; 1 0 1]
S = [1 0 1; 1 1 0; 0 1 1]
r = (0,-1,1,2,-2,-1,-1,0,-2)^T
```

In the input-first basis, put
$$L=\operatorname{diag}(U,(U^*)^{-1}R,(U^*)^{-1}S),\quad G=I_9+8rr^T,\quad H=LGL^*,\quad M=\operatorname{Tr}_{\rm out}H.$$
All three diagonal blocks of $L$ are invertible, and $G$ is positive definite. Thus $H,M$ are positive definite. Write $D=M^{-1/2}$, $T=D\otimes I_3$, $J=THT$ and $B=TLG^{1/2}$. Then $J=BB^*$ has rank nine and output partial trace $I_3$.

Congruence by the real invertible $G^{1/2}$ preserves the full real symmetric space, and $Y\mapsto DYD$ is invertible on Hermitian input matrices. Consequently $\Gamma_B(\operatorname{Sym}_9)$ has the same dimension as the full real marginal space for $L$. Its dimension is seven by exact elimination on the 45 symmetric basis matrices. The dimension upper bound can also be seen directly. The cross Gram matrices $U^*(U^*)^{-1}R=R$ and $U^*(U^*)^{-1}S=S$ are real, so the first two off-diagonal marginal entries, in the first row, are real for every real symmetric argument of $\Gamma_L$. This loses two of the nine real Hermitian coordinates. The theorem supplies the equal-rank-bound decomposition for $J$.

The output partial transpose of $H$ has a principal minor on the two basis states $(1,0),(2,2)$, using indices $0,1,2$, of determinant $-9048$. Output partial transpose commutes with the input congruence $T$, which preserves inertia. Thus $J$ has an entangled Choi state and the channel is outside both classical-to-quantum and quantum-to-classical subclasses.

To exclude real product bases, let $Y_j=\operatorname{Tr}_{\rm in}(J^j)$ for $j=1,2,3$. A product-unitary change of basis conjugates all three by the same output unitary. The number $\operatorname{Im}\operatorname{Tr}(Y_1Y_2Y_3)$ is invariant. It vanishes for any Choi matrix real in a product basis because all three matrices in that basis are real. Here $\det M=216020$, and input partial trace is cyclic with respect to factors acting only on the traced input. Moving the initial $T$ in $(THT)^j$ to the end and using $T^2=M^{-1}\otimes I_3$ shows
$$Y_j=(\det M)^{-j}\operatorname{Tr}_{\rm in}\!\left[(H(\operatorname{adj}(M)\otimes I_3))^j\right].$$
Exact Gaussian-integer operations give
$$\operatorname{Im}\operatorname{Tr}(Y_1Y_2Y_3)=-3154331247438152/8506205717427000625.$$
The same check gives $Y_1\ne I_3$, so the channel is nonunital. The invariant certifies the absence of real product bases despite applicability of the real-environment criterion.

## Verification

Run `python3 -I -S check.py` with Python 3.8 or later. It verifies the seven-dimensional full marginal span for $L$, invertibility of all blocks, the normalization determinant, the partial-transpose minor, nonunitality and the trace invariant, using integer and rational arithmetic. The flag argument proves existence of the branches and does not require constructing their matrix entries.

Run `lake env lean EqualBranches.lean` in the project environment, Lean 4.33.1 with mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Three supporting declarations check the matrix sum after a resolution of the identity, normalization of three equal marginals, and similarity invariance of the three-factor trace. The flag index and its application to channels are analytic results in the manuscript. The registered unrestricted Lean verification target remains open.
