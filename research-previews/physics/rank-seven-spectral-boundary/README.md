# A dimension-independent neighborhood of the rank-six boundary for stabilizer purity

Let $t_0\ge\cdots\ge t_6>0$ be the seven **squared** Schmidt coefficients, normalized to sum one. In qubit registers of arbitrary size, the ordered computational-basis representative attains the maximum stabilizer purity over all states of this spectrum if
\[
                        t_6\le t_5^{16}/5376. \tag{1}
\]
The constant and exponent are conservative. The test covers every positive choice of the first six weights, including multiplicities. The seventh mode may be placed arbitrarily. We give a more permissive parameter test below. This is an analytic partial result on the open rank-seven question. It addresses a different part of the spectrum from our earlier sufficient condition near the flat spectrum, which controls the first, second, third and sixth gaps relative to the smallest weight. Sierant established the complete rank-at-most-six result and the result for dyadic staircases. [Proposal #159552](https://github.com/lefttosolve2/open-math-agents/pull/159552) · [Sierant, Sections III–V and Appendix B](https://arxiv.org/html/2609.13106v2) · [Earlier spectral criterion](https://github.com/jh005479-sudo/open-math-agents/blob/12e6c025d15878a12aa41190a9cd1a263a19adbb/research-previews/physics/rank-seven-pfaffian-bound/Spectrum.md)

A separate theorem in [Fidelity.md](Fidelity.md) gives the exact largest fourth Pauli moment for a pure state whose squared overlap with a specified stabilizer state is $p\ge1/2$. It also supplies an error estimate for embedding an arbitrary state in a stabilizer code. We use the latter here.

## A finite error threshold for placement in a code

Write $F(\psi)=2^{-n}\sum_P|\langle\psi,P\psi\rangle|^4$ for the stabilizer purity on $n$ qubits, also allowing unnormalized vectors. Take any three-logical-qubit stabilizer codes on the two parties, viewed after local Clifford transformations as fixing all surplus qubits to zero. Let $\epsilon$ be the probability the joint projection onto these two codes fails. A state of Schmidt rank seven and ordered squared spectrum $t$ obeys the computational-basis purity bound if
\[
 \epsilon\le1/2,\qquad
 14(1-\epsilon)^2\epsilon^2+\epsilon^4\le m(t)\epsilon,\qquad
 m(t)=\tfrac14\min_i\partial_i H(t). \tag{2}
\]
Here the sorted computational-basis purity polynomial is
\[
 H(t)=\sum_i t_i^4+14\sum_{i<j}t_i^2t_j^2+
 168\sum_{A\text{ a four-point affine plane in }\{0,\ldots,6\}}\prod_{i\in A}t_i.
\]
Under the binary labeling these are the four-subsets whose XOR is zero. To see the coefficients, local Clifford controlled-NOTs take the full-register computational Schmidt state to a single register with nonnegative entries $\sqrt{t_i}$ and fixed auxiliary zeros. The affine-cube formula in the companion then counts constant maps once per point, rank-one maps fourteen times per line, and rank-two maps 168 times per four-plane. No injective affine three-cube can fit on seven points.

The unnormalized projection to the two codes has squared Schmidt coefficients $s_i\le t_i$ by the min–max characterization of singular values under left and right orthogonal projection. Their sum is $1-\epsilon$. The exact rank-seven, local-dimension-eight comparison bounds the projected state's purity by $H(s)$, by homogeneity (zero eigenvalues are allowed). Every monomial of $H$ has degree four and a nonnegative coefficient. For such a monomial $M$, $M(t)-M(s)\ge\frac14\sum_i (t_i-s_i)\partial_i M(t)$ because $1-\prod_{j=1}^4z_j\ge\sum_{j=1}^4(1-z_j)/4$ for $0\le z_j\le1$. Thus $H(t)-H(s)\ge m(t)\epsilon$. The stabilizer-code inequality (F1) in the companion proves (2). [Exact local-dimension-eight result and rational dual certificates](https://github.com/jh005479-sudo/open-math-agents/tree/610d64e5a94840694f91f99215e273154479692f/research-previews/physics/stabilizer-renyi-entropy-schmidt-rank-seven)

For $\tau\le t_5$, $m(t)\ge120\tau^3$. For each of the first six indices its fourth-power term contributes $\tau^3$, its five large partners in the pair term contribute $35\tau^3$, and two four-planes contained within the first six contribute $84\tau^3$. The last index belongs to four four-planes supported otherwise on the first six, contributing $168\tau^3$. Since $14(1-\epsilon)^2+\epsilon^2\le14$ for $0\le\epsilon\le1$, it suffices in (2) that $\epsilon\le(60/7)\tau^3$; this is less than $1/2$ since $\tau\le1/6$.

## Recovering a stabilizer basis from small anticommuting Pauli mass

By Sierant's Lemma 1 and padding, a violation would give a single-register positive matrix $N=V\operatorname{diag}(\sqrt{t})V^*$ such that the normalized bipartite state obtained by vectorizing $N$ has purity exceeding $H(t)$. Put $C=N^2$, a positive trace-one matrix of rank seven, $d=2^n$, $q=4/d$, $c_P=\operatorname{Tr}(PC)$ for Hermitian Pauli representatives $P$, and $f=t_6$. Write $e=\Delta_d(C)/d$ for Sierant's Pauli sum-of-squares defect. His Proposition 2, Theorem 7 and Eq. (175) give
\[
 0\le e < 168\,[Z(C)-Z_{\rm CB}(t)],\qquad
 Z(C)=q^{-1}\operatorname{Tr}(\Pi_{\rm F}\Lambda^4 C).
\]
Here $42dq=168$ and the ordered seven-point comparator attains the intermediate bounds. Our previous 210 coefficient certificates give $Z(C)-Z_{\rm CB}(t)\le\tfrac{f}{2}[f(a+b)(b+c)+ace']$, where $a,b,c,e'$ are the first, second, third and sixth ordered gaps. Every gap is at most one, $a+b\le1$, $b+c\le1$, and $f\le1$. In particular $e<168f$. [Sierant, Eqs. (42), (46), (104), (175) and Theorem 7](https://arxiv.org/html/2609.13106v2) · [Prior universal seven-frame polynomial bound](https://github.com/jh005479-sudo/open-math-agents/tree/610d64e5a94840694f91f99215e273154479692f/research-previews/physics/stabilizer-renyi-entropy-schmidt-rank-seven)

For each Pauli set $b_P=\|[C,P]\|_{\rm HS}^2$. Orthogonality of the Hermitian Pauli basis gives $b_P=(4/d)\sum_{Q:\,PQ=-QP} c_Q^2$. Sierant's Eq. (104) gives $e\ge(4/d^2)\sum_{\{P,Q\}:PQ=-QP}c_P^2c_Q^2$, with unordered pairs. It follows that
\[
              d^{-1}\sum_P c_P^2 b_P\le2e .
\]
For a parameter $c_0>0$ call a Pauli good if $b_P\le c_0$. Labels that are not good carry squared Hilbert–Schmidt mass at most $2e/c_0$, where the mass of a label is $c_P^2/d$.

Assume $c_0<1/294$. The binary span of the good labels has symplectic rank at most four, where the alternating pairing is the Pauli commutation form. To verify this, if the rank were at least six, choose six **original good** labels with a nonsingular $6\times6$ commutation matrix. One can first select a nonorthogonal pair of good vectors. Project every original generator symplectically onto its orthogonal complement and select another nonorthogonal pair as long as the remaining rank is positive. The orthogonalized pairs form nondegenerate blocks, and at each step the chosen original vectors span the same subspace as the orthogonalized ones. Use these six original good Paulis for the following twirl, the uniform average of their conjugations and products. It removes precisely those coefficients anticommuting with at least one of the six. Thus $\|C-C'\|_{\rm HS}^2\le6c_0/4$ for the averaged matrix $C'$. In a symplectic basis of this nondegenerate six-dimensional label space the corresponding operators are three commuting pairs of anticommuting Pauli generators. Equivalently a Clifford sends their algebra to the full matrix algebra on three physical qubits, tensored with identity. Every eigenvalue of its commutant is repeated at least eight times. The first and eighth eigenvalues of $C'$ coincide, whereas those of $C$ differ by at least $1/7$ because $C$ has trace one and rank seven. Weyl's inequality gives $1/7\le2\|C-C'\|_{\rm op}\le2\sqrt{6c_0/4}$, impossible. [Binary symplectic representation of Clifford operations](https://arxiv.org/abs/quant-ph/0304125)

Choose at most four original good generators spanning a maximal nondegenerate subspace $W$ of the good span. Inside that span, $W^\perp$ is its radical, hence is isotropic. Complete the radical to a maximal commuting Pauli subgroup and let $C_0$ be the dephasing of $C$ in a common stabilizer eigenbasis. Any coefficient outside the subgroup belongs to a bad Pauli or anticommutes with a chosen generator. The same union bound gives
\[
               \|C-C_0\|_{\rm HS}^2\le c_0+2e/c_0 .
\]
This argument uses rank seven and the trace normalization. It puts no spectral simplicity assumption on $C$.

## Six large labels determine an eight-dimensional code

Take $c_0=\sqrt{336 f}$ and $r=\sqrt{2c_0}$. We then have $\|C-C_0\|_{\rm HS}\le r$. Assign the ordered eigenvalues $t_0,\ldots,t_6,0,\ldots$ of $C$ to the stabilizer-basis labels in descending order of the diagonal entries of $C_0$ to obtain $C_*$. Hoffman–Wielandt, or the doubly stochastic matrix of squared overlaps of the two eigenbases followed by the rearrangement inequality, gives $\|C_0-C_*\|_{\rm HS}\le r$. As $C$ and $C_*$ each have rank seven, $\|C-C_*\|_1\le2\sqrt{14}\,r$. Ties can be resolved in any order.

On the positive trace-one cone,
\[
                         |Z(C)-Z(B)|\le\tfrac16\|C-B\|_1. \tag{3}
\]
Indeed polarize the fourth exterior power trace into a symmetric four-linear form. On four positive rank-one matrices $|v_i\rangle\langle v_i|$ it equals $\|\Pi_{\rm F}(v_1\wedge\cdots\wedge v_4)\|^2/(24q)$. The wedge uses the convention that orthonormal vectors have unit wedge. For unit $v_i$ its norm is at most one by the Gram determinant inequality, and every nonzero such wedge is proportional to an orthonormal wedge. Sierant's rank-seven compression, applied on its four-dimensional span, bounds the squared projection by $q$ times the wedge norm squared. Positive spectral decompositions therefore bound the polarized form by $1/24$ on positive trace-one inputs and by $\|J\|_1/24$ when one input is a signed Hermitian $J$. Telescoping four arguments proves (3).

Suppose the first six selected labels fail to lie in an affine binary three-space in that stabilizer basis. They can then contain at most one four-plane: two distinct four-planes on six labels must intersect in two, and their union is the whole set of six in the affine three-space they span. The ordered labels $0,\ldots,5$ contain three four-planes. For diagonal inputs $Z$ sums the products of the four weights over internal affine four-planes. In the expansion in the first six nonnegative spectral gaps (including the bottom weight $t_5$), every coefficient for an arbitrary placement is at most the ordered coefficient. This is the earlier all-dimension certificate restricted to cutoffs at most six, equivalently the rank-six matching-polytope bound at its individual cutoffs. The coefficient of $t_5^4$ in this expansion counts four-planes; the loss relative to the comparator is at least $\tau^4$ whenever $\tau\le t_5$. This step remains valid for degenerate weights, since the bottom term is still positive and the other differences are nonnegative. Adding the seventh label can increase $Z(C_*)$ by at most $f\sum_{i<j<k\le5}t_i t_j t_k\le f/6$. Adding it to the ordered comparator only increases the sum. Hence $Z_{\rm CB}(t)-Z(C_*)\ge\tau^4-f/6$. This contradicts (3) and $Z(C)>Z_{\rm CB}(t)$ as soon as
\[
                     (\sqrt{14}/3)r + f/6 < \tau^4 .
\]

The first six labels consequently lie inside an affine binary three-space in the recovered stabilizer basis. Its span is a three-logical-qubit stabilizer code $K$. The spectral ordering of $C_0$ and Weyl's inequality give $\operatorname{Tr}((I-P_K)C)\le f+6r$: the six diagonal entries sum to at least $\sum_{i=0}^5(t_i-r)$, and the trace on these labels agrees with the dephased trace. The reduced states of the normalized vectorization of $N$ are $C$ and its transpose. Its probability of falling outside $K\otimes\overline K$ is at most $2(f+6r)$ by the union bound (interchange the factors for the other vectorization convention). The seventh eigenvector can be inside, outside, or partially inside $K$. Apply (2) directly to that joint pure state.

Altogether the calculation proves optimality whenever $\tau\le t_5$, $c_0=\sqrt{336 f}<1/294$, $r=\sqrt{2c_0}$ and
\[
    (\sqrt{14}/3)r+f/6<\tau^4,\qquad 2(f+6r)\le (60/7)\tau^3. \tag{4}
\]
For (1), take $\tau=t_5\le1/6$: $(336f)^{1/4}\le\tau^4/2$. Thus $c_0\le\tau^8/4<1/294$, $r\le\tau^4/\sqrt2$, and $(\sqrt{14}/3)r\le(\sqrt7/3)\tau^4<(9/10)\tau^4$. Also $f\le\tau^4/5376$, proving the first test in (4). Finally $2(f+6r)\le(2/5376+6\sqrt2)\tau^4<(60/7)\tau^3$ using $\tau\le1/6$. This contradicts the hypothetical violation and proves (1) simultaneously for every local dimension.

The analytic argument imports Sierant's stated theorems and the linked exact coefficient certificates. The companion checker tests their finite combinatorial uses here, the cube estimate, the scalar constants and stabilizer-purity examples. The full unrestricted spectral problem remains open.

## Replay

Run `python3 -I check.py` with Python 3.10 or newer. The standard-library verifier enumerates all 4,096 affine cube maps in the three-bit control, compares 376 exact state/code tests with direct fourth Pauli moments (including 130 saturations), enumerates all 8,008 six-label placements in four bits, and checks 768 individual Pauli commutators for seventh modes inside, outside and across the reference code. In the pinned mathlib checkout `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1, run `lake env lean /path/to/Cubes.lean`. The three supporting lemmas prove the relative four-factor loss inequality, the three-weight inequality on a nonzero binary plane, and the final scalar absorption of the higher-rank contributions. The operator, finite-geometry and spectral theorems are analytic.
