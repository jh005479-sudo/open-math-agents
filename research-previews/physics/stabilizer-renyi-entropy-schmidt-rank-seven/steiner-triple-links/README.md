# A stabilizer direction in a Schmidt two-plane suffices for rank-seven optimality

For a bipartite state of Schmidt rank seven, suppose that the **leading Schmidt vector on each side is a stabilizer state**. The other six Schmidt vectors can be arbitrary in registers of any size. The state's stabilizer purity is bounded above by the purity of the ordered computational-basis state with the same Schmidt coefficients. The latter attains the bound within this restricted class of Schmidt frames. The unrestricted optimization still includes placements whose leading vectors are not stabilizer states. More generally, on each side consider the two planes spanned by Schmidt vectors $01$ and $02$ separately, in decreasing spectral order from index zero. For each pair either of the following conditions suffices.

* Its two-plane contains a stabilizer state. The state can be a linear combination of the two displayed Schmidt vectors.
* The span of its five complementary Schmidt vectors is a coordinate subspace in a common stabilizer basis. The five labels can have arbitrary binary affine span and the other two vectors can have arbitrary support.

These alternatives may be combined separately for the two pairs and the two parties. The two earlier eight-dimensional code placement criteria can also be used for any of the four tests. In a degenerate Schmidt space one qualifying ordered representation suffices. The question of optimality for arbitrary pairs and arbitrary five-planes in larger registers remains open. [Problem #159552](https://github.com/lefttosolve2/open-math-agents/pull/159552) · [Earlier seven-frame reduction and certificates](https://github.com/jh005479-sudo/open-math-agents/tree/610d64e5a94840694f91f99215e273154479692f/research-previews/physics/stabilizer-renyi-entropy-schmidt-rank-seven)

## The all-dimension incidence bound

Let $H$ have orthonormal basis indexed by $G=\mathbb F_2^n$, and write $d=2^n$, $q=4/d$. Use the normalized exterior basis, so wedges of distinct orthonormal vectors have norm one. For each two-dimensional binary linear subspace $D$, let $S_D$ be Sierant's real sum of the oriented unit wedges on the affine four-point planes parallel to $D$. With the computational labels in increasing binary order, every plane coefficient is $+1$. His antisymmetric stabilizer projector satisfies $\Pi_{\rm F}/q=\sum_D |S_D\rangle\langle S_D|$. The operator is invariant under four copies of a Clifford unitary. These are results from his decomposition, not assumptions on the competing Schmidt frames. [Sierant, Corollary 2 and Appendix C](https://arxiv.org/html/2609.13106v2#A3.SS1)

Let $u,v$ be any orthonormal pair, $W$ a perpendicular $k$-plane with orthonormal basis $w_1,\ldots,w_k$, and define its normalized link
$$
L(u,v;W)=q^{-1}\sum_{a<b}\|\Pi_{\rm F}(u\wedge v\wedge w_a\wedge w_b)\|^2.
$$
This depends only on the pair subspace and $W$. The following sharp estimate treats every $k$:
$$
L(u,v;W)\le\lfloor k/2\rfloor
$$
whenever the pair contains a stabilizer state or $W$ is a coordinate subspace in a stabilizer basis. The integer is attained whenever one can choose $k$ complementary labels in coordinate pairs of common nonzero difference, with a single unmatched label if $k$ is odd. In particular it is sharp at $k=5$ already for $d=8$.

### When the pair contains a stabilizer state

Use Clifford invariance and a unitary change within the pair to take $u=e_0$. For each $D$, exactly one coset of $D$ contains label $0$. Contracting $S_D$ by $e_0$ leaves a single coordinate triple $T=D\setminus\{0\}$, up to sign. These triples form a Steiner triple system on $G\setminus\{0\}$: through any two distinct labels $i,j$ there is exactly one triple, completed by $i+j$. Thus the normalized four-form expression with its first entry $e_0$ becomes the diagonal projector $Q$ onto the coordinate three-forms of these triples. Setting $S=W\oplus\operatorname{span}(v)$ gives
$$
L(e_0,v;W)=\operatorname{Tr}(Q P_{\Lambda^3 S})-
               \operatorname{Tr}(Q P_{\Lambda^3 W}).
$$
Indeed $\Lambda^3 S=\Lambda^3 W\oplus (v\wedge\Lambda^2 W)$ orthogonally, with the evident interpretation when $k<3$.

For any $r$-plane $U$ in the coordinate space on $G\setminus\{0\}$, choose an orthonormal basis and let $x_U$ be its unit volume $r$-form. Draw an $r$-set $X$ of coordinates with probability $|\langle e_X,x_U\rangle|^2$. This is the projection determinantal measure of $U$. For a fixed coordinate triple $T$, the inclusion probability equals $\langle e_T,P_{\Lambda^3 U} e_T\rangle$. One verification is to contract the volume by the three orthonormal coordinate vectors: its squared norm is the sum of the squared minors on supersets of $T$, and is also the Gram determinant of the three coordinate vectors projected to $U$, by the exterior inner-product formula. For $r<3$ both sides vanish. Consequently each trace above equals the expected number $N(X)$ of triples entirely in $X$. [Lyons, *Determinantal Probability Measures*, §§5–6](https://rdlyons.pages.iu.edu/pdf/bases.pdf)

The elementary one-rank comparison below also proves the required expectation bound without building a coupling. Put $x=x_W$, $y=v\wedge x$ and $c=\lfloor k/2\rfloor$. Removing one label from a $(k+1)$-set destroys at most $c$ triples: the other two vertices of each destroyed triple form disjoint pairs among the $k$ remaining labels. For an integer $j\ge1$, let $B$ consist of the $(k+1)$-sets with at least $j+c$ triples and $A$ of the $k$-sets with at least $j$ triples. Every size-$k$ predecessor of a member of $B$ is in $A$. Writing $P_A,P_B$ for the corresponding coordinate projections on exterior forms gives
$$
P_B y=P_B(v\wedge P_Ax),\qquad
\|P_B y\|^2\le\|P_Ax\|^2.
$$
Exterior multiplication by a unit vector is a contraction, as seen by splitting into components containing or perpendicular to that vector. These norms are the two tail probabilities of the determinantal laws. Summing over $j\ge1$ gives $\mathbb E_S[(N-c)_+]\le\mathbb E_W N$, hence $\mathbb E_S N-\mathbb E_W N\le c$. This proves the bound. Equivalently, Lyons's monotone coupling of the two nested projection measures adds exactly one coordinate and reaches the same conclusion from the matching at that coordinate. [Lyons, Theorem 6.2](https://rdlyons.pages.iu.edu/pdf/bases.pdf)

### When the complementary plane is a coordinate subspace

Choose a Clifford basis in which $W$ is the span of a set $B$ of $k$ distinct labels; any orthonormal basis of that same subspace gives the same link. Expand $u\wedge v=\sum_{i<j}\xi_{ij}e_i\wedge e_j$, supported on pairs outside $B$. For distinct $a,b\in B$ and each direction $D$, at most one coset of $D$ contains $a,b$. Its remaining pair $i,j$ must have $i+j=a+b$. Conversely four distinct labels with these equal sums form an affine plane and occur for one $D$. This removes all interference terms, giving
$$
L(u,v;W)=\sum_{i<j}|\xi_{ij}|^2
     \#\{\{a,b\}\subset B:a+b=i+j\}\le\lfloor k/2\rfloor.
$$
For a fixed nonzero binary difference, the counted pairs are disjoint and $\sum_{i<j}|\xi_{ij}|^2=1$.

## Applying the bound at Schmidt rank seven

In the single-register reduction use Sierant's $M$ with its seven nonzero Schmidt coefficients in decreasing order, and let $F_{\rm CB}$ be the ordered computational-basis purity. Lemma 1, Proposition 2, Theorem 7 and equation (46) bound the single-register gain by $42d[c_{\rm F}(V M^2 V^*)-c_{\rm F}(M^2)]$. In the expansion in nonnegative ordered spectral gaps there are 210 monomials. The previous exact coefficient certificates bound 205 of them for every frame using the previously known marginal and five-plane inequalities. The remaining five coefficients are all bounded by the ordered computational-basis coefficients after adding just the two rows $L(u_0,u_1;W_{01})\le2$ and $L(u_0,u_2;W_{02})\le2$, where $W_{ab}$ is the span of the other five vectors. The present two placement conditions each establish such a row. With both rows on each side, equation (25) and Cauchy–Schwarz in Sierant's Lemma 1 bound the physical purity by the geometric mean of the two single-register purities, hence by $F_{\rm CB}$. Conjugating one frame and padding unequal local registers by zero qubits preserve the placement conditions. [Sierant, §§III–V](https://arxiv.org/html/2609.13106v2) · [Seven-frame certificates](https://github.com/jh005479-sudo/open-math-agents/tree/610d64e5a94840694f91f99215e273154479692f/research-previews/physics/stabilizer-renyi-entropy-schmidt-rank-seven) · [Eight-dimensional placement criteria](https://github.com/jh005479-sudo/open-math-agents/tree/a930608c5af53da7537c9f379d073a480addae68/research-previews/physics/stabilizer-renyi-entropy-schmidt-rank-seven/code-placement)

## A strict purity gap for almost every frame with a fixed stabilizer direction

Keep the leading Schmidt vector fixed to a stabilizer state on each side, and use a local Clifford basis to put it at $e_0$. Write $U$ for an isometry onto the span $S$ of the six remaining Schmidt vectors. In the link for pair $01$, the determinantal calculation uses this same six-plane. The tail inequality gives the more precise deficit
$$
2-L(e_0,u_1;W_{01})\ge \mathbb E_S[(2-N)_+].
$$
Indeed $\mathbb E_S(N-2)_+\le\mathbb E_W N$ and $N=(N-2)_++2-(2-N)_+$. For any nonzero binary linear functional $a$, the affine hyperplane $B_a=\{x:a(x)=1\}$ contains no Steiner triple. If the sampled six-set lies in $B_a$, the deficit contribution is two. By Cauchy–Binet this event has probability $\det(U^*P_{B_a}U)$, the sum of the squared six-minors on $B_a$. Define $D$ as the maximum of these determinants. Then $2-L_{01}\ge2D$.

In the ordered gap calculation put $t_i=\mu_i^2$, $\delta_j=t_{j-1}-t_j$ for $1\le j\le6$, and $\delta_7=t_6$. The coefficient of $\delta_2^2\delta_7^2$ in $c_{\rm F}/q$ is exactly $L_{01}$. Its four cutoffs are $(2,2,7,7)$, which force inclusion of the pair $01$, and the two duplicate factorials cancel the four admissible orderings. The cutoffs $(1,2,7,7)$ likewise give exactly $L_{01}$, and $(1,3,7,7)$ give $L_{01}+L_{02}$, because the second label can be one or two. The corresponding computational link values are both two. The six-plane $S$ and its determinant test are the same for both pairs. All remaining coefficients obey their ordinary computational upper bounds. Applying the single-register comparison and then the arithmetic–geometric mean upper bound to the two nonnegative single-register values yields the physical purity deficit
$$
F_{\rm CB}-F_2(\psi)\ge
168(D_A+D_B)(\delta_2^2+\delta_1\delta_2+2\delta_1\delta_3)\delta_7^2.
$$
Here $D_A,D_B$ can be computed in the actual local registers. Padding one register by zero qubits preserves the original hyperplane test by extending the functional trivially, which is sufficient for the same estimate.

For $d\ge16$, $B_a$ has at least six coordinates. The determinant is positive for Haar-almost every six-frame perpendicular to $e_0$: some fixed six-row minor in $B_a$ is a nonzero polynomial on frames, as seen by choosing those very coordinate vectors; equivalently a Gaussian matrix on $e_0^\perp$ has a nonsingular submatrix on those six rows almost surely and orthonormalization preserves its rank. This gives a pointwise strict bound whenever the displayed gap factor is positive.

**All positive rank-seven spectra also have strict inequality for almost every choice of the six other vectors in dimension $d\ge16$.** The coefficient of $\delta_7^4$ in the normalized overlap is the sum $B$ of all 35 normalized four-form weights. At the ordered computational frame $B=7$. In every frame $B\le7$ by summing the 21 five-plane inequalities from the first manuscript; each weight is counted three times. Thus the single-register deficit is at least $168(7-B)\delta_7^4$ when the leading vector is fixed to a stabilizer.

To compute its mean for the fixed-anchor Haar ensemble, put $m=(d-1)(d-2)/6$, the number of binary two-dimensional directions. The trace of the normalized plane operator on coordinate four-forms containing $e_0$ is $m$, one for each plane through zero. Its trace on coordinate four-forms excluding $e_0$ is $m(d/4-1)$. Averaging a decomposable wedge of random nonleading columns gives the normalized identity on its exterior power of $e_0^\perp$. This follows already from coordinate phase and permutation invariance: phases remove off-diagonal entries and permutations equalize all diagonal entries, with trace one. The expected normalized overlap of any specified four columns is then $m/\binom{d-1}{3}=1/(d-3)$ if it contains the anchor, and $m(d/4-1)/\binom{d-1}{4}=1/(d-3)$ otherwise. Therefore
$$
\mathbb E B=35/(d-3).
$$
In dimension $d\ge16$ this is strictly below seven. The function $7-B$ is a nonnegative, nonzero real-analytic function of the orthonormal frame on the connected unitary group $U(d-1)$ and its zero locus has Haar measure zero. This last step uses the usual zero-set theorem in real-analytic charts, with Haar measure locally absolutely continuous. [Mityagin, *The Zero Set of a Real Analytic Function*](https://arxiv.org/abs/1512.07276)

Since $\delta_7>0$, almost every frame on this side gives strict physical purity loss whenever the fixed opposite frame obeys one of the stated optimality criteria for both its leading pairs. More quantitatively, the physical deficit averaged over this single random side is at least
$$
84\left(7-\frac{35}{d-3}\right)\delta_7^4,
$$
by the same arithmetic–geometric mean comparison. The mean contributions from both sides add when both marginal frame laws have this distribution. The pointwise hyperplane bound and the $\delta_7^4$ term come from different coefficients and may also be added.

## An ensemble bound without a stabilizer assumption on the leading vector

On either side, fix **any** unit vector $u$, possibly a nonstabilizer, and choose the six remaining columns uniformly among orthonormal frames in $u^\perp$. For this ensemble let $Z=c_{\rm F}(VM^2V^*)/q$ be the weighted overlap, $Z_0=c_{\rm F}(M^2)/q$ its reference, and $e_4(t)=\sum_{|A|=4}\prod_{i\in A}t_i$. Then
$$
\mathbb E[Z\mid u]=e_4(t)/(d-3),\qquad Z_0\ge e_4(t)/5.
$$
To verify the first identity, let $N_u$ be the number operator of the one-particle projection $|u\rangle\langle u|$ on four-forms, which projects onto the four-forms containing $u$. Matrix elements of a one-particle operator between coordinate four-forms vanish unless their four-sets differ in at most one slot. Distinct cosets in $S_D$ are disjoint. Therefore $\langle S_D,N_uS_D\rangle=\sum_{A\parallel D}\sum_{i\in A}|u_i|^2=1$ for each $D$. The two trace fractions used above consequently hold relative to this arbitrary $u$. Haar phase and permutation invariance in an orthonormal basis of $u^\perp$ gives the same $1/(d-3)$ for every four-set of columns. Summing with the nonnegative spectral weights proves the first formula. For the second, randomly permute the seven computational Schmidt labels in a three-qubit register. Exactly seven of the 35 coordinate four-sets have normalized overlap one, giving mean weighted overlap $e_4(t)/5$. The earlier eight-dimensional coefficientwise **overlap** theorem shows that the ordered computational overlap bounds each permuted overlap, before the passage to stabilizer purity.

Let the local register dimensions be $d_A,d_B$, and assume the specified conditional Haar distribution on the remaining six vectors of each side. The two leading vectors may have any joint distribution. The two frame draws need not be independent as long as each conditional marginal given its own leading vector has the specified law. For the physical purity this implies
$$
\Pr\{F_2(\psi)>F_{\rm CB}\}\le
\frac52\left[\frac{1}{d_A-3}+\frac{1}{d_B-3}\right].
$$
Indeed the single-register gain is at most $168(Z-Z_0)$ in each register. The arithmetic–geometric mean bound for the physical purity implies that a gain requires $Z_A+Z_B>2Z_0$. Markov's inequality and the two mean formulas give the displayed bound. For unequal register sizes, the normalized overlap is preserved on padding: the coordinate code has exactly its original affine planes in the normalized plane sum, and the other directions give zero on four columns from that code. This justifies using the original local dimensions. At equal dimension the bound is $5/(d-3)$. It constrains the frequency of possible counterexamples in this ensemble. It does not establish pointwise optimality for unrestricted frames.

## Exact replay

Run `python3 -B check.py` with a standard Python 3 interpreter. The checker evaluates the four-form plane sums on rational collective frames and compares them directly to the difference of the five- and six-coordinate determinantal expectations. It also tests the complementary coordinate-plane formula and the sharp odd-size matching ceiling. In both dense four-qubit examples, the checker exhausts the 255 nonidentity projective Pauli labels to verify that neither the pair nor the complementary five-plane is contained in an eight-dimensional stabilizer code. The direct normalized links are $38914/50625$ and $9793/14641$. A separate six-mode example with nonzero hyperplane determinant checks the strict deficit. The general argument is analytic.


`Lines.lean` verifies three supporting steps: the cardinality ceiling for a matching, the expected lower-tail deficit from a tail inequality, and the two rational identities for the conditional trace fractions. Replay with `lake env lean -j 1 Lines.lean` and Lean 4.33.1, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The determinantal model, Haar and stabilizer-purity arguments are in the manuscript.
