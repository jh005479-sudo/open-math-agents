# Two PPT stages on three and four locally rotation-covariant qubits

A quantum channel is entanglement breaking (EB) if it removes entanglement with every reference system. Equivalently, its normalized Choi state is separable across all input qubits versus all output qubits. A PPT channel has a positive partially transposed Choi state across that same cut. Independent rotation covariance here means covariance under every tensor product of one-qubit rotations. It permits arbitrary classical correlations between the sets of qubits on which the Pauli errors occur.

**Theorem.** On three or four qubits, the composition of any two PPT channels with independent rotation covariance in the same tensor decomposition is EB. For three qubits the Choi state of the composition is even fully separable across the six individual qubits. For four qubits full eight-party separability can fail. In both sizes a single such PPT channel can retain entanglement, so depth two is sharp.

**Three-qubit extension.** Fix the ambient three-qubit Pauli group. Allow each stage to choose its own Clifford-conjugated tensor decomposition and even to mix channels from different such decompositions, provided each component is PPT and independently rotation covariant in its chosen decomposition. Every two stages still compose to an EB channel. This extension asserts input-versus-output separability. The six-party conclusion above uses a common tensor decomposition.

The proposal asks about unrestricted PPT maps. OpenAI's September 2026 preprint reported a negative answer in dimension 10. This companion studies the remaining positive question for specified families of covariant channels in dimensions 8 and 16. Arbitrary binary Pauli laws at those dimensions and general Weyl laws remain outside this theorem. The argument combines a proof about Choi states with finite integer certificates. [OpenAI, Theorem 1.2](https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Entanglement-with-zero-distillable-secret-key-in-local-dimension-ten-September-27-2026/paper.pdf) · [Proposal #154988](https://github.com/lefttosolve2/open-math-agents/pull/154988)

## One-stage sharpness and the earlier separability assertion

Write $P=|\Phi_2\rangle\langle\Phi_2|$ for the normalized qubit Bell projector, $Q=I-P$, and order the three pairs as $A_iB_i$. Consider
\[
J=(3P^{\otimes3}+Q^{\otimes3})/30.
\]
It has trace one, its marginal on either side is $I/8$, and each pair is invariant under $U\otimes\bar U$. On transposing all three Bob qubits, $P$ becomes half the swap. On a simultaneous swap sector with exactly $k$ negative swaps, the eigenvalue of $240J^\Gamma$ is $3(-1)^k+3^k$. The four possibilities are $4,0,12,24$.

For a Hermitian three-qubit Pauli $W$ of weight $w$, its correlation $\operatorname{tr}(J(\bar W\otimes W))$ equals $(3+(-1)^w3^{3-w})/30$. For one pair the corresponding expectation in $P$ is one, and its trace on $Q$ is $3$ for the identity and $-1$ otherwise. Summing the absolute correlations, including the identity, gives $1+9/5+27/5+27/15=10$. A product state across the dimension-$d$ grouped partition has total at most $d$, by Cauchy–Schwarz and $\sum_W|\operatorname{tr}(\rho W)|^2=d\operatorname{tr}(\rho^2)\le d$ on each side. Convexity extends the bound to separable states. Here $10>8$. Tensoring $J$ with a completely depolarizing one-qubit Choi state gives a four-qubit PPT entangled example by partial trace.

Vollbrecht and Werner analyzed two independently twirled Werner pairs, including a grouped-separable extreme point requiring entangled vectors within Alice's and Bob's respective registers. Vollbrecht and Wolf subsequently exhibited grouped PPT entanglement for independent Werner and isotropic symmetries in local dimension at least three. Chruściński and Kossakowski's arXiv v3, Section IV, equations (97), (104)–(105), defines the full-transpose and all-isotropic conventions used here. The final sentence after (115) asserts that the grouped cut is separable whenever the grouped partial transpose is positive for all such invariant families. The explicit $d_{\rm local}=2$, $K=3$ state above shows that direction of that sentence fails in this case. This comparison concerns the specified sentence in the preprint. [Vollbrecht–Werner, Example 7](https://arxiv.org/pdf/quant-ph/0010095) · [Vollbrecht–Wolf, Section III](https://arxiv.org/pdf/quant-ph/0201103) · [Chruściński–Kossakowski, p. 8](https://arxiv.org/pdf/quant-ph/0601027v3#page=8)

Müller-Hermes established the two-stage theorem for arbitrary two-qubit Pauli-diagonal maps. Tomar used exact extreme-ray enumeration and twirled product certificates for other covariant classes, including specified two-factor representations of $SU(2)\times SU(2)$. Those are precedents for the proof method. The calculation below concerns three or four independent fundamental rotation factors, and in three qubits also allows different encoded frames. [Müller-Hermes, Theorem 6.3](https://arxiv.org/pdf/2006.14543#page=25) · [Tomar, Theorem 6.13](https://hexagonmath.org/pdf/2611.00387v1#page=30)

## The PPT polytope

A channel in the fixed-frame family has Choi state
\[
 Z_p^{-1}\sum_{T\subseteq[n]}p_T\bigotimes_{i=1}^n
 \begin{cases}Q,&i\in T,\\P,&i\notin T,\end{cases}
 \qquad Z_p=\sum_T3^{|T|}p_T,\quad p_T\ge0 .
\]
Indeed the one-site commuting algebra is spanned by $P,Q$, and independence of the rotations gives the tensor product of these algebras. Equivalently, $p_T/Z_p$ is the probability of each individual Pauli label of support $T$. The marginals are maximally mixed. Since $P^\Gamma=F/2$ and $Q^\Gamma=I-F/2$, positivity after grouped transpose is equivalent to the $2^n$ inequalities
\[
 \sum_T (-1)^{|s\setminus T|}3^{|s\cap T|}p_T\ge0 \qquad(s\subseteq[n]). \tag{1}
\]
The Pauli eigenvalue of the channel on any label of support $a$ is $\ell_a(p)/Z_p$, where
\[
 \ell_a(p)=\sum_T(-1)^{|a\cap T|}3^{|T\setminus a|}p_T.
\]
At an occupied error site, the three Pauli commutation signs sum to $3$ or $-1$ according as the tested label there is trivial or nontrivial. In particular $\ell_0=Z_p$. Composition multiplies normalized eigenvalues pointwise. Bilinearity reduces every claim about two fixed-frame inputs to all pairs of extreme points of the normalized polytope.

The verifier starts with the coordinate rays and clips by (1) one row at a time, keeping nonnegative rays and adding intersections of the new boundary with straddling edges. The affine section $Z_p=1$ is bounded and of dimension $2^n-1$ throughout, since $p_T=1$ strictly satisfies all inequalities after scaling. For two current vertices, the equalities tight at both define their smallest common face. They form an edge iff exactly these two vertices lie on that face. The checker intersects incidence bitsets to decide this condition. An edge in the section requires at least $2^n-2$ common active rows. With respective cut values $u>0>v$, a new positive ray is $u p_--v p_+$, reduced by its integer gcd. The active rows of the new ray are exactly the common active rows and the new cut. This procedure enumerates the extreme points, including nonsimple vertices. All arithmetic in the C++ checker is integral and its intermediate bounds are recorded in the source. A second C++ implementation decides adjacency by rank of the shared active constraints. It uses five prime fields with product larger than the Hadamard bound on the relevant minors. It obtains identical primitive ray sets using forward and reverse cut orders; the four-qubit rays also matched a separate integer enumeration entry by entry.

## Positive decompositions in a common frame

At one site, an isotropic channel with multiplier $+1/3$ or $-1/3$ is EB. It can measure a uniformly random Pauli axis and prepare the same or the opposite measured eigenstate. Independent products of these endpoint channels are fully separable across the $2n$ individual Choi parties. Conversely, twirling any product state of the $2n$ individual parties yields a product of single-site isotropic states. Each single-site multiplier is in $[-1/3,1/3]$: the Bell overlap for a product of qubit states lies in $[0,1/2]$, and the multiplier is $(4\,\operatorname{tr}(P\rho)-1)/3$. Thus the convex hull of endpoint products is exactly the fully separable part of the invariant family.

For a pair $p,q$ define the integer Walsh transform
\[
 D_s=\sum_a(-1)^{|s\cap a|}3^{|a|}\ell_a(p)\ell_a(q).
\]
The unique signed coefficients of the product endpoints are $D_s/(2^n Z_p Z_q)$. This follows by inverting the binary characters: the endpoint with sign mask $s$ acts on support $a$ by $(-1)^{|s\cap a|}/3^{|a|}$. Hence nonnegative $D$ proves full individual separability.

For grouped separability use an additional set of EB channels. A symmetric binary zero-diagonal matrix $G$ determines a maximal commuting Pauli subgroup with labels $(x,Gx)$. Dephasing in its common rank-one eigenbasis is EB. A Pauli correction with label $(0,b)$ multiplies its retained channel eigenvalues by $(-1)^{b\cdot x}$, and all other eigenvalues vanish. Twirling by independent one-qubit Cliffords preserves EB and averages each support uniformly. The rescaled multiplier on $a$ is therefore
\[
 m_a=\sum_{x:\ \operatorname{supp}(x,Gx)=a}(-1)^{b\cdot x}.
\]
Here the support takes the bitwise OR of $x$ and $Gx$. Put $g_s=\sum_a(-1)^{|s\cap a|}m_a$. If $D-\alpha g\ge0$ entrywise for $\alpha\ge0$, the graph channel gets weight $\alpha/(Z_pZ_q)$ and the remaining endpoint weights are $(D_s-\alpha g_s)/(2^nZ_pZ_q)$. They sum to one since $\sum_sg_s=2^n$. The residual test chooses the maximum of $D_s/g_s$ over $D_s<0$, requiring $g_s<0$ at each such entry, then checks every inequality by cross-multiplication.

| Qubits | PPT vertices | Unordered pairs | Product endpoint mixtures | Pairs needing one extra graph channel |
|---:|---:|---:|---:|---:|
| 3 | 24 | 300 | 300 | 0 |
| 4 | 2,818 | 3,971,971 | 3,967,237 | 4,734 |

All pairs are checked directly. There are 25 and 149 distinct graph profiles respectively. The one-graph description is per pair of vertices. Mixtures of vertex pairs give the assertion for arbitrary inputs.

For an explicit four-qubit distinction, in binary mask order take
\[
 p=(9,0,0,0,0,3,0,0,0,0,3,0,0,0,0,1),\qquad
 q=(3,3,3,0,3,0,0,0,3,0,0,0,0,0,0,1).
\]
Both are PPT, and the unique endpoint coefficient at sign mask $3$ is $-1/20$. The composite is grouped-separable, yet fails full eight-party separability.

## Three qubits with different Clifford frames

Write $V=\mathbb F_2^6$ with its nondegenerate Pauli commutation pairing $[\, ,\, ]$. For 22 of the 24 fixed-frame PPT vertices, the verifier gives a positive sum of independent single-site Clifford twirls of uniform laws on translates of two-dimensional isotropic subspaces $U\subset V$. Each term lists two independent commuting generators, a translate, and a positive integer coefficient. Its mass at a support $T$ is counted from the four affine labels. The sums exactly reproduce the raw support probabilities $3^{|T|}p_T$ up to the displayed scale. The 22 listed rays and the two exceptions below are distinct and verified to meet seven independent inequalities with equality. Rank seven modulo 101 gives rank at least seven over the rationals. The 24-vertex count proves coverage.

Every such plane component composes to EB with **any** PPT channel diagonal in the common ambient Pauli basis. Averaging over the four Paulis dephases the two commuting syndromes, leaving four two-dimensional input sectors. Fix a sector and let the other channel act on it. Each Pauli error sends the sector into a unique output syndrome, so the output is block diagonal on syndrome sectors. Compression to any input and output pair is a completely positive map between qubits. Its output transpose is also completely positive: encode the input, apply the globally output-transposed PPT channel, and then compress using the complex conjugate of the output isometry. Its Choi matrix is a two-qubit PPT operator, hence separable, including after rescaling any nonzero branch. Summing these EB branches, with the classical syndrome labels and fixed Pauli corrections, gives an EB map. The two channels commute as Pauli convolutions, so the argument applies on either side. Conjugating an isotropic plane by any Clifford gives another isotropic plane. The qubit separability step is the Peres–Horodecki theorem, and the use of stabilizer measurement conditioning for PPT Pauli laws has earlier precedent. [Horodecki, Horodecki and Horodecki](https://arxiv.org/abs/quant-ph/9605038) · [Kitzinger, Eisert and Kunjwal, proof of Theorem 2(v)](https://arxiv.org/html/2611.34872v1)

It remains to compose the exceptional rays, with raw arrays $(3,0,0,0,0,0,0,1)$ and $(6,3,3,0,3,0,0,1)$. Their multipliers are $h(w)=(15,-3,3,1)_w/15$ and $(-1)^w h(w)$ for Pauli weight $w$. After conjugating the first frame back to standard, the second frame is an unordered orthogonal direct sum of three nondegenerate symplectic planes. The weight $w'(a)$ is the number of planes on which the projection of $a$ is nonzero. To enumerate all frames list all nondegenerate planes $\{0,u,v,u+v\}$ with $[u,v]=1$, select two orthogonal ones, then take the orthogonal complement as the third and order the triple. The program checks all 1,120 triples without taking quotient orbits.

For each maximal isotropic $L$ (a stabilizer basis), put $r_a=h(w(a))h(w'(a))$ on its seven nonzero elements and define
\[
 b_L=-\frac1{15}\min_{\chi\in\widehat L}
            \sum_{a\in L\setminus\{0\}}r_a\chi(a).
\]
The minimum is nonpositive by averaging characters. There are 135 spaces $L$, each nonzero Pauli label belonging to exactly 15. If $\sum_L b_L\le1$, choose $t_L\ge b_L$ summing to one. For every character on $L$, give the corresponding corrected dephasing channel weight
\[
 \frac18\left(t_L+\frac{1}{15}\sum_{a\in L\setminus\{0\}}r_a\chi(a)\right).
\]
These weights are nonnegative and sum to one. Character orthogonality gives eigenvalue $r_a/15$ from each $L$ containing $a$, and zero from the other spaces. Thus the channels realize all desired multipliers. All characters arise by a Pauli correction because the ambient pairing is nondegenerate.

The parity of Pauli weight on a single site, as a function of the two label bits $(x,z)$, is $x+z+xz$ over $\mathbb F_2$. Its polar form is the site symplectic form. Consequently both $w\bmod 2$ and $w'\bmod 2$ restrict linearly on every isotropic $L$. Switching either exceptional ray multiplies $r_a$ on $L$ by a character and permutes the minimization in $b_L$. This proves the same bound for all four exceptional pairings. The exact verifier finds
\[
 \max_{\text{1,120 frames}}\ \sum_L b_L=2631/3375<1.
\]
Bilinearity now permits any convex mixture of the allowed PPT components at either stage.

## Replay and verification scope

Run the following locally with a C++20 compiler and Python 3.10 or later. Both Python scripts use only the standard library. The C++ run enumerates the complete two fixed-frame polytopes and checks every pair of vertices. The supplementary Python tests verify the plane and character certificates and compare the two explicit examples with unreduced Choi matrices or full Pauli-label arrays.

```sh
c++ -std=c++20 -O2 -Wall -Wextra -Werror check.cpp -o check
./check
c++ -std=c++20 -O2 -Wall -Wextra -Werror rank.cpp -o rank
./rank > rays.txt
python3 -I examples.py
python3 -I frames.py
```

The recorded C++ run took 0.64 seconds with 6.9 MB maximum resident memory. The three-qubit frame verifier took 0.96 seconds with 18 MB. In the pinned mathlib checkout, run `lake env lean /path/to/TwoStages.lean`. Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` uses Lean 4.33.1. The three Lean lemmas cover the scalar Cauchy–Schwarz correlation bound, normalization of the graph and residual weights, and cross-multiplied residual positivity. The physical equivalences and finite exhaustiveness arguments are in the manuscript and accompanying code. The present contribution is an analytic and computational research preview.
