# Two-stage loss of high-dimensional PPT entanglement under arbitrary intermediate processing

A channel can retain entanglement involving many local levels in a single use while two uses destroy all entanglement with a reference, whatever deterministic quantum operation is inserted between them. We prove this for Piani and Mora's family whose error is either the identity on every site or a uniformly random nonidentity error at every site. They generalized Ishizaka's earlier two-site construction to arbitrary site counts, calculated the family's PPT interval, and established its one-stage entanglement in the relevant multisite cases. Huber, Lami, Lancien and Müller-Hermes later gave a Schmidt-number lower bound for its two-site PPT endpoint. We compute its exact Schmidt number on two sites of arbitrary dimensions and on every register of equal-dimensional sites. The two-stage theorem concerns this family. OpenAI's earlier counterexample addresses unrestricted PPT channels. [Piani–Mora, Section VI.A and Eqs. (27)–(30)](https://arxiv.org/pdf/quant-ph/0607061#page=8) · [Huber and coauthors, Theorem III.2](https://arxiv.org/pdf/1802.04975) · [Unrestricted counterexample, Theorem 1.2](https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Entanglement-with-zero-distillable-secret-key-in-local-dimension-ten-September-27-2026/paper.pdf) · [Proposal discussion](https://github.com/lefttosolve2/open-math-agents/pull/154988)

Let the register have site dimensions $d_i\ge2$, total dimension $D=\prod_i d_i$, $H=\prod_i(d_i+1)$ and $m=\max_i d_i$. For a single site put $P_i=|\Phi_{d_i}\rangle\langle\Phi_{d_i}|$, the normalized maximally entangled projector, and $Q_i=I-P_i$. Write $\Delta_D(X)=\operatorname{tr}(X) I_D/D$. For $0\le a\le1$ the normalized Choi matrix and channel are
\[
 J(a)=a\bigotimes_i P_i+(1-a)\bigotimes_i\frac{Q_i}{d_i^2-1},
 \qquad E_a=a\,\mathrm{id}+(1-a)F,\quad
 F=\bigotimes_i N_{d_i},\quad
 N_d(X)=\frac{d\,\operatorname{tr}(X)I-X}{d^2-1}.
\]
Both Choi marginals equal $I_D/D$. A Choi state is EB (entanglement breaking) when it is separable across the entire input versus the entire output. Its Schmidt number is the smallest possible maximum Schmidt rank in a pure-state decomposition.

**Results.**

1. Piani and Mora’s exact PPT threshold is $a/(1-a)\le(m+1)/[(m-1)H]$. Any two PPT channels from this family compose to an EB channel through **every** intermediate completely positive trace-preserving map between the registers, including size changes. The operation acts on the transmitted system, with any internal environment discarded. The guarantee is for deterministic processing; postselection on a filter outcome imposes different normalization conditions.
2. For two sites of dimensions $c,d\ge2$ and any $0<a\le a_{\rm PPT}$, the Schmidt number is
\[
 \left\lceil\frac{c^2+d^2-\gcd(c,d)^2}{cd}\right\rceil .
\]
At $(3,5)$ the exact number is $3$, improving the bound $2$ from $\lceil 5/3\rceil$. At $(2,d)$ with $d\ge2$ the number is $\lceil d/2\rceil$.
3. For $n\ge2$ qubits, at every $0<a\le a_{\rm PPT}=1/(1+3^{n-1})$, the exact Schmidt number is $2^{n-1}$ for odd $n$ and $2^{n-2}$ for even $n$. At $a=0$ it is one. Thus for all $n\ge3$ in the positive PPT interval the filtered entanglement-breaking index is exactly two. These states approach the separable endpoint in trace distance $a$ as $a\downarrow0$.
4. For every local dimension $d\ge3$ and every number $n\ge2$ of equal-dimensional sites, the Schmidt number is $d^{n-2}$ throughout the positive PPT interval. A four-party absolutely maximally entangled state and a two-site extension of its reduced projector furnish the upper bound.
5. We prove the exclusivity of the realignment witness proposed after Eq. (30) of Piani–Mora and extend it to heterogeneous site dimensions. A PPT member can pass the detection threshold only on an odd number of qubits, starting with three. The exact parameter interval is given below.

## PPT and a deterministic intermediate channel

On transposing all Bob systems, the local Bell projector becomes the swap divided by $d_i$. On a simultaneous swap sector with antisymmetric index set $S$, the eigenvalue of $DJ(a)^\Gamma$ is
\[
 (-1)^{|S|}a+\frac{1-a}{H}\prod_{i\in S}\frac{d_i+1}{d_i-1}.
\]
Each sector exists. Among odd sets the smallest product occurs at a singleton of largest dimension. This proves the stated threshold, and $a=1$ is NPT.

A one-site $N_d$ is EB. Its Choi state is the independent $U\otimes\bar U$ twirl of a product vector with zero Bell overlap. If $R_d(X)=\operatorname{tr}(X)I$, then
\[
 N_d-\frac{R_d}{d+1}=\frac{R_d-\mathrm{id}}{d^2-1}
\]
is a positive map. For positive input $X$ this follows from $X\le \operatorname{tr}(X)I$. Tensor telescoping gives
\[
 F-\frac{D}{H}\Delta_D\ \text{positive}. \tag{1}
\]
In each telescoping term, exactly one factor is the positive difference above; every other factor is EB, either $N_d$ or $R_d/(d+1)$. Apply the other factors first to any positive input: a measure-and-prepare decomposition leaves a positive conditional operator on the remaining site. The positive difference can therefore be applied there. This argument uses ordinary positivity of (1). A product of pure local input states and expectation in that same product vector attains the coefficient $1/H$ multiplying $I_D$.

Let the first stage be on a register of dimension $D_1$, the second on dimension $D_2$, with mixture weights $a,b$. Let $\Xi:M_{D_1}\to M_{D_2}$ be an arbitrary intermediate channel. Trace preservation gives $\Delta_{D_2}\Xi F_1=\Delta_{2\leftarrow1}$, where $\Delta_{2\leftarrow1}(X)=\operatorname{tr}(X)I_{D_2}/D_2$. Since $\Xi F_1$ is EB, (1) implies
\[
 F_2\Xi F_1-\frac{D_2}{H_2}\Delta_{2\leftarrow1}
 \quad\text{belongs to the cone of EB maps}. \tag{2}
\]
Indeed, postcomposing a measure-and-prepare map with any positive map simply replaces each prepared operator by a positive operator. The two cross terms in $E_b\Xi E_a$ are also EB. The remaining channel is $ab\,\Xi$ plus at least $(1-a)(1-b)(D_2/H_2)\Delta_{2\leftarrow1}$ from (2). The map $\Xi+D_2\Delta_{2\leftarrow1}$ is in the EB cone: it is $\Xi$ followed by the positive multiple $\mathrm{id}+D_2\Delta_{D_2}$ of the isotropic EB channel at the one-site separability threshold. Its normalized Choi state is the twirl of a product vector with Bell overlap $1/D_2$. This proves the sufficient inequality
\[
 \frac{a}{1-a}\frac{b}{1-b}\le\frac1{H_2}. \tag{3}
\]
For a first PPT register of at least two sites, its odds are at most $3/H_1\le1/3$. The second PPT odds are at most $3/H_2$, proving (3). If a register consists of one site, its channel is isotropic, and positivity after partial transpose already implies EB there. This covers different dimensions and different parameters without any shared-frame condition. The filtered-index question allowing intermediate channels was introduced and studied before this calculation. [Lami–Giovannetti, filtered entanglement-breaking indices](https://arxiv.org/abs/1411.2517)

## A constraint from the support of the Choi state

Under vectorization, $\bigotimes P_i$ is the identity direction and $\bigotimes Q_i$ is the tensor product of the local traceless matrix spaces. Any coefficient matrix $X$ of a vector in the sum of these two spaces satisfies
\[
 \operatorname{Tr}_i X=\frac{\operatorname{tr}X}{D/d_i}\,I_{D/d_i}
 \qquad\text{for every }i. \tag{4}
\]
Any ensemble of $J(a)$ consists of vectors in its support. If $a>0$, at least one vector has $\operatorname{tr}X\ne0$. Partial trace over a dimension-$d_i$ factor is a sum of $d_i$ compressions, so its rank is at most $d_i\operatorname{rank}X$. This gives $\operatorname{SN}(J(a))\ge\max_i\lceil D/d_i^2\rceil$. In particular, $a=0$ is the only separable point for three or more sites, or for two sites of unequal dimensions. Piani and Mora already proved these one-stage entanglement cases in Section VI. In particular the single-stage example and its realignment violation in our preceding three-qubit companion are instances of their Eqs. (27)–(30). Higher Schmidt number for PPT states is a well-established phenomenon.

## Exact Schmidt number for the two-site Huber family

Take $2\le c\le d$. At the PPT endpoint our state is proportional to
\[
 Q_c\otimes Q_d+(c-1)(d+1)P_c\otimes P_d.
\]
This is Ishizaka's 2004 Eq. (7) after normalization and exchanging the site order. Ishizaka's Lemma 4 proves bound entanglement at unequal dimensions. The same matrix appears in Huber–Lami–Lancien–Müller-Hermes, Theorem III.2, which proves a lower bound $\lceil d/c\rceil$. The endpoint probability is $a_{\rm PPT}=1/(cd+d-c)$. On two sites the equations (4) are also sufficient for membership in the support sum, since they remove the two components with exactly one nontrivial site. We derive the exact value by allowing general complex coefficient matrices for the lower bound and constructing positive matrices for the upper bound. The underlying numerical condition is the classical Kronecker-quiver threshold appearing in Derksen–Makam's matrix-normal likelihood results. Rank problems with prescribed uniform partial traces were also studied by Xin Li. The use here is to compute the mixed-state Schmidt number. [Ishizaka, Eq. (7) and Lemma 4](https://arxiv.org/pdf/quant-ph/0403016#page=3) · [Huber and coauthors, Theorem III.2](https://arxiv.org/pdf/1802.04975) · [Derksen–Makam, Theorems 1.2–1.3](https://arxiv.org/pdf/2007.10206) · [Li, Section 3 and Examples 3.7–3.8](https://arxiv.org/pdf/1801.00986)

Fix a candidate integer rank $r\ge1$. Reshape a rank-at-most-$r$ matrix on $\mathbb C^c\otimes\mathbb C^d$ as $X=\sum_{j=1}^r|\mathrm{vec}(A_j)\rangle\langle\mathrm{vec}(B_j^\dagger)|$, where $A_j$ has size $d\times c$ and $B_j$ size $c\times d$. With nonzero trace we may scale $X$ to obtain
\[
 \sum_j A_j B_j=I_d,\qquad \sum_j B_j A_j=\frac dc I_c. \tag{5}
\]
Indeed, the two partial traces are the first sum and the transpose of the second. They are scalar by (4). Conversely, (5) gives a matrix of rank at most $r$ with scalar partial traces. Positive solutions arise by taking $B_j=A_j^\dagger$; scaling then gives a density operator.

**Reflection.** Set $A=[A_1\ \cdots\ A_r]$ and stack the $B_j$ vertically into $B$. Equation (5) says $AB=I_d$ and the sum of the diagonal $c\times c$ blocks of the idempotent $BA$ is $(d/c)I_c$. It requires $d\le rc$. When $k=rc-d>0$, factor $I_{rc}-BA=B'A'$ through dimension $k$ with $A'B'=I_k$ using a basis of its image. The diagonal blocks now sum to $(k/c)I_c$. Thus (5) at $(c,d)$ produces (5) at $(c,k)$, with the same $r$. The transformation is reversible by the same construction. For $B=A^\dagger$ the complement is an orthogonal projection. Choosing an orthonormal image basis gives $B'=(A')^\dagger$. Exchanging the dimensions is allowed by transposing the coefficient factors and rescaling, or by swapping the two sites of $X$. Hence the reflection works both for arbitrary complex pairs and for positive solutions.

**Initial constructions.** There is no solution if $d>rc$. If $d=rc$, take $A$ to be the identity from $\mathbb C^{rc}$ to $\mathbb C^d$ in its $r$ column blocks. For $c\le d\le(r-1)c$, partition the unit interval into $c$ equal row intervals and also into $d$ equal column intervals. Use the positive intersection lengths as edge weights of a bipartite graph. Each row meets at most $\lceil d/c\rceil+1\le r$ columns in positive length and each column meets at most two rows. This case has $r\ge2$. By the bipartite edge-coloring theorem the graph splits into at most $r$ matchings. Put the square roots of their weights into the corresponding entries of matrices, one matrix per color. The two sums of Gram matrices are diagonal because each color is a matching. Their diagonal entries are the uniform interval marginals. Scaling gives (5) with adjoints. Equivalently, the coloring follows by padding this bipartite graph to an $r$-regular bipartite multigraph on equal sides and repeatedly using a perfect matching.

If $(r-1)c<d<rc$, reflection and site exchange give the smaller pair $(rc-d,c)$, so the reduction terminates. Both $g=\gcd(c,d)$ and $c^2+d^2-rcd$ are invariant under this change. For $d>rc$ the latter exceeds $g^2$; for $d=rc$ it equals $g^2$; when $d\le(r-1)c$ it is nonpositive. This proves the equivalence
\[
 \text{a complex solution to (5) exists}\ \Longleftrightarrow\
 c^2+d^2-rcd\le g^2\ \Longleftrightarrow\
 \text{a solution to (5) with adjoints exists}. \tag{6}
\]
The argument also handles $r=1$ and auxiliary dimension one produced by reflection.

For the lower bound on Schmidt number use the trace-bearing vector in any ensemble and apply the complex necessity in (6). For the upper bound choose a positive density matrix $X$ with rank at most the least allowed $r$ and the two uniform partial traces. Its normalized vectorization has identity-sector probability $a_X=|\operatorname{tr}X|^2/(cd\,\operatorname{tr}X^2)\ge1/(cd)$. Twirling under independent local rotations on the two sites uses unitaries that are local across the grouped cut, so does not increase this vector's Schmidt number. The two surviving orthogonal sectors are irreducible under those rotations (on each site the traceless matrix representation is irreducible), so the twirled state is exactly $J(a_X)$. Mixing with the separable $J(0)$ yields every $J(a)$ up to $a_{\rm PPT}\le1/(cd)$. This proves the formula, including the equal-site PPT-separable case.

## Odd and even qubit registers

For odd $n$, each full-weight Pauli changes sign under the linear spin-flip transpose $\Theta(X)=Y^{\otimes n}X^{\mathsf T}Y^{\otimes n}$ while the identity is fixed. Every support vector therefore satisfies $X+\Theta(X)=2(\operatorname{tr}X) I/D$. If the trace is nonzero, $\operatorname{rank}(X)\ge D/2$. This is the antisymmetric-projection rank argument of Sindici–Piani and Pál–Vértesi in these coordinates: multiplying $X$ on the left by the skew unitary $Y^{\otimes n}$ takes the identity component to a full-rank skew matrix and every full-weight Pauli to a symmetric one. Those authors already established the mechanism giving linear-in-dimension Schmidt number. [Pál–Vértesi, Section III.A](https://arxiv.org/pdf/1904.08282) · [Sindici–Piani, construction with the antisymmetric projection](https://doi.org/10.1103/PhysRevA.97.032319)

Let $\sigma_x,\sigma_z$ denote the usual Pauli matrices. The projection $(I+\sigma_x^{\otimes n})/2$ has rank $D/2$ and belongs to the identity plus full-weight subspace. Its normalized vectorization has identity probability $1/2$. For even $n$, the sharper lower bound $D/4$ follows from (4). The commuting full-weight stabilizers $\sigma_x^{\otimes n},\sigma_z^{\otimes n}$ define the projection $(I+\sigma_x^{\otimes n})(I+\sigma_z^{\otimes n})/4$. Its trace and rank equal $D/4$ because its three nonidentity terms are full weight and traceless. Its normalized vectorization has identity probability $1/4$. This is the standard two-generator qubit error-detecting code. Twirling each projection as above yields $J(1/2)$ or $J(1/4)$ respectively. The PPT interval for $n\ge2$ is contained in the applicable mixing interval from $J(0)$. This proves both exact values. The three-qubit endpoint is the single-stage example in the earlier fixed-frame result, now with Schmidt number exactly four. [Earlier three- and four-qubit two-stage certificate](https://github.com/jh005479-sudo/open-math-agents/tree/59326a15cdbac9f1f634ee4c439c18408b509d4d/research-previews/physics/locally-isotropic-pauli-two-stages)

## Equal site dimensions greater than two

For every homogeneous register with $n\ge2$ sites and local dimension $d\ge3$, the Schmidt number at every positive PPT parameter is exactly $d^{n-2}$. Equation (4) gives this lower bound. To attain it, we use known quantum code constructions as coefficient-matrix projectors in a pure-state ensemble. In particular the exceptional dimension six of the four-party seed uses the published solution of the quantum 36 officers problem. [Rather and coauthors, four-party absolutely maximally entangled states and the six-level code](https://doi.org/10.1103/PhysRevLett.128.080507) · [Grassl–Rötteler, Section I, previous distance-two code families](https://arxiv.org/pdf/1502.05267#page=1) · [Rains, Lemma 5, qubit two-site extension](https://arxiv.org/pdf/quant-ph/9704043#page=4)

On two sites, the Bell state projector has rank one and both one-site marginals are scalar. On three sites, take an absolutely maximally entangled pure state on four $d$-level parties. Such a state exists for every $d\ge3$. For $d\ne6$ a pair of orthogonal Latin squares gives four labels for each of $d^2$ words, such that each pair of coordinates specifies the word uniquely. The normalized equal superposition is then maximally mixed on each pair. For $d=6$ we invoke the quantum construction of Rather and coauthors. Since its fourth marginal is $I/d$, the reduced state on the first three is $P/d$ for a rank-$d$ projector $P$. Every two-site marginal of $P$ is $I/d$. Thus the expansion of $P$ in a product Weyl basis has only the identity and terms that act nontrivially on all three sites. The same full-support property holds for the two-site seed.

There is a simple length extension for such projectors. Let $X|j\rangle=|j+1\rangle$ and $Z|j\rangle=\exp(2\pi i j/d)|j\rangle$ on cyclic labels. On any one site apply the unital matrix-algebra embedding
\[
 X\longmapsto X\otimes X\otimes X,\qquad
 Z\longmapsto Z\otimes Z\otimes Z^{-1}.
\]
Indeed, on the three new labels $(x,y,z)$ define $(j,p,q)=(x+y-z,y-x,z-x)$ modulo $d$. These are bijective coordinates: $x=j-p+q$, $y=x+p$, $z=x+q$. In the latter coordinates the displayed images act as the original $X,Z$ on $j$ tensor the identity on $(p,q)$. Hence the embedding sends a projector to a projector of $d^2$ times its rank. Every nonidentity $X^u Z^v$ maps to a product of three nonidentity Weyls, since the local labels are $(u,v),(u,v),(u,-v)$. The identity plus full-support property is preserved. Iterating from the two seeds gives a projector of rank $d^{n-2}$ on any length $n\ge2$. Its normalized vectorization has identity probability $d^{n-2}/d^n=1/d^2$. The same independent rotation twirl and mixing with $J(0)$ yield every $a\le1/d^2$, which includes the entire PPT interval because $1+(d-1)(d+1)^{n-1}\ge d^2$. This completes the homogeneous classification, with odd qubit registers following the different rank in the preceding section.

## Which PPT members can realignment detect?

Piani and Mora identified the detecting qubit cases and reported numerical evidence after their Eq. (30) that these were the only equal-site cases. The following classification also covers unequal dimensions. At a PPT parameter, the realignment norm exceeds one precisely when **all dimensions are two, the number $n\ge3$ of sites is odd, and $a/(1-a)>1/(3^n-2^n)$**. This statement concerns detection by this specific witness. Many PPT entangled states above have realignment norm at most one.

Write $t=a/(1-a)$ and $h_i=d_i^2-1$. In an orthonormal Weyl operator basis the Choi matrix has operator Schmidt coefficients $D^{-1}$ times the absolute channel eigenvalues. A nontrivial Weyl on site $i$ has $N_{d_i}$ eigenvalue $-1/h_i$. Multiplying by the multiplicity $\prod_{i\in T}h_i$ for a given support $T$ yields the exact norm
\[
 \mathcal R(t)=\frac1{D(1+t)}
 \sum_{T\subseteq[n]}\left|t\prod_{i\in T}h_i+(-1)^{|T|}\right|. \tag{7}
\]
In equal dimensions, expanding instead in $a$ gives $|1-a+a(1-d^2)^j|$ inside the binomial sum. The typeset arXiv v2 Eq. (30) has a minus before that last term. The plus sign follows directly from the channel eigenvalues and reproduces the authors' odd-qubit conclusion. For example at $(n,d,a)=(3,2,1/10)$ the norm is $5/4$.

For qubits in the PPT interval $t\le3^{1-n}$, every odd support of size at most $n-1$ satisfies $t3^{|T|}\le1$. With $n$ even, summing the signed terms in (7) gives $\mathcal R(t)=1$. With $n$ odd, only the last support can change this sign, giving numerator $2^n(1-t)+2\max\{t3^n-1,0\}$. Division by $2^n(1+t)$ yields the threshold above. It is reached strictly within the PPT interval for every odd $n\ge3$.

For the other dimensions it suffices to bound (7) at the PPT endpoint, since the norm is convex in $a$ and $\mathcal R(0)=2^n/D\le1$. One site is elementary from PPT separability. At two sites $c\le d$, $t=1/[(c+1)(d-1)]$ and $t(c^2-1)\le1\le t(d^2-1)$. Substituting these signs gives
\[
 1-\mathcal R(t)=\frac{(d-c)(cd-2c-2)}{cd(cd+d-c)}\ \ge0 .
\]
For $d=c$ the numerator vanishes, and for $d>c$ the second factor is nonnegative.

For at least three sites use the triangle inequality in (7), which proves $\mathcal R(t)\le1$ whenever
\[
 B=\frac{2^n}{D}+\frac{(m+1)(D-1)}{(m-1)H}\le1.
\]
Adding a site of dimension $e\le m$ to a tuple already containing $m$ cannot increase $B$: the first term is multiplied by $2/e$, and $(De-1)/(e+1)\le D-1$ since $D\ge e$.

If $m\ge5$ it therefore suffices to check three sites including $m$. Hold this maximum fixed. As a function of either of the other dimensions $x\in[2,m]$, $B$ has form $A-C/(x+1)+K/x$ with $C,K>0$. The derivative has the sign of $C(x/(x+1))^2-K$, an increasing function. Hence the maximum occurs at an endpoint for each coordinate. For the three resulting tuples, let $\ell=1,2,3$ be the multiplicity of $m$ and $x=m-5$. The coefficients, in ascending powers of $x$, of $(m-1)HD(1-B)$ are respectively
\[
\begin{array}{c|l}
1&312,\ 628,\ 216,\ 20\\
2&3444,\ 4894,\ 2352,\ 512,\ 52,\ 2\\
3&8088,\ 13066,\ 7785,\ 2304,\ 366,\ 30,\ 1 .
\end{array}
\]
They are all positive. For $m=3$ the largest $B$ among the five ordered-up-to-permutation five-site tuples containing 3 is $155/162$. For $m=4$ the largest among the ten four-site tuples containing 4 is $143/162$. Adding sites covers all larger registers with the same maximum. The remaining seven three- or four-site tuples at $m=3$ and six three-site tuples at $m=4$ have maximum exact (7) respectively $56/57$ and $557/608$. These short sums and the three polynomial expansions are independently replayable in the checker.

## Replay and scope

With Python 3.10 or later run `python3 -I check.py`. The standard-library verifier compares the closed formula with reflection on 16,860 pairs of dimensions, checks a positive three-term certificate for the $(3,5)$ site's uniform marginal matrices, tests eigenvalue thresholds and the filtering inequalities for 125 register shapes, checks the finite comparison cases and symbolic coefficients in the realignment proof, and verifies the exact ranks, marginals and overlaps of the even and odd qubit projectors through six sites. For three- and five-level systems it also reconstructs the four-party Latin-square seed and checks every one-site partial trace of the three- and five-site projectors by integer arithmetic. The six-level seed is imported from the cited paper. In the pinned mathlib checkout `0df444a360eaa60ab8c11dca51a86af692955474`, run `lake env lean /path/to/Filtered.lean`. Four supporting Lean lemmas cover the odds-product inequality, the reflection invariant, and the two endpoint inequalities for the reflection. The channel theorem, rank factorization, conversion to Schmidt number and arbitrary-size proofs are analytic.
