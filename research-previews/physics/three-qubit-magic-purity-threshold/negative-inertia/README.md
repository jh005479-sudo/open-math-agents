# The sharp purity bound for stabilizer witnesses with one negative eigenvalue

Let $d=2^n$, $n\ge1$, and let $\Lambda_n$ consist of the trace-one Hermitian matrices $A$ with $\langle s|A|s\rangle\ge0$ for every pure $n$-qubit stabilizer state $s$. Let $n_-(A)$ count strictly negative eigenvalues **with multiplicity**. Then
\[
 n_-(A)\le1\quad\Longrightarrow\quad \operatorname{Tr} A^2\le2.
\]
Equality holds precisely at the Clifford images of
\[
  \frac{I\pm X\pm Y\pm Z}{2}\ \otimes\ |0^{n-1}\rangle\langle0^{n-1}|.
\]
The positive and the negative eigenvalue at equality are simple, $(1+\sqrt3)/2$ and $(1-\sqrt3)/2$. All other eigenvalues vanish. The initial operator can have arbitrary rank and its support can occupy any position relative to the stabilizer bases.

Thus every state with purity at most $1/(d-1/2)$ passes all the witness tests in this spectral class. Indeed for such a state $\rho$ one has $\operatorname{Tr}A\rho\ge 1/d-\sqrt{(2-1/d)(1/(d-1/2)-1/d)}=0$. The proposed **unrestricted** three-qubit threshold $2/15$ remains open. [Left to Solve proposal #155499](https://github.com/lefttosolve2/open-math-agents/pull/155499)

## Prior results and scope

Liu, Haug, Ye, Liu and Roth identify the entire Clifford family displayed above as their Triangle Criterion witnesses in equation (3) and Appendix B.1. Their near-boundary examples motivate Conjecture 1. Okay, Zurel and Raussendorf's Theorem 2 embeds every lower-register vertex using a stabilizer projector and Clifford conjugation. Zurel and Davis give the dual circumradius formulation and verify the unrestricted conjecture by the one- and two-qubit classifications. The construction and the value attained by these witnesses are established results. Here we show that the same family exhausts equality in a restricted **spectral** class, without first putting its support in a stabilizer code. [Triangle Criterion](https://arxiv.org/html/2512.16777v2) · [Extremal points of the Λ-polytopes](https://arxiv.org/pdf/2104.05822) · [Zurel–Davis, §V.1 and Appendix A](https://arxiv.org/html/2602.22336v1)

We use the Pauli compression and twirl of Zhenhuan Liu and Zi-Wen Liu, Appendix A, equations (18)–(23). We apply the argument to a class preserved by every branch and retain its nonnegative terms to recover equality. The three-qubit exclusion of a single negative eigenvalue for a putative witness of purity strictly greater than two already follows from Ximing Wang's extremal-eigenvalue compression estimates and the exact two-qubit input, as explained in the earlier spectral note on this proposal. A previous two-outcome-face result imposed support on measured probabilities in some stabilizer basis. The hypothesis here concerns only the negative inertia of $A$. [Liu–Liu, Appendix A](https://arxiv.org/html/2609.03944v3#A1) · [Wang's release](https://github.com/vexpaer/justsomepaper/releases/tag/e29-magic-purity-threshold-v1.0.0) · [Earlier discussion and previews](https://github.com/lefttosolve2/open-math-agents/pull/155499#issuecomment-7293731508)

## 1. A weighted Pauli identity

Write $q=\operatorname{Tr}A^2$, $t=\operatorname{Tr}A^3$. In dimension two, $A=(I+\mathbf r\cdot\boldsymbol\sigma)/2$ has $|r_j|\le1$ by testing the two eigenstates of each Pauli. This gives $q\le2$ with equality precisely at the eight cube vertices.

Suppose the assertion on $q$ holds with one fewer qubit. For each nonidentity Hermitian tensor Pauli $P$ (one representative per projective label), choose Clifford isometries $V_\epsilon$ onto the two eigenspaces, with projections $\Pi_\epsilon=(I+\epsilon P)/2$. Put
\[
 B_\epsilon=V_\epsilon^*AV_\epsilon,\quad x=\operatorname{Tr}(PA),\quad
 p_\epsilon=\operatorname{Tr}B_\epsilon=(1+\epsilon x)/2.
\]
Every compressed stabilizer test lifts to a stabilizer test, and each $p_\epsilon\ge0$ since the sector has a stabilizer eigenbasis. If $p_\epsilon=0$, testing against the stabilizer mixtures $(I\pm R)/(d/2)$ for all nonidentity compressed Paulis $R$ gives $\operatorname{Tr}(B_\epsilon R)=0$. Together with the trace this implies $B_\epsilon=0$. If $p_\epsilon>0$, then $B_\epsilon/p_\epsilon\in\Lambda_{n-1}$. A negative-definite subspace for the compression lifts isometrically to a negative-definite subspace for $A$. In both cases the class-specific induction yields $D_{P,\epsilon}=2p_\epsilon^2-\operatorname{Tr}B_\epsilon^2\ge0$.

Let $y=\operatorname{Tr}(P A^2)$ and $c=\operatorname{Tr}(PAPA)$. Since $4\operatorname{Tr}B_\epsilon^2=q+c+2\epsilon y$, direct multiplication gives
\[
4\sum_\epsilon \frac{1-\epsilon x}{2}D_{P,\epsilon}
 =2-q-c-2x^2+2xy .
\]
All the weights are nonnegative. Pauli orthogonality and the Pauli twirl give $\sum_{P\ne I}x^2=dq-1$, $\sum_{P\ne I}xy=dt-q$, and $\sum_{P\ne I}c=d-q$. Hence
\[
 4\sum_{P\ne I,\epsilon}\frac{1-\epsilon x_P}{2}D_{P,\epsilon}
   =d\,[2t-2q-1-d(q-2)] .                                      \tag{1}
\]
In particular $d(q-2)\le 2t-2q-1$. When the right-hand side of (1) vanishes, each branch with $|x_P|<1$ has $D_{P,\epsilon}=0$ for **both** signs.

## 2. One negative eigenvalue

A positive semidefinite trace-one matrix has $q\le1$. Otherwise write the negative eigenvalue as $-\nu$ and collect the strictly positive eigenvalues into a list $p$ of sum $S=1+\nu$. Let $u=e_2(p)$ and $v=e_3(p)$ be its elementary symmetric sums. We have $S v\le u^2$ for any such list. One direct proof expands the two products. A monomial $p_i^2p_jp_k$ has coefficients one and two respectively, and a square-free fourfold monomial has coefficients four and six. The right-hand side additionally contains the nonnegative products $p_i^2p_j^2$. This proof includes lists of length one and two.

If $q\ge2$, the identity $q=S^2-2u+\nu^2=1+2S\nu-2u$ gives $u\le S\nu-1/2$. Therefore
\[
 S\,e_3(A)=S(v-\nu u)\le u^2-S\nu u\le -u/2.                 \tag{2}
\]
Newton's trace identity $2t=3q-1+6e_3(A)$ turns (1) into $(d-1)(q-2)\le 6e_3(A)$. Equations (1)–(2) imply $q\le2$, finishing the induction. At $q=2$ they imply $u=0$. There is a positive eigenvalue, so it is unique with multiplicity one. The negative eigenvalue is likewise simple by hypothesis. The two are the roots of $z^2-z-1/2=0$. In particular $e_3(A)=0$ and the sum in (1) vanishes.

## 3. Recovering the support from equality

Let $U:\mathbb C^2\to\mathbb C^d$ be an arbitrary isometry onto the rank-two support $S_0$ at equality. Put $A_0=U^*AU$. We know $\det A_0=-1/2$, and have yet to determine the position of $S_0$. For each physical Pauli define the Hermitian contraction $M=U^*PU=c_0 I+\mathbf h\cdot\boldsymbol\sigma$, where $c_0\in\mathbb R$ and $\mathbf h\in\mathbb R^3$. Also $x=\operatorname{Tr}(A_0 M)$. With $T=V_\epsilon^*U$ one has $B_\epsilon=T A_0 T^*$ and $T^*T=(I+\epsilon M)/2$. The second elementary symmetric sum satisfies
\[
 e_2(B_\epsilon)=\det A_0\;\det((I+\epsilon M)/2).            \tag{3}
\]
Indeed $\det(I+sT A_0 T^*)=\det(I+sA_0 T^*T)$ by the rectangular determinant identity. Comparing the quadratic coefficients proves (3), including singular $T$.

For $|x|<1$ both deficits vanish by (1). Since $2e_2(B)= (\operatorname{Tr}B)^2-\operatorname{Tr}B^2$, (3) gives $\det(I\pm M)=(1\pm x)^2$. Their difference and sum give $\operatorname{Tr}M=2x$, $\det M=x^2$. Hermiticity implies $M=xI$.

For $|x|=1$, the zero-trace branch vanishes, as shown in §1. Equation (3) now gives $\det(I-xM)=0$, so $M$ has eigenvalue $x=\pm1$. Its eigenvalues are $c_0\pm\|\mathbf h\|$ and lie in $[-1,1]$. Thus $|c_0|+\|\mathbf h\|=1$. For every physical Pauli, including $I$ by inspection, the two cases imply
\[
 x^2-(c_0^2+\|\mathbf h\|^2)\ge0 .
\]
For $|x|<1$ this difference is zero. For $|x|=1$ it equals $2|c_0|\,\|\mathbf h\|$.

Pauli Parseval gives $\sum_P x_P^2=dq=2d$. Since $c_0=\tfrac12\operatorname{Tr}(P U I U^*)$ and $h_j=\tfrac12\operatorname{Tr}(P U\sigma_j U^*)$, the same identity gives $\sum_P c_0^2=d/2$ and $\sum_P h_j h_k=(d/2)\delta_{jk}$. The nonnegative differences have zero total and vanish termwise. Consequently the only nonscalar $M$ occur when $|x|=1$, and are precisely traceless unitaries, with $c_0=0$, $\|\mathbf h\|=1$. A unitary compression forces $P$ to preserve $S_0$, since its orthogonal component on every vector of $S_0$ then has squared norm zero. Exactly $3d/2$ projective physical Pauli labels have a nonscalar restriction, by summing $\|\mathbf h\|^2$.

Take the subgroup $G$ of projective Pauli labels preserving $S_0$, acting projectively on it. A nonidentity image element is represented by a traceless two-dimensional Hermitian unitary. Two such matrices either commute or anticommute, since the physical Paulis do. If they commute then they lie on the same Bloch axis (each has two simple eigenvalues), and they give the same projective element. Inequivalent axes are therefore mutually perpendicular. There are exactly three axes: there are at most three in $\mathbb R^3$, and the positive-definite matrix $\sum_P\mathbf h_P\mathbf h_P^T=(d/2)I_3$ shows they span. The projective image consists of the identity and three such elements.

Let $K$ be the kernel of this action. Each nontrivial image element has $|K|$ preimages. Therefore $3|K|=3d/2$ and $|K|=2^{n-1}$. Each member of $K$ has a unique Hermitian phase choice fixing $S_0$ pointwise. These choices commute, are closed under multiplication and exclude $-I$. Their average is the projector onto their common fixed space and has trace $d/|K|=2$, as only the identity has nonzero trace. This space contains $S_0$ and hence equals it. A Clifford maps such a simultaneous Pauli eigenspace to one data qubit and $n-1$ fixed ancillas (extend the $n-1$ independent commuting labels to a symplectic basis). In that frame stabilizer tests with the fixed ancillas give the one-qubit cube. Equality fixes the three absolute Bloch coordinates to one.

Conversely, postselecting the ancillas of any pure stabilizer state onto $0^{n-1}$ gives zero or an unnormalized one-qubit stabilizer vector. Thus each displayed embedding is stabilizer-positive. Its purity is two and its inertia has one negative eigenvalue. This also follows from the embedding theorem cited above.

## Replay

Run `python3 -B check.py` with Python 3.8 or newer. The standard-library program checks all 5,456 Pauli compressions of one entangled rank-two code in each register of two through six qubits. It also forms the projected operators directly for 312 branches, both for an extremizer and for a full-rank witness obtained by adding white noise. It checks the summed identity, zero-trace blocks and strict defects in the mixed examples. A separate test checks the spectral inequalities and the trace identity on 773 rational spectra. All arithmetic is integral or rational.

`Compression.lean` compiles with Lean 4.33.1 and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Its four theorems verify the elementary-symmetric inequalities for an arbitrary finite list, the spectral sign estimate, the scalar purity and equality implication, and the two-determinant implication for Pauli compressions. Their reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The matrix compression, group action and stabilizer code classification are proved in the manuscript.
