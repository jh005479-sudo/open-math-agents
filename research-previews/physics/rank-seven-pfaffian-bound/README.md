# A uniform rank-seven stabilizer-purity bound and a certificate for Schmidt supports

For any Schmidt-rank-seven pure state on two qubit registers, the possible stabilizer-purity advantage over its ordered computational-basis representative is at most **$1/56$**, improving our previous $3/112$. We also prove that no such advantage occurs, for any Schmidt spectrum or choice of Schmidt vectors in the two supports, whenever the two seven-dimensional supports satisfy a test by skew Pauli matrices below. The condition holds on an explicit seven-qubit support and with high probability for large Haar-random supports. The original problem asks for every support and every spectrum. [Proposal #159552](https://github.com/lefttosolve2/open-math-agents/pull/159552) · [Sierant, rank-seven compression and rank-six optimality](https://arxiv.org/html/2609.13106v2) · [Prior coefficient certificates and $3/112$ upper bound](https://github.com/jh005479-sudo/open-math-agents/tree/610d64e5a94840694f91f99215e273154479692f/research-previews/physics/stabilizer-renyi-entropy-schmidt-rank-seven)

Let $d=2^n$ be a local register dimension, $q=4/d$, $S$ a seven-dimensional subspace, and $U$ any orthonormal frame for $S$. Use the real Pauli representatives $P=X^a Z^b$, indexed by binary strings $a,b$ of length $n$. They are real orthogonal. Exactly those with $a\cdot b=1$ are skew-symmetric. Define
\[
 \eta(S)=\max_{P^{\mathsf T}=-P}\|U^{\mathsf T}P U\|_{\rm op}^2.
\]
The transpose here is the bilinear transpose. A unitary change of the seven columns acts by unitary congruence, so this number belongs to the support. It lies in $[0,1]$. Our sufficient condition on each side is **$\eta(S)\le6/7$**. In fact, since all seven Schmidt coefficients are positive, each such two-sided placement has strictly smaller stabilizer purity than the ordered representative, with a quantitative deficit below.

## Pfaffian expression for an antisymmetric four-copy overlap

For a normalized alternating wedge of four orthonormal vectors $f_1,\ldots,f_4$, let $p_f=\|\Pi_{\rm F}(f_1\wedge\cdots\wedge f_4)\|^2$. Sierant’s Eq. (38) expresses $\Pi_{\rm F}$ as the Pauli fourth-power average restricted to alternating tensors. In the paired tensor ordering, write $\phi_P=(I\otimes P)\sum_x|xx\rangle/\sqrt d$. All $\phi_P$ form an orthonormal basis, and $R\otimes R$ acts on each by the binary commutation character between $R$ and $P$. Distinct Pauli labels give distinct characters. Consequently the four-copy average is the orthogonal projector onto the span of all $\phi_P\otimes\phi_P$. A symmetric $P$ gives zero on an alternating tensor. For skew $P$ put $B_{ij}=f_i^{\mathsf T}P f_j$ and $\operatorname{Pf}(B)=B_{12}B_{34}-B_{13}B_{24}+B_{14}B_{23}$. Contracting the normalized alternating tensor against $\phi_P\otimes\phi_P$ gives this Pfaffian times $8/(d\sqrt{24})$ up to an irrelevant sign: each of the three pairings has eight equivalent signed terms. It follows that
\[
 \frac{p_f}{q}=\frac{2}{3d}\sum_{P^{\mathsf T}=-P}|\operatorname{Pf}(f^{\mathsf T}P f)|^2. \tag{1}
\]
The skew representatives are also a Frobenius-orthogonal basis of all complex skew matrices, each of norm $\sqrt d$. Thus for any orthonormal pair $u,v$,
\[
                 \sum_{P^{\mathsf T}=-P}|u^{\mathsf T}P v|^2=d/2. \tag{2}
\]
Indeed the squared Frobenius norm of the alternating part of the unit rank-one coefficient matrix is $1/2$.

## Compressing one skew form

Choose orthonormal $u,v$ and an orthogonal odd-dimensional $k$-plane $W$ with frame $w_1,\ldots,w_k$. For a skew matrix in this $(k+2)$-frame write its blocks as
\[
 B=\begin{pmatrix}aJ&T\\-T^{\mathsf T}&C\end{pmatrix},\qquad
 J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad h=aC-T^{\mathsf T}JT.
\]
The entries $h_{ij}$ on $W$ are just the Pfaffians of the four labels $u,v,w_i,w_j$. If $r=\|B\|_{\rm op}$, then
\[
 2\sum_{i<j}|h_{ij}|^2\ \le\ r^2\big[(k-1)|a|^2+\|T\|_F^2\big]. \tag{3}
\]
For $r=0$ this is immediate. Otherwise divide $B$ by $r$ so its norm is one. A skew contraction has a skew unitary dilation, explicitly
\[
 \begin{pmatrix}B&(I-BB^*)^{1/2}\\-(I-B^*B)^{1/2}&B^*\end{pmatrix}.
\]
The two defects are transposes of each other because $B$ is skew. They satisfy $(I-BB^*)^{1/2}B=B(I-B^*B)^{1/2}$ by singular value decomposition, proving unitarity. Apply the block notation above to the full dilation, with complement now including $W$ and the extra modes. Denote its complementary blocks by $T_0,C_0$ and its Pfaffian matrix by $h_0$. Unitarity gives $T_0T_0^*=(1-|a|^2)I_2$ and $C_0C_0^*=I-T_0^{\mathsf T}\bar T_0$. We claim
\[
                    h_0h_0^*=|a|^2I+T_0^{\mathsf T}\bar T_0. \tag{4}
\]
When $a\ne0$ the Schur complement of $aJ$ is $h_0/a$ and its inverse is the complementary block $C_0^*$ of the inverse unitary. Therefore $h_0h_0^*=|a|^2(C_0C_0^*)^{-1}$. The nonzero eigenvalues of $T_0^{\mathsf T}\bar T_0$ are $1-|a|^2$, which proves (4), including $|a|=1$. For $a=0$, substitute $h_0=-T_0^{\mathsf T}JT_0$ and $T_0T_0^*=I$ directly.

The compression $h$ to $W$ is odd skew and has a left null unit vector $z$ in $W$. Its other $k-1$ orthonormal row directions contribute at most the corresponding diagonal values of $h_0h_0^*$ since projecting columns is a contraction. By (4) their sum is at most $(k-1)|a|^2+\|T\|_F^2$. This is the squared Frobenius norm of $h$, twice its squared two-form norm. Rescaling from $B/r$ proves (3).

## Bounds in all local dimensions

Define the normalized pair link $L=q^{-1}\sum_{i<j}p_{u,v,w_i,w_j}$. For $S=\operatorname{span}(u,v,W)$ use the same definition of $\eta(S)$ in this general dimension $k+2$. Summing (3) in (1) and using (2) on the pair and on the $2k$ entries of $T$ gives
\[
                          L\le\frac{3k-1}{6}\eta(S). \tag{5}
\]
In particular the unrestricted five-plane link is at most $7/3$ in every dimension. If $\eta(S)\le6/7$, every distinguished pair in this seven-plane has $L\le2$. Our earlier reduction with explicit rational dual certificates therefore proves the ordered computational bound for every frame of this support. The same reduction applies on both sides, using the geometric mean of the two independent single-register purity bounds; conjugating a frame in that formula preserves $\eta$ because the Pauli representatives are real. Unequal local register dimensions can be padded on unused qubits. The normalized plane overlaps on the smaller code are unchanged by padding, so its own local estimates still apply. [Five residual coefficients and two needed links](https://github.com/jh005479-sudo/open-math-agents/tree/610d64e5a94840694f91f99215e273154479692f/research-previews/physics/stabilizer-renyi-entropy-schmidt-rank-seven)

There is also a strict deficit for completely mixed weights on the seven-plane. In the skew unitary congruence normal form of the $7\times7$ compressed $B$, write the three possibly nonzero singular values counted once per pair as $s_1,s_2,s_3$. The sum of squared four-index Pfaffians is $\sum_{a<b}s_a^2s_b^2\le\eta(S)\sum_a s_a^2$. This follows by a unitary basis change on the alternating fourth power, or directly by taking the exterior square of the two-form. Its squared two-form norm is $\sum_a s_a^2=\sum_{i<j}|B_{ij}|^2$. Summing (1) over all 35 four-sets and applying (2) to the 21 pairs proves the normalized total is at most $7\eta(S)$. The ordered computational total is seven. If the ordered squared Schmidt coefficients are $t_i=\mu_i^2$ for $0\le i\le6$, the coefficient of $t_6^4$ in the nonnegative spectral-gap expansion is exactly this total. Under $\eta(S)\le6/7$ all other coefficients already obey their ordered bounds. Sierant’s single-register inequality then gives a purity deficit of at least $168\cdot7(1-\eta(S))t_6^4$ on that side. For a physical state satisfying the criterion on both sides the arithmetic mean of the two such deficits is a valid lower bound on its deficit, by the geometric-mean purity comparison.

For unrestricted supports, keep the previous 205 coefficient inequalities. Let the ordered spectral gaps be $\delta_i=t_{i-1}-t_i$ ($1\le i\le6$) and $\delta_7=t_6$. Set $a=\delta_1,b=\delta_2,c=\delta_3,e=\delta_6,f=\delta_7$. In the five remaining coefficient certificates the sums of the newly used link multipliers for cutoff lists $1277,1367,1377,2277,2377$ are $2,2,4,4,2$ respectively. Each link now exceeds its target of two by at most $1/3$. Taking the better of this and the previous coefficient bound, then dividing by repeated-index factorials, gives the following upper bound for the possible normalized overlap excess:
\[
 R'=f^2[(ab+b^2+bc)/3+ac/2]+acef/2 .
\]
The possible physical purity gain is at most $168R'$. Put $X=a+b$, $Y=b+c$, $Z=7f+6e$. Since $X+(Y+2c)+Z\le1$, $ac\le Xc$, $f\le Z/7$, and $28 f^2+84ef\le(112/49)Z^2$, we obtain
\[
 168R'\le(56/49)X(Y+2c)Z^2\le(56/49)/64=1/56 .
\]
The last step is the arithmetic–geometric mean bound for $X,Y+2c,Z/2,Z/2$. The spectrum-specific estimate can be preferable to this uniform constant.

## How often does a random Schmidt support qualify?

Let $U$ be a Haar seven-frame, let $x$ independently be uniform on the unit sphere of $\mathbb C^7$, and fix one skew Pauli $P$. Write $B=U^{\mathsf T}P U$. Conditional on $Ux=y$, the remaining six directions of $S$ form a uniform six-plane in $y^\perp$. The unit vector $P\bar y$ belongs to $y^\perp$. Its squared projection into that six-plane equals $\|Bx\|^2$, by conjugating the coordinates and using that $P$ is real. Consequently $\|Bx\|^2$ has the $\operatorname{Beta}(6,d-7)$ distribution. This follows by taking the first six squared coordinate moduli of a uniform complex unit vector in dimension $d-1$, expressed as independent exponentials divided by their sum. Its upper tail at $v$ is $\sum_{j=0}^5\binom{d-2}{j}v^j(1-v)^{d-2-j}$, as follows by differentiating and checking the endpoint.

In the other order of conditioning, fix $U$. If $\|B\|^2>6/7$, its maximal singular value has multiplicity at least two by skew unitary congruence normal form. Choose two corresponding orthonormal right singular directions. At least the fraction $(1-z)^5(1+5z)$ of uniform test vectors have squared projection at least $z$ on these two directions, by the $\operatorname{Beta}(2,5)$ distribution. Each then has $\|Bx\|^2>6z/7$. Comparing these two probabilities and summing over all skew Paulis yields, for $0<z<1$ and $v=6z/7$,
\[
 \Pr[\eta(S)>6/7]\le\frac{d(d-1)}{2(1-z)^5(1+5z)}
   \sum_{j=0}^5\binom{d-2}{j}v^j(1-v)^{d-2-j}.
\]
At dimensions $32,64,128,256$, take $z=19/20,63/64,127/128,255/256$, respectively. The resulting upper bounds are $7.75\times10^{-6}$, $1.15\times10^{-28}$, $7.25\times10^{-79}$, and $2.76\times10^{-183}$. For two Haar-marginal supports use the sum of their failure bounds; independence is unnecessary. One event per support gives simultaneous control of every frame in that support and every admissible spectrum.

## An explicit dense seven-qubit example

Let the 128 signs $h(x)=(-1)^{f(x)}$ be specified in increasing binary label order by the bits of the hexadecimal integer `cde7feba85a8a43ef580392b675e5e47` (bit zero labels $x=0$). For $0\le j<7$ set $U_{xj}=h(x)(-1)^{x\cdot j}/\sqrt{128}$. Its columns are orthonormal Walsh functions multiplied by the same sign pattern. For $P=X^aZ^b$ skew, the entries of $128 U^{\mathsf T}PU$ are the Walsh transform of $h(x)h(x+a)$ at frequencies $b+i+j$, multiplied by signs from $a,j$ and possibly a common sign. All binary additions here are XOR. The verifier checks positive definiteness of $3\cdot128^2I-5(128U^{\mathsf T}PU)^*(128U^{\mathsf T}PU)$ for every one of the 8,128 skew matrices. Thus $\eta(S)<3/5$ in this example.

This support contains no stabilizer state. Each of its vectors on a fixed low-three-bit slice is a scalar times the same sign function $h$ on the four high bits. A nonzero slice has full support on those four bits. A full-support stabilizer state has phase given, up to global phase, by $i^{\ell(x)}(-1)^{q(x)}$ with $\ell$ linear and $q$ Boolean quadratic, in the usual binary expansion of quadratic phases. Computational-basis postselection of a stabilizer state yields a stabilizer state on every nonzero outcome. For real signs on a full slice the relative phases are $\pm1$, so that their binary signs must be a polynomial of degree at most two: the odd linear phase coefficients must vanish modulo two. On every one of the eight slices the verifier exhibits a three-direction cube whose product of the eight signs is negative, excluding such a polynomial. The seven displayed column vectors also have no nontrivial projective Pauli fixing any one of them. Full support excludes a nontrivial pure diagonal Pauli; for every nonzero shift the program checks its sign derivative is not a Walsh character up to sign. The argument concerns this support and this exhibited basis. [Dehaene–De Moor, binary quadratic forms for stabilizer states](https://arxiv.org/abs/quant-ph/0304125)

## Replay

The argument for arbitrary supports, the Haar estimate and the purity bound are analytic. The standard-library verifier checks all 8,128 positive-definiteness certificates of the explicit example, tests the two descriptions of the four-form overlap at rational non-coordinate frames, verifies the numerical probability bounds by exact arithmetic, and checks the relevant multiplier sums against the prior public certificate. Run `python3 -I check.py` with Python 3.10 or newer. In the pinned mathlib checkout `0df444a360eaa60ab8c11dca51a86af692955474`, run `lake env lean /path/to/Pfaffian.lean`. Its four supporting lemmas cover singularity of odd complex skew matrices, finite summation of the five-plane estimate, the scalar uniform-gap bound and the $\operatorname{Beta}(2,5)$ tail polynomial identity. The operator formulas, probability laws and quantum conclusions are proved in the manuscript.
