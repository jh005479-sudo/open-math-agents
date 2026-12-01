# The sharp magic-purity bound on faces with two occupied stabilizer outcomes

Let $A$ be a trace-one Hermitian operator on $n$ qubits with $\langle s|A|s\rangle\ge0$ for every pure stabilizer state. These operators form the dual polytope $\Lambda_n$. Consider any $A$ for which a measurement in some stabilizer basis has **at most two nonzero probabilities**. For every $n\ge2$,
$$
\operatorname{Tr}A^2\le 2.
$$
Equality holds exactly for Clifford conjugates of a one-qubit cube vertex tensored with a pure stabilizer state on the other $n-1$ qubits. In the two-outcome hypothesis only the *diagonal probabilities* are restricted. Coherences between the occupied code and its orthogonal complement are allowed.

All the states with purity at most $1/(2^n-1/2)$ thus have nonnegative expectation against these witnesses. For three qubits the threshold is $2/15$. Any witness separating a state in the conjectured ball from stabilizer mixtures must have at least **three positive probabilities in every stabilizer basis**. The general three-qubit inradius remains open. The conjecture is due to Liu, Haug, Ye, Liu and Roth; the dual formulation, the two-qubit spectra and the lower-dimensional vertex construction are established results. [Proposal #155499](https://github.com/lefttosolve2/open-math-agents/pull/155499) · [Liu et al.](https://arxiv.org/abs/2512.16777) · [Zurel and Davis](https://arxiv.org/abs/2602.22336) · [Okay, Zurel and Raussendorf, Theorem 2](https://arxiv.org/abs/2104.05822)

The last assertion about states follows by centered Hilbert–Schmidt Cauchy–Schwarz. For $d=2^n$, $\operatorname{Tr}(A\rho)\ge1/d-\sqrt{(2-1/d)(\operatorname{Tr}\rho^2-1/d)}\ge0$ at the stated purity. Liu and Liu proved a uniform bound for general witnesses by Pauli compression, and Wang improved their numerical recursion. Our proof uses an additional assumption on a measured basis and reaches the conjectured constant on that face. [Liu and Liu, §III](https://arxiv.org/html/2609.03944v3) · [Wang, research release](https://github.com/vexpaer/justsomepaper/releases/tag/e29-magic-purity-threshold-v1.0.0)

## One occupied basis vector

By a Clifford change of basis take the occupied vector to be $|0\rangle$ in the binary computational coordinates $b\in\mathbb F_2^k$. More generally let its diagonal entry be $h\ge0$ without requiring trace normalization. Every matrix element connecting two different unoccupied coordinates vanishes. Indeed $(|i\rangle+\zeta|j\rangle)/\sqrt2$ is a stabilizer state for $\zeta=1,-1,i,-i$, by an invertible affine binary relabeling of an elementary one-qubit stabilizer state. Its nonnegative expectations with both signs make both parts of the matrix entry zero. Hence the matrix has a single diagonal entry $h$ and off-diagonal row $(b_j)_{j\ne0}$ at coordinate zero, with its Hermitian conjugate below.

Take independent uniform $a_l\in\mathbb Z/4$ and $c_{lm}\in\mathbb Z/2$ for $l<m$. Define the diagonal Clifford phases
$$
\chi_j=i^{\sum_l a_lj_l}(-1)^{\sum_{l<m}c_{lm}j_lj_m}.
$$
The state with amplitudes $2^{-k/2}\chi_j$ is obtained by phase and controlled-$Z$ gates from the uniform stabilizer state. Positivity shows that $h+g\ge0$, where $g=2\operatorname{Re}\sum_{j\ne0}b_j\chi_j$. Its first and third moments vanish and $\mathbb E g^2=2\sum_{j\ne0}|b_j|^2$. To check these identities, shifting $a_l$ by two gives an independent binary linear sign. A monomial of degree at most three can survive only when its labels add to zero in $\mathbb F_2^k$. For degree two this requires equal labels. The character of a nonzero label takes all four phases, so only the conjugate products survive. For degree three the surviving candidates have distinct labels $r,s,r+s$. Some $2\times2$ minor on the independent binary rows $r,s$ has determinant one. Toggling its corresponding $c_{lm}$ changes the sign of that cubic monomial regardless of conjugations, giving mean zero.

Taking the mean of $(h+g)(g-h)^2\ge0$ gives $h^3-h\mathbb E g^2\ge0$. For $h=0$, nonnegativity and the zero mean directly imply $g=0$. It follows that
$$
2\sum_{j\ne0}|b_j|^2\le h^2. \tag{1}
$$

Equality for $h=1$ forces $g^2=1$ at every phase assignment, since a finite nonnegative family with zero average vanishes everywhere. We record why this implies exactly one nonzero $b_j$. For distinct nonzero labels $r,s$, the character $\chi_r\chi_s$ in $g^2$ has coefficient $2b_rb_s$. In fact any other pair of signed characters giving this character has the same binary sum $t=r+s$, by linear signs. It has the same quadratic signatures $r_l r_m+s_l s_m$ for each $l<m$. For a pair $x,x+t$ these signatures determine $x$ up to addition of $t$: their differences at $x,x'$ are the off-diagonal coefficients of $(x+x')\wedge t$, which vanish exactly when $x+x'$ is zero or $t$. With the unordered pair now fixed, changing one or both signs produces a distinct character, since the binary linear parts of $\chi_r^2,\chi_s^2$ are independent. Terms involving the same label twice have zero binary sum. The nonconstant coefficient must therefore vanish. A sole nonzero entry then has $|b_j|^2=1/2$ by (1), with $\operatorname{Re}(b_j^2)=0$ because its squared-sign second harmonic must vanish in $g^2=1$. Hence $b_j=(\pm1\pm i)/2$. Affine binary relabeling gives a one-qubit cube vertex on the span of the two labels and a pure stabilizer factor on the remaining qubits.

## Two active coordinates

Choose a Clifford basis carrying the two labels to the two basis states of one logical qubit at syndrome $0\in\mathbb F_2^{n-1}$. This hypothesis is equivalent to deterministic values for $n-1$ independent commuting Pauli observables: two binary strings lie on an affine line, and conversely a joint eigenspace of such a group is a stabilizer code of dimension two. Positivity on the four superpositions used above eliminates every matrix element between unoccupied coordinates. The entire matrix thus has a trace-one $2\times2$ block $B$ in syndrome zero, off-diagonal blocks $C_b$ from each other logical qubit block to the occupied one, and zero elsewhere. Set $T=\sum_{b\ne0}C_bC_b^*$. Then $T\succeq0$ and
$$
\operatorname{Tr}A^2=\operatorname{Tr}B^2+2\operatorname{Tr}T.
$$
For each logical one-qubit stabilizer state $s$ write $h_s=\langle s|B|s\rangle\ge0$. Choose independent uniform binary linear functions $l,m$ on the syndrome and set $P_b=X^{l(b)}Z^{m(b)}$. The controlled gate with branches $P_b$ is Clifford, since it is a product of controlled $X$ and $Z$ gates from syndrome coordinates to the logical qubit. Sandwich the conjugated $A$ against $|s\rangle$ on the logical register. Its expectations on all syndrome stabilizer states are nonnegative, since the corresponding full-system states are Clifford images of stabilizer products. It has one occupied diagonal $h_s$ and off-diagonal entries $\langle s|C_bP_b|s\rangle$. Equation (1) applies. At any fixed $b\ne0$, $P_b$ is uniform over four projective Paulis and $\mathbb E P_b|s\rangle\langle s|P_b^*=I/2$. Averaging (1), with no independence required between different $b$, gives
$$
\langle s|T|s\rangle\le h_s^2 \qquad\text{for all six logical stabilizer states.} \tag{2}
$$

## The one-qubit inequality

Write $B=(I+r\cdot\sigma)/2$ and $T=(tI+z\cdot\sigma)/2$. Here $|r_i|\le 1$ by stabilizer positivity, $t=\operatorname{Tr}T\ge\|z\|_2$, and (2) says $2(t\pm z_i)\le(1\pm r_i)^2$. Reflecting coordinates of both real vectors lets us assume $r_i\ge0$. Put $s=\sum_i r_i^2$, $m=\min r_i$, $M=\max r_i$, $u=\sum_i r_i$, and $w=\sum_i r_i^3$. Adding opposite signs and then using the minus inequalities weighted by $r_i$ gives
$$
2t\le1+m^2,\qquad
2t(u-\sqrt s)\le u-2s+w.
\tag{3}
$$
The second bound uses $r\cdot z\le\sqrt s\,t$. We claim $4t\le3-s$. If $s+2m^2\le1$ the first bound suffices. In the other case $u>\sqrt s$, since at most one nonzero coordinate would give $m=0$ and $s\le1$. The desired conclusion from the second bound amounts to
$$
D=(1-s)u+4s-2w-(3-s)\sqrt s\ge0.
$$

* For $1\le s\le3$, use $u\le\sqrt{3s}$ and $w\le s$. This bounds $D$ below by $\sqrt s(\sqrt s-1)[2-(\sqrt3-1)(\sqrt s+1)]\ge0$.
* For $s\le1$ and $s+2m^2\ge1$, we have $s\ge3/5$ since $3m^2\le s$. Also $M^2\le s-2m^2\le2s-1\le s^2$. Using $u\ge\sqrt s$ and $w\le Ms$ therefore bounds $D$ below by $2\sqrt s[(2-s)\sqrt s-1]$. This is nonnegative: $s(2-s)^2-1=(s-1)(s^2-3s+1)\ge0$ for $3/5\le s\le1$.

Now $\operatorname{Tr}B^2=(1+s)/2$, proving $\operatorname{Tr}A^2\le2$.

For equality, if $s+2m^2<1$ the first bound in (3) is strict compared with the target. At $s+2m^2\ge1$ with $s<1$, the polynomial bound above is strict, and $u>\sqrt s$ unless there is only one nonzero entry, which cannot occur there. For $1<s<3$ the first displayed lower bound on $D$ is also strict. At $s=1$ one has $D=2(1-w)$. Equality therefore requires one $r_i=1$ and both other entries zero, including the case $u=\sqrt s$. The active block $B$ is a pure logical stabilizer state; choosing its eigenbasis leaves a single occupied coordinate, whose equality case was classified above. At $s=3$ equality forces $t=0$ and $r_i=1$ for each $i$ in the reflected convention, giving a logical cube vertex directly. Conversely such embeddings are stabilizer-positive and have purity two. Stabilizer positivity follows also by taking the partial inner product of a pure stabilizer with the fixed pure stabilizer factor: the result is zero or proportional to a logical stabilizer state, by Pauli measurement closure. The embedded vertices were constructed by Okay, Zurel and Raussendorf. [Okay et al.](https://arxiv.org/abs/2104.05822)

## A necessary matrix inequality in every stabilizer basis

This test also treats witnesses with any number of positive diagonal probabilities. Fix any stabilizer basis, use its Clifford coordinates, let $p_i=A_{ii}$, and set $H=A-\operatorname{diag}(p)$. Write $v=\operatorname{Tr}H^2$. Then
$$
2\operatorname{Tr}H^3\ge v(v-1).
$$
In particular, if $\operatorname{Tr}H^3\le0$ in even one stabilizer basis, the witness satisfies $\operatorname{Tr}A^2\le1+\sum_i p_i^2\le2$. This covers a triangle-free graph of nonzero off-diagonal entries, and also purely imaginary off-diagonal entries in the chosen Clifford coordinates: the corresponding Hermitian $H$ is $i$ times a real skew matrix and has zero cubic trace. A possible witness with purity above two must instead have positive $\operatorname{Tr}H^3=6\sum_{i<j<k}\operatorname{Re}(H_{ij}H_{jk}H_{ki})$ in every stabilizer basis.

For the flat stabilizer vector $\phi_j=d^{-1/2}\chi_j$ used above, set $X=d\langle\phi|A|\phi\rangle$. It is nonnegative, and its mean is one. The diagonal Clifford phases match the balanced monomial moments of independent uniform circle phases through degree three on each side. This ensemble is the degree-three case of the discrete diagonal designs of Nakata, Koashi and Murao. Their phase alphabet has four choices on single qubits and two on pairs. We give a direct check for this case. [Nakata, Koashi and Murao, Theorem 1 and Proposition 3](https://arxiv.org/pdf/1311.1128)

List three labels on each side of a monomial $\chi_i\chi_j\chi_k\overline{\chi_{i'}\chi_{j'}\chi_{k'}}$. Degree one or two can be padded by common zeros. Regard either triple as a three-row binary matrix of bit coordinates. Averaging the phase gates requires each column to have equal weight modulo four across the two lists, hence equal weight in $\{0,1,2,3\}$. Averaging the controlled-$Z$ gates requires each pair of columns to have equal intersection size modulo two. Weight zero and three columns are determined. For a column of weight one or two, its minority row position determines it, given its weight. For any pair of such columns their known weights and intersection parity determine whether the minority positions coincide: this follows by complementing weight-two columns to singletons. Thus the partition of columns by minority position agrees, so one permutation of the three rows identifies the two triples, including repeated labels. Conversely equal multisets of rows give the same phase product for every draw. This is exactly the independent-phase rule for balanced monomials.

Expanding $X-1=\sum_{i\ne j}H_{ij}\overline{\chi_i}\chi_j$ now gives $\mathbb E(X-1)^2=v$ and $\mathbb E(X-1)^3=2\operatorname{Tr}H^3$. In the second moment only opposite directed edges survive. In the third moment the zero diagonal forces three distinct vertices on a directed three-cycle. Its three edges can be ordered six ways in the expansion, while its cyclic rotations are counted three times in the trace. Finally $\mathbb E[X(X-(1+v))^2]\ge0$ expands to the claimed bound. This is a condition on entries of dual witnesses. The original Triangle Criterion of Liu et al. tests a different family of observables built from triples of stabilizer projectors. [Liu et al., equation (2)](https://arxiv.org/pdf/2512.16777)

## Verification

The proof on all qubit registers, its equality classification, and the matrix-inequality applications are analytic. Run `python3 -B check.py` (standard Python 3.8+). It enumerates the 512 three-qubit flat phase assignments, tests all 1,080 three-qubit stabilizer states on two exact witnesses, verifies 96 controlled Pauli averages and checks 10,188 distinct signed pair-character keys across one to six qubits. It also verifies the balanced triple-character signatures and compares the quadratic and cubic moments of a dense off-diagonal Hermitian matrix with direct matrix traces.

`Faces.lean` verifies five supporting steps: the scalar star second moment (including zero trace), the low- and high-Bloch-length algebraic bounds, the purity conversion and the nonnegative third-moment estimate. Run `lake env lean -j 1 Faces.lean` with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.
