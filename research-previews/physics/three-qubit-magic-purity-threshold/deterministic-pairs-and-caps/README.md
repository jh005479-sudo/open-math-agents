# Three-qubit magic witnesses with two deterministic Pauli measurements

Let $A$ be Hermitian with trace one, and suppose $\langle s|A|s\rangle\ge0$ for every pure three-qubit stabilizer state. Call a nonidentity Hermitian tensor Pauli $P$ deterministic if $|\operatorname{Tr}(PA)|=1$, counting $P$ and $-P$ as one observable. If **two different projective Pauli labels are deterministic**, then
$$
  \operatorname{Tr}(A^2)\le 2.
$$
Equality occurs precisely at Clifford conjugates of a one-qubit cube vertex $(I\pm X\pm Y\pm Z)/2$ tensored with two pure stabilizer ancillas. Two independent deterministic measurements may anticommute because a dual witness need only be nonnegative on stabilizers.

Consequently every density matrix of purity at most $2/15$ passes every such witness test. By centered Hilbert–Schmidt Cauchy–Schwarz, $\operatorname{Tr}(A\rho)\ge1/8-\sqrt{(2-1/8)(2/15-1/8)}=0$. A separating witness for the proposed purity ball would therefore have at most one deterministic nonidentity Pauli. An independent estimate in [Neighborhood.md](Neighborhood.md) also rules out every witness with $\operatorname{Tr}(EA)\ge 5/3$ for at least one known embedded cube $E$, without requiring even one deterministic Pauli. The unrestricted inclusion of that ball remains open. [Proposal #155499](https://github.com/lefttosolve2/open-math-agents/pull/155499) · [Liu, Haug, Ye, Liu and Roth, Conjecture 1](https://arxiv.org/html/2512.16777v2) · [Zurel and Davis, §V.1](https://arxiv.org/html/2602.22336v1)

For example, $A=(I+X+Z)\otimes I_4/8$ has exactly two deterministic nonidentity observables. It has four strictly negative eigenvalues, and every stabilizer basis has at least four positive outcomes. Thus the hypotheses here also reach witnesses outside the two earlier classes on this proposal.

## Reduction to a six-vertex graph

For two commuting deterministic Paulis, complete them to a stabilizer basis. At most two of its eight outcomes have positive weight, since the other outcomes belong to zero-weight marginal sectors and all weights are nonnegative. The bound and equality classification on this face follow from the earlier two-outcome result. We treat two anticommuting Paulis below. The equality examples were constructed earlier by Okay, Zurel and Raussendorf and appear in Liu et al.'s Triangle Criterion. [Two-outcome face proof](https://github.com/jh005479-sudo/open-math-agents/tree/bf9f4a0dd9e05b68d11733c091f061e909b181cf/research-previews/physics/three-qubit-magic-purity-threshold/two-outcome-faces) · [Vertex embeddings, Theorem 2](https://arxiv.org/abs/2104.05822) · [Triangle Criterion, equation (3)](https://arxiv.org/html/2512.16777v2)

By a Clifford change of coordinates including Pauli sign flips, take the two expectations to be $+1$ on $X\otimes I$ and $Z\otimes I$. The compression onto either negative sector vanishes. Indeed, it is a trace-zero Hermitian operator nonnegative on logical stabilizer states. In a joint stabilizer eigenbasis of any logical Pauli all of its diagonal entries must vanish, forcing all Pauli coefficients to vanish. Expanding in first-register Paulis now gives
$$
 A=\tfrac12[(I+X+Z)\otimes B+Y\otimes D],
 \qquad \operatorname{Tr}B=1 .
$$
For the 15 nonidentity logical Paulis $R$ let $x_R=|\operatorname{Tr}(BR)|$ and $y_R=|\operatorname{Tr}(DR)|$. Write $U=\sum x_R^2$, $V=\sum y_R^2$, and $W=(\operatorname{Tr}D)^2$. All magnitudes are at most one, as expectations of physical Pauli measurements. Orthogonality gives
$$
 8\operatorname{Tr}(A^2)=3+3U+V+W. \tag{1}
$$

If $R,S$ anticommute, let $T$ be the projective Hermitian label of $iRS$. The joint measurements of the commuting pair $(X\otimes R,Z\otimes S)$ and of $(Z\otimes R,X\otimes S)$ have identical individual expectations $\operatorname{Tr}(BR),\operatorname{Tr}(BS)$. Their product expectations are opposite and have magnitude $y_T$, since $XZ=-ZX$. Both pairs have nonnegative joint probabilities, obtained by sums in a common stabilizer basis. Choose the two individual outcome signs to subtract both individual magnitudes, then choose the pair orientation to subtract $y_T$. The resulting joint probability gives
$$
  x_R+x_S+y_T\le1. \tag{2}
$$

Identify the logical Paulis with the edges of $K_6$. For an explicit convention use the five pairwise anticommuting $\gamma_i=XI,YI,ZX,ZY,ZZ$ as labels of the five edges $i6$. Label $ij$ for $i,j\le5$ by $i\gamma_i\gamma_j$, up to sign. These 15 labels are distinct. Incident edges anticommute, and their product up to phase labels the third edge of their triangle. Thus (2) says $x_{ij}+x_{ik}+y_{jk}\le1$ for distinct vertices. The duad representation of two-qubit Paulis is classical. [Lévay, Holweck and Saniga, §2](https://arxiv.org/abs/1704.01598)

## A weighted matching inequality

For any nonnegative edge weights $x,y$ in $[0,1]$ satisfying the triangle constraints above,
$$
         4\sum_e x_e^2+\sum_e y_e^2\le15 . \tag{3}
$$
Set $D_{jk}=\max_{i\notin\{j,k\}}(x_{ij}+x_{ik})$. We prove $4\sum x_e^2\le\sum D_e$. Since $D_e+y_e\le1$ and $y_e^2\le y_e$, this implies (3).

The heavy edges, those with $x_e>1/2$, form a matching $M$ by (2). Put $L(x)=\sum_{e\notin M}2x_e+\sum_{e\in M}(6x_e-2)$. The two secant lines of $4x^2$ on $[0,1/2]$ and $[1/2,1]$ give $4\sum x_e^2\le L(x)$. To show $L(x)\le\sum D_e$ for each fixed $M$, average $x$ over all permutations preserving $M$. The linear $L$ is unchanged and the convex, invariant sum of the maxima $D_e$ can only decrease. The averaged heavy edges share value $h$. Edges connecting different matched pairs, edges from a matched to an unmatched vertex, and edges joining unmatched vertices have respective values $c,u,v$ whenever present. Each low weight is at most $1/2$, and $h+c,h+u\le1$ when these edge types occur.

* For $|M|=0$, each maximum is at least the average of its four candidates. Summing these averages gives $2\sum_e x_e=L(x)$ since each edge appears in eight candidates.
* For $|M|=1$, the sum of maxima is $8h+10u+12\max(u,v)$ and $L=6h-2+16u+12v$. Their difference is at least $2h+2-6u\ge 8h-4\ge0$.
* For $|M|=2$, the sum is $4\max(c,u)+4\max(h+c,2u)+8h+10u$. Here $L=12h-4+8c+16u+2v$. Subtracting $L$ leaves at least $4-6u-2v\ge0$.
* For $|M|=3$, the sum is $12h+18c$ and $L=18h-6+24c$. Their difference is $6(1-h-c)\ge0$.

## Combination with the stabilizer second moment

For every two-qubit stabilizer state $s$, the first-qubit $Y$ measurement gives $|\langle s|D|s\rangle|\le\langle s|B|s\rangle$. The two-qubit stabilizer states are a complex projective 2-design. Equivalently, in the mean of the squared expectation of a Hermitian $H$, the identity coefficient contributes $(\operatorname{Tr}H)^2/16$ and each squared nonidentity Pauli coefficient contributes $|\operatorname{Tr}(RH)|^2/80$. To see this directly, average uniformly over the 15 maximal commuting triples and their four joint eigenstates. Averaging the four characters kills distinct Pauli cross terms, and each nonidentity Pauli belongs to three triples. Squaring the pointwise bound and averaging therefore gives
$$
              V+5W\le5+U. \tag{4}
$$
Add four times (3) to (4) and divide by five. This gives $3U+V+W\le13$ as required by (1).

At equality both (3) and (4) are equalities, so $W=U-2$ and $2\le U\le3$. The secants in the proof of (3) are strict except at $x_e\in\{0,1/2,1\}$. Suppose no edge has weight one. In the empty-matching case every maximum must equal the average of its four candidates, so $x_{ij}+x_{ik}=x_{aj}+x_{ak}$ for four distinct $i,a,j,k$. With $i,a$ fixed the four numbers $x_{ij}-x_{aj}$ for $j\notin\{i,a\}$ thus have all pairwise sums zero, so all are zero. All incident edge values agree and hence all 15 weights coincide. This would give $U=0$ or $15/4$, both outside $[2,3]$. Some $x_R=1$ follows. Then $I\otimes R$ and $X\otimes I$ are two independent commuting deterministic measurements. The preceding commuting equality classification applies. Conversely each known cube embedding has the stated norm and has multiple deterministic labels.

The unrestricted three-qubit estimates by Liu and Liu and Wang use the compression recursion. The two-qubit dual-vertex enumeration and the known embedded cube examples are published inputs to the surrounding problem. The argument here restricts three-qubit *witnesses* by two deterministic Pauli marginals; the other expectations can be fractional. [Liu–Liu, Appendix A](https://arxiv.org/html/2609.03944v3) · [Wang, research release](https://github.com/vexpaer/justsomepaper/releases/tag/e29-magic-purity-threshold-v1.0.0) · [Zurel–Davis](https://arxiv.org/html/2602.22336v1)

## Verification

The operator theorems, graph argument and equality classifications are analytic. With Python 3.8 or later, run `python3 -B check.py` and `python3 -B neighborhood.py` in this directory. The first standard-library checker verifies the signed Pauli and design conventions, exact half-integral graph configurations, and rational physical witnesses against all three-qubit stabilizer tests. The second enumerates all 1,152 signed path pairs and tests all 10,080 cube embeddings, 150 mixtures inside the cap and 60 pure-state controls. `Matching.lean` checks the two secants, the three nonempty matching-size comparisons, the scalar purity bound, the ordered-deficit quadratic and the cap endpoint conversion. There are seven supporting declarations. Use `lake env lean -j 1 Matching.lean` with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.
