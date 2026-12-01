# Unrestricted optimality on an open set of rank-seven Schmidt spectra

Consider seven ordered, positive squared Schmidt coefficients $t_0\ge\dots\ge t_6>0$ with sum one. Write $a=t_0-t_1$, $b=t_1-t_2$, $c=t_2-t_3$, $e=t_5-t_6$, $f=t_6$. In local qubit registers of arbitrary sizes, **every state with this Schmidt spectrum has stabilizer purity at most that of the ordered computational-basis representative** provided
\[
 f^2(ab+2ac+b^2+bc)+2acef\le\tfrac32 f^4. \tag{S1}
\]
There are no restrictions on the Schmidt vectors. It suffices that $a,b,c,e\le f/2$; the fourth and fifth gaps are arbitrary. In particular, the condition holds if $t_0/t_6\le3/2$. Its strict interior contains spectra with seven distinct values. The computational-basis representative attains the upper bound. This is a partial answer to the general rank-seven proposal, which includes arbitrary ratios and gaps. Sierant proved the ordered result for every spectrum of rank at most six and for dyadic-staircase spectra regardless of rank. [Sierant, Theorems 1–2](https://arxiv.org/html/2609.13106v2) · [Original rank-seven proposal](https://github.com/lefttosolve2/open-math-agents/pull/159552)

## Pair link versus the full seven-plane deficit

Take any seven-dimensional Schmidt support $S$ with orthonormal frame. In the notation of the accompanying Pfaffian manuscript, put $x_A=p_A/q$ for each four-set of the seven frame indices, and put $D=7-\sum_A x_A$. This deficit is frame invariant by the trace over the alternating fourth power. For each orthonormal pair $u,v$ in $S$ let $L$ be the sum of the ten normalized overlaps obtained by appending two of the five orthogonal modes. We prove
\[
                         D\ge0,\qquad L\le 2+\tfrac23D. \tag{S2}
\]
This couples the same pair and seven-plane, including when $D=0$.

For one real skew Pauli, its compression is a complex skew contraction $B$. Work in a unitary congruence basis for the associated two-form $\omega$. Write $E_i=g_{2i-1}\wedge g_{2i}$ for three orthonormal pair wedges, $s_i\in[0,1]$, $\lambda_i=s_i^2$, and
\[
 \omega=\sum_{i=1}^3s_i E_i,\quad
 \Omega=\tfrac12\omega\wedge\omega=\sum_{i<j}s_i s_j E_i\wedge E_j.
\]
The seventh basis direction is a kernel direction. A zero $s_i$ is allowed. Let $A$ be the one-body operator with eigenvalue $\lambda_i$ on the $i$th pair and zero on the seventh mode. Let $d\Gamma(A)$ act on $h\wedge k$ as $(Ah)\wedge k+h\wedge(Ak)$. Let $K$ be the anti-linear contraction from two-vectors to two-vectors given by $\langle\Omega,\xi\wedge\zeta\rangle$ with the usual Hermitian pairing; by $K^*K$ we mean the positive Hermitian quadratic form $\xi\mapsto\|K\xi\|^2$. Equivalently, in our displayed basis its matrix is obtained by squaring the real symmetric matrix of signed four-form coefficients indexed by pairs of indices. These definitions are independent of the auxiliary choice of the normal basis. Put
\[
 \alpha=\lambda_1+\lambda_2+\lambda_3,\qquad
 h=\sum_{i<j}\lambda_i\lambda_j,\qquad \gamma=(\alpha-2h)/3 .
\]
The operator estimate we need is
\[
 K^*K\preceq |\omega\rangle\langle\omega|+d\Gamma(A)+\gamma I. \tag{S3}
\]
First, $\gamma+\lambda_i\ge0$ for each $i$. Indeed $\alpha+3\lambda_i-2h$ is affine separately in each of the three $\lambda_j$, so it takes its minimum at a vertex of the unit cube. At vertices with zero, one, two, or three occupied pairs the minimum over the choice of $i$ is respectively $0,1,0,0$.

An exterior basis vector using the seventh mode and one member of pair $i$ is annihilated by $K$ and $\langle\omega|$. The right side on it is $\lambda_i+\gamma$. A wedge using one member from each of two distinct pairs $i,j$ is mapped by $K$ to the complementary member in each of those pairs, up to sign and the factor $s_i s_j$. On these modes (S3) follows from $\lambda_i\lambda_j\le\max(\lambda_i,\lambda_j)$ and $\gamma+\min(\lambda_i,\lambda_j)\ge0$.

The remaining invariant block has basis $E_1,E_2,E_3$. There $K$ has zero diagonal and entry $s_i s_j$ off diagonal. In this block the right side of (S3) minus its left side is exactly
\[
 \operatorname{diag}(\lambda_i+\gamma)+
 \sum_{i<j}(1-\lambda_k)\,|s_i E_i+s_j E_j\rangle\langle s_i E_i+s_j E_j|,\qquad
 \{k\}=\{1,2,3\}\setminus\{i,j\}.
\]
This is positive semidefinite. These three mutually orthogonal types exhaust the 21 two-vectors.

Evaluate (S3) on the unit pair $\xi=u\wedge v$. The squared contraction norm is the sum of the ten squared Pfaffians for that pair, since a repeated direction in an alternating four-form contributes zero. For complex frames one may use the usual two-vector with coefficients $\overline{B}_{ij}$ in the original coordinate basis: its Hermitian matrix elements against wedges reproduce the bilinear Pauli form up to conjugation. In particular the $|\omega\rangle\langle\omega|$ term is $|u^{\mathsf T}P v|^2$, and the one-body term is the sum, for each of $u,v$, of the squared bilinear Pauli entries against a seven-frame of $S$. Formula (2) in the accompanying manuscript gives the following sums over all skew Paulis, with $d$ the physical register dimension:
\[
 \sum_P|\langle\omega,u\wedge v\rangle|^2=d/2,\quad
 \sum_P\langle u\wedge v,d\Gamma(A)(u\wedge v)\rangle=6d,\quad
 \sum_P\alpha=21d/2 .
\]
For the middle value, each of the two distinguished vectors has six other orthonormal partners. Also $h=\|\Omega\|^2$ is the sum of the 35 squared four-index Pfaffians, while $h\le\alpha$ since each $\lambda_i\le1$. Formula (1) of the accompanying manuscript gives $D=\tfrac{2}{3d}\sum_P(\alpha-h)$. Now $\gamma=\tfrac23(\alpha-h)-\tfrac13\alpha$. Multiplying the preceding inequalities by $2/(3d)$ proves (S2). The coefficient $2/3$ in this one-compression operator argument is forced if its other terms are fixed: take singular-pair squares $(1,1,0)$ and a pair wedge using one mode in the third pair and the seventh mode. This example establishes no optimality claim about the physically summed (S2).

## Transferring to the spectrum

Use the seven-frame coefficient certificates from our first contribution. The gaps are $\delta_i=t_{i-1}-t_i$ for $1\le i\le6$ and $\delta_7=f$. The normalized antisymmetric overlap is a polynomial of degree four in these gaps. Its $f^4$ coefficient is exactly $\sum_A x_A$, seven in the ordered computational frame. Of the 209 other coefficients, 204 already have certified upper bounds equal to the ordered coefficients. For the remaining five cutoff lists the augmented certificates use the two pair links $01,02$, each with reference upper bound two. The sums of their nonnegative dual multipliers are $2,2,4,4,2$ for $1277,1367,1377,2277,2377$, respectively. Repeated-index factorials are $2,1,2,4,2$. Consequently (S2) bounds the whole excess by
\[
 D\left[-f^4+\tfrac23\{abf^2+2acef+2acf^2+b^2f^2+bcf^2\}\right].
\]
The earlier certificates are rational and available for replay. Summations here use one deficit for all links in the same support. If all four displayed gaps are at most $f/2$, the brace is at most $5f^4/4+f^4/4=3f^4/2$. [Prior certificate, all 210 ordered cutoffs and the five extra duals](https://github.com/jh005479-sudo/open-math-agents/tree/610d64e5a94840694f91f99215e273154479692f/research-previews/physics/stabilizer-renyi-entropy-schmidt-rank-seven)

Under (S1) the overlap on either physical register is therefore at most its ordered value. Sierant's Proposition 2, Theorem 7 and Eq. (46) imply the single-register purity comparison because the computational diagonal on seven consecutive indices saturates both intermediate comparisons. His Lemma 1 then bounds the bipartite purity by the geometric mean of the single-register bounds, with complex conjugation on one side. The support argument holds for every frame on each side. A smaller qubit register can be padded by fixed computational qubits: the normalized overlap and stabilizer purity are unchanged, as is the ordered comparator. This completes the claimed unrestricted spectral result. [Sierant, Sections III–V](https://arxiv.org/html/2609.13106v2)

The proof is analytic. Run `python3 -I spectrum.py` with Python 3.10 or newer to check the one-compression matrix identity on a grid of exact rational singular values, all eight multiaffine vertices, the per-pair formulas and both spectral polynomials. The four Lean declarations in the accompanying manuscript concern its Pfaffian and arithmetic preliminaries.
