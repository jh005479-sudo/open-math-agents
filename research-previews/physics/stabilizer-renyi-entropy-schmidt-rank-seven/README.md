# Computational-basis optimality for rank-seven entanglement on three qubits per side

The stabilizer Rényi-2 entropy of a bipartite pure state measures its departure from the class of stabilizer states. For a six-qubit state of Schmidt rank seven, the least entropy over **all local unitaries on the two three-qubit systems** is achieved by aligning the Schmidt vectors with the ordered computational bases. This holds for every rank-seven Schmidt spectrum.

For arbitrary local system sizes, the same conclusion holds whenever the largest three Schmidt coefficients coincide or the second through fourth coincide. For every other rank-seven spectrum the possible gain in stabilizer purity over the computational basis is at most **$3/112$**, with a sharper spectrum-specific expression below. These results leave the unrestricted larger-dimensional case in the proposal open. [Left to Solve proposal #159552](https://github.com/lefttosolve2/open-math-agents/pull/159552) · [Open Quantum Problems E27](https://open-quantum-problems.vercel.app/p/E27)

## From stabilizer purity to a weighted collection of four-element sets

Write $F_2(\psi)=2^{-N}\sum_P |\langle\psi|P|\psi\rangle|^4$, summed over phase-free Pauli strings on all $N$ qubits. The entropy is $-\log_2 F_2$. In a balanced bipartition of local dimension $d=2^n$, let $M$ be diagonal with the decreasing Schmidt coefficients $\mu_0,\ldots,\mu_6$, followed by zeros. Write $F_{\rm CB}$ for the purity of $\sum_i\mu_i|ii\rangle$ and $F_*$ for the maximum over local unitaries. Adding local qubits initialized to zero leaves stabilizer purity unchanged. Thus a bound on the balanced system of the larger local size gives the same upper bound on the unbalanced system by padding the smaller side.

We use Piotr Sierant's v2 preprint. Its Lemma 1 and Eq. (23) identify $F_*$ with the maximum of a single-unitary functional $G(V)$. Its Proposition 2 and Theorem 7, combined as in Eq. (46), give for rank at most seven

$$
G(V)-F_{\rm CB}\ \le\ 42d\,[c_{\rm F}(V M^2 V^*)-c_{\rm F}(M^2)].
$$

In this step one uses Eq. (42), drops the nonnegative defect, and uses $Q_{(1^4)}(V M V^*)\le(4/d)c_{\rm F}(V M^2 V^*)$ from Theorem 7. Both inequalities are equalities at $V=I$ for the rank-seven ordered diagonal. The rank-six overlap theorem is a subsequent step in Sierant's proof. We address the overlap here. [Sierant, Sections III–V and Appendix C](https://arxiv.org/html/2609.13106v2)

Let $q=4/d$, $L=\{0,\dots,6\}$, and let $u_i$ be the first seven columns of $V$. For $A\subset L$ of size four write $u_A$ for the normalized exterior basis vector with these indices in increasing order, and $p_A=\|\Pi_{\rm F}u_A\|^2$, where $\Pi_{\rm F}$ is Sierant's antisymmetric stabilizer projector. Complementation inside $L$ indexes the 35 variables $x_T=p_{L\setminus T}/q$ by triples $T\subset L$. All are nonnegative. Set $t_i=\mu_i^2$. By Eq. (47),

$$
c_{\rm F}(V M^2 V^*)/q
=\sum_{|T|=3} x_T\prod_{i\in L\setminus T}t_i.
$$

At the computational basis the variables are $x_T^0=1$ if the bitwise exclusive-or of the three labels in $T$ is $7$, and zero otherwise. Indeed the exclusive-or of all seven labels is $7$, and a coordinate four-set has $p_A=q$ exactly when its exclusive-or is zero (an affine plane). The seven nonzero triples have exactly one occurrence of each pair across them. In particular Eqs. (42)–(46) give the explicit reference purity $F_{\rm CB}=7(\sum_i t_i^2)^2-6\sum_i t_i^4+168\sum_{T:\,x_T^0=1}\prod_{i\in L\setminus T}t_i$.

## The equations specific to local dimension eight

Extend the seven columns to any full orthonormal basis of eight. For every triple $S$ in that basis, Eq. (178) (or its use in the proof of Proposition 10) gives the exact sum

$$
\sum_{A\supset S,\ |A|=4}p_A=q,
$$

where $p_A$ here also includes the four-sets containing the eighth mode. Summing over triples containing a fixed pair shows that the sum over four-sets containing that pair is $3q$: six triples contain the pair and each four-set with that pair was counted twice. Likewise the sum over four-sets containing a fixed single label is $7q$, and the total is $14q$, by the incidence counts $\binom72/3=7$ and $\binom83/4=14$.

For a five-subset of this basis, use inclusion–exclusion on its three omitted modes. The sum of the $p_A$ for its internal four-sets equals
$14q-3(7q)+3(3q)-q=q$. Apply this to $L\setminus\{i,j\}$ for each pair of the seven frame labels. This gives **21 equalities**

$$
\sum_{T\supset\{i,j\}}x_T=1.
$$

The numerical coefficients here use dimension eight. In larger ambient dimensions the omitted modes extend beyond this triple.

## Inequalities in every local dimension

Four families of rows hold for the same frame in every $d=2^n\ge 8$.

1. For each pair $\{r,s\}\subset L$, $\sum_{T\supset\{r,s\}}x_T\le1$ by the five-plane bound on $L\setminus\{r,s\}$ (Corollary 4).
2. For $r\in L$ and a triple $D\subset L\setminus\{r\}$, $\sum_{T:\,r\in T\subset D\cup\{r\}}x_T\le1$. Apply the triangle row of Proposition 10 to the six-frame $L\setminus\{r\}$. Its complementary-edge variable on $ij$ is $x_{rij}$.
3. For $r,s\in L$, $r\ne s$, $\sum_{T:\,r\in T,\,s\notin T}x_T\le2$. This is the five-vertex odd-set row on the same six-frame, excluding $s$.
4. For a four-subset $K\subset L$, $\sum_{T\subset K}x_T\le1$. Each complementary four-set contains the fixed triple $L\setminus K$. Its four possible fourth modes occur in the exact three-particle sum of Eq. (178), along with other nonnegative terms when the frame does not exhaust the system.

These are 21, 140, 42 and 35 inequalities respectively. [Sierant, Theorem 17, Corollary 4 and Proposition 10](https://arxiv.org/html/2609.13106v2)

## Simultaneous bounds for every ordered spectrum

Define the seven nonnegative gaps by $\delta_j=t_{j-1}-t_j$ for $1\le j\le 6$ and $\delta_7=t_6$. Thus $t_i=\sum_{j>i}\delta_j$ and $\sum_j j\delta_j=\sum_i t_i=1$. To expand the overlap, take a sorted list of four cutoffs $h=(h_1,h_2,h_3,h_4)$ from $1,\ldots,7$, allowing repetition. For a triple $T$, let $w_h(T)$ count the permutations $(a_1,a_2,a_3,a_4)$ of $L\setminus T$ for which $a_j<h_j$ at every position. If $m_j$ is the multiplicity of cutoff $j$, then the coefficient of $\prod_j\delta_j^{m_j}$ in the overlap divided by $q$ is $w_h\cdot x/\prod_j m_j!$. The divisor removes the orderings of repeated cutoffs.

There are $\binom{10}4=210$ cutoffs. For each, the files give two exact dual inequalities. A dual consists of rational multipliers for rows of the preceding systems. The weighted sum of rows dominates $w_h$ coordinate by coordinate, so $x\ge0$ bounds the objective by the weighted sum of right hand sides. Multipliers may have either sign for the 21 exact equations and are nonnegative for all upper-bound rows. The verifier reconstructs every row, weight and comparator from the index definitions and checks the claims by integer multiplication.

* In dimension eight the certified bound is $w_h\cdot x^0$ for every cutoff. Summing with the nonnegative gap monomials gives $c_{\rm F}(V M^2 V^*)\le c_{\rm F}(M^2)$. Sierant's inequality above proves $F_*=F_{\rm CB}$.
* In every dimension the same coefficient bound holds for 205 of the 210 cutoffs. For $1277,1367,1377,2277,2377$ the excess over $w_h\cdot x^0$ is bounded by $1,1/2,1,2,1$, respectively. After dividing by the respective multiplicity factorials, each of these five monomials has excess coefficient at most $1/2$.

Consequently write

$$
R=\frac{\delta_7}{2}\left[\delta_7(\delta_1+\delta_2)(\delta_2+\delta_3)
       +\delta_1\delta_3\delta_6\right].
$$

The all-dimension overlap excess is at most $qR$. Since $42dq=168$ this gives $0\le F_*-F_{\rm CB}\le168R$. It is zero if $\delta_1=\delta_2=0$ or $\delta_2=\delta_3=0$, proving the two arbitrary-size cases in the opening paragraph.

To obtain a uniform bound, set $a=\delta_1,b=\delta_2,c=\delta_3,e=\delta_6,f=\delta_7$, $X=a+b$, $Y=b+c$, and $Z=7f+6e$. The normalization gives $X+Y+Z\le1$. Since $ac\le XY$ and $49 f(f+e)\le Z^2$,

$$
168R\le (84/49)XY Z^2\le (84/49)/64=3/112,
$$

where the arithmetic–geometric mean inequality is applied to $X,Y,Z/2,Z/2$. This is an upper bound on a possible purity gain. A positive gain for an actual state would require a separate construction.

## One geometric inequality sufficient for the remaining cases

There is a single kind of experimental or analytic counter-test for the remaining overlap question. For every orthonormal pair $u,v$ and orthonormal five-frame $w_1,\ldots,w_5$ perpendicular to it, consider

$$
\sum_{a<b}\bigl\|\Pi_{\rm F}
  (u\wedge v\wedge w_a\wedge w_b)\bigr\|^2\ \le\ 2q.
$$

This inequality for all such frames is **equivalent to the universal rank-seven computational-basis overlap bound** in the given local dimension. For necessity, give $u,v$ eigenvalues $1,1$ and each $w_a$ eigenvalue $\epsilon>0$ in $N$, rescaling the spectrum if desired. In $c_{\rm F}(N)$ the $\epsilon^2$ coefficient is exactly the sum in question. In the sorted computational basis precisely two four-element planes contain the first two labels, giving coefficient $2q$. Divide the overlap comparison by $\epsilon^2$ and take $\epsilon\downarrow0$.

Conversely the displayed inequality supplies the row $\sum_{T:\,T\cap\{i,j\}=\varnothing}x_T\le 2$ for every choice of the two distinguished modes. Five additional dual certificates in the files now give the exact computational-basis comparator for the five residual coefficients. In fact the certificates use added rows only for the ordered-frame pairs $\{0,1\}$ and $\{0,2\}$. It follows that proving the displayed inequality in all local dimensions would resolve the proposal by Sierant's reduction. A failure of the inequality would refute the intermediate overlap bound; the nonnegative defect in Eq. (42) would still have to be addressed to disprove the original purity conjecture.

The displayed inequality holds in every dimension if the span of $u,v$ is a two-dimensional stabilizer code. First consider two computational-basis vectors with distinct labels $s,t$. The plane expansion of $\Pi_{\rm F}$ in Corollary 2 pairs every unused coordinate $z$ with $z\mathbin{\rm xor}s\mathbin{\rm xor}t$. Its contraction in the fixed pair, divided by $q$, is the projector onto the span of the resulting mutually disjoint coordinate two-forms $e_{z_j}\wedge e_{z'_j}$. Indeed, for each plane direction containing the fixed pair's displacement, exactly one plane of that direction contains the two fixed letters. Other directions contribute zero.

Let $W$ be any complex five-plane of the remaining coordinates. Give the disjoint two-forms independent random signs and sum them to a form $h$. The desired left hand side divided by $q$ equals the expectation of $\|P_{\Lambda^2 W}h\|^2$, since cross terms average to zero. The skew matrix of $h$ on the full remaining coordinates consists of signed two-by-two unitary blocks and has norm one. Compression to $W$ yields a five-by-five complex skew matrix of norm at most one and rank at most four. Its squared Frobenius norm is at most four, so the squared norm of its two-form is at most two. Averaging proves the bound. The stabilizer projector is Clifford-invariant by Eq. (38), every two-dimensional stabilizer code is a Clifford image of such a coordinate pair, and changing the orthonormal basis inside that two-space multiplies its wedge by a phase.

## Verification and scope

Run `python3 check.py` in this directory. The script uses Python's standard library, reads `dual.json`, and verifies 425 integer dual certificates against all 35 coordinates apiece. The data stores a positive denominator and the indexed nonzero integer numerators of each dual. It can be checked without an optimization package. The verifier also checks the computational-basis solution against every row and the five multiplicity factors.

The file `Gap.lean` proves the general dual-summation inference over real finite arrays and the scalar $3/112$ estimate. It uses Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1 and runs with `lake env lean Gap.lean` in that environment. The finite dual data are checked by Python. The quantum-to-linear reduction uses the cited preprint and the analytic argument above. The public proposal asks for the unrestricted result in all local dimensions with a Lean proof or counterexample. This manuscript is partial progress on that target.
