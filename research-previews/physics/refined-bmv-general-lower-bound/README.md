# Refined BMV trace inequalities for a Hamiltonian with two energy levels

Let $A=e^H$, $B=e^K$, and let $\mathcal A_{n,m}(A,B)$ be the mean trace of all words with $n$ copies of $A$ and $m$ copies of $B$. If $H$ has at most two distinct eigenvalues, then for every finite dimension and every $n,m\ge1$,

$$
\operatorname{Tr}e^{nH+mK}
\ \le\ \operatorname{Tr}[(A^{n/m}B)^m]
\ \le\ \mathcal A_{n,m}(A,B)
\ \le\ \operatorname{Tr}(A^n B^m).
$$

The eigenspaces of $H$ can have any multiplicities and $K$ is an arbitrary Hermitian matrix. By exchanging the factors, the proposed trace-exponential lower bound and the clustered upper bound also hold whenever $K$ has at most two energy levels. The upper inequality can fail outside this class. The proof below gives explicit commutator bounds on both word-average gaps and an open neighborhood of each noncommuting two-level example on which the proposed lower inequality holds for unrestricted spectra. The proposed lower inequality for two unrestricted Hamiltonians remains open. [Left to Solve #153926](https://github.com/lefttosolve2/open-math-agents/pull/153926) · [Hägele's original problem](https://oqp.iqoqi.oeaw.ac.at/refinement-of-the-bessis-moussa-villani-conjecture) · [Cha and Lee's upper-bound counterexamples](https://arxiv.org/abs/2603.19927)

## A positive distribution for symmetrized traces

The scalar-$A$ case is equality throughout. Otherwise write $A=aP+bQ$, where $P,Q=I-P$ are the two spectral projections and $a>b>0$. For $B\succeq0$ set $C=B^{1/2}P B^{1/2}$ and $D=B^{1/2}Q B^{1/2}$. For a fixed $m$ define real weights $W_k$ by

$$
\operatorname{Tr}[(D+zC)^m]=\sum_{k=0}^{m}W_k z^k .
$$

Both $C$ and $D$ are positive semidefinite. The polynomial form of the Bessis–Moussa–Villani theorem therefore gives $W_k\ge0$. Their sum is $\operatorname{Tr}(B^m)$. This is where grouping all paths with the same sector count matters. An individual cyclic product of more than two positive factors need not have a nonnegative trace. [Lieb and Seiringer, equivalent polynomial formulation](https://arxiv.org/abs/math-ph/0210027) · [Stahl's proof of BMV](https://arxiv.org/abs/1107.4875)

For $s=(s_1,\ldots,s_m)\in\mathbb R^m$, let $F(s)$ be the average over all permutations $\pi$ of the trace of $A^{s_{\pi(1)}}B\cdots A^{s_{\pi(m)}}B$. Then

$$
F(s)=\sum_{k=0}^m\frac{W_k}{\binom mk}
  \sum_{|T|=k}a^{\sum_{j\in T}s_j} b^{\sum_{j\notin T}s_j}.
$$

Indeed, expand each $A^{s_j}=a^{s_j}P+b^{s_j}Q$. A cyclic trace with a particular sector pattern is the corresponding cyclic trace word in $C,D$, by inserting the half powers of $B$. The permutation average makes its scalar factor depend only on the number $k$ of $P$ occurrences. The traces of all such patterns sum to the coefficient $W_k$.

This is a positive exponential-sum representation. For $B\ne0$, dividing by $b^{\sum s_j}\operatorname{Tr}(B^m)$ gives the moment generating function at $s\log(a/b)$ of an exchangeable binary vector. Choose $k$ with probability $W_k/\operatorname{Tr}(B^m)$, then choose a uniform $k$-subset for its ones. Hölder's inequality gives joint log-convexity. Since $F$ is symmetric and convex, it is Schur-convex: at fixed sum it can only increase when the gap vector is replaced by one that majorizes it.

To see why the positive representation does not follow from the same argument for an arbitrary spectral partition, take the coordinate spectral projections of a three-level $A$ and
$B=\left(\begin{smallmatrix}4&1&1\\1&5&-1\\1&-1&6\end{smallmatrix}\right)$, which is positive definite by strict diagonal dominance. For $m=3$ the coefficient with one occurrence of each sector is $6B_{12}B_{23}B_{31}=-6$. This example concerns the grouped proof and makes no claim of failure of the proposed lower inequality.

## Recovering the word average

A cyclic trace can start at any occurrence of $B$. Mark one of the $m$ letters $B$ in a uniformly chosen word, rotate it to a prescribed position and record the $m$ nonnegative numbers of $A$'s between successive $B$'s. The resulting weak composition of $n$ is uniform. Equivalently each composition has $n+m$ preimages among the $m\binom{n+m}{m}$ marked words, with the original start recorded, even for periodic words. Because the uniform composition law is permutation-invariant, averaging its cyclic traces gives exactly the same result as averaging $F(s)$ over these compositions. [Hägele, Lemma 3 and the cyclic path expansion](https://arxiv.org/html/2611.00129v1)

Each composition is majorized by $(n,0,\ldots,0)$ and majorizes $(n/m,\ldots,n/m)$. The corresponding symmetrized traces are $\operatorname{Tr}(A^nB^m)$ and $\operatorname{Tr}[(A^{n/m}B)^m]$. This proves both word comparisons. For positive definite $A,B$, the usual trace-power comparison followed by the Lie–Trotter formula gives $\operatorname{Tr}\exp(n\log A+m\log B)\le\operatorname{Tr}[(A^{n/m}B)^m]$, as in Hägele's Eq. (E). [Hägele, Section 2](https://arxiv.org/html/2611.00129v1)

## Quantitative strictness

Suppose $m\ge2$. Write $\beta=\lambda_{\min}(B)>0$, $L=\log(a/b)>0$, and let

$$
S=b^n\left(\frac{L}{a-b}\right)^2\beta^{m-2}\,\|[A,B]\|_{\rm HS}^2.
$$

For $E=\operatorname{Tr}[(A^{n/m}B)^m]$ and $U=\operatorname{Tr}(A^nB^m)$, the same distribution gives

$$
\mathcal A_{n,m}-E\ \ge\ \frac{n(n+m)(m-1)}{24}S,
\qquad
U-\mathcal A_{n,m}\ \ge\ \frac{n(n-1)m(m-1)}{24}S.
$$

Here $A,B$ commute precisely when $S=0$. Thus the lower word comparison is strict for a noncommuting pair when $m\ge2$, and the upper comparison is strict when also $n\ge2$. With $n=1$ the upper word comparison is always equality by cyclicity.

To derive the estimates, let $X$ be the total of $k$ specified positions of a uniform weak composition of $n$ into $m$ parts. Its mean is $nk/m$. Its variance and its expected distance below the endpoint chord, in the form needed here, are

$$
\operatorname{Var}(X)=\frac{n(n+m)k(m-k)}{m^2(m+1)},\qquad
\mathbb E[X(n-X)]=\frac{n(n-1)k(m-k)}{m(m+1)}.
$$

For example the bivariate counting series is $(1-uz)^{-k}(1-z)^{-(m-k)}$. Differentiate zero, one and two times in $u$ at one and take $[z^n]$. Dividing by $\binom{n+m-1}{m-1}$ gives $\mathbb E X=nk/m$ and $\mathbb E[X(X-1)]=n(n-1)k(k+1)/(m(m+1))$, which imply the formulas including $k=0,m$.

On $[0,n]$, the function $g(x)=e^{Lx}-L^2x^2/2$ is convex. Jensen's inequality for $g$ bounds the lower exponential defect by $L^2\operatorname{Var}(X)/2$. Applying its endpoint chord bounds the upper defect by $L^2\mathbb E[X(n-X)]/2$. Multiply by $b^n W_k$ and sum. In both cases it remains to bound $M=\sum_k k(m-k) W_k$.

Mark one occurrence of $C$ and one of $D$ in the coefficient expansion. Read the trace cyclically starting at the marked $C$ and sum over all remaining letters. Since $C+D=B$ this yields

$$
M=m\sum_{r=1}^{m-1}\operatorname{Tr}(P B^r Q B^{m-r}).
$$

If $\lambda_i$ are the eigenvalues of $B$ and $P_{ij}$ are the entries of $P$ in its eigenbasis, the term for $r$ is
$\frac12\sum_{i,j}|P_{ij}|^2(\lambda_i^r-\lambda_j^r)(\lambda_i^{m-r}-\lambda_j^{m-r})$. To see this, expand $Q=I-P$, use $P^2=P$ for the diagonal term, and symmetrize in $i,j$. Each power product is at least $r(m-r)\beta^{m-2}(\lambda_i-\lambda_j)^2$, by the scalar mean-value bound in either order of the eigenvalues. Finally $\sum_{r=1}^{m-1}r(m-r)=m(m^2-1)/6$. Consequently

$$
M\ge \frac{m^2(m^2-1)}{12}\beta^{m-2}\|[P,B]\|_{\rm HS}^2,
\qquad [A,B]=(a-b)[P,B].
$$

Substitution gives the two displayed gap bounds. Their numerical prefactors are sharp with this choice of $S$. Take $A=I+\varepsilon\operatorname{diag}(1,0)$ and $B=I+\varepsilon\left(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\right)$. Both have minimum eigenvalue one, and they fail to commute at every $\varepsilon>0$. As $\varepsilon\downarrow0$, $e^{Lx}$ has second derivative uniformly $(1+O(\varepsilon))L^2$ on $[0,n]$, so the bounds on each nonzero scalar defect agree to relative error $O(\varepsilon)$. All nonzero divided differences of the powers of $B$ also equal their derivatives at one to relative error $O(\varepsilon)$, uniformly over the finite index set. Thus the positive sums have the stated limiting ratios. For the upper prefactor take $n\ge2$; the $n=1$ defect vanishes identically.

## An explicit radius for perturbing the energy levels

Fix $m\ge2$ and a Hermitian $H_0$ with two distinct levels, write $A_0=e^{H_0}$, let $a=\|A_0\|$, and evaluate $S_0$ from $A_0,B=e^K$ by the formula for $S$ above. Take any Hermitian $H$ in the same dimension $d$ and let $\epsilon=\|H-H_0\|$ in operator norm. Then

$$
\mathcal A_{n,m}(e^H,B)-\operatorname{Tr}e^{nH+mK}
\ \ge\ \frac{n(n+m)(m-1)}{24} S_0
          -2d\,a^n\|B\|^m(e^{n\epsilon}-1).
$$

Indeed $\lambda_{\max}(H)\le\log a+\epsilon$. In the Duhamel integral for $e^H-e^{H_0}$ the integrand is $e^{(1-t)H}(H-H_0)e^{tH_0}$. Its integrated norm is at most $a(e^\epsilon-1)$. Telescope the $n$ factors of $e^H$ in each trace word, bound its other $B$ factors in operator norm, and use $|\operatorname{Tr}X|\le d\|X\|$. The resulting difference of the word means is bounded by $d a^n\|B\|^m(e^{n\epsilon}-1)$, using the geometric sum. The eigenvalues of $nH+mK$ differ from their ordered counterparts for $nH_0+mK$ by at most $n\epsilon$, by the min–max principle. Their trace exponentials therefore differ by at most $(e^{n\epsilon}-1)\operatorname{Tr}e^{nH_0+mK}\le d a^n\|B\|^m(e^{n\epsilon}-1)$. Subtract these two errors from the two-level gap.

In particular, for any noncommuting $A_0,B$, the proposed strict lower inequality holds for every Hermitian $H$ in the open operator-norm ball of radius

$$
\frac1n\log\!\left(1+
\frac{n(n+m)(m-1)S_0}{48d\,a^n\|B\|^m}\right)
$$

around $H_0$. The perturbation can split any degenerate level or rotate its eigenspaces.

## Baseline and replay

Hägele's path-by-path proposition uses nonnegative individual weights and includes every two-dimensional system. This argument groups by the two spectral sectors, which permits arbitrarily large, noncommuting eigenspace blocks. The trureturing project proves many fixed-word comparisons, including the $(p,3)$ case for three spectral values in every degree $p$, and a quantitative $(3,3)$ gap for general finite traces. Here both word counts vary freely under the two-level hypothesis. [Hägele, Proposition 1](https://arxiv.org/html/2611.00129v1) · [Three spectral values with three second letters](https://github.com/the-omega-institute/trureturing/pull/32830) · [Quantitative cubic trace bound](https://github.com/the-omega-institute/trureturing/pull/34001)

Run `python3 check.py` with the standard library. It compares direct word sums in 15 noncommuting complex Gram-matrix test cases with the grouped distribution, tests the composition moments, verifies the marked-word identity and checks both commutator inequalities with the rational estimate $\log(a/b)\ge2(a-b)/(a+b)$. It also checks a negative mixed coefficient for three spectral sectors.

`PowerGaps.lean` proves three statements. The first bounds the exponential moment of each finite sector ensemble between its Jensen value and its endpoint chord. The other two establish the scalar power divided-difference inequality for all positive integer exponents and its eigenvalue-pair product bound. Run `lake env lean PowerGaps.lean` with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1. The matrix, probability and trace results are analytic proofs in this manuscript. The public proposal requests a formal proof or counterexample for unrestricted spectra; the result here covers a stated special case.
