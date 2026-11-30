# A diffusive bound on the low spectrum of critical two-dimensional Ising heat-bath dynamics

Research preview for [proposal 145399](https://github.com/lefttosolve2/open-math-agents/pull/145399), 30 November 2026.

Let a rate-one clock at each site of the periodic square lattice of odd side $L$ resample that spin from its Gibbs conditional distribution. The coupling is nearest neighbour, the external field is zero, and $\beta=\tfrac12\log(1+\sqrt2)$. Split minus the continuous-time generator into its even and odd sectors under reversal of all spins. In each sector list the **positive** eigenvalues, including multiplicity, in increasing order. Write these as $\lambda_{k,+}(L)$ and $\lambda_{k,-}(L)$. The constant observable is omitted from the even list.

**Theorem.** There are absolute constants $c,C>0$ and $L_0$ such that for every odd $L\ge L_0$, each integer $1\le k\le cL^2$, and both parities,
$$
 \lambda_{k,\pm}(L)\le C k/L^2 .
$$
In particular the spectral gap is at most $C/L^2$. More generally each parity contains at least $\lfloor E L^2/C\rfloor$ positive relaxation rates at most $E$ for $0<E\le cC$. This is an upper bound on ordered rates. The existence and value of the dynamic exponent in the proposal remain open here.

Masaoka, Soejima and Watanabe proved the finite-size gap bound $C(\log L/L)^2$ on odd tori for all dimensions $d\ge 2$ and all $\beta\ge\beta_c$. Their result already implies the lower exponent bound 2 when the exponent exists. They supply the local projection representation, the detectability estimate and the finite-propagation polynomial identity used below. In Appendix C of their related Physical Review X paper, they explicitly anticipated the logarithm-free bound for the critical kinetic Ising model. Their stated heuristic uses the normalized covariance of two macroscopic concentric loop magnetizations. Here planar critical spin theorems supply a rigorous periodic-box argument with square probes. A family of product probes and a finite-rank filter extend the calculation to the ordered spectrum in both parities. The polynomial upper bound on the relaxation time due to Lubetzky and Sly goes in the other direction. This manuscript makes no global priority claim. [Masaoka–Soejima–Watanabe, equation (22) and Appendices E–F](https://arxiv.org/html/2502.09908v2), [Masaoka–Soejima–Watanabe, Appendix C, equations (139)–(144)](https://arxiv.org/html/2406.06415v3#A3), [Lubetzky–Sly](https://arxiv.org/abs/1001.1613).

## Static estimates on the torus

Write $G(x,y)=E[\sigma_x\sigma_y]$ in the critical periodic Gibbs state. Distances below are in the periodic maximum norm. We use two consequences of Chelkak, Hongler and Izyurov. In a square of radius $r$ with all-plus boundary, the center magnetization is at most $C r^{-1/8}$. In a free square of side proportional to $\ell$, the two-point function is at least $c\ell^{-1/4}$ between points in two prescribed disjoint interior squares of side $\ell$ at distance proportional to $\ell$. The constants in the second statement depend only on that fixed geometry. These are respectively the one-point plus and two-point free cases of the authors' scaling theorems, using their positive continuum expressions and uniformity on separated compact interior subsets. [Chelkak–Hongler–Izyurov, Theorems 1.1 and 1.2](https://arxiv.org/pdf/1202.2838).

For two torus sites at distance $r$, surround them by disjoint squares of radius $\lfloor r/5\rfloor$. Conditional on their exterior spins, the interiors are independent when $r$ is large enough. Each conditional center mean is bounded in absolute value by the plus-boundary magnetization, by monotonicity in the boundary condition and spin-flip symmetry. Thus
$$
 0\le G(x,y)\le C(1+r)^{-1/4}. \tag{1}
$$
The lower bound quoted for the free square is also a lower bound for the torus correlation when that square embeds in the torus, by ferromagnetic monotonicity under adding couplings.

For a square $B$ of side $\ell$ lattice sites set $X_B=\ell^{-15/8}\sum_{x\in B}\sigma_x$. Summing (1) in shells shows $E X_B^2\le C$ uniformly: each site contributes $O(\ell^{7/4})$ and there are $\ell^2$ sites. Two such squares at distance at least $r\ge\ell$ satisfy
$$
 0\le E X_B X_{B'}\le C(\ell/r)^{1/4}. \tag{2}
$$
Two companion squares at a displacement $(3\ell,0)$ satisfy $E X_B X_{B'}\ge b>0$ by embedding them in a free square of side $12\ell$ with a fixed positive margin and summing the two-point lower bound. This estimate holds for all sufficiently large $\ell$ with the same $b$.

We also use the zero-field ferromagnetic inequality
$$
 0\le E\prod_{a=1}^{2m}\sigma_{x_a}
 \le \sum_{\mathcal P}\prod_{\{a,b\}\in\mathcal P}G(x_a,x_b), \tag{3}
$$
where $\mathcal P$ runs through pair partitions. For distinct sites with source set $S$, take independent random currents with sources $S$ and $\varnothing$. The component of a marked $x\in S$ in their union contains some $y\in S\setminus\{x\}$ by evenness of the number of sources in every component. By the switching lemma, $E\sigma_S$ times the probability of the connection $x\leftrightarrow y$ is $G(x,y)E\sigma_{S\setminus\{x,y\}}$. The union bound and induction give (3). For repeated sites one can first cancel the equal pair using $\sigma_x^2=G(x,x)=1$ and retain the corresponding nonnegative terms in the pairing sum. Summing (3) with positive weights gives the same pairing bound for block variables. The second Griffiths inequality, expanded with the same positive weights, supplies the complementary lower bound by the product of any selected pair correlations, and nonnegative covariance between two products of spins or blocks. [Aizenman–Duminil-Copin, random currents and spin correlations](https://arxiv.org/abs/1912.07973), [Duminil-Copin, Frame 5](https://arxiv.org/abs/2208.00864).

## Collections of separated probes

Fix $m=9$ for the odd sector and $m=10$ for the even sector. Take $m$ mutually separated fixed square patches in the unit torus. For example put their centers at $(s/m,1/2)$ and use side $1/(4m)$, for $0\le s<m$. Inside each patch place identical copies of an $n\times n$ grid, with $n=\lceil\sqrt k\rceil$. Use $k$ cells of the grid indexed by $i$, the same cells in each patch. After scaling by $L$, the mesh $d$ can be chosen as an integer comparable to $L/(mn)$: for example use $d=\lfloor L/(8mn)\rfloor$ and place the grid centrally in each patch. Let $\ell=\lfloor\epsilon d\rfloor$, with a small fixed $\epsilon>0$ chosen below. In each cell fit a square $A_{i,s}$ of side $\ell$ and its companion $B_{i,s}$ translated by $(3\ell,0)$. Lattice rounding of the patch centers translates the whole grid in each patch by a common bounded amount. These placements have four properties with constants independent of $L,k$:

1. The union of all $A$ squares has torus distance at least $\ell$ from the union of all $B$ squares.
2. Companion squares fit in the free comparison square used above.
3. For $i\ne j$, every pair of the $2m$ squares comprising either family at index $i$ and either family at index $j$ has distance at least $c_0 d\,\|i-j\|_\infty$. Within a given family at each index there is just one square per patch. Different patches are separated by at least a fixed multiple of $L/m$, while the largest grid displacement is at most $dn$. In the same patch the cell-center distance is $d\|i-j\|_\infty$ and the offsets cost at most $4\ell$.
4. The $m$ squares within one family and one index have mutual distances at least $c_m L$.

Choose the absolute constant $c$ in $k\le c L^2$ sufficiently small that $d$ and $\ell$ exceed all fixed thresholds in the proof. Thus $d\asymp L/\sqrt k$ and $\ell\asymp\epsilon d$, with constants that may depend on the fixed $m$.

Define $U_i=\prod_s X_{A_{i,s}}$ and $V_i=\prod_s X_{B_{i,s}}$. Subtract their means to form $A_i=U_i-EU_i$ and $B_i=V_i-EV_i$. The odd means vanish. The even centered observables have even spin parity and are orthogonal to constants.

Their variances are bounded by a constant depending on $m$: apply (3) to the $2m$ variables of $U_i^2$ or $V_i^2$. Every possible pairing factor is bounded by Cauchy–Schwarz and the uniform block variance. By Griffiths and the companion lower bound, $E U_i V_i\ge b^m$. For even $m$, (2), (3) and the inter-patch separation give $0\le EU_i,EV_i\le C_m(\ell/L)^{m/8}$. Shrinking $\epsilon$ if necessary thus yields a uniform number $a>0$ with
$$
 E A_i B_i\ge a. \tag{4}
$$

For distinct indices $i,j$, the raw product moment of either pair of families is bounded by $C_m(\ell/(d\|i-j\|_\infty))^{m/4}$: every one of the $m$ pairs in (3) has this separation before taking its $1/4$ power. Centered covariances are nonnegative by Griffiths, and bounded above by the same raw moments since the subtracted means are nonnegative. Hence every row and column sum of off-diagonal absolute values, in each of the two self-covariance matrices and in the cross-covariance matrix, is bounded by
$$
 C_m\epsilon^{m/4}\sum_{j\in\mathbb Z^2\setminus\{0\}}\|j\|_\infty^{-m/4}.
$$
The series is finite because $m/4>2$ and the shell at maximum radius $r$ contains $8r$ sites. Make $\epsilon$ small enough that this bound is at most $a/2$ for both choices of $m$. For any real coefficient vector $t$, let $A(t)=\sum_i t_i A_i$ and $B(t)=\sum_i t_i B_i$. The matrix norm bound from the row and column sums now gives
$$
 E[A(t)B(t)]\ge (a/2)\|t\|^2,\qquad
 E[A(t)^2],\,E[B(t)^2]\le M\|t\|^2 \tag{5}
$$
with a fixed $M$. One may also sum $2|t_i t_j|\le t_i^2+t_j^2$ against the symmetric off-diagonal envelope. The odd and even constants can be combined by taking their worse values.

## From block correlations to eigenvalue counts

Work in real $L^2$ of the periodic Gibbs measure, with unit constant vector $\Omega$. Let $P_x$ be conditional expectation given the spins except at $x$. Then $P_x$ is an orthogonal projection, $H_x=I-P_x$, and $H=\sum_x H_x$ is exactly minus the generator with the proposal's time normalization. The only zero mode is constant, by irreducibility. Every local projection commutes with global spin reversal. Non-neighbouring $H_x,H_y$ commute, and a diagonal spin observable supported on a set $S$ commutes with $H_x$ for $x\notin S$. Thus the interaction graph has degree $g\le4$ and admits a coloring with at most five colors, on odd tori as well.

Let $P$ be the product of all $P_x$ in successive color layers. Put $T=P^*P$, a positive contraction. Both $P$ and $P^*$ fix $\Omega$, as does $T$. Two results used in the proof of the Gosset–Huang bound are
$$
 \langle P v,H P v\rangle\le g^2(\|v\|^2-\|Pv\|^2), \tag{6}
$$
and, for separated multiplication observables $A,B$,
$$
 \langle A\Omega,Q(T)B\Omega\rangle=\langle A\Omega,B\Omega\rangle
 \quad\hbox{if }Q(1)=1,\quad \deg Q\le \left\lfloor (D-1)/(2(c_{\rm col}-1))\right\rfloor. \tag{7}
$$
Here $D$ is the interaction-graph distance between the sites whose terms fail to commute with the respective observables, and $c_{\rm col}$ is the number of color layers. The degree bound follows from the finite number of layers traversed by $T^j$ and is independent of the number of support components. These formulas hold before making any assumption on the spectral gap. They are equations (69)–(70) and (78)–(80) in the cited derivation, after unitary identification of weighted functions with the square-root Gibbs representation. In our construction $D\ge\ell$, so choose a common integer degree $h\ge c_1\ell$ valid for every $A(t),B(t)$, increasing the fixed lower threshold on $\ell$ if necessary. [Masaoka–Soejima–Watanabe, Appendices E and F](https://arxiv.org/html/2502.09908v2).

Work in one parity sector orthogonal to $\Omega$. Choose a constant $J>0$ large enough that $2M e^{-2J}<a/2$. Take $\delta=J^2/h^2$ and make $h$ large enough that $\delta\le1/2$. The degree-$h$ polynomial
$$
 Q(u)=\frac{\mathrm T_h(2u/(1-\delta)-1)}
              {\mathrm T_h(2/(1-\delta)-1)}
$$
has $Q(1)=1$ and $\sup_{0\le u\le1-\delta}|Q(u)|\le 2e^{-2h\sqrt\delta}$. This follows from the cosine and hyperbolic-cosine formulas for Chebyshev polynomials and $\operatorname{arcosh}((1+\delta)/(1-\delta))=2\operatorname{artanh}\sqrt\delta\ge2\sqrt\delta$.

If the spectral subspace of $T$ for $(1-\delta,1]$ in this sector had dimension less than $k$, a nonzero real vector $t$ would make $B(t)\Omega$ orthogonal to that subspace. Fix $\|t\|=1$. Equation (7), the spectral theorem, and (5) would give
$$
 a/2\le E[A(t)B(t)]\le
 \|A(t)\Omega\|\,\|Q(T)B(t)\Omega\|\le 2M e^{-2J}<a/2 .
$$
Thus at least $k$ dimensions of $T$ in this sector have eigenvalue greater than $1-\delta$. On this subspace $\|Pv\|^2=\langle v,Tv\rangle\ge(1-\delta)\|v\|^2$. The image under $P$ still lies in the chosen sector orthogonal to constants, and it has at least $k$ dimensions because the restriction is injective. By (6) its vectors have $H$-Rayleigh quotient at most $g^2\delta/(1-\delta)$. The min–max principle gives
$$
 \lambda_{k,\pm}(L)\le 2g^2J^2/h^2\le C/\ell^2\le C'k/L^2 ,
$$
as required. No estimate on the limiting exponent beyond the previously known lower bound 2 follows from this one-sided spectrum bound.

## Replay and scope

The full asymptotic proof is the analytic manuscript. Three supporting Lean theorems in `Filters.lean` check the weighted matrix estimate from the row-sum bound, the conversion of a norm-loss bound into a Rayleigh quotient, and the finite-rank implication of a strict correlation bound and exact filter identity. The model-specific geometry, imported spin theorems, detectability estimates and min–max application are in the written proof. Run `lake env lean -j 1 /absolute/path/to/Filters.lean` from the project's Lean 4.33.1 mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474`. Each declaration uses only `propext`, `Classical.choice` and `Quot.sound`.

Run `python3 -I check.py` with Python 3.10 or newer. This exact-arithmetic control uses a separate two-by-six ladder with cyclic rows, one rung per column and rational coupling weight $e^{2\beta}=2$. It enumerates all 4,096 states, checks the pairing upper bound and two-spin Griffiths splits for all 2,047 nonempty even spin supports, and checks the one-step polynomial locality identity and the detectability energy inequality on both an odd and a centered even probe. The two preserved covariances are $505/4537$ and $774400/185259321$. This finite example checks the projector and correlation calculations and supplies no estimate of the critical exponent.
