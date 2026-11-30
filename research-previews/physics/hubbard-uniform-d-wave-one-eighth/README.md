# An upper bound on uniform d-wave pairing at one-eighth hole doping

For the nearest-neighbor square-lattice Hubbard model with $t=1$, $U=8$ and $7L^2/8$ electrons, let $P_L$ be the uniform d-wave pair structure factor in the normalized ground-space projector, with the bond singlet divided by $\sqrt{2}$. We obtain

$$
\limsup_{8\mid L,\ L\to\infty}P_L
\ \le\ \frac{364674677689}{2000000000000}=0.1823373388445 .
$$

The result holds for every state supported on that ground space. It bounds how large a uniform pair signal can be. It allows both a vanishing signal and a smaller positive signal, as well as lack of convergence. The finite-size inequality below holds for each allowed torus. [Exact proposal and observable](https://github.com/lefttosolve2/open-math-agents/pull/148376)

Qin et al. studied pairing with DMRG and auxiliary-field quantum Monte Carlo. More recent variational work by Chen et al. and by Shang and Yang investigates competing stripes and superconductivity. Our inequality uses the energy of an explicit trial state and upper bounds on local operators. It requires no assumption about the ordering pattern, charge gap, or accuracy of an extrapolated numerical correlation. [Qin et al.](https://doi.org/10.1103/PhysRevX.10.031016) · [Chen et al.](https://arxiv.org/abs/2610.30321) · [Shang and Yang](https://arxiv.org/abs/2611.16430)

## An inequality valid at finite size

Set $V=L^2$, $q=603883/10^6$ and

$$
F_m(r)=\frac1{2\pi}\int_0^{2\pi}(3+r\cos\theta)^m\,d\theta
=\sum_{2j\le m}{m\choose 2j}3^{m-2j}\frac{{2j\choose j}}{4^j}r^{2j}.
$$

For every positive integer $m$, every allowed $L$, and $r_L=\sqrt{2P_L}$,

$$
F_m(r_L)\ \le\ (3+q)^m+\frac{13m^2 5^m}{L^2}. \tag{1}
$$

All coefficients are explicit. For a bound on $P_L$ one can invert the increasing polynomial for any $m\ge2$ and take the best resulting upper endpoint. The $1/L^2$ error is for fixed $m$. The main thermodynamic bound follows by first taking $L\to\infty$, then $m\to\infty$.

## Pairing, energy and a local certificate

Write $s_{ij}=1$ on horizontal bonds, $s_{ij}=-1$ on vertical bonds and $d_i=n_{i\uparrow}n_{i\downarrow}$. Let $b_{ij}=c_{i\uparrow}c_{j\downarrow}-c_{i\downarrow}c_{j\uparrow}$ and $t_{ij}=\sum_\sigma(c_{i\sigma}^\dagger c_{j\sigma}+c_{j\sigma}^\dagger c_{i\sigma})$. The bond pair is symmetric in $i,j$ by anticommutation. Define

$$
w_i=\tfrac12\sum_{j\sim i}s_{ij}b_{ij},\quad
X_i=(w_i+w_i^\dagger)/2,\quad
h_i=-\tfrac12\sum_{j\sim i}t_{ij}+8d_i,\quad n_i=n_{i\uparrow}+n_{i\downarrow}.
$$

Then $W=\sum_i w_i=\sqrt2\,D_L$, $H=\sum_i h_i$, and $N=\sum_i n_i$.

Take $a=9/20$, $b=-28/25$ and $\lambda=18414/10000$. For a horizontal segment $C$ of three consecutive sites we certify

$$
G_C=\tfrac13\sum_{i\in C}(X_i-a h_i-b n_i)\ \preceq\ \lambda I. \tag{2}
$$

Each internal horizontal link $ij$ contributes $(b_{ij}+b_{ij}^\dagger)/6+(a/3)t_{ij}$. At a center site the diagonal term is $-(8a d_i+b n_i)/3$. The remaining terms are couplings to its exterior neighbors. For a center $i$, write $E_i=\{j\sim i:j\notin C\}$ and

$$
y_{i\uparrow}=\sum_{j\in E_i}\big((a/6)c_{j\uparrow}-(s_{ij}/12)c_{j\downarrow}^\dagger\big),\qquad
y_{i\downarrow}=\sum_{j\in E_i}\big((a/6)c_{j\downarrow}+(s_{ij}/12)c_{j\uparrow}^\dagger\big).
$$

Expanding $\sum_\sigma(c_{i\sigma}^\dagger y_{i\sigma}+y_{i\sigma}^\dagger c_{i\sigma})$ recovers every exterior link with its correct half weight. Direct anticommutation gives $\{y_{i\sigma},y_{i\tau}^\dagger\}=\kappa_i^2\delta_{\sigma\tau}$ and $\{y_{i\sigma},y_{i\tau}\}=0$, with $\kappa_i=\sqrt{|E_i|(a^2/4+1/16)}/3$. The two spin cross terms cancel. The exterior sets have sizes $3,2,3$ and are disjoint for $L\ge8$. They also miss every central site. Consequently $f_{i\sigma}=y_{i\sigma}/\kappa_i$ define three canonical spinful orbitals in addition to the three central orbitals. The finite canonical anticommutation relations generate a full matrix algebra on these twelve single-particle modes, represented with multiplicity on the full system. An upper bound on its ordinary six-site Fock representation proves (2).

The program constructs this operator using only the two internal hopping and pairing links, three center-to-auxiliary hoppings with strengths $\kappa_i$, and the central diagonal terms. It commutes with the difference of the up and down occupation numbers in these six canonical orbitals. The spin rotation $c_\uparrow\mapsto c_\downarrow$, $c_\downarrow\mapsto -c_\uparrow$ on all six orbitals exchanges opposite differences and preserves the operator. The seven nonnegative sectors have dimensions $924,792,495,220,66,12,1$.

On a grid with denominator $2^{72}$ the checker rounds each entry of $\lambda I-G_C$ and subtracts an allowance from its diagonal dominating the sum of off-diagonal rounding errors in its row. This produces an integer lower matrix in the quadratic-form order, in scaled units. At each positive pivot $d$, the next exact Schur complement has entries $M_{ij}-u_i u_j/d$. The off-diagonals are rounded to integers. For each affected row the new diagonal is rounded down and decreased by the number of other pivot neighbors. The resulting diagonal surplus of the exact Schur complement dominates the sum of the new off-diagonal errors. Every rounded Schur complement is therefore a lower matrix. Positivity of all pivots inductively proves positivity of the initial matrix. All square roots and rounded comparisons use integer arithmetic.

## Variational bound and the global operator

The file *tile.json* gives an integer matrix-product state on a $4\times4$ open square. Sites follow alternating left-to-right and right-to-left row order, with the up spin first at each site. Each nonzero tensor entry is $(i,s,j,v)$ for left index $i$, local state $s=n_\uparrow+2n_\downarrow$, right index $j$ and integer value $v$. The bond labels count the partial up and down occupations. They start at $(0,0)$ and end at $(7,7)$. Integer contraction produces a strictly positive squared norm and a Rayleigh quotient per site strictly below $e_*=-0.57226$. The trial coefficients were generated by a local variational search and rounded to integers. Verification needs only the listed coefficients.

The kinetic energy contraction uses the local four-state creation and annihilation matrices and the Jordan–Wigner parity string in this order, including between vertical neighbors. The interaction contributes 8 on the doubly occupied local state. Tile the torus with copies of this normalized state. Hopping between distinct tiles has zero expectation because every tile has exact particle number. The product has $7V/8$ electrons, hence the canonical ground energy satisfies $E_L/V<e_*$ for every allowed $L$.

Define $Z=W/V$, $X=(Z+Z^\dagger)/2$ and $A=\lambda I+aH/V+bN/V$. Summing (2) over all horizontal translates counts every center three times and gives $X\preceq A$. All vectors in the prescribed ground space are eigenvectors of $A$ of the same eigenvalue

$$
q_L=\lambda+aE_L/V+7b/8<\lambda+a e_*+7b/8=q.
$$

## Passage from a real pairing field to the structure factor

A fixed-number state has zero expectation of $X$, so a linear bound on that expectation alone would give no information about $P_L$. The following moment estimate controls $Z^\dagger Z$.

For each spin the signed and unsigned sums of the four neighbor annihilators with coefficient $1/2$ are normalized fermion modes. Thus $\|w_i\|,\|X_i\|\le2$. Also $\|h_i\|\le10$, because the hopping contribution pairs the central site with one normalized neighbor mode for each spin, and each of those self-adjoint two-mode hoppings has norm one. The supports of $h_i$ and $X_j$ overlap only for center separation at most two in graph distance. Even fermion operators commute on disjoint supports. There are at most 13 such centers $j$ per $i$. Since $[N,W]=-2W$,

$$
\|Z\|\le2,\qquad
\delta=\|[A,X]\|\le(520a+4|b|)/V<240/V .
$$

In momentum space $W=2\sum_k(\cos k_x-\cos k_y)c_{k\uparrow}c_{-k\downarrow}$. The distinct momentum pair modes commute with each other's adjoints and each individual commutator has norm at most one. The discrete torus average of $(\cos k_x-\cos k_y)^2$ is one. This gives $\|[Z,Z^\dagger]\|\le4/V$.

Put $S=3I+X$, so $I\preceq S\preceq5I$. Let $\mu_m=\langle S^m\rangle$ in a unit ground vector. Because $S\preceq3I+A$ and $A\psi=q_L\psi$, setting $p=m-1$ gives

$$
\mu_m\le (3+q)\mu_{m-1}
      +\|S^{p/2}\|\,\|[A,S^{p/2}]\|.
$$

For $T=\sqrt S\succeq I$, the Sylvester equation $T[A,T]+[A,T]T=[A,S]$ gives $\|[A,T]\|\le\delta/2$ by integration against $e^{-tT}$ on both sides. The telescoping identity for a commutator of $T^p$ bounds the error in the last display by $p5^{m-1}\delta/2$ (and by zero when $p=0$). Since $3+q<5$, iteration yields

$$
\mu_m\le(3+q)^m+\tfrac14m(m-1)5^{m-1}\delta .
$$

In a fixed-number state an unbalanced word in $Z,Z^\dagger$ has zero expectation. A balanced word of length $h=2j$ can be reordered to $(Z^\dagger Z)^j$ using at most $h^2$ neighboring swaps. Each swap changes its expectation by at most $(4/V)2^{h-2}$. Thus in $\langle X^{2j}\rangle$ the leading term is $\binom{2j}{j}4^{-j}\langle (Z^\dagger Z)^j\rangle$, with absolute error at most $(2j)^2 2^{2j}/V$. Odd moments vanish. Positivity and scalar Jensen give $\langle (Z^\dagger Z)^j\rangle\ge\langle Z^\dagger Z\rangle^j$. These arguments hold also in the normalized ground projector or any mixture on the canonical ground space. Applying the binomial theorem to $S^m$ now gives $\mu_m\ge F_m(r_L)-m^25^m/V$, where $r_L^2=\langle Z^\dagger Z\rangle=2P_L$. Combining both bounds proves (1).

Take a subsequence along which $r_L$ tends to its limsup $r$. For every fixed $m$, (1) gives $F_m(r)^{1/m}\le3+q$. As $m\to\infty$, these norms of the positive continuous function $3+r\cos\theta$ converge to its maximum $3+r$. Hence $r\le q$, proving the stated bound.

For comparison, a bound using only the free momentum modes and their occupation constraints is $\limsup P_L\le32/\pi^4\approx0.3285$ if the filling information is discarded. Indeed $X$ is a sum of independent two-mode quadratures, so its norm is the discrete mean of $|\cos k_x-\cos k_y|$. The limiting mean is $8/\pi^2$, by the sine product formula and uniform measure on the torus. The same balanced-word moment argument bounds $\limsup\sqrt{2P_L}$ by this limiting norm. Inequality (2) and the trial energy incorporate the repulsive Hamiltonian and the specified filling.

## Replay

~~~sh
python3.12 -B check.py
~~~

Run in this directory with assertions enabled. The checker uses only the standard library, processes one spin sector at a time, and needs no network access. It took 3.25 seconds and 34.4 MB maximum resident memory in a single-core replay. The exact finite local inequalities, energy quotient, and final rational arithmetic are machine-checked. The operator reduction and moment argument are given above for mathematical review.
