# Low-frequency spin weight in a fixed random chain

Consider the nearest-neighbor spin-½ Heisenberg chain with coupling one and independent longitudinal fields uniform on $[-W,W]$. For a field realization $h$ and site $x$, let $\mu_{h,x}$ be the spectral probability measure of $Z_x=2S_x^z$ in the infinite-volume normalized product trace. With the constants of Theorem 1 of De Roeck, Giacomin, Huveneers and Prośniak, set
$$
\gamma=\sqrt{2/W},\qquad s=\gamma^c,\qquad u=\gamma^{c'},\qquad
b(W)=\frac{2u}{|\log s|+u}.
$$
For every sufficiently large fixed $W$, almost every field realization satisfies, **simultaneously at every fixed lattice site**,
$$
\limsup_{\varepsilon\downarrow0}
\frac{\log\mu_{h,x}([-\varepsilon,\varepsilon])}{\log\varepsilon}
\le b(W).                                                        \tag{1}
$$
The coefficient tends to zero as $W$ increases. In particular, for sufficiently large fixed disorder, $\mu_{h,x}([-\varepsilon,\varepsilon])/\varepsilon\to\infty$ at every site in almost every sample. This controls the spectrum in an individual infinite chain. Positive spectral weight exactly at zero, the persistent-memory question in the proposal, remains open. [Original proposal and discussion](https://github.com/lefttosolve2/open-math-agents/pull/157700#issuecomment-7290677691)

The essential localization input is De Roeck, Giacomin, Huveneers and Prośniak’s finite-interval theorem. Their proof of suppressed heat conduction locates rare insulating blocks and splits the energy across a successful cut. Griffiths-region explanations of typical local autocorrelations for conserved densities were already developed by Gopalakrishnan, Agarwal, Demler, Huse and Knap. We use two such barriers and the exactly conserved spin charge to bound the infinite-temperature spectral projection of a specified bare site in a typical fixed realization. The earlier companion proves an averaged lower power bound with exponent $a(W)=2u/|\log s|$. The exponent here is strictly smaller, $b(W)=2a(W)/(2+a(W))$, and also bounds the upper local dimension of the averaged spectral measure. [De Roeck et al., Theorem 1 and §2.3](https://arxiv.org/html/2408.04338v2#S2) · [Gopalakrishnan et al.](https://doi.org/10.1103/PhysRevB.93.134206) · [Earlier averaged spin bound](https://github.com/jh005479-sudo/open-math-agents/tree/d0e2108c86b3f04ffa84d4715a5e74cbba47d2c9/research-previews/physics/heisenberg-chain-infinite-temperature-spin-memory/finite-disorder-low-frequencies)

Khait, Gazit, Yao and Auerbach previously studied the local spin spectrum of this random Heisenberg chain numerically and found evidence of anomalous transport. Scardicchio and Sondhi subsequently studied localized intervals by explicitly following finite-system Schrieffer–Wolff steps and estimating the probability of nonresonance; their model includes transverse spin flips. The estimate here concerns the bare conserved-density probe in a chain with conserved total longitudinal spin and uses the rigorous finite-interval probability from De Roeck and coauthors. [Khait et al.](https://arxiv.org/abs/1603.06588) · [Scardicchio and Sondhi, v2](https://arxiv.org/abs/2609.13834v2)

## A conserved charge for one good block

For a finite open block $B$ write $H_B$ for its physical Hamiltonian and $M_B=\sum_{y\in B}Z_y$. The normalized Hamiltonian $H'_B=H_B/W+M_B/2$ meets the hypotheses of that theorem. Its fields $h_j/(2W)+1/2$ are independent uniform on $[0,1]$, the $Z_jZ_{j+1}$ coefficient is $1/(4W)$, and the norm-one spin-exchange perturbation has coefficient $1/(2W)=(\gamma/2)^2$. Take $\gamma<\gamma_0$ with $s\le1/4$. The good event in $B$ has probability at least $e^{-u|B|}$ and depends only on fields in $B$. On this event there exists a diagonalizing unitary $U$ such that both conjugations send any interval-supported operator $A$ to a sum of operators supported in the $n$-site enlargements of that interval and bounded by $s^n\|A\|$ for $n\ge0$.

Almost surely all finite $H'_B$ have simple spectrum. Indeed their characteristic discriminants are nonzero polynomials in the continuous fields, as seen by separating all product levels by arbitrarily large binary-weighted fields at one test point. The countable intersection over blocks has full probability. Let $\Pi$ denote deletion of off-diagonal entries in the product $Z$ basis. In the physical basis the spectral pinching map is
$$
E_B(A)=U\Pi(U^*AU)U^*.
$$
It is an orthogonal projection in the normalized Hilbert–Schmidt inner product, preserves trace, and is measurable in the fields because on the simple-spectrum event it equals the sum of the pinches by the rank-one spectral projections of $H'_B$. Since $[H'_B,M_B]=0$, we have $E_B(M_B)=M_B$. Every $E_B(A)$ commutes with both $H'_B$ and $M_B$, hence with $H_B$. This uses the conserved total charge and permits $U$ itself to change magnetization labels.

There is an operator-norm convergent expansion of $E_B(Z_y)$ into terms indexed by $n,k\ge0$, supported within distance $n+k$ of $y$ and bounded by $s^{n+k}$. To see this, expand $U^*Z_yU$ first. Product-basis pinching preserves each summand's support and does not increase its operator norm. Apply the second locality bound to each resulting term. Absolute summability permits all subsequent regrouping. At distance $d$ from $y$, the sum of the upper bounds of terms which can reach a specified endpoint is at most $\sum_{\ell\ge d}(\ell+1)s^\ell$.

Split an odd block $B=[b-m,b+m]$ between $b$ and $b+1$. The pinches of the two half charges add to $M_B$. At either endpoint of the block the pinched charge of the **far** half has, up to terms supported away from that endpoint, operator norm at most
$$
F_m=\sum_{d=m}^\infty\sum_{\ell=d}^\infty(\ell+1)s^\ell
=s^m\left(\frac{m+1}{(1-s)^2}+\frac{2s}{(1-s)^3}\right)
\le4(m+1)s^m.                                                     \tag{2}
$$
Indeed distances from the endpoint within the far half are distinct integers at least $m$.

## Two barriers around the observation site

Take the observation site as $0$. Suppose good, disjoint length-$(2m+1)$ blocks $B_L$ and $B_R$ lie entirely on its left and right and within $[-D,D]$. Take the right half of $B_L$, the left half of $B_R$, and the complete ordinary sites $J$ strictly between the two blocks. The observable
$$
Q=E_{B_L}(M_{\mathrm{right\ half}})+\sum_{y\in J}Z_y
  +E_{B_R}(M_{\mathrm{left\ half}})
$$
is traceless and has $\langle Z_0,Q\rangle=1$. Its three parts are orthogonal since they are traceless on disjoint supports. Contraction under pinching and orthonormality of different bare spins give $\|Q\|_2^2\le 2D+1$.

The commutator with the infinite-chain Hamiltonian has at most four contributions, one at each external block edge. Every complete block term commutes by construction, and $M_J$ commutes with its open Hamiltonian. At an outer edge the pinched selected half is the far half. At an edge facing $J$, write the selected half as $M_B-E_B(M_{\rm far})$. The exchange bond there commutes with the sum of $M_B$ and the neighboring bare spin in $J$ because it conserves the two-site charge. At either type of boundary only the tail estimated in (2) remains. The bond norm is $3/4$, so for the tracial Liouvillian $\mathcal L=[H,\cdot]$,
$$
\|\mathcal LQ\|_2\le4(2\cdot3/4)F_m\le24(m+1)s^m.              \tag{3}
$$
All observables in this estimate have finite support in the infinite chain.

Let $P_\varepsilon=\mathbf1_{[-\varepsilon,\varepsilon]}(\mathcal L)$ and $\varepsilon_m=48(m+1)s^m$. From the exact overlap,
$$
1\le \|P_\varepsilon Z_0\|_2\,\|Q\|_2
         +\|(1-P_\varepsilon)Q\|_2
 \le\|P_\varepsilon Z_0\|_2\,\|Q\|_2
         + \|\mathcal LQ\|_2/\varepsilon .
$$
Thus whenever the two barriers are present,
$$
\mu_{h,0}([-\varepsilon_m,\varepsilon_m])\ge [4(2D+1)]^{-1}.     \tag{4}
$$
The length cost in (4) comes from the squared norm of the conserved spin between the barriers. The overlap with the probed site is one for each realization.

## Counting sites with small window mass

For each $m$ put $L=2m+1$, $N_m=\lceil3e^{uL}\log(m+2)\rceil$ and $D_m=L N_m$. Place the $N_m$ disjoint consecutive length-$L$ candidate blocks in $[-2D_m,-D_m-1]$ and the same number in $[D_m+1,2D_m]$. The sites in $K_m=[-D_m,D_m]$ then lie strictly between any successful pair. The events on disjoint blocks are independent. Each has probability at least $e^{-uL}$, giving failure probability at most $\exp(-N_m e^{-uL})\le(m+2)^{-3}$ on each side.

On the good event use one pair of successful blocks for all sites in the core $K_m$. In the preceding construction take $D=2D_m$. For every $j\in K_m$ the same $Q$ satisfies $\langle Z_j,Q\rangle=1$, $\|Q\|_2^2\le4D_m+1$ and $\|\mathcal LQ\|_2\le\delta_m=24(m+1)s^m$. For a given window $\eta>0$ call $j$ bad when
$$
\mu_{h,j}([-\eta,\eta])<\frac{1}{4(4D_m+1)}.
$$
This event at a site is intrinsic to its spectral measure and does not involve any choice of blocks. For a bad site Cauchy–Schwarz implies $|\langle Z_j,P_\eta Q\rangle|<1/2$; the overlap one then gives $|\langle Z_j,(1-P_\eta)Q\rangle|>1/2$. Since the bare spins $Z_j$ are orthonormal, Bessel’s inequality bounds the total number of bad sites in the core by
$$
4\sum_{j\in K_m}|\langle Z_j,(1-P_\eta)Q\rangle|^2
\le4\|(1-P_\eta)Q\|_2^2\le4\delta_m^2/\eta^2.                    \tag{5}
$$
This bound on the good event suffices regardless of how a good pair is selected. On the failure event there are at most $2D_m+1$ bad sites. Translation covariance and stationarity give the same unconditional probability of a bad site at every $j$, so taking expectations and dividing by $2D_m+1$ yields
$$
\mathbb P(0\text{ bad})\le2(m+2)^{-3}
     +\frac{4\delta_m^2}{(2D_m+1)\eta^2}.                            \tag{6}
$$
No assumption of independence between a site's spectrum and either barrier is used.

## Almost-sure and averaged consequences

Set $\eta_m=\delta_m(m+1)/\sqrt{D_m}$. The right side of (6) is at most $2(m+2)^{-3}+2(m+1)^{-2}$, summable in $m$. The first Borel–Cantelli lemma gives $\mu_{h,0}([-\eta_m,\eta_m])\ge[4(4D_m+1)]^{-1}$ for every sufficiently large $m$, almost surely. By countable intersection of its translates the conclusion holds simultaneously at every site. The scale beyond which the bound holds can depend on the site and realization. The disorder-averaged measure obeys the same lower bound multiplied by $1-2(m+2)^{-3}-2(m+1)^{-2}$ whenever this factor is positive.

Here $\log D_m=2um+O_W(\log m)$ and $\log\eta_m=-(|\log s|+u)m+O_W(\log m)$. The scales eventually decrease, since $D_m$ increases and $(m+2)^2s/(m+1)^2<1$ eventually. For $\eta_m\le\varepsilon<\eta_{m-1}$ use monotonicity of the window mass and $|\log\eta_{m-1}|/|\log\eta_m|\to1$. This gives (1) for the individual and the averaged spectral measure. For any $b>b(W)$ the window mass divided by $\varepsilon^b$ tends to infinity; in particular this holds for $b=1$ once $b(W)<1$.

For the integrated spin $A_{T,x}=\int_0^T Z_x(t)dt$, restricting its spectral integral to $|\omega|\le\pi/T$ gives $\|A_{T,x}\|_2^2\ge (4/\pi^2)T^2\mu_{h,x}([-\pi/T,\pi/T])$. Therefore almost surely at each site
$$
\liminf_{T\to\infty}\frac{\log\|A_{T,x}\|_2^2}{\log T}\ge2-b(W).
$$
An atom at zero would also satisfy these inequalities. They impose no pointwise lower envelope on the unsmoothed time autocorrelation.

## Exact finite controls

Run `python3 -I -S verify.py`. The first check computes the exact spectral pinches of all six site spins on two three-site Heisenberg chains with different rational fields. It computes each projection by solving for a polynomial in the simple-spectrum Hamiltonian in the normalized Hilbert–Schmidt inner product. On a nine-site open chain the four predicted boundary commutators reproduce the full commutator, including all 4,864 nonzero entries. It also checks the exact overlap and norm estimate. A finite rational projection check exercises the exceptional-site count in (5). The locality theorem, infinite-chain and probability steps are analytic.
