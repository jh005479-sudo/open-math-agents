# Necessary streamwise harmonic content for two-dimensional plane Couette flow

At streamwise period $L=1659/1000$ and Reynolds number $200$, every disturbance whose kinetic energy is instantaneously nondecreasing must put more than two thirds of its viscous dissipation in the fundamental streamwise harmonic. The same fraction bound holds after averaging any nonzero steady, travelling, time-periodic or statistically stationary disturbance that satisfies the mean energy balance. An arbitrary disturbance with period $L/2$ decays exponentially at every Reynolds number up to $269.6475230$. These statements follow from certified enclosures for two harmonics of Orr's classical energy stability problem. A separate sharp inequality shows how an exact finite streamwise spectrum must produce a higher vorticity harmonic at any viscosity.

The unrestricted global stability threshold at the registered period remains open. Zhang's November certificate gives the all-disturbance guarantee through $197.639065\ldots$. The present estimates describe restrictions on potential counterexamples above that guarantee. The smaller effective period of an exactly half-periodic disturbance is essential to the guarantee through $269.6475230$. The proposal asks for a new enclosure on the full-period global threshold. The two certified spectral intervals below concern the energy method. [Proposal](https://github.com/lefttosolve2/open-math-agents/pull/147473) · [Aoran Zhang, certified global bound](https://doi.org/10.5281/zenodo.24031059)

## Energy production in a given harmonic

Use the periodic strip $[0,L]\times[0,1]$, with unit wall separation, unit velocity difference and shear $U(y)=y-1/2$. The pressure is periodic and the velocity perturbation $u$ vanishes at both walls. With $\nu=1/\mathrm{Re}$ and the horizontal spatial integral normalized by $1/L$, its kinetic energy $E=\|u\|_2^2/2$ satisfies
$$
 \dot E=P-\nu D,\qquad P=-\int u_x u_y,\qquad D=\|\nabla u\|_2^2 .
$$
Here $u_x,u_y$ denote the two velocity **components**. Advection by the full velocity integrates to zero. Orr's variational criterion compares $D$ with $P$. The approximate energy threshold $177.2$ at this period is long established. Fuentes, Goluskin and Chernyshenko distinguished the energy threshold from nonlinear stability beyond it, and Darrow, Carlson and Goluskin developed Lyapunov certificates valid on Reynolds-number intervals. We use their full-gap, full-velocity-difference convention. [Fuentes, Goluskin and Chernyshenko, 2022](https://doi.org/10.1103/PhysRevLett.128.204502) · [Darrow, Carlson and Goluskin, equations 34–39, 46–50](https://arxiv.org/html/2606.18232v1)

Write $u=(-\psi_y,\psi_x)$ using subscripts on $\psi$ for derivatives. For a positive integer $k$, its streamwise coefficient $f(y)$ multiplies $e^{i\alpha x}$ with $\alpha=2\pi k/L$. No slip gives $f(0)=f(1)=f'(0)=f'(1)=0$. Expand $f=\sum_{n\in\mathbb Z}c_n e^{2\pi i n y}$. A clamped $H^2$ function has a periodic $H^2$ extension, and the converse follows from the two boundary traces
$$
 \sum_n c_n=0,\qquad \sum_n n c_n=0.
$$
Both series converge absolutely by Cauchy–Schwarz. Every such complex $f$ gives a real disturbance after adding its conjugate harmonic. With $a=k/L$ and $\rho=R/(4\pi^2)$ the contribution of this conjugate pair to $D-RP$, divided by the positive factor $2(2\pi)^4$, is
$$
 \sum_n w_n|c_n|^2,\qquad w_n=(n^2+a^2)^2-\rho a n. \tag{1}
$$
Indeed $P$ on the pair is $2\alpha\sum_n (2\pi n)|c_n|^2$. Also $D$ is twice $\int(|f''|^2+2\alpha^2|f'|^2+\alpha^4|f|^2)$. The streamwise mean has $P_0=0$, since its wall-normal velocity is constant by incompressibility and zero at a wall.

Define $R_k=\inf_{P_k>0}D_k/P_k$ on the conjugate pair. To test the two enclosures below, $w_1<0$ and all other $w_n>0$. With $v_n=(1,n)^T$ set
$$
 M=\sum_{n\ne1}\frac{v_n v_n^T}{w_n}.
$$
The positive definite real matrix $M$ is the Gram matrix of the two trace constraints on the positive coordinates. Among sequences with those two traces equal to $-c_1v_1$, the minimum positive energy is $|c_1|^2 v_1^T M^{-1}v_1$. Cauchy–Schwarz in the weighted sequence space gives the lower bound, and the minimizing sequence of coefficients is explicitly $c_n=-c_1v_n^TM^{-1}v_1/w_n$ for $n\ne1$. It is in periodic $H^2$, since at large $|n|$ the coefficients are $O(|n|^{-3})$. Thus positivity or negativity of
$$
 F=w_1\det M+M_{00}-2M_{01}+M_{11} \tag{2}
$$
decides the sign of the minimized form when $c_1\ne0$. A negative sign supplies an admissible field with positive energy production and $D-RP<0$. A positive sign gives $R\le R_k$. Continuity in $R$ on a neighborhood with one negative weight makes the latter comparison strict.

## Two certified bands and their consequence

| Harmonic | Lower endpoint for $R_k$ | Upper endpoint for $R_k$ |
|---|---:|---:|
| $k=1$ | 177.2141902 | 177.2141905 |
| $k=2$ | 269.6475230 | 269.6475233 |

All endpoints are strict. The first enclosure refines the numerical display of the classical Orr value. The second is the same classical variational problem at twice the wavenumber. We use their separation to quantify where a hypothetical nondecaying flow must dissipate energy. No priority for either mode's energy variational principle or its numerical approximation is claimed.

For completeness all $k\ge3$ satisfy $R_k>395$. For any nonzero $f$ set $s=\|f'\|_2/(\alpha\|f\|_2)>0$. Integration by parts and Cauchy–Schwarz give $\|f''\|_2\|f\|_2\ge\|f'\|_2^2$ and $P_k\le2\alpha\|f\|_2\|f'\|_2$. Thus
$$
 R_k\ \ge\ \alpha^2\min_{s>0}\frac{(1+s^2)^2}{s}
       =\frac{16\sqrt3}{9}\alpha^2>395 .
$$
The energy threshold among all perturbations of period $L/2$ is consequently exactly $R_2$. Translation invariance and uniqueness preserve this symmetry. On such solutions $\dot E\le-(\nu-1/R_2)D$ and the wall-normal Poincaré inequality $D\ge2\pi^2 E$ gives exponential decay whenever $R<R_2$.

At the full period put $D_1$ equal to the dissipation of the pair of streamwise harmonics $+1,-1$, and let $\eta=D_1/D$ for $D>0$. Orthogonality gives
$$
 \frac{\dot E}{D}\le \frac{\eta}{R_1}+\frac{1-\eta}{R_2}-\frac1R .
$$
For $R_1<R<R_2$, nonnegative instantaneous growth requires
$$
 \eta\ \ge\ \frac{1/R-1/R_2}{1/R_1-1/R_2}. \tag{3}
$$
The constant on the right is sharp for instantaneous production as a variational condition on perturbation fields. Take first- and second-harmonic fields approaching their respective optima, use orthogonality and choose their amplitudes to obtain any desired dissipation fraction. The actual nonlinear trajectory from any resulting field can exchange energy between harmonics.

For any time interval with $E(t_2)\ge E(t_1)$ and positive integrated dissipation, (3) holds for $\eta=\int D_1\,dt/\int D\,dt$. It also applies to stationary averages with finite mean dissipation and zero mean energy change. For example, every nonzero steady or travelling disturbance satisfying the prescribed walls has constant energy. Periodic trajectories give the same identity over a period. All endpoint comparisons in the following table use the adverse rational endpoints of both intervals. The positive fraction in (3) increases with either threshold on this range.

| $\mathrm{Re}$ | Necessary fraction of total dissipation in $k=\pm1$ |
|---:|---:|
| 200 | $>2/3$ |
| 210 | $>1/2$ |
| 225 | $>19/50$ |
| 250 | $>3/20$ |

## Sharp residual for a streamwise truncation

A second obstruction applies at every Reynolds number and at arbitrary streamwise period. On a strip of height $H$, suppose the smooth velocity at a particular time has finite streamwise spectrum, with largest positive streamwise wavenumber $\alpha$ and nonzero streamfunction coefficient $f(y)$. With $\zeta=\Delta\psi$, the vorticity equation gives the coefficient at doubled wavenumber
$$
 \partial_t\zeta_{2\alpha}=-i\alpha (ff'''-f'f''),\qquad
 \|\partial_t\zeta_{2\alpha}\|_{L^1(0,H)}
 \ \ge\ \frac{2\pi^2\alpha}{H^2}\|f\|_\infty^2. \tag{4}
$$
The formula follows from the Jacobian of $\psi$ and $\zeta$. Only the top harmonic can pair with itself to make $2\alpha$. The terms linear in the disturbance have no contribution there, and the $\alpha^2$ terms in the self-interaction cancel. The same expression is a lower bound for the doubled vorticity residual of any proposed steady or travelling finite Fourier profile. This is a wall-bounded result with arbitrary wall-normal dependence. For comparison, Elgindi, Hu and Šverák characterized two-dimensional Euler solutions supported on a finite set of *two-dimensional* Fourier frequencies on the torus in their Theorem 5.1. [Elgindi, Hu and Šverák](https://doi.org/10.1007/s00220-017-2877-y)

Here is a proof of the sharp scalar inequality in (4). Write $K=ff''-(f')^2$, $A=\|f\|_\infty>0$ and $\Lambda=\|K\|_\infty$. The clamped traces give $K(0)=K(H)=0$, so $\int|K'|\ge2\Lambda$, including complex coefficients. On any interval where $b=|f|>0$,
$$
 bb''-(b')^2=\operatorname{Re}\!\left(K\frac{\overline f^{\,2}}{|f|^2}\right)
 \ \ge-\Lambda.
$$
On a component where $b'<0$, the derivative of $((b')^2-\Lambda)/b^2$ is nonpositive. Its starting endpoint has $b>0$ and $b'=0$, since a positive decreasing function cannot start at zero. Thus $(b')^2\le\Lambda(1-b^2/A^2)$ on that component. Reflecting $y$ yields the same inequality where $b'>0$. Consequently the speed of $\arcsin(b/A)$ is at most $\sqrt\Lambda/A$ while $0<b<A$. One can truncate $b$ at $A-\varepsilon$, use absolute continuity on the component from either neighboring zero to a maximum, and let $\varepsilon$ decrease to zero. The angle traverses at least $\pi$ from zero to its maximum and back to zero within length $H$. Hence $\Lambda\ge\pi^2 A^2/H^2$ and (4) follows.

The scalar coefficient $2\pi^2$ is optimal. In height one take $f(y)=\sin^p(\pi y)$ for $p>1$. It has unit maximum and $K=-p\pi^2\sin^{2p-2}(\pi y)$, monotone on each half-interval, so $\int|K'|=2p\pi^2$. For each fixed $p$ multiply by smooth cutoffs which vanish for distance below $\delta/2$ from either wall and equal one above $\delta$. Derivatives of order $j\le3$ on the transition are $O_p(\delta^{p-j})$, so its contribution to the integral is $O_p(\delta^{2p-2})$. Let $\delta$ tend to zero and then $p$ decrease to one. This gives smooth clamped examples and scaling yields every $H$.

In any smooth time-dependent solution with the time derivative in (4) continuous as an $L^1$ coefficient, times when the largest positive wavenumber corresponds to a fixed $k$ form a discrete set relative to the time interval. Indeed the $2k$ coefficient vanishes at each such time and has a nonzero derivative there, so each is isolated from all other zeros of that coefficient. Taking the union over $k$ gives at most countably many times with a nonzero finite streamwise spectrum. Every exact finite-band travelling or steady solution thus has only its streamwise mean. A shear perturbation obeys the one-dimensional Dirichlet heat equation and decays. Smoothness here is a condition on the physical solution. A Fourier–Galerkin simulation discards the doubled harmonic and obeys a different truncated equation.

## Reproducing the intervals

Run `python3 -I check.py` with Python 3.9 or later. The program uses integer bounds and rational arithmetic for every sign decision. Its printed small determinant margins are converted to floating point for display. In (1) it tests rational $\rho$ brackets $(4.488887880,4.488887884)$ and $(6.830251550,6.830251555)$. The $w_1$ test and all other weights with $|n|\le N=8192$ have their signs checked directly. For $|n|>N$, write $w_n=n^4(1+e_n)$ with $|e_n|\le5/n^2$, since $2a^2+a^4/N^2+\rho a/N<5$. Thus $w_n>0$ and $|1/w_n-n^{-4}|\le6|n|^{-6}$.

Every finite sum is rounded outward to denominator $10^{28}$. For the tail of a Gram entry with numerator $n^j$, $0\le j\le2$, the preceding replacement costs at most $12N^{j-5}/(5-j)$ in absolute value. The leading terms cancel when $j=1$. For even $j$ let $s=4-j$. Twice the integral of $x^{-s}$ from $N+1/2$ to infinity is an upper bound on $2\sum_{n>N}n^{-s}$ by convexity. On each unit interval about $n$, the midpoint error is at most $s(s+1)(n-1/2)^{-s-2}/24$. Integral comparison on the decreasing sum therefore bounds the total error by $(s/12)(N-1/2)^{-s-1}$. These enclosures give the strict signs of (2). Alternating arctangent series and Machin's identity enclose $\pi$ in the conversion from $\rho$ to $R$. The program also verifies all four displayed dissipation fractions and a clamped quartic example for (4). The derivations of the variational characterization, the sharp inequality and its physical consequences are analytic.
