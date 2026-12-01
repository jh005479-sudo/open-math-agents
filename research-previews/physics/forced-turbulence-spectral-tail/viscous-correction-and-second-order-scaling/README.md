# A finite-scale test for longitudinal velocity increments in forced turbulence

Use the unit-amplitude forcing, normalized torus volume, uniform spherical average, and spherical Fourier cutoff $N\ge2$ of proposal #157708. Let $X_r=(u(x+r n)-u(x))\cdot n$, where the velocity has any stationary Galerkin law, and the point $x$ and direction $n$ have their specified uniform distributions. Define $S_2(r)=\mathbb E X_r^2$ and $S_3(r)=\mathbb E X_r^3$ at this finite viscosity and cutoff. The following bounds use only a second-order measurement at the tested separation:
$$
rF(r)-12\nu S_2(r)/r\ \le\ -S_3(r)\ \le\ rF(r)+6\nu S_2(r)/r.                \tag{1}
$$
For $0<r\le1$ the force profile satisfies
$$
\frac{128}{5}-\frac{156}{35}r^2\le F(r)\le
\frac{128}{5}-\frac{156}{35}r^2+\frac{37}{105}r^4.                             \tag{2}
$$
It is independent of the viscosity, cutoff and stationary law. For each $r>0$, the absolute area of the difference between the actual third moment and its force profile also gives a positive observable with exactly the same small-scale exponent as any limiting second-order function:
$$
S_2(r)\ \le\ \frac1{6\nu}\int_0^r|S_3(s)+sF(s)|\,ds\ \le\ C_* S_2(r).       \tag{3a}
$$
The sharp constant over nonnegative energy spectra is $1.4182248<C_*<1.4182250$. It comes from the total variation of the longitudinal spectral kernel. Sharpness here concerns divergence-free Fourier fields; attainability by the proposal’s stationary measures is a separate question.

All angular averages are over measurements on the torus; the velocity law itself can be anisotropic. In particular, any finite limiting second-order function in the proposal has an accompanying signed third moment $-rF(r)$ at each fixed separation, in the precise limit sense below. A proposed exponent above $2/3$ requires a polynomially rare set of large negative increments to carry a fixed share of the cubic flux.

McComb, Yoffe, Linkmann and Berera derived the exact force correction and viscous term for forced isotropic turbulence using the Lin equation. Bedrossian, Coti Zelati, Punshon-Smith and Weber established rigorous angularly averaged third-order laws under weak anomalous dissipation and derived the radial Kármán–Howarth–Monin identities. Cheskidov and Shvydkoy studied active velocities and fractions of the volume supporting a turbulent cascade. Here a finite Fourier identity gives the force-specific error envelope (1), with its viscosity term controlled at the same separation, and a one-sided population bound under the exact limit ordering. Existence of the limiting second-order function and the value of its exponent remain open. [McComb et al., §§IV–V](https://doi.org/10.1103/PhysRevE.90.053010) · [Bedrossian et al., (4.6) and (5.9)](https://arxiv.org/html/1803.09695) · [Cheskidov and Shvydkoy](https://doi.org/10.1137/120876447) · [Proposal and its author’s requested distinction](https://github.com/lefttosolve2/open-math-agents/pull/157708#issuecomment-7283431067)

## A cubic identity on each finite velocity field

Write $u(x)=\sum_k u_k e^{ik\cdot x}$ with $u_{-k}=\bar u_k$ and $k\cdot u_k=0$. Sum over both signs of every wavevector. Let $T_k=2\operatorname{Re}\big(\overline{u_k}\cdot N_k\big)$, where the Galerkin convective drift at $k$ is
$$
N_{i,k}=-i|k|(P_k)_{i\ell}\widehat{u_\ell u_j}(k)e_j,\qquad e=k/|k|.
$$
Here $P_k=I-ee^\mathsf T$ and repeated Cartesian indices are summed. Projection outside the cutoff has no effect in this definition because the coefficient is paired with $u_k$. Put
$$
H(t)=\int_0^1(1-s^2)(1-\cos ts)\,ds,\qquad
q(t)=\frac{3\sin t-3t\cos t-t^2\sin t}{t^5},\quad q(0)=1/15.
$$
At each fixed field, with brackets denoting just spatial and angular averaging,
$$
\langle X_r^2\rangle=\sum_k |u_k|^2 H(|k|r),\qquad
\langle X_r^3\rangle=6r\sum_k T_k q(|k|r).                                 \tag{3}
$$
For the quadratic formula, spatial averaging leaves opposite Fourier modes. At fixed $n\cdot e=s$, the azimuthal average of $|u_k\cdot n|^2$ is $|u_k|^2(1-s^2)/2$ by transversality. The symmetry $s\mapsto-s$ gives the stated kernel.

For the cubic formula set $A=u(x)\cdot n$, $B=u(x+rn)\cdot n$. Translation gives $\langle B^3\rangle=\langle A^3\rangle$. Reversing $n$ and translating $x$ gives $\langle AB^2\rangle=-\langle A^2B\rangle$. Thus $\langle(B-A)^3\rangle=6\langle A^2B\rangle$. Write $D_{ij,k}=\widehat{u_i u_j}(k)$. The latter average before the factor six is the angular integral of $\sum_k\bar D_{ij,k} u_{\ell,k} n_i n_j n_\ell e^{ir k\cdot n}$. The tensor angular integral is symmetric and invariant under rotations fixing $e$. Its terms are multiples of $e_i e_j e_\ell$ and the symmetrized $\delta_{ij}e_\ell+\delta_{i\ell}e_j+\delta_{j\ell}e_i$. Terms with a factor $e_\ell$ vanish against $u_{\ell,k}$. The coefficient of the symmetrized delta tensor, evaluated in a frame with $e$ along the third coordinate and indices $(1,1,3)$, is
$$
\frac{i}{2}\int_0^1(1-s^2)s\sin(ts)\,ds
=\tfrac{i}{2}H'(t)=itq(t),\qquad t=|k|r.
$$
The last identity follows by integrating the elementary Fourier kernel. The two surviving delta terms give twice $\operatorname{Re}(itq(t)\bar D_{ij,k}e_j u_{i,k})$, which equals $r q(t) T_k$ because $P_k u_k=u_k$. This proves (3) and requires no ensemble symmetry.

Finite-dimensional stationarity and Itô’s formula give
$$
\mathbb E T_k=2\nu|k|^2\mathbb E|u_k|^2-2\mathbf1_{1\le |k|\le2}.
$$
Each opposite pair has two polarizations, each with independent forced orthonormal sine and cosine coordinates. Their total squared amplitude injection is four per pair, or two per signed vector. Testing the square of each Fourier coordinate is legitimate: at fixed $\nu,N$, stationarity of the total squared speed $V$ gives all polynomial moments by the dissipative Lyapunov estimates for $(1+V)^p$. In detail the generator has $LV\le64-2\nu V$ and its quadratic variation rate is at most $4V$, so $L(1+V)^p\le C_{p,\nu}-c_{p,\nu}(1+V)^p$ for every $p\ge1$. Applying a bounded increasing concave cutoff to $(1+V)^p$ and then Fatou controls its moment. The finite-dimensional polynomial drifts are consequently integrable.

Since $H'(t)=2tq(t)$, averaging (3) now gives the exact known balance in the proposal’s convention:
$$
S_3(r)=6\nu S_2'(r)-rF(r),\qquad
F(r)=12\sum_{k\in\mathbb Z^3:\ 1\le |k|\le2}q(|k|r).                         \tag{4}
$$

## Bounds requiring only the measured separation

For all $t>0$,
$$
-H(t)\le tH'(t)\le2H(t).                                                      \tag{5}
$$
For the lower bound, change variables $z=ts$ in $tH(t)$. Differentiation gives $(tH)'=2t^{-3}\int_0^t z^2(1-\cos z)dz\ge0$. For the upper bound on $t\le2\pi$, $z\sin z\le2(1-\cos z)$ on $[0,2\pi]$. On $[0,\pi]$ this follows from $\sin(z/2)\ge(z/2)\cos(z/2)$; the sine is nonpositive on the remaining half. Integrating proves the assertion. For $t\ge2\pi>6$, use $H=2/3-2(\sin t-t\cos t)/t^3$. Then
$$
2H-tH'=4/3+(2/t)\sin t+(10/t^2)\cos t-(10/t^3)\sin t
\ge4/3-2/6-10/36-10/216>0.
$$
The nonnegative spectral weights in (3) give $-S_2(r)\le rS_2'(r)\le2S_2(r)$. Substitution in (4) proves (1).

The shell contains 6, 12, 8 and 6 signed vectors at radii $1,\sqrt2,\sqrt3,2$. Thus $\sum 1=32$, $\sum |k|^2=78$ and $\sum |k|^4=222$. The integral $q(t)=\frac12\int_0^1(1-s^2)s^2\operatorname{sinc}(ts)\,ds$ and the polynomial bounds $1-z^2/6\le\operatorname{sinc}z\le1-z^2/6+z^4/120$ yield
$$
1/15-t^2/210\le q(t)\le1/15-t^2/210+t^4/7560 .
$$
The sinc inequalities follow by integrating the corresponding cosine bounds. Summation proves (2). In particular $F(r)>21$ for $0<r\le1$ and $F(0)=128/5$, the usual $4/5$ coefficient at mean energy input 32.

For any collection of finite systems and shrinking radii $r$ along which $\nu S_2(r)/r^2\to0$, (1)–(2) imply $S_3(r)/r\to-128/5$. For example, a measured uniform $S_2(r)\le C r^\alpha$, with $0\le\alpha<2$, suffices along $r/\nu^{1/(2-\alpha)}\to\infty$. This condition concerns those actual finite systems at those radii; a limiting exponent alone does not supply a rate of convergence.

## The entire first viscosity correction and a possible atom

Let $V(r)>0$ be a finite limiting second-order function on $(0,r_0)$ in the proposal’s order of limits. On the same common subsequences, the inner signed third-moment limits exist at every separation in that interval. Denote the inner limits of $S_2,S_3$ by $V_\nu,S_{3,\nu}$. Then on every compact subinterval of $(0,r_0)$,
$$
S_{3,\nu}(r)=-rF(r)+6\nu V'(r)+o(\nu)                                        \tag{6}
$$
**uniformly in the separation**. Moreover the signed first-correction measures converge weakly against continuous test functions compactly supported in $[0,r_0)$:
$$
\frac{S_{3,\nu}(r)+rF(r)}{6\nu}\,dr
\ \longrightarrow\ V'(r)\,dr+V(0+)\delta_0.                               \tag{7}
$$
Thus the signed correction through first order determines the full limiting second-order profile, including any constant lost by differentiating at positive separations.

For details let $B=\mathbb E\|u\|_2^2$ denote the total spectral mass at each finite system. From (3), $H(t)\ge\min(t^2,1)/40$. For $0\le t\le\pi$ use $1-\cos(ts)\ge2t^2s^2/\pi^2$. For $t\ge\pi>3$ use $H(t)\ge2/3-2/t^2-2/t^3$. As $|k|\ge1$, a value of $S_2$ at any fixed $R\in(0,\min(1,r_0))$ bounds $B\le40 S_2(R)/R^2$. For fixed $\nu$, Poincaré and stationarity also bound $B\le32/\nu$ uniformly in $N$. Hence the limiting energy masses are bounded uniformly along the outer subsequence.

The functions $|tH'(t)|$ and $|t^2H''(t)|$ are bounded on $[0,\infty)$. For the second assertion use the integral at $t\le3$ and, for $t\ge3$,
$$
t^2 H''(t)=-2\cos t+10\sin(t)/t+24\cos(t)/t^2-24\sin(t)/t^3.
$$
A common bound on $B$ now bounds $S_2'$ and $S_2''$ uniformly on each compact positive-radius interval. Thus pointwise convergence of $S_2$ implies convergence in $C^1$ on such intervals by Arzelà–Ascoli, since the unique limit of the derivatives is the derivative of the pointwise limit. Apply this once at fixed $\nu$. The inner limits inherit the derivative bounds locally with the limiting energy masses (or bound the masses using $S_2(R)$). Apply it again along the viscosities. Equation (4) proves (6).

At $t\le2$ one has $|H'(t)|\le 2t/15$, and at $t>2$ the explicit derivative gives $|H'(t)|\le 2/t^2+6/t^3+6/t^4$. Thus $\int_0^\infty|H'|\le34/15$. By the triangle inequality and the positive spectral weights, $\int_0^R|S_2'|\le(34/15)B$ for every $R$. Every inner limit has the same local variation bound through the endpoint. At fixed viscosity, $S_2(r)\le r^2\sum_k |k|^2\mathbb E|u_k|^2/15=32r^2/(15\nu)$, so the inner profile has $V_\nu(0+)=0$. Integration by parts against smooth test functions $f$ supported in $[0,r_0)$ gives $\int f V_\nu'=-\int f' V_\nu$. These integrals converge by dominated convergence, using $|V_\nu(r)|\le4B/3$ uniformly. The limit $V$ has globally bounded variation on each such interval by the same argument or lower semicontinuity, hence has a right limit at zero. Integrating the right-hand side by parts first above a positive lower endpoint and then letting it decrease to zero gives $\int f V'+f(0)V(0+)$. Uniform variation bounds extend the convergence to all continuous compactly supported $f$. This proves (7).

If the energy measures of the Fourier shell radii are compactified by adding the point $\infty$, their subsequential weak limits have total mass uniformly bounded as above. The kernel has $H(\infty)=2/3$ and $H(0)=0$. Therefore $V(0+)=(2/3)m_\infty$, where $m_\infty$ is the spectral mass at infinity. This conclusion is independent of the particular representing measure because the left-hand side is fixed. When the mass is positive the second-order exponent is zero. The atom in (7) is a mass at **zero separation**, arising from that energy at arbitrarily high wavenumber. [Earlier spectral representation for these limits](https://github.com/jh005479-sudo/open-math-agents/tree/b39274adf8d88e8a56440b6442aea528b53b4f80/research-previews/physics/forced-turbulence-spectral-tail)

The iterated lower and upper limits of the positive observable in (3a) both lie between $V(r)$ and $C_*V(r)$. Their lower and upper logarithmic small-radius exponents therefore equal those of $V$, even if the positive observable's two limits differ.

## Sharp variation of the longitudinal kernel

Let $h_0=2/3$, $J(T)=\int_0^T|H'(t)|dt$, and enumerate the positive zeros $t_1,t_2,\ldots$ of
$$
p(t)=(3-t^2)\sin t-3t\cos t.
$$
Then
$$
C_*=\sup_{T>0} J(T)/H(T)=1+3\sum_{j=1}^{\infty} A_j,
\qquad A_j=\frac{2}{\sqrt{t_j^4+3t_j^2+9}}.                               \tag{10}
$$
Indeed $H'(t)=2p(t)/t^4$, $p'(t)=t g(t)$ for $g(t)=\sin t-t\cos t$, and $g'(t)=t\sin t$. The function $p$ is positive on $(0,\pi]$. On each interval $(j\pi,(j+1)\pi)$ for $j\ge1$, $g$ moves monotonically between values of opposite sign, and $p'$ initially has the same sign as $p(j\pi)$, then reverses. Since $p$ also reverses sign between the endpoints, it has exactly one zero in that interval. At its midpoint $p$ has the starting sign because $t^2>3$. Hence
$$
(j+1/2)\pi<t_j<(j+1)\pi .
$$
At each zero, $g(t_j)=t_j^2\sin(t_j)/3$. Using both $p(t_j)=0$ and $\sin^2+\cos^2=1$ gives $H(t_j)=h_0+(-1)^{j+1}A_j$. The extrema alternate and their amplitudes decrease to zero. It follows by summing the lengths of the monotone arcs that $J(\infty)=h_0+2\sum A_j$. Since $H(\infty)=h_0$, its ratio to $h_0$ is the series on the right side of (10), denoted $C$ here.

It remains to show $J(T)\le C H(T)$ at every finite $T$. This holds if $H(T)\ge h_0$. It also holds on the initial increasing arc since there $J(T)=H(T)$. For any remaining $T$ with $H(T)=h_0-d<h_0$, the excursion is bounded by a minimum at an even $t_j$ with $j\ge2$, so $d\le A_j$. The next positive maximum is at $t_{j+1}$; it lies after $T$ whether $T$ is on the descending or the ascending side of that minimum. Thus the variation still to come is at least $d+2A_{j+1}$, by reaching that maximum and returning to the limiting level. The root intervals give
$$
\frac{A_{j+1}}{A_j}\ge(t_j/t_{j+1})^2\ge(5/8)^2\qquad(j\ge2).
$$
Also $C<1+6\pi^{-2}\sum_{j\ge1}(j+1/2)^{-2}\le1+6\pi^{-2}(4/9+2/3)<1+2(5/8)^2$, by the integral test and $\pi>3$. Hence $d+2A_{j+1}\ge C d$. Subtract this tail from $J(\infty)=C h_0$ to obtain $J(T)\le C H(T)$ as required.

By the triangle inequality and positive Fourier weights, $\int_0^r |S_2'|\le\sum_k\mathbb E|u_k|^2 J(|k|r)\le C_* S_2(r)$. The reverse lower inequality is $S_2(r)\le\int_0^r|S_2'|$ since $S_2(0)=0$. Equation (4) proves (3a) for the proposed forced system. For an arbitrary divergence-free single-shell Fourier field the ratio of its second-order variation to its structure function is exactly $J(|k|r)/H(|k|r)$, approaching $C_*$ at growing wavenumber for any fixed $r>0$.

The standard-library certificate encloses the first 256 roots by rational signs of $p$. For the infinite tail put $n=j+1$ and $d=n\pi-t_j$. The zero equation gives $d=\arctan(3t_j/(t_j^2-3))\le4/t_j$ since $t_j^2>12$. Hence $n\pi(1-1/n^2)\le t_j\le n\pi$, using $(n-1/2)\pi<t_j$ and $4n<\pi^2(n-1/2)$ for $n\ge2$. For $w_j=A_j/2$, comparison with $(t_j^2+3)^{-1}$ below and $t_j^{-2}$ above yields
$$
\frac{1-1/n^2}{\pi^2 n^2}\le w_j\le\frac{1+4/n^2}{\pi^2 n^2}.
$$
Here $(1-x)^{-2}\le1+4x$ for $0\le x\le1/4$. Euler’s sum $\sum n^{-2}=\pi^2/6$ and the integral tail bound $\sum_{n\ge N}n^{-4}\le[3(N-1)^3]^{-1}$ complete the enclosure. The floating-point estimates in the program only propose intervals. Alternating rational Taylor bounds on an argument in $[0,1]$, rational Machin bounds on $\pi$, integer square roots, and the signs on both ends validate every retained interval.

For a boundary-layer check, put all spectral weight at one growing integer wavenumber $k=8n$ and set $R=\pi/4$. Its $S_2(r)=H(kr)$ tends to $2/3$ for every $r>0$. Integrating its derivative against $1-(r/R)^p$ on $[0,R]$ gives $p\int_0^1 x^{p-1}H(kRx)dx$. With $t=kR$, the expressions for $p=2,4$ are respectively $2/3+4(\operatorname{sinc}t-1)/t^2$ and $2/3+8(t\sin t+2\cos t-2)/t^4$, by elementary integrations by parts. Since $t=2\pi n$, these equal $2/3-1/(\pi^2n^2)$ and $2/3$ and recover the mass in (7). This is a kinematic test of the endpoint formula.

## Rare negative increments and the comparison with two-thirds

In a finite system write $v=S_2(r)>0$, $A=-S_3(r)>0$. For $0<\theta<1$ set $E=\{-X_r>\theta A/v\}$ and $X_-=\max(-X_r,0)$. Since $X_r$ has zero mean, Cantelli’s inequality gives
$$
\mathbb P(E)\le\frac{v^3}{v^3+\theta^2 A^2},\qquad
\mathbb E[X_-^3\mathbf1_E]\ge(1-\theta)A.                                  \tag{8}
$$
The second bound follows from $\mathbb E X_-^3\ge A$ and $X_-^3\mathbf1_{E^c}\le(\theta A/v)X_-^2$. In addition Pearson’s elementary moment inequality gives
$$
\mathbb E X_r^4\ge v^2+A^2/v .                                              \tag{9}
$$
Indeed $\mathbb E(X_r^2-v+(A/v)X_r)^2\ge0$. Both (8) and (9) can use $A_0=(rF(r)-12\nu v/r)_+$ in place of $A$ for a test involving only $v$ and the inputs (for (8), take the threshold $\theta A_0/v$).

If the limiting second-order exponent $\zeta_2>2/3$, then at small fixed $r$ the right side of the probability estimate in (8) is at most $r^{3\zeta_2-2+o(1)}$ after the two sequential limits. Its cubic-weight lower bound is $(1-\theta)rF(r)$. Formally these claims apply respectively to the iterated limsup of probabilities and liminf of the weighted cubic moments, with the event in each finite system defined using its own $v,A_0$. They require no convergence of increment laws or fourth moments. Equation (9) gives a lower bound $V(r)^2+r^2F(r)^2/V(r)$ on the iterated liminf of the fourth moments. The averaged signed skewness magnitude has ordinary outer limit $rF(r)/V(r)^{3/2}$. Its logarithmic exponent is $1-3\zeta_2/2$ whenever the exponent in the question exists. These restrictions on a possible departure from $2/3$ do not decide whether such departure occurs.


## Replay

Run `python3 -I -S verify.py` and `python3 -I -S constant.py`. The latter verifies (10) to the stated decimal enclosure. The program constructs four finite, anisotropic, divergence-free Fourier fields with complex integer coefficients. It independently contracts the cubic tensor against exact sphere moments and compares six Taylor coefficients per field with the convective-transfer formula. It also checks the three forcing coefficients, 149 rational increment laws and 64 coefficients of the two explicit boundary-layer controls. The infinite-limit and analytic inequalities are proved above.
