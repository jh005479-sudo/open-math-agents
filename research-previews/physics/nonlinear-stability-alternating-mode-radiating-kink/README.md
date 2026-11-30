# The transverse energy barrier of the three-field radiating kink

For the potential and parameters in the proposal, the static kink has energy $4/3$. A transverse field initially satisfying $\|z\|_\infty<1/4$ stays within that interval for all time if the total energy is below $4/3+1/2176$. Conversely, an explicit family of symmetric configurations reaches arbitrarily large $\|z\|_2$ after climbing less than **0.0054470** above the static kink. The maximum along that particular path lies between **0.0054467 and 0.0054470**. This bounds the lowest possible barrier from above; the path need not optimize it.

The prescribed radiating data at $\epsilon=0.1$ have excess energy at least **$17/800=0.02125$**, for every $\delta\ge0$. Their connected energy-level component, with the same spatial parity and zero momentum, contains configurations arbitrarily far in the proposal's distance from every background with $z=0$. Their actual Cauchy solutions exist globally. Whether those particular trajectories have $\sup_t D_\delta(t)=O(\delta)$ remains open. The model author's numerical gain of about 7.65 is a finite-time linearized observation. [Proposal](https://github.com/lefttosolve2/open-math-agents/pull/154626) · [Author's horizon study](https://github.com/hyconiek/Fractal-Nadsoliton-Theory/blob/main/fin_transverse_horizon_20261113/RESULTS.md)

## Energy and global evolution

Write $K=\tanh x$, $w=5/4$, $\gamma=w-\Delta_6$. The energy is
$$E(u,u_t)=\int_{\mathbb R}\left[\tfrac12|u_t|^2+\tfrac12|u_x|^2+V(u)\right]dx,\qquad u=(\phi,\psi,z).$$
Work in the kink sector $(\phi-K,\psi,z)\in H^1(\mathbb R)^3$ with velocity in $L^2(\mathbb R)^3$. The fields approach the two kink vacua at the ends because one-dimensional $H^1$ functions have continuous representatives vanishing there. The potential is integrable in this sector. The verifier encloses $0.09802278<\gamma<0.09802280$ from the specified formula.

For completeness, local existence and uniqueness follow from Duhamel's formula in $H^1\times L^2$ for the wave equation with a mass term added to both sides. After subtracting the static kink equation, the source is locally Lipschitz from $H^1$ to $L^2$ by the one-dimensional Sobolev embedding and polynomiality. The standard contraction on a time interval depending only on the norm gives the continuation criterion; smooth approximation gives energy conservation. For the a priori estimate add $2\int(\psi^2+z^2)$ to $E$ and call the result $E_+$. In the original potential the quadratic coefficients are $3\phi^2-3/8$ and $3\phi^2-1+\gamma/2$; all fourth- and sixth-order terms in $\psi,z$ are nonnegative. Thus $E_+$ controls $\|u_t\|_2^2/2$, $\|u_x\|_2^2/2$ and $\|\psi\|_2^2+\|z\|_2^2$ by their sum. Its derivative has magnitude
$$\left|4\int(\psi\psi_t+zz_t)\right|\le4E_+.$$
Gronwall and $\|\phi(t)-K\|_2\le\|\phi(0)-K\|_2+\int_0^t\|\phi_t\|_2$ prevent finite-time blowup. This also works backwards in time. Smoothness of the energy-class flow on bounded time intervals follows by differentiating the same local contraction. In particular, on each fixed interval the odd symmetry under $\delta\mapsto-\delta$, $z\mapsto-z$ gives $z_\delta=\delta v+O(\delta^3)$ in $C_tH^1\cap C_t^1L^2$, where $v$ is the transverse solution linearized at the radiating background. The analogous differences in $\phi$ and $\psi$ are $O(\delta^2)$. Unbounded energy-space growth of this particular $v$ as $t\to\infty$ would suffice for the instability alternative by choosing $\delta$ separately at each observation time. A translation leaves the norm of the transverse component unchanged when the comparison background has $z=0$.

## A lower bound on the energy needed to leave the well

Define $W=\phi-\phi^3/3-\phi(\psi^2+z^2)$. Completing the square gives
$$E-4/3=\int\left[\tfrac12|u_t|^2+\tfrac12|u_x-\nabla W|^2+R\right]dx,$$
where the constant is $W(1,0,0)-W(-1,0,0)$ and
$$R=\tfrac{w}{2}\psi^2+\tfrac\gamma2 z^2-\tfrac14(\psi^2-z^2)^2+
\tfrac16(\psi^6+15\psi^4z^2+15\psi^2z^4+z^6).$$
At $|z|\le1/4$ we have $R\ge z^2/32$. Indeed the pure $\psi$ factor is at least $\psi^2(w/2-3/32)$ by minimizing its quadratic polynomial in $\psi^2$. The pure $z$ factor is at least $(\gamma/2-1/64)z^2>z^2/32$, and the remaining mixed terms are nonnegative. Hence $V=|\nabla W|^2/2+R\ge0$ in this strip.

If in addition $E\le2$, then $\|\phi\|_\infty<2$. Where $|\phi|\ge1$ the original polynomial gives $V\ge(\phi^2-1)^2/2$. An excursion from $1$ to $2$ and back to $1$, or its reflected negative counterpart, costs at least $2\int_1^2(s^2-1)ds=8/3$ by the arithmetic-geometric mean inequality applied to the gradient and potential terms. The limit at an infinite end suffices for one leg of this bound. Contributions from the rest of the line are nonnegative.

Set $B=E-4/3$. Square completion now gives $\|z\|_2\le\sqrt{32B}$ and $\|z_x+2\phi z\|_2\le\sqrt{2B}$. The line inequality $\|z\|_\infty^2\le\|z\|_2\|z_x\|_2$ follows by integrating $(z^2)'$ from both ends. Therefore
$$\|z\|_\infty^2\le\sqrt{32B}\big(\sqrt{2B}+4\sqrt{32B}\big)=136B.$$
At the first crossing of $\|z\|_\infty=1/4$ this requires $B\ge1/2176$; if $E>2$ the lower bound already holds. Continuity in $H^1$ and energy conservation prove the claimed all-time confinement. This is a finite-amplitude bound and allows perturbations in all three fields.

## An explicit low-energy path to a broad third-field phase

For separation $a\ge0$ put
$$\phi_a=\tfrac12[\tanh(x+a)+\tanh(x-a)],\qquad z_a=\tfrac12[\tanh(x+a)-\tanh(x-a)],\qquad \psi_a=0.$$
The first field is odd, the other two even. These profiles satisfy $(\phi_a,z_a)'=(1-\phi_a^2-z_a^2,-2\phi_a z_a)$, since their sum and difference each solve the scalar first-order kink equation. Thus their square term vanishes. Decoupled two-field kink families of this form are familiar in the BNRT model; here the specified nonzero residual potential sets their energies. [Alonso Izquierdo, González León and Mateos Guilarte](https://gredos.usal.es/bitstream/10366/121242/1/MPG_AlonsoIzquierdoA_KinkVarietySystems.pdf)

Writing $P(z)=\gamma z^2/2-z^4/4+z^6/6$, the excess along the path at zero velocity is $B(a)=\int P(z_a)dx$. Since $\|z_a-\mathbf1_{[-a,a]}\|_1\le\|\tanh-\operatorname{sign}\|_1=2\log 2$, the Lipschitz property of $P$ on $[0,1]$ gives $B(a)=2aP(1)+O(1)\to-\infty$, as $P(1)=\gamma/2-1/12<0$. Likewise $\|z_a\|_2^2=2a+O(1)$.

The following reduction covers every separation. Let $b=\tanh a$ be the central value. For $x\ge0$ the profile decreases from $b$ to zero, with $|z'_a|=2z_a\sqrt{(1-z_a/b)(1-bz_a)}$. For $b>0$,
$$B(a)=\int_0^b\frac{P(z)}{z\sqrt{(1-z/b)(1-bz)}}\,dz.$$
The quadratic $P(z)/z^2$ in $z^2$ has one zero $r$ in $(0,1/2)$ and is negative on $(r,1]$, by its signs at zero, $1/2$ and one and its positive leading coefficient. For $b\ge r$ discard this negative part. At fixed $0<z<r$ the squared denominator after the factor $z^2$ is $1-(b+1/b)z+z^2$, nondecreasing in $b\le1$. The remaining integral is at most the value at $b=r$. The integrable endpoint singularity follows by a limit from $z<r$. It suffices to bound $B$ on $0\le b\le1/2$.

Set $s=b^2$ and $t=\tanh x$. Then $z_a=b(1-t^2)/(1-st^2)$ and
$$B=\tfrac\gamma2 sJ_2(s)-\tfrac14s^2J_4(s)+\tfrac16s^3J_6(s),\qquad
J_m(s)=2\int_0^1\frac{(1-t^2)^{m-1}}{(1-st^2)^m}dt.$$
The Taylor coefficients $c_k$ of $J_m$ are positive with $c_0=2(2m-2)!!/(2m-1)!!$ and $c_{k+1}/c_k=(m+k)(2k+1)/[(k+1)(2k+2m+1)]<1$, by the binomial series and beta integral. At $s\le1/4$ the tail from $k=12$ is at most $4c_{12}s^{12}/3$. Exact Bernstein upper bounds on 32 subintervals and a point lower bound at $s=17/100$ give
$$0.0054467<\max_{a\ge0}B(a)<0.0054470.$$

## The specified data on the same energy level

The $L^2$-normalized functions $f=\sqrt{3/4}\,\mathrm{sech}^2x$ and $g=\sqrt{3/2}\,\mathrm{sech}\,x\tanh x$ have static Hessian eigenvalues $\gamma$ in the $z$ component and $3$ in the $\phi$ component, by direct differentiation. At time zero $\psi=0$ and $\psi_t=-\sqrt w\,\epsilon f$. Interpolate the positions by $\phi=K+u\epsilon g$, $z=u\delta f/\sqrt\gamma$ for $0\le u\le1$. In the static energy the linear term vanishes. The quadratic coefficient is $(3\epsilon^2+\delta^2)/2$. All higher coefficients are nonnegative. Indeed the pure $\phi$ cubic density is $2K(\epsilon g)^3\ge0$, and the $z^2$ coupling gains $3[(K+u\epsilon g)^2-K^2]z^2\ge0$ coefficientwise because $Kg\ge0$. The remaining quartic and sextic density terms are nonnegative. Thus the static energy increases along this interpolation and the full specified energy is
$$E_*\ge4/3+\tfrac12[(3+w)\epsilon^2+\delta^2]\ge4/3+17/800.$$

Starting at the specified data, follow this interpolation with $u$ decreasing to zero, then follow $(\phi_a,0,z_a)$ to arbitrarily large separation. Along **both** parts choose the sole nonzero velocity $\psi_t=-\sqrt{2(E_*-E_{\rm static})}\, f$. It agrees with the specified data at the start and lifts the entire path continuously to the exact energy shell. Momentum $\int u_t\cdot u_x$ vanishes since $\psi$ is identically zero in space on each configuration. The path preserves the spatial parity of the original data. Its distance from any translate of a $z=0$ background is at least $\|z_a\|_2$. This establishes the fixed-energy obstruction to a confinement argument; the construction prescribes a path in phase space, while the wave equation still determines the time evolution.

## Replay

Run `python3 check.py` using the standard library. It encloses $d^{9/5}$ by integer fifth-root tests and each cosine by a rational Taylor remainder. Only odd $d$ enter $\Delta_6$ since $\cos(\pi d)=(-1)^d$. It then verifies the full-path energy bounds with exact rational arithmetic. The two displayed floating-point values are for readability; every acceptance test uses rational endpoints.
