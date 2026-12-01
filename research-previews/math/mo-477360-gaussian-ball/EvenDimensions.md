# A smooth prescribed potential excludes boundary charge in even dimensions

Let $n\ge2$ be even, and let $R,\lambda>0$. Suppose a finite real signed Borel measure $\nu$ on the closed ball satisfies Boby’s Gaussian convolution equation there. Then
$$\nu\big|_{\{|y|=R\}}=0.$$
Consequently every such solution is absolutely continuous with respect to volume on the whole ball. The conclusion is conditional on existence. It also holds for smooth radial prescribed data, since the argument uses only radial boundary regularity and uniqueness. [Original question](https://mathoverflow.net/questions/477360) · [Uniqueness and interior regularity](ThreeDimensions.md)

## Detecting the radial atom

Let $m$ be the image of $\nu$ under $y\mapsto |y|$. The average of the potential on the sphere of radius $r$ equals $U(r)=\int_{[0,R]}A(r,\rho)\,dm(\rho)$, where
$$
 A(r,\rho)=c_n\int_0^\pi e^{-\lambda d}\sin^{n-2}\theta\,d\theta,\qquad
 d^2=(r-\rho)^2+2r\rho(1-\cos\theta).
$$
Here $c_n>0$ normalizes the angular weight to total mass one. This equality follows by averaging the observation direction and applying Fubini to the finite signed measure. It holds before any use of rotational invariance.

Write $D_hF=h^{-n}\sum_{j=0}^n(-1)^j\binom njF(R-jh)$, taking $0<h<\min(1/2,R/(4n))$. For a $C^n$ function this is the average of the $n$th derivative over $r=R-h(t_1+\cdots+t_n)$, with each $t_i$ integrated from zero to one. Applying the same identity at order $n-1$ and taking one more difference gives the second bound
$$
 |D_hF|\le2h^{-1}\sup_{[R-nh,R]}|F^{(n-1)}|.
$$
For each $\rho<R$, the distance from all shell points stays positive near $R$. Thus $D_hA(\cdot,\rho)/\log(1/h)\to0$.

The quotient is uniformly bounded for $0\le\rho\le R$. If $\rho<R/2$, all the required derivatives are uniformly bounded. For $\rho\ge R/2$ and $r\in[R-nh,R]$, one has $d\ge c_R\theta$ throughout $[0,\pi]$. The ordinary $j$th radial derivative of $e^{-\lambda d}$ away from $d=0$ is bounded by $C(1+d^{1-j})$ for $j\ge1$. This follows from homogeneity of the derivatives of the norm and the chain rule. On $0<\theta<h$ apply the order-$(n-1)$ bound above. After multiplying by $\sin^{n-2}\theta$, its integral is $O(h^{-1}\int_0^h 1\,d\theta)=O(1)$. On $h\le\theta\le\pi$ apply the order-$n$ bound. Here the integral is $O(1+\int_h^1 d\theta/\theta)=O(1+\log(1/h))$.

## The boundary shell has a nonzero logarithmic coefficient

Set $\rho=R$ and $u=r-R$, so $-nh\le u\le0$. Put $a=R(1-\cos\theta)$, $b=R\sin\theta$. Then $d=\sqrt{(u+a)^2+b^2}$. Fix a small positive $\delta<\pi/4$. The angles $\theta<h$ and $\theta>\delta$ contribute $O(1)$ to $D_hA$, by the previous bounds. For $h\le\theta\le\delta$,
$$
 \partial_r^n d=b^{1-n}H_n((u+a)/b),\qquad
 H_n(s)=\frac{d^n}{ds^n}\sqrt{1+s^2}.
$$
On this interval $|(u+a)/b|\le C(h/\theta+\theta)\le C'$, so the mean value theorem gives $H_n((u+a)/b)=H_n(0)+O(h/\theta+\theta)$ uniformly in $u$. The remainder $e^{-\lambda d}-1+\lambda d$ has $n$th radial derivative bounded by $C d^{2-n}$ here. Indeed it equals $d^2\psi(d)$ for a smooth function $\psi$ with bounded derivatives on the relevant compact interval. Repeated differentiation and $|\partial_r^j d|\le C_jd^{1-j}$ give the bound. After multiplication by the angular weight, this remainder contributes $O(1)$ to the integrated difference quotient.

For the term $-\lambda d$, the product of $b^{1-n}$ with the angular weight is exactly $R^{1-n}/\sin\theta$. Replacing $1/\sin\theta$ by $1/\theta$ changes the integral by $O(1)$. The error from $H_n$ integrates to $O(\int_h^\delta (h/\theta^2+1)\,d\theta)=O(1)$. Averaging over the difference-quotient cube therefore yields
$$
 D_hA(\cdot,R)=-\lambda c_nR^{1-n}H_n(0)\log(1/h)+O(1).
$$
Since $n$ is even, $H_n(0)=n!\binom{1/2}{n/2}\ne0$, from the Taylor series of $\sqrt{1+s^2}$.

Dominated convergence with respect to the total variation of $m$ now gives the exact detection formula
$$
 \lim_{h\downarrow0}\frac{D_h U}{\log(1/h)}=-\lambda c_nR^{1-n}n!\binom{1/2}{n/2}\,m(\{R\}).
$$
The prescribed Gaussian has bounded $n$th derivative on $[R-nh,R]$, so the left-hand side is zero. Thus $m(\{R\})=0$. Fourier positivity gives uniqueness of the original measure. Its orthogonal images solve the same equation, hence it is rotation invariant. Its restriction to the boundary sphere is therefore its total mass there times normalized surface area. The zero radial atom proves that this entire restriction vanishes. Interior smoothness of the density then gives the asserted absolute continuity on the full ball.

## Necessary conditions for a nonnegative bulk

In even dimensions the absence of a boundary charge means a nonnegative bulk would make the entire solution nonnegative. Such a solution must satisfy both strict inequalities
$$
 \lambda>R,\qquad R(\lambda^2+n)>(n-1)\lambda.
$$
For the first, fix a unit vector $e$. The left radial derivative at $x=Re$ of each individual kernel is at least $-\lambda K_\lambda(Re-y)$. The difference quotients are uniformly bounded by $\lambda$, and the Gaussian derivative equals $-R g(Re)$. Integration therefore gives $R\le\lambda$. Equality would force $Re-y$ to be a positive multiple of $e$ for almost every $y$; at $y=Re$ the kernel's left derivative has the other sign. Applying the same argument to two orthogonal directions forces the measure to be concentrated at the origin. Its potential, after normalization there, would be $e^{-\lambda r}$, whose right derivative at zero differs from that of the Gaussian. This gives strictness.

For the second, let $L=\lambda^2-\Delta$. The positive measure $dP(y)=e^{-\lambda|y|}\,d\nu(y)$ is a probability by the prescribed value at the origin. For $r=|y|>0$ one has $LK_\lambda=(n-1)\lambda e^{-\lambda r}/r$. This identity holds distributionally on all of $\mathbb R^n$ for $n\ge2$ because the flux across a small centered sphere tends to zero. Evaluating $Lu$ at the origin gives
$$
 m_1:=\mathbb E_P\frac{1}{|y|}=\frac{\lambda^2+n}{(n-1)\lambda}.
$$
The density of $\nu$ is smooth near the origin, ensuring local integrability and continuity of this convolution there. For example, cut the density off smoothly on an interior ball and move the derivatives onto the cutoff density, leaving a smooth kernel for the remaining charges. The previously established absence of boundary mass gives $m_1>1/R$.

For even $n\ge4$ there is a further obstruction independent of the radius. A second radial differentiation gives $L^2K_\lambda=\lambda(n-1)(n-3)e^{-\lambda r}(\lambda/r^2+1/r^3)$. The possible small-sphere flux from $e^{-\lambda r}/r$ is $O(r^{n-3})$, hence vanishes; the right side is locally integrable for $n\ge4$. Evaluating $L^2g$ at zero and using convexity of $x\mapsto \lambda x^2+x^3$ on $[0,\infty)$ gives
$$
 \lambda^4+2n\lambda^2+n(n+2)
 \;\ge\;\lambda(n-1)(n-3)(\lambda m_1^2+m_1^3).
$$
For instance, in dimension four with $\lambda=1/2$ the left side is $417/16$ and the right side is $1445/36$. For this rate there is no nonnegative solution at any radius. The argument leaves open the existence of signed solutions in even dimensions.

The Lean companion checks the nonvanishing even Taylor coefficients of $\sqrt{1+s^2}$, extraction of a signed atom from uniformly bounded tests with the stated pointwise limits, and the moment inequality. The angular estimates, elliptic identities, and their application to measures on the Euclidean ball are proved in this manuscript. [Supporting Lean theorems](GaussianEven.lean)
