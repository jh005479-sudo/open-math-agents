# The exponential-kernel potential of a Gaussian on a ball

Boby asks which finite signed measures supported in the radius-$R$ ball have potential $e^{-|x|^2/2}$ throughout that ball, for the kernel $K_\lambda(x)=e^{-\lambda |x|}$. Here $R,\lambda>0$. The registered statement asks whether every solution is rotationally invariant and is a sum of an absolutely continuous measure and a constant multiple of sphere area. The registrant @manolosake reports a complete Lean proof of both structural conclusions in all positive dimensions in Left to Solve desk note #825443. We give the background argument and address a different part of the original question: in dimension three we determine existence and positivity, and compute the measure. Mateusz Kwaśnicki gave the one-dimensional Green-function method. A [separate note](OneDimension.md) corrects the normalization and coefficients in the displayed source formula. The potential method and boundary conditions for related *constant* potential problems on odd-dimensional balls were developed by Barceló and Carbery and by Willerton. [Original question](https://mathoverflow.net/questions/477360) · [Kwaśnicki’s answer](https://mathoverflow.net/a/478602) · [Barceló and Carbery](https://www.pure.ed.ac.uk/ws/portalfiles/portal/26690785/magnitude_AJM_final.pdf) · [Willerton](https://arxiv.org/abs/1804.02174)

## Background on uniqueness and the registered structural theorem

Use the convention $\widehat g(\xi)=\int e^{-i x\cdot\xi}g(x)\,dx$. Put $s=(n+1)/2$. The Fourier transform of the kernel is
$$
 \widehat K_\lambda(\xi)=c_{n,\lambda}(\lambda^2+|\xi|^2)^{-s},
 \qquad c_{n,\lambda}=2^n\pi^{(n-1)/2}\Gamma(s)\lambda.
$$
For example, insert the Gaussian mixture
$$
 e^{-\lambda |x|}=\frac{\lambda}{2\sqrt{\pi}}\int_0^\infty t^{-3/2}e^{-\lambda^2/(4t)}e^{-t|x|^2}\,dt
$$
and use the Fourier transform of a Gaussian. The multiplier is strictly positive and integrable.

Suppose two solutions differ by $\eta$. Their potential difference $K_\lambda*\eta$ vanishes on the closed ball supporting $\eta$. By Fourier inversion and Fubini for a finite signed measure,
$$
 0=\int(K_\lambda*\eta)\,d\eta=(2\pi)^{-n}\int\widehat K_\lambda(\xi)|\widehat\eta(\xi)|^2\,d\xi .
$$
Thus the continuous Fourier transform of $\eta$ vanishes identically and $\eta=0$. An orthogonal transformation pushes any solution to another solution, so the unique solution, if present, is rotationally invariant.

For interior regularity, write $u=K_\lambda*\nu$ and $g=e^{-|x|^2/2}$. Then $w=u-g$ vanishes on the ball, and $w\in L^1\cap L^\infty$ because $K_\lambda$ is bounded and integrable and $\nu$ is finite. Let $A=\lambda^2-\Delta$. Fourier transformation in tempered distributions gives $c_{n,\lambda}\nu=A^s u$. Since $A^s$ maps Schwartz functions to themselves, $A^s g$ is smooth. For odd $n$, $s$ is integral and $A^s w$ vanishes in the interior.

For even $n$ write $s=m+1/2$. Away from the support of $w$, the distribution $A^{1/2}w$ is the smooth function
$$
 -\frac{1}{2\sqrt\pi}\int_0^\infty t^{-3/2}e^{-\lambda^2t}
    \int (4\pi t)^{-n/2}e^{-|x-y|^2/(4t)}w(y)\,dy\,dt.
$$
Indeed the scalar identity $a^{1/2}=(2\sqrt\pi)^{-1}\int_0^\infty(1-e^{-ta})t^{-3/2}\,dt$ gives the distributional identity by testing against Schwartz functions, with the identity term vanishing on every interior test function. The expression can be differentiated at every order on a compact interior subset at distance $\delta>0$ from the complement. Gaussian derivative bounds supply factors $t^{-M}e^{-\delta^2/(8t)}$ near zero, and $e^{-\lambda^2t}$ gives integrability at infinity. Applying the local differential operator $A^m$ preserves this interior smoothness.

Thus $\nu$ restricts to a smooth density on the open ball. Extending the restriction by zero gives a finite absolutely continuous measure. The difference is a finite signed rotationally invariant measure on the boundary sphere. Averaging each continuous test function over the orthogonal group makes it constant on the sphere, so the residual measure is its total mass times normalized surface area. This proves the conditional statement registered by @manolosake, including $n=1$ (the two boundary points then have equal weights).

## Exact existence and positivity in three dimensions

Put $q=\lambda-R$. A finite signed solution exists **if and only if**
$$
 q^2-1+2q/R=0. \tag{1}
$$
In particular, $R=\lambda$ never admits a finite signed solution. The two formal candidates are $\lambda=R-R^{-1}\pm\sqrt{1+R^{-2}}$. The plus sign is always positive, and the minus sign is positive exactly for $R>\sqrt 3$. The solution on the plus branch is positive. On the admissible minus branch its boundary mass is negative.

### Boundary matching

For $r,\rho>0$, the spherical average of the kernel with source radius $\rho$ is
$$
 M(r,\rho)=\frac{(1+\lambda|r-\rho|)e^{-\lambda|r-\rho|}
 -(1+\lambda(r+\rho))e^{-\lambda(r+\rho)}}{2\lambda^2r\rho}.
$$
This follows by integrating $e^{-\lambda\sqrt{r^2+\rho^2-2r\rho t}}$ against $dt/2$ on $[-1,1]$. At $\rho=0$ the formula extends to $e^{-\lambda r}$. The even function $(1+\lambda|t|)e^{-\lambda|t|}$ is $C^2$. On a compact interval about $R>0$ the first two $r$ derivatives of $M$ are uniformly bounded for $0\le\rho\le R$. For $\rho$ bounded away from zero use the displayed formula. For $\rho<R/4$ and $r>R/2$ the source stays away from the observation point, so the same bounds follow directly under the spherical integral. Integrating against the radial image of the finite measure shows that the radial potential and its first two derivatives are continuous across $R$.

For $r>R$, the displayed kernel is $e^{-\lambda r}(A_\rho+B_\rho/r)$, with a continuous limiting pair of coefficients as $\rho\to0$. The exterior potential has the form $e^{-\lambda r}(A+B/r)$. Its product with $e^{\lambda r}$ satisfies $H''+2H'/r=0$. Inside the ball the corresponding product is $F(r)=e^{\lambda r-r^2/2}$. By continuity of two derivatives,
$$
 0=F''(R)+2F'(R)/R=F(R)(q^2-1+2q/R).
$$
This proves necessity.

Conversely, assume (1) and let $u$ equal the Gaussian for $r\le R$, and $e^{-\lambda r}(A+B/r)$ for $r>R$, with $B=-R^2F'(R)$ and $A=F(R)+RF'(R)$. These choices match the value and first derivative after multiplication by $e^{\lambda r}$, and (1) matches the second derivative. Hence $u$ is $C^2$ and piecewise smooth. Since $(\lambda^2-\Delta)^2K_\lambda=8\pi\lambda\delta_0$, put $\nu=(8\pi\lambda)^{-1}(\lambda^2-\Delta)^2u$. This is a finite signed measure on the closed ball. The exterior term satisfies $(\lambda^2-\Delta)^2u=0$ for $r>R$. The only singular term in the fourth-order operator is the jump of the third radial derivative times surface area, because all lower derivatives match. Finally $K_\lambda*\nu=u$ by the Fourier multiplier formula, giving sufficiency and uniqueness.

### Density and sign

With ordinary Euclidean volume $dx$ and sphere area $dS_R$, the unique measure is
$$
 d\nu=\frac{e^{-r^2/2}}{8\pi\lambda}
 \big[r^4-(10+2\lambda^2)r^2+15+6\lambda^2+\lambda^4\big]\,1_{r<R}dx
 +\frac{e^{-R^2/2}}{8\pi\lambda}\big(6q/R^2-q^3+3q\big)\,dS_R.
$$
The density follows by applying $(\lambda^2-\Delta)^2$ to the Gaussian in three dimensions. At the boundary the exterior third derivative of $e^{\lambda r}u$ is $6F'(R)/R^2$ and $F'''(R)=(q^3-3q)F(R)$. This gives the stated signed jump.

Under (1), the boundary factor is $2q(3/R^2+\lambda/R)$, with the sign of $q$. On the plus branch, $0<q<1$ and $R=2q/(1-q^2)$. The density polynomial in $r^2$ has roots $\lambda^2+5\pm\sqrt{4\lambda^2+10}$. Its lower root exceeds $R^2$. Indeed for $x=q^2\in(0,1)$ one has $\lambda^2+5-R^2=(5-x^2)/(1-x)>0$ and
$$
 (\lambda^2+5-R^2)^2-4\lambda^2-10 =
 \frac{15-x+3x^2-x^3}{1-x}>0 .
$$
The interior density is therefore strictly positive up to the boundary on the plus branch. On the admissible minus branch, (1) and $0<\lambda<R$ imply $1<x=q^2=1-2q/R<3$. The boundary value of the density polynomial equals $(15-x+3x^2-x^3)/(1-x)<0$, since the numerator is $15-x+x^2(3-x)>0$. By continuity the interior density is negative throughout an annulus next to the boundary, whereas it is positive at the origin. Thus the bulk measure itself is nonnegative precisely on the plus branch. The minus branch has both a sign-changing bulk and a negative shell.
