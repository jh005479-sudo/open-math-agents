# A finite Gaussian existence and sign test in every odd dimension

Fix $n=2k+1\ge3$, $R>0$ and $\lambda>0$. The existence of a finite signed measure on the closed ball with prescribed potential $e^{-|x|^2/2}$ for the kernel $e^{-\lambda|x-y|}$ is equivalent to $k$ explicit polynomial equations in $s=R(\lambda-R)$ and $t=R^2$. When the test succeeds, the formulas below construct the unique measure and determine whether its bulk and shell are positive. This addresses the existence and sign parts of Boby’s source question. The exterior radial modes for related constant-potential magnitude problems are classical. [Source question](https://mathoverflow.net/questions/477360) · [Barceló and Carbery](https://arxiv.org/abs/1507.02502) · [Willerton](https://arxiv.org/abs/1804.02174)

Put $d=2k-1$, $z=s+t=R\lambda$, and $F(w)=w^d\exp(z(w-1)-t(w^2-1)/2)$. Let $Q$ be its Taylor polynomial of degree $d$ at $w=1$. The test is
$$
F^{(d+1)}(1)=0,\qquad
[w^{2j+1}]\big(e^{-zw}Q(w)\big)=0\quad(0\le j\le k-2).
$$
For $k=1$ the second list is empty. In each dimension one can generate all the coefficients with rational arithmetic. Indeed $F(1+v)=(1+v)^d e^{sv-tv^2/2}$. The derivatives of the exponential factor at zero obey $H_0=1$, $H_1=s$, $H_{j+1}=sH_j-jtH_{j-1}$. Multiplication by $(1+v)^d$ and translation $v=w-1$ yield $Q$ without evaluating any exponential.

## Necessity

Rotate-average a hypothetical measure to preserve the prescribed potential. Its spherical averages are $C^{2k}$ in the radial variable near $R$. For shells of radii $\rho\ge R/2$ and observation radius $r$ close to $R$, the Euclidean distance from a source point is bounded below by a multiple of its angle $\theta$ from the observation ray. Derivatives of order $1\le j\le 2k$ of the kernel are bounded by $C(1+\theta^{1-j})$, uniformly over these shell radii. Against the angular weight $\sin^{2k-1}\theta$ even the last derivative is integrable. Smaller shell radii stay a fixed distance away. Differentiation under the finite radial measure proves the stated matching, including for boundary mass.

For $D=-r^{-1}\partial_r$ and $L_n=\lambda^2-\partial_r^2-(n-1)r^{-1}\partial_r$, one has $L_{n+2}D=DL_n$ and $L_n e^{-\lambda r}=(n-1)D e^{-\lambda r}$. Hence $D^j e^{-\lambda r}$ for $0\le j\le k$ solve $L_n^{k+1}h=0$. Together with the versions at $-\lambda$, these are $2k+2$ independent solutions by their leading behavior at infinity. Integrating the translated kernel against the supported measure gives this same differential equation on the exterior. The exponential decay bound for the potential eliminates the growing solutions.

Multiply the decaying modes by $w^d e^{zw}$, with $r=Rw$, and absorb constant scale factors. The results are polynomials of degrees $d-j$, for $j=0,\ldots,k$. To check this, differentiating $e^{-zw}$ once gives $ze^{-zw}/w$ under $-w^{-1}\partial_w$; the $j$th iterate for $j\ge1$ is $e^{-zw}$ times a polynomial in $w^{-1}$ supported on powers $j$ through $2j-1$. Since $d\ge2j-1$, no negative powers remain. Their distinct degrees give independence.

The span of these polynomials is exactly the space of degree-at-most-$d$ polynomials satisfying the displayed odd-coefficient conditions. For inclusion, expand $w^d(-w^{-1}\partial_w)^j e^{-zw}$ in powers of $w$. An input power $w^m$ contributes to degree $d+m-2j$ with coefficient proportional to $m(m-2)\cdots(m-2j+2)$. An odd output degree below $d$ would need an even $m<2j$, which makes the coefficient zero. For equality, there are $k-1$ independent constraints. In increasing order of the odd degrees, each has coefficient one on the corresponding coefficient of $Q$ and uses only lower coefficients otherwise. The remaining dimension is $2k-(k-1)=k+1$, exactly the number of independent decaying modes. Matching $2k=d+1$ derivatives with the Gaussian now forces its Taylor polynomial to be in that span and its next derivative to vanish.

## Sufficiency, uniqueness and the sign test

Given the displayed conditions, take the prescribed Gaussian inside the ball. Outside use the decaying-mode combination determined by $Q$, with the multiplicative normalization chosen to give the interior value at $R$. Equivalently,
$$
 u_{\rm out}(Rw)=e^{-t/2}w^{-d}e^{-z(w-1)}Q(w),\qquad w\ge1 .
$$
The resulting $u$ is $C^{2k}$ across the sphere. Its interior is a smooth function of the Euclidean coordinates, including at the origin. In the convention $\widehat f(\xi)=\int e^{-i x\cdot\xi}f(x)\,dx$, the kernel has Fourier transform $c(\lambda^2+|\xi|^2)^{-(k+1)}$, with $c=2^n\pi^{(n-1)/2}\Gamma((n+1)/2)\lambda$. This follows by taking the Fourier transform of the Gaussian-mixture formula for $e^{-\lambda r}$. Therefore $\nu=c^{-1}(\lambda^2-\Delta)^{k+1}u$ has the desired potential. Its exterior density is zero by the exterior equation. All radial derivatives through order $2k$ match, so the only singular boundary term comes from the highest radial derivative. Its order is $2k+2$ and its leading coefficient is $(-1)^{k+1}$. Thus $\nu$ is a finite measure with the constant area density
$$
 c^{-1}(-1)^{k+1}\big(u_{\rm out}^{(2k+1)}(R)-u_{\rm in}^{(2k+1)}(R)\big)
$$
on the sphere. For uniqueness, the difference of any two solutions integrates its zero potential to zero against itself. The Fourier expression for this energy is the integral of the strictly positive kernel multiplier times the squared modulus of the transformed difference. The multiplier is integrable in dimension $n$, so Fubini applies to finite signed measures. The Fourier transform of the difference vanishes everywhere by continuity.

The bulk has density $c^{-1}e^{-r^2/2}P_{k+1}(r^2)$, where $P_0=1$ and
$$
 P_{i+1}(x)=-4xP_i''(x)+(4x-2n)P_i'(x)+(\lambda^2+n-x)P_i(x).
$$
This follows by applying $\lambda^2-\Delta$ in radial coordinates. The bulk is nonnegative exactly when $P_{k+1}$ is nonnegative on $[0,R^2]$, which can be checked at the two endpoints and its interior critical points. The sign of the shell follows from the displayed derivative jump. These finite tests apply at every fixed odd dimension; exclusion of every positive parameter pair in a particular dimension requires solving the corresponding equations. [Five-dimensional exclusion](FiveDimensions.md) · [Seven-dimensional exclusion](SevenDimensions.md)
