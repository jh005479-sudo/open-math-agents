# The unique nonnegative Gaussian-potential branch on small planar disks

For every sufficiently small $R>0$ there is exactly one rate $\lambda>0$ for which a nonnegative measure supported on the closed planar disk has Gaussian potential $e^{-|x|^2/2}$ throughout the disk. The measure has no boundary charge. Relative to the disk's positive Newtonian equilibrium measure, its rescaled density tends uniformly in essential norm to one. The admissible rate is $\lambda=R k(R^2)$ for a real analytic function near zero, with
$$
 k(t)=\frac4\pi+\frac4\pi\left(\frac{16}{\pi^2}-\frac53\right)t+O(t^2).
$$
This concerns the positivity bonus in Boby's original question. Existence for other signed charges and the positive classification at arbitrary disk radius remain open here. [Source question](https://mathoverflow.net/questions/477360)

## A scalar equation for the screened disk

Work on the unit disk $D$ after scaling $x=R\xi$, and put $t=R^2$, $z=\lambda R$. Let $g_t(r)=e^{-t r^2/2}$ and denote the planar kernels by $K_z(d)=e^{-zd}$ and $S_z(d)=e^{-zd}/d$. For $z>0$, $(z^2-\Delta)K_z=zS_z$ as distributions on the plane, with zero point mass since $K'_z$ is bounded at zero. Therefore it suffices to solve
$$
 S_z\mu=h_{k,t},\qquad z=kt,\qquad
 h_{k,t}(r)=\left(kt+\frac2k-\frac{t r^2}{k}\right)g_t(r),\qquad
 (K_z\mu)(0)=1. \tag{1}
$$
Indeed $z h_{k,t}=(z^2-\Delta)g_t$. A radial solution of the first equation makes $v=K_z\mu-g_t$ a smooth radial solution of $(z^2-\Delta)v=0$ on the open disk. Such a solution with $v(0)=0$ vanishes: $(r v')'=z^2rv$ and $v'(0)=0$ imply $\sup_{[0,r]}|v|\le z^2 r^2\sup_{[0,r]}|v|/4$, then ordinary uniqueness extends vanishing to the whole disk. Continuity gives the equation on its boundary too.

## An explicit right inverse for the Newtonian disk

For $0<s\le1$ let $E_s$ have area density $1/(2\pi\sqrt{s^2-r^2})$ on $r<s$, zero elsewhere. It has mass $s$ and
$$
 (S_0 E_s)(r)=\begin{cases}\pi/2,&0\le r\le s,\\ \arcsin(s/r),&r>s.\end{cases}
$$
To verify this, use polar rays based at the observation point $x$. Their Jacobian cancels $1/|x-y|$. On a ray in unit direction $v$ the remaining integrand is $[s^2-r^2+(x\cdot v)^2-(\ell+x\cdot v)^2]^{-1/2}d\ell$. Inside the disk of radius $s$, the integrals of two opposite half-rays sum to $\pi$. Outside the disk, each ray meeting it gives $\pi$ and the angular width of these directions is $2\arcsin(s/r)$. At $r=s$ exactly a half-circle of directions contributes full chords. This proves the formula, including its normalization.

Let $X$ be the Banach space of radial measures $wE_1$ with $w\in L^\infty(E_1)$, equipped with the essential sup norm. Let $Y$ be radial $C^{1,1}$ functions on the disk, with norm controlling the function, first derivatives and Lipschitz constant of the gradient. Their radial profiles $f$ satisfy $f'(0)=0$. A bounded right inverse $T:Y\to X$ for $S_0$ can be written explicitly. Set $H(v)=\sqrt v f'(\sqrt v)$, $H(0)=0$, and
$$
 p(s)=-\frac2\pi\int_0^{s^2}\frac{H'(v)}{\sqrt{s^2-v}}\,dv,
 \quad A=\frac{2f(0)}\pi-\int_0^1p(s)\,ds,
 \quad Tf=A E_1+\int_0^1p(s)E_s\,ds.
$$
Almost everywhere $H'(v)=f'(\sqrt v)/(2\sqrt v)+f''(\sqrt v)/2$, so $H$ is Lipschitz and $|p(s)|\le4s\|f''\|_\infty/\pi$. The integral part of $Tf$ at radius $r$, divided by the density of $E_1$, has absolute value at most $C\|f''\|_\infty\sqrt{1-r^2}\int_r^1s/\sqrt{s^2-r^2}\,ds=C\|f''\|_\infty(1-r^2)$. This proves boundedness into $X$.

The value of $S_0Tf$ at zero is $f(0)$. The equilibrium-disk formula differentiated in $r$ gives its radial derivative as $-r^{-1}\int_0^r sp(s)/\sqrt{r^2-s^2}\,ds$. One can justify this by integrating the displayed derivative on annuli and using Fubini, since the square-root singularity is integrable. In variables $v=s^2$, the inner Abel integral composed with itself has kernel $\int_a^b[(v-a)(b-v)]^{-1/2}dv=\pi$. Thus $\int_0^{r^2}p(\sqrt v)/\sqrt{r^2-v}\,dv=-2H(r^2)$. The radial derivative is $f'(r)$, proving $S_0Tf=f$.

## Small screening, calibration and expansion

Set $P_z=S_z-S_0$. As an operator $X\to Y$, $P_z$ is analytic near zero and $P_z\mu=-z\mu(D)+O(z^2)\|\mu\|_X$ in $Y$. To see this, expand $(e^{-zd}-1)/d=-z+\sum_{j\ge2}(-z)^j d^{j-1}/j!$ for $0\le d\le2$. The gradient and Hessian of $d^m$ are bounded by $m d^{m-1}$ and $C m^2 d^{m-2}$ for $m\ge1$. The Hessian bound is distributionally valid even for $m=1$, by vanishing small-circle flux. Since $S_0 E_1=\pi/2$ on $D$, integrating these bounds produces uniform $W^{2,\infty}$ bounds on the open disk and hence $C^{1,1}$ control up to its boundary. The resulting series converges in operator norm, by the factorial denominator. In particular $\|TP_z\|_{X\to X}=O(|z|)$.

Now $\mu_{k,t}=(I+TP_{kt})^{-1}T h_{k,t}$ is defined by a norm-convergent Neumann series for small $|kt|$. It solves the first equation of (1), is radial, and depends analytically on $(k,t)$ near any $k>0$, $t=0$. At $t=0$, $\mu_{k,0}=4E_1/(\pi k)$. The scalar $F(k,t)=(K_{kt}\mu_{k,t})(0)-1$ is analytic and $F(k,0)=4/(\pi k)-1$. At $k_0=4/\pi$ its $k$-derivative is $-\pi/4$. The real analytic implicit function theorem gives a unique local branch. Its density relative to $E_1$ tends to one in $L^\infty$ and hence is bounded below by a positive constant for small $t$.

For the coefficient, Fubini and $S_0E_1=\pi/2$ give $(Tf)(D)=(2/\pi)\int f\,dE_1$. The radial moments of $E_1$ are $\mathbb E_{E_1}r=\pi/4$ and $\mathbb E_{E_1}r^2=2/3$. Differentiating the preceding norm convergent expansions at $t=0$ gives $\partial_t\mu_{k,0}=T(k+4/\pi-2r^2/k)$. Consequently $F_t(k_0,0)=16/\pi^2-5/3$. This yields the expansion above.

## Why no other positive rates survive at small radius

A positive solution gives a radial positive solution by rotation averaging, and uniqueness of any finite signed solution for a fixed rate follows from strict Fourier positivity of the exponential kernel. Put $d=(1+\tau^2-2\tau\cos\theta)^{1/2}$ for a source ring $0\le\tau\le1$ observed at the unit rim. The outward cosine $(1-\tau\cos\theta)/d$ is at least $d/2$, since $1-\tau^2\ge0$. With the angular weight $e^{-zd}\,d\theta$ on $[0,\pi]$, the weighted mean of $d$ is bounded below by $c/(1+z)$ uniformly in $\tau$. In fact, write $\delta=(1+z)^{-1}$. When $\tau<1/2$ or $1-\tau\ge\delta$ the claim follows from $d\ge1-\tau$. In the remaining case $d\ge c_0\theta$ everywhere. On $[\delta,2\delta]$ one also has $d\le1-\tau+\theta\le3\delta$. The integral of $d e^{-zd}$ over that subinterval is at least $c_1\delta^2$, whereas the integral of $e^{-zd}$ on $[0,\pi]$ is at most $C\delta$, by the global lower bound on $d$ and the trivial bound by $\pi$ for $z\le1$.

Integrate the resulting lower bound on the weighted cosine over the positive source rings. Differentiating the prescribed Gaussian at the rim gives $t\ge c_2 z/(1+z)$ since its logarithmic radial slope there is $-t$. The individual one-sided derivatives are bounded by $z$, and the exceptional coincident angular point has measure zero, even for a full boundary ring. Conversely the same derivative has magnitude at most $z$, so $k=z/t\ge1$. Therefore for small $t$ every positive solution lies in a common compact range $1\le k\le C$.

For completeness, the screened single-layer equation is injective among these charges. A positive solution $\sigma$ has zero boundary mass and has a smooth density on the open disk. Thus its distributional equality $S_z\sigma=h_{k,t}$ in the interior holds $\sigma$-almost everywhere as well, and its energy $\int S_z\sigma\,d\sigma$ is finite. The smooth interior density also gives local continuity of its single-layer potential. [Interior smoothness](ThreeDimensions.md) · [Absence of boundary mass](EvenDimensions.md) The constructed candidate and its absolute value have finite energy as well, since $|\mu_{k,t}|\le C E_1$ and $S_z E_1\le\pi/2$. Their mixed absolute energy is finite by the same bound. The difference $\eta=\sigma-\mu_{k,t}$ has zero energy because its potential vanishes in the interior and neither measure charges the boundary. The representation
$$
 \frac{e^{-zd}}d=\frac1{\sqrt\pi}\int_0^\infty s^{-1/2}e^{-sd^2-z^2/(4s)}\,ds
$$
expresses its energy as a positive mixture of Gaussian energies. Each Gaussian energy is a Fourier integral of $|\widehat\eta|^2$ against a strictly positive Gaussian, and finite absolute energy justifies the interchange. Thus $\eta=0$.

Uniformly on this compact range $F(k,t)=4/(\pi k)-1+O(t)$ as $t\to0$. Every positive solution must therefore have $k\to4/\pi$ and must lie on the unique local branch furnished by the implicit function theorem. This establishes uniqueness of the admissible positive rate at all sufficiently small radii.

## The other even dimensions at small radius

For **each fixed even $n\ge4$** there is a radius $R_n>0$ below which no nonnegative solution exists at any rate. The rim-slope estimate extends to $n$ dimensions with angular weight $\sin^{n-2}\theta$. In the only nontrivial case above, the numerator $\int d e^{-zd}\sin^{n-2}\theta\,d\theta$ is at least $c_n\delta^n$ on $[\delta,2\delta]$, since $d\gtrsim\theta$ and $\sin\theta\gtrsim\theta$ on $[0,2]$. The denominator is at most $C_n\delta^{n-1}$, using $d\gtrsim\theta$, $\sin\theta\le\theta$, and the exponential integral. This gives $t\ge c_n z/(1+z)$, hence $\lambda\le C'_n R$ for small $R$.

On the other hand the [moment inequality](EvenDimensions.md) forces every admissible positive rate to stay away from zero. For $0<\lambda\le1$, its left side is bounded by $1+2n+n(n+2)$. Its right side is at least $\lambda(n-1)(n-3)m_1^3\ge n^3(n-3)/[(n-1)^2\lambda^2]$, since $m_1=(\lambda^2+n)/[(n-1)\lambda]$. These bounds and $\lambda\le C'_nR$ are incompatible for all sufficiently small $R$.

Thus at small radius the dimensions admitting a wholly nonnegative solution are exactly one, two and three. In dimension one the admissible rates are $\lambda\ge R$. In dimension two they form the single analytic branch above. In dimension three only the larger of the two explicit rates gives a positive measure. Every odd dimension at least five excludes even signed measures. [One dimension](OneDimension.md) · [Three dimensions](ThreeDimensions.md) · [All odd dimensions](AllOdd.md)

## Formal scope

The Lean companion evaluates the Abel kernel integral and both interior half-ray integrals. It checks the leading rate, first slope, the rim estimate after the angular lower bound, and the positive lower bound on rates from the fourth moment. The construction by integral operators, its analytic dependence, and the uniqueness argument are proved above. [Supporting Lean file](GaussianSmallDisk.lean)
