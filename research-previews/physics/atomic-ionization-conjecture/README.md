# Exact weighted Coulomb constants and a finite-charge ionization bound

Let $1<s\le3$. For the three-dimensional weighted Coulomb quotient $\beta_s$ of Hundertmark, Pattakos and Schulz (HPS), set
$$
a=(s-1)/2,\quad b=(s+1)/2,\quad k=\sqrt{ab},\quad
h=k^{-1}\arctan(b/k).
$$
Then
$$
\boxed{\displaystyle \beta_s^{-1}=1+\frac{e^{-2ah}}{s}} .
$$
The formula also gives the infimum restricted to radial probability measures for every $s>1$. At $s=1$ the infimum is $1/2$. The radial optimizer for $s>1$ has radius distribution proportional to $e^{-at}\cos(kt)\,dt$ in the logarithmic coordinate $t=\log r$ on $[-h,h]$, up to a common radial dilation. In particular $\beta_2=0.8701569016\ldots$, $\beta_3=0.9205346822\ldots$, and $\beta_3^{-1}=1.0863251751\ldots$.

For the proposal's spinless atom, if the ground energy is an eigenvalue, including at a binding threshold, Nam's quadratic theorem gives
$$
N_c(Z)<\left(1+\tfrac12 e^{-2\pi/(3\sqrt3)}\right)Z+3Z^{1/3}
<1.149219 Z+3Z^{1/3}\qquad(Z\in\mathbb N,\ Z\ge1).
$$
Under the stronger strict-binding assumption $E_N<E_{N-1}$, the cubic estimate gives $N<1.086326Z+3.470 Z^{1/3}$ for $Z\ge4$. For two spin states, the threshold-inclusive bound is the same and the cubic strict-binding bound has remainder $3.897Z^{1/3}$. These estimates give partial progress on the proposal. A bound uniform in $Z$ on the excess in the threshold-inclusive definition does not follow. The classical asymptotic-neutrality estimate $Z+O(Z^{5/7})$ has leading coefficient one. [Proposal](https://github.com/lefttosolve2/open-math-agents/pull/147088) · [Nam's survey](https://arxiv.org/abs/2206.15393)

Nam introduced the quadratic constant and proved $0.8218\le\beta_2<0.8705$. HPS established radialization across $1\le s\le3$, as well as $N<1.1185Z+4Z^{1/3}$ for strict binding and $Z\ge4$. Their Proposition 4.5 lower-bounds $\beta_s$ by a two-radius pointwise minimum. The explicit numbers in their Remark 4.6 evaluate that pointwise expression; their equations (4.5) and (7.1) specify the inequality used in the paper. A September 2026 public notebook in wustep/maths gives $\beta_3\ge0.9087$ and a reported bound $1.1005Z+3.933 Z^{1/3}$ using a finite matrix certificate. We use its endpoint observation in the compactness proof, with attribution below. [Nam, maximum ionization and the quadratic constant](https://arxiv.org/abs/1009.2367) · [HPS, Theorem 4.2 and Proposition 4.5](https://arxiv.org/html/2504.18487v1#S4) · [September bound and certificate](https://maths.wustep.me/files/problems/simon-ionization-excess/compute/q14/CLAIM.md)

A separate OpenAI manuscript dated September 24, 2026 states a universal $Z+CM$ bound for $M$-nucleus molecules in the two-spin full Coulomb model **under strict binding**, $E_N<E_{N-1}$. Immediately after Theorem 1.1, the authors explicitly exclude ground states at threshold from the theorem's count. The present proposal uses one spin state and counts a minimizer even at threshold. Our quadratic corollary includes those threshold minimizers. We use the cubic HPS argument in its strict-binding setting. The strict-binding result is credited here as a previously proposed proof in its own setting. [OpenAI, Theorem 1.1 and the paragraph following it](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Uniform-excess-charge-for-Coulomb-molecules-and-the-outer-radius-of-neutral-atoms-September-24-2026/build/sections/01-introduction.tex#L32-L50)

## The radial variational problem

In HPS equation (4.1), the numerator is the double integral of $(|x|^s+|y|^s)/(2|x-y|)$ against a probability measure on $\mathbb R^3$, and the denominator is its $(s-1)$-moment. We use their Theorem 4.2, which permits taking the infimum over rotation-invariant measures for $1\le s\le3$. The radial calculation below also makes sense for all $s>1$. Newton's shell theorem gives the angular mean $1/\max(r,u)$. Thus for a probability law $m$ of positive radii,
$$
Q(m)=\frac{\iint g(r,u)\,dm(r)dm(u)}{D(m)},\qquad
g(r,u)=\frac{r^s+u^s}{2\max(r,u)},\qquad
D(m)=\int r^{s-1}\,dm(r).
$$
Finite mixtures of uniform spherical shells of positive radius are admissible. They have finite Coulomb energy since their support is bounded away from zero. The same is true of any radius law on a compact subinterval of $(0,\infty)$. A point mass at the spatial origin is excluded by the $H^{-1}$ condition. Any admissible radius law may be truncated to $[\epsilon,M]$ and normalized. Its numerator and denominator converge by $0\le g(r,u)\le(r^{s-1}+u^{s-1})/2$ and finite moment. On such a compact interval the kernel is continuous, so finite radius laws weakly approximate the truncated law with convergence of both integrals. The full infimum therefore equals the infimum over finite radius laws.

To express the problem as a convolution, put $t=\log r$ and let $d\sigma(t)=r^a\,dm(r)$ under that change of coordinates. Multiplying or translating $\sigma$ preserves the quotient. For arbitrary nonzero finite compactly supported positive $\sigma$, the unnormalized radius law is $e^{-at}d\sigma(t)$. Including its mass as a factor in the denominator shows that the two quadratic forms on $\sigma$ have kernels
$$
U(t)=\tfrac12(e^{a|t|}+e^{-b|t|}),\qquad B(t)=\cosh(at).
$$
Indeed, $g(r,u)/(ru)^a=U(\log r-\log u)$, and symmetrizing the product of mass and moment gives $B$. For the law giving equal $\sigma$-weights to radii 1 and 2, the deficit from one is
$$
1-Q=\frac{2^{-a}-2^{-b}}{2[1+\cosh(a\log 2)]}>0
$$
because $a>0$ and $b=a+1$. Call this trial quotient $q_*<1$. Hereafter $\beta$ denotes the radial infimum, equal to $\beta_s$ in the radialization range.

## Attainment and first variation

Start from a finite minimizing sequence, adjoining radii 1 and 2 as allowed support points to every member. Re-minimize the masses on each of these finite simplices. A minimum exists by compactness and positivity of $D$ there. These operations keep the quotients between the radial infimum and the original minimizing sequence and ensure each $q=Q(m)\le q_*<1$. Discard unused points and rescale the smallest used radius to 1. This leaves $Q$ invariant. Let $R$ be the largest used radius.

For $V(r)=\int g(r,u)\,dm(u)$, variations among positive masses show that $2V(r)-q r^{s-1}$ is constant on the used radii. Integration gives that constant as $qD$. At the two endpoints we obtain
$$
\int u^{-1}dm=q-(1-q)D>0,\qquad
R^{-1}\int u^s dm=qD-(1-q)R^{s-1}>0.
$$
Thus $R^{s-1}<[q/(1-q)]^2\le[q_* /(1-q_*)]^2$. All the re-minimized probabilities are supported on the single compact interval $[1,(q_* /(1-q_*))^{2/(s-1)}]$. They have a weakly convergent subsequence. All mass stays in this interval, $D\ge1$, and continuity on its square passes the quotient to the limit. The limit is an admissible radial law attaining the unrestricted infimum, including against competitors with unbounded radial support. Splitting into several components within the compact interval is permitted at this stage. The endpoint argument generalizes the cubic calculation in §4 of the earlier notebook proof. [wustep/maths, q14 proof](https://raw.githubusercontent.com/wustep/maths/main/problems/simon-ionization-excess/compute/q14/PROOF.md)

Every attaining radial law has compact support in a positive annulus. Indeed, varying an arbitrary attaining probability $m$ toward a shell at $r$ gives $2V(r)-\beta(r^{s-1}+D)\ge0$, with equality on its support by continuity and integration. As $r\downarrow0$, $2V(r)\to D$. As $r\to\infty$, $2V(r)/r^{s-1}\to1$. Both limits follow by dominated convergence using $2g(r,u)\le r^{s-1}+u^{s-1}$. The first-variation expression thus tends to $(1-\beta)D>0$ at zero, and its ratio to $r^{s-1}$ tends to $1-\beta>0$ at infinity. Neither end can contain support. The argument that follows applies to every attaining radial law.

Write $K=U-\beta B$ and let $\sigma$ correspond to such an optimizer. Every compactly supported positive trial measure has nonnegative quadratic form with kernel $K$, since its normalization gives an admissible radius law with $Q\ge\beta$. The optimizer's form vanishes. Applying this inequality to $\sigma+\epsilon\delta_x$, dividing by $\epsilon>0$ and letting $\epsilon\downarrow0$ gives
$$
P(x):=(K*\sigma)(x)\ge0\quad(x\in\mathbb R).
$$
Continuity and $\int P\,d\sigma=0$ give $P=0$ everywhere on the support.

## Why the support is a single interval

For $t>0$,
$$
2K(t)=(1-\beta)e^{at}-\beta e^{-at}+e^{-bt}.
$$
On a gap between support points we may differentiate under the integral on compact subintervals of the gap. The exponentials with exponents $a,-a$ vanish under $\partial^2-a^2$ there. Consequently
$$
P''(x)=a^2P(x)+\tfrac12(b^2-a^2)\int e^{-b|x-y|}d\sigma(y)>0.
$$
Here $P\ge0$ is the first-variation inequality. Strict convexity and zero values at both gap endpoints would give $P<0$ inside. Thus there are no gaps. The support is a compact interval $[A,H]$; it cannot be a singleton, whose quotient would be one. The one-sided derivatives of $K$ at zero have jump $-1$. Dominated convergence for the one-sided difference quotients of the convolution, using compact support and local Lipschitz continuity, gives $P'_+(x)-P'_-(x)=-\sigma(\{x\})$. At any support point $P$ has a minimum, so this jump is nonnegative. Thus there are no atoms, including at either endpoint. In particular $P'$ is continuous, and $P=P'=0$ on the whole support.

## The density and its boundary conditions

Let $\partial$ denote the distributional derivative and $L=(\partial^2-a^2)(\partial^2-b^2)$. For $q\ne0$, $(\partial^2-q^2)e^{q|t|}=2q\delta_0$. Substituting the three exponentials above and $b-a=1$ gives
$$
LK=-(\partial^2+ab)\delta_0.
$$
Convolving with $\sigma$ yields $LP=-(\sigma''+ab\sigma)$. In the open support interval the left side vanishes. Every distributional solution of this scalar, constant-coefficient ODE is a smooth linear combination of $\cos(kt)$ and $\sin(kt)$, as follows also by factoring over the complex numbers and integrating twice. Let $f$ be that density. Since endpoint atoms have been excluded, $d\sigma=f\mathbf1_{(A,H)}dt$. The density extends smoothly from inside to both endpoints.

For $x>H$, the convolution is a combination of $e^{ax}, e^{-ax}, e^{-bx}$. Hence $(\partial+b)(\partial^2-a^2)P=0$ there. The double zero at $H$ gives $P'''(H+)=-bP''(H+)$. For $x<A$ the corresponding identity is $P'''(A-)=bP''(A-)$. These are classical one-sided derivatives of the exterior exponential sums. Since $P,P'$ match continuously and vanish inside, the singular terms of $LP$ at $H$ are $P''(H+)\delta'_H+P'''(H+)\delta_H$. Those of $-(\sigma''+ab\sigma)$ are $f(H)\delta'_H+f'(H)\delta_H$. At $A$ the terms have the opposite jumps, giving $P''(A-)=f(A)$ and $P'''(A-)=f'(A)$. Consequently
$$
f'(A)=b f(A),\qquad f'(H)=-b f(H).
$$
Neither endpoint value can vanish, by uniqueness for the ODE with two zero initial data. The nonnegative nonzero solution is strictly positive inside. A positive cosine arc with these logarithmic slopes has its maximum at the midpoint, with half-width $h$ characterized by $k\tan(kh)=b$ and $0<kh<\pi/2$. Translate its midpoint to zero. Then $f(t)=c\cos(kt)$ on $[-h,h]$ with $c>0$.

At $h+$ denote the values of the three exterior exponential terms in $P$ by $X,Y,T$, in order of exponents $a,-a,-b$. The double zero implies $X+Y+T=0$ and $aX-aY-bT=0$, hence $Y=-(a+b)X/(b-a)=-sX$. From the convolution,
$$
X=\tfrac12(1-\beta)e^{ah}\int e^{-ay}d\sigma(y),\qquad
Y=-\tfrac12\beta e^{-ah}\int e^{ay}d\sigma(y).
$$
The two integrals agree by the evenness just proved. Thus $\beta/(1-\beta)=s e^{2ah}$, giving the stated exact value. Existence guarantees that the necessarily determined density attains it. This determines the radial optimizing shape. Radialization transfers the value to the unrestricted three-dimensional quotient.

## Independent evaluation of the trial energy

There is also a direct integration check in the original radial quotient. With $f(t)=\cos(kt)$ and $|t|\le h$ put $E_c(t)=\int_{-h}^h e^{c|t-y|}f(y)dy$. Splitting the integral at $y=t$ and taking the elementary exponential–cosine antiderivatives gives
$$
E_c(t)=-\frac{2c}{c^2+k^2}\cos(kt)+
\frac{2e^{ch}(c\cos(kh)+k\sin(kh))}{c^2+k^2}\cosh(ct).
$$
The Newton numerator minus $\beta$ times mass times moment has potential proportional to $(1-\beta)E_a-\beta E_{-a}+E_{-b}$. Its cosine coefficient vanishes since $a/(a^2+k^2)=b/(b^2+k^2)$. The hyperbolic coefficient in $E_{-b}$ vanishes by $k\sin(kh)=b\cos(kh)$. The two remaining hyperbolic terms cancel by $\beta e^{-ah}=s(1-\beta)e^{ah}$ and $b-a=1$, $a+b=s$. Integrating against $f$ gives the claimed quotient directly. The accompanying code independently discretizes the radius law in the original radius variable and evaluates Newton's double sum at $s=2$ and $s=3$.

For $s=1$, the shell kernel is $(1+\min(r,u)/\max(r,u))/2$ and the denominator is one. For log-radius uniform on $[0,L]$, the double mean of $e^{-|t-y|}$ is at most $2/L$. Letting $L$ grow proves the stated endpoint infimum.

## Consequence for the number of bound electrons

**Ground-energy eigenstates, including threshold.** Nam's Theorem 1 says that for $Z>0$, whenever the ground energy is an eigenvalue, either $N=1$ or $N<\beta_2^{-1}Z+3Z^{1/3}$. The statement explicitly permits replacing only its printed leading factor 1.22 by the reciprocal of the variational constant in Nam (2). The exception $N=1$ also satisfies the displayed inequality for $Z\ge1$. With $a=1/2$, $b=3/2$ and $\arctan\sqrt3=\pi/3$, our formula gives $\beta_2^{-1}=1+\frac12 e^{-2\pi/(3\sqrt3)}$.

Nam's definition (2) lists probability measures, while HPS include an $H^{-1}$ condition. These give the same infimum. For any finite numerator and finite nonzero first moment, a restriction to an annulus bounded away from zero has finite ordinary Coulomb energy, since its weighted kernel dominates a positive multiple of the Coulomb kernel there. Removing the tails and normalizing passes both integrals to their limits for a law with no atom at zero. If a law has mass $p$ at zero, the cross terms give the quotient $(1-p)Q(m_1)+p$ for the remaining normalized law $m_1$ when the origin diagonal is assigned zero; any nonnegative diagonal cost only increases it. Such a mixture cannot lower the infimum below its already-established value less than one.

Nam uses two spin states. The same coefficient and remainder apply with one: in his Lemma 2 the two-spin Bohr lower bound (10) and kinetic inequality (11) both hold for a spinless antisymmetric trial function by tensoring it with the all-up spin vector. The virial identity is applied to the actual minimizing state in its own sector. The remaining steps use particle symmetry, the sector's own $H_{N-1}\ge E_{N-1}\ge E_N$, and spin-independent classical inequalities, giving Nam's (14) and the same conclusion. This argument does not require identifying ground energies of the two different spin sectors. [Nam, Theorem 1 and §§2.1–2.3](https://arxiv.org/pdf/1009.2367)

**Strict binding.** HPS assume $E_N<E_{N-1}$ in §2 and in their derivation of (3.6). Under this assumption, take $s=3$, write $d=\beta_3^{-1}$, $A_0=3(3/10)^{1/3}$ and use $c<1.5855$ from HPS equation (7.34). For $Z\ge4$ we may assume $N\ge dZ$, since smaller $N$ already meet the claimed bound. Their smoothing parameter in (7.21), (7.24) has cube $(5/12)/(N\beta_3)\le5/48<1/8$. Equations (7.26)–(7.33) give
$$
N\le dZ+a_1 Z^{1/3}+a_2+a_3 Z^{-1/3}+a_4 Z^{-2/3},
$$
where we can take $a_2=d/84$, $a_3=(c/5)(25d/144)^{1/3}$ and $a_4=(c/84)d^{1/3}$. For $a_1$, Lieb's bound gives $N/Z<2+1/Z\le9/4$. The derivative of $A_0d^{2/3}x^{1/3}+cd x^{-2/3}$ changes sign only from negative to positive, so its maximum on $[d,9/4]$ is attained at an endpoint. We may take
$$
a_1=\max\{A_0d+c d^{1/3},\; A_0(9d^2/4)^{1/3}+c(16d^3/81)^{1/3}\}.
$$
The spin multiplicity $u$ enters the HPS kinetic estimate (6.12) through $u^{-2/3}$ and their Bohr bound in Lemma A.7 through $u^{2/3}$. Combining them as in (6.13) and taking the square root gives $c_u=(u/2)^{2/3}c$ in place of the two-spin constant $c$. All remaining estimates here hold on the corresponding antisymmetric space. A common spatial dilation changes the kinetic-energy convention without changing the charges or the count of bound electrons. Using $d<1.086326$, the verifier bounds $a_1+a_2/4^{1/3}+a_3/4^{2/3}+a_4/4$ by $3.470$ for $u=1$ and $3.897$ for $u=2$. This yields the strict-binding bounds for every real $Z\ge4$. [HPS, §7.3](https://arxiv.org/html/2504.18487v1#S7.SS3) · [Lieb's maximum-ionization bound](https://doi.org/10.1103/PhysRevA.29.3018)

## Replay

Run `python3 check.py` with the standard library. The displayed numerical enclosures of $\beta_2$, $\beta_3$, and the electron-count coefficients use rational endpoint arithmetic. A separate floating-point quadrature printed by the same program checks the candidate radius distributions directly in the original Newton kernel.
