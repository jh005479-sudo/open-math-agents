# Radial minimizers of the weighted Coulomb energy up to exponent 31/10

In the original probability-measure class of Hundertmark, Pattakos and Schulz (HPS), every minimizer of their weighted Coulomb constant $\beta_s$ is radial for $3\le s\le31/10$, and a minimizer exists. Consequently in this range the unrestricted infimum is the previously computed radial value
\[
 \beta_s^{-1}=1+\frac{e^{-2ah}}s,\qquad
 a=\frac{s-1}2,\quad b=\frac{s+1}2,\quad h=\frac{\arctan\sqrt{b/a}}{\sqrt{ab}} .
\]
HPS Theorem 4.2 established equality of the unrestricted and radial infima through $s=3$. A preceding construction showed that individual measures can have lower energy than their own rotational averages at every $s>3$, and that the proposed bound (4.5) fails at all $s\ge11/2$. The present result concerns *minimizers*, using a uniform bound on their radial support. It proves the proposed lower estimate on an interval to the right of three. This leaves $31/10<s<11/2$ undecided by these results. [HPS, §4](https://arxiv.org/html/2504.18487v1#S4) · [Radial variational formula](https://github.com/jh005479-sudo/open-math-agents/blob/d65f93b884c4bca5b5b2a1e0525f6b72e1f5c7a4/research-previews/physics/atomic-ionization-conjecture/README.md) · [Large-weight and dipole counterexamples](https://github.com/jh005479-sudo/open-math-agents/tree/bf9bfb648c7386b0c4de279120ae34b2ae1bb8dd/research-previews/physics/atomic-ionization-conjecture/large-weight-asymptotic)

## Existence and a common annulus for minimizers

For a probability $\mu$ on $\mathbb R^3$ with finite moment $M=\int |x|^{s-1}d\mu>0$, write $Q=I/M$ where $I=\iint g(x,y)d\mu(x)d\mu(y)$ and $g=(|x|^s+|y|^s)/(2|x-y|)$. The definition additionally requires $\mu\in H^{-1}(\mathbb R^3)$. Such finite measures have finite ordinary Coulomb energy: their Fourier transforms are bounded near zero, where $|\xi|^{-2}$ is integrable, and at large frequency $|\xi|^{-2}\le2/(1+|\xi|^2)$. In particular the measures have no atoms. Conversely every finite measure of finite Coulomb energy is in $H^{-1}$.

First, $\beta_s<37/40$ uniformly on the displayed range. Here is a finite radial trial independent of the formula for the optimal value. Put $v=151/150$ and take uniform spherical shells at radii $r_j=v^{20j}$, $0\le j\le8$, with masses proportional to $r_j^{-a}$. Thus their measures after reweighting by $r^a$ have equal mass. For log-radius difference $z$, Newton's theorem gives the kernel pair for numerator and symmetrized mass-times-moment as $U_a(z)=(e^{a|z|}+e^{-(a+1)|z|})/2$ and $B_a(z)=\cosh(az)$. Since $B_a-U_a=e^{-a|z|}(1-e^{-|z|})/2$, the trial deficit $1-Q=\sum(B_a-U_a)/\sum B_a$ decreases in $a$. At $a=21/20$ the check is simply a rational sum over 81 ordered pairs; the resulting $Q$ is below $0.92474<37/40$.

For each integer $j$ large enough that the trial is available, minimize over all probabilities supported in the closed annulus $1/j\le|x|\le j$. Compactness of probability measures there, continuity and positivity of $M$, and lower semicontinuity of the nonnegative kernel $g$ (extended by infinity on the diagonal) give a minimizer of finite numerator. Its ordinary Coulomb energy is finite since the weight is bounded below on the annulus, so it is admissible. These compact-annulus infima decrease to the global one. Indeed truncating any admissible law of finite numerator to the increasing annuli gives convergence of its mass, numerator and moment by monotone convergence, followed by normalization.

Every such constrained minimizer has the stationarity identity
\[
 2V(x)=Q(M+|x|^{s-1})\quad\mu\text{-almost everywhere},\qquad V(x)=\int g(x,y)d\mu(y).      \tag{1}
\]
For any bounded mean-zero $h$ use the two admissible probabilities $(1+\epsilon h)\mu$ for small $|\epsilon|$. Differentiating the ratio gives $\int(2V-Q|x|^{s-1})h\,d\mu=0$. This integrable function is constant almost everywhere and its integral gives the constant $QM$. This uses only perturbations inside the existing support. It applies to an unrestricted attaining measure as well.

Dilate each constrained minimizer so that $M=1$. The quotient and the stationarity identity are preserved with the rescaled moment. Let $r=|x|$, $t=|y|$ and let $d\nu(y)=t^{s-1}d\mu(y)$. Jensen gives $\int t\,d\mu\le1$ and $\int(1/t)\,d\nu=\int t^{s-2}d\mu\le1$. From $|x-y|\le r+t$ and the convex decreasing reciprocal it follows that, for $\mu$-almost every $x$,
\[
  Q(1+r^{s-1})=2V(x)\ge
     r^s\int\frac{d\mu(y)}{r+t}+\int\frac{d\nu(y)}{1+r/t}
       \ge\frac{1+r^s}{1+r}.                                           \tag{2}
\]
The resulting ratio $(1+r^s)/[(1+r)(1+r^{s-1})]$ is unchanged by $r\mapsto1/r$. For $r\le3/40$ it is at least $[(1+3/40)(1+(3/40)^2)]^{-1}=64000/69187>37/40$. Thus all rescaled supports lie in $3/40\le r\le40/3$. Weak compactness again yields a global minimizing law there: its moment is one by continuity, and lower semicontinuity gives energy at most the infimum. It is admissible by the same annular energy comparison. Every other global minimizer satisfies (1) and is likewise supported in this annulus after dilation. This rules out both escaping mass and separation over arbitrarily distant radii.

## Positive angular modes on the logarithmic annulus

Put $t=\log r$, and weight the measure by $r^a$ in logarithmic radius and direction. In the Coulomb expansion in Legendre polynomials $P_\ell(\omega\cdot\omega')$, the scalar coefficient after this reweighting is
\[
 K_\ell(z)=\tfrac12\big[e^{(a-\ell)|z|}+e^{-(b+\ell)|z|}\big],
 \qquad z=t-t'.                                                       \tag{3}
\]
This follows from the usual multipole coefficient $(\min(r,r')/\max(r,r'))^\ell/\max(r,r')$. The addition formula for spherical harmonics converts each angular degree into a positive multiple of a sum of quadratic forms $\iint K_\ell(t-t')\,d\overline{\sigma_{\ell m}}(t)\,d\sigma_{\ell m}(t')$. Here the finite complex signed marginal $\sigma_{\ell m}$ is obtained by integrating the weighted measure against a harmonic of degree $\ell$; its phase convention has no effect. The zero-degree term is exactly the energy of the angularly averaged law.

For $\ell\ge2$, both exponents in (3) are strictly negative. Each decaying exponential $e^{-c|z|}$ has strictly positive Fourier transform $2c/(c^2+\xi^2)$, and hence a strictly positive quadratic form on every nonzero compactly supported complex measure. For $\ell=1$ put $\lambda=a-1\in[0,1/20]$, $m=3+\lambda$ and $H=26/5$. The logarithmic support has length $2\log(40/3)<H$ (equivalently $e^{13/5}>40/3$). Reflect $e^{\lambda|z|}+e^{-m|z|}$ periodically with period $2H$ from $[-H,H]$. All differences between support points lie in this interval.

The zero Fourier coefficient is positive. For $k\ge1$, integration of the cosine modes, with $y=(k\pi/H)^2$, gives the coefficient up to a common positive normalization
\[
 \frac{\lambda[(-1)^k e^{\lambda H}-1]}{\lambda^2+y}
  +\frac{m[1-(-1)^k e^{-m H}]}{m^2+y}.                               \tag{4}
\]
The even coefficients are positive. At odd $k$ it suffices that $m(\lambda^2+y)/(m^2+y)>\lambda(1+e^{\lambda H})$, since $1+e^{-mH}>1$. The left side increases in $y$. At $y_1=(\pi/H)^2<1$, $m/(m^2+y_1)$ decreases in $m\in[3,61/20]$. Discarding $\lambda^2$ and then using $y_0=((157/50)/H)^2<y_1$, the left side is at least $(61/20)y_0/[(61/20)^2+y_0]$. The right side is at most $(1/20)(1+e^{13/50})<23/200$. The difference of the preceding rational lower bound and $23/200$ is $1359/32674900>0$. All modes of the reflected kernel are strictly positive with absolutely summable coefficients, as they decay like $O(k^{-2})$. Thus its quadratic form is positive on each nonzero finite measure on this circle, by uniqueness of Fourier coefficients. The support interval embeds injectively in the circle. This proves strict positivity of the degree-one block on the annulus.

For completeness, regularize the angular expansion by multiplying degree $\ell$ by $q^\ell$, $0<q<1$. This gives a uniformly convergent series for fixed $q$ on the annulus. With $t=\min(r,r')/\max(r,r')$ the regularized reciprocal-distance kernel is at most $q^{-1/2}$ times the original: $(1-qt)^2+qt|\omega-\omega'|^2\ge q[(1-t)^2+t|\omega-\omega'|^2]$. Dominated convergence as $q\uparrow1$ applies to the finite original weighted energy. The angular average has finite energy by the radial kernel and the compact annulus. Hence the true energy is its radial-average energy plus the sum of nonnegative angular contributions. At a minimizer all those contributions vanish, because averaging preserves mass and moment. Strict positivity gives $\sigma_{\ell m}=0$ for all $\ell\ge1$. Continuous test functions on the compact radial-angular space are uniformly approximable by sums of products of continuous radial functions and spherical harmonics. Thus the weighted measure, and hence the original law, is rotationally invariant. The previously proved radial formula now applies. Independently of that formula, Newton's radial bound gives HPS (4.5) on this extended interval.

## Consequence and verification

At $s=31/10$ the exact value satisfies $0.9234840555<\beta_s<0.9234840556$. The [finite-charge corollary](strict-binding.md) gives the resulting explicit estimates for one and two spin states under strict binding. The ground-energy eigenvalue formulation of the full ionization conjecture remains open here.

Run `python3 check.py` using the standard library. It evaluates all 81 ordered trial-shell pairs twice with rational arithmetic, proves the exponential and Fourier margins, checks the nine principal pivots of an independent dipole grid, and bounds the radial constant and both finite-charge remainders. The analytic proof above covers arbitrary measures and all angular modes. With Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, `lake env lean Annulus.lean` checks three supporting inequalities for the frequency ratio, the mass ratio, and the Abel kernel square.
