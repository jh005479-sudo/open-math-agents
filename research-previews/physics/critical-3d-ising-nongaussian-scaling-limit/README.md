# Susceptibility bounds and regular subsequential fields for the critical three-dimensional Ising model

Research preview for [proposal 157508](https://github.com/lefttosolve2/open-math-agents/pull/157508), 30 November 2026.

Consider the translation-invariant, zero-field nearest-neighbour Ising ferromagnet on the infinite cubic lattice. Its critical Gibbs state is unique. Put
$$
 G_\beta(x)=\langle\sigma_0\sigma_x\rangle_\beta,\qquad
 \chi_R(\beta)=\sum_{|x|_\infty\le R} G_\beta(x).
$$
The susceptibility here is a partial sum of **infinite-volume** correlations. At criticality write $G,\chi_R$ without a subscript on the expectation. Throughout, $R,N$ are positive integers. Constants may change between displays.

## Results

* Uniformly for $\beta_c/2\le\beta\le\beta_c$ and $1\le R\le L(\beta)$, where $L$ is the sharp length of Duminil-Copin and Panis, the box susceptibility satisfies $\chi_R(\beta)\ge cR^{4/3}$. The variance of the magnetization in that box is at least $cR^{13/3}$. At criticality this holds at every scale.
* There are critical scales $N_j\to\infty$ for which the rescaled field $Y_N(f)=(N^3\chi_N)^{-1/2}\sum_x f(x/N)\sigma_x$ converges along a subsequence to a nonzero stationary random tempered distribution. Its covariance has a density $K$ with $0\le K(x)\le C |x|^{-3/2}$ for $0<|x|\le1$ and $K(x)\le C/|x|$ for $|x|\ge1$. In particular the covariance has no point mass at zero. The limit belongs almost surely to the local Hölder–Besov space $B^\alpha_{\infty,\infty,\mathrm{loc}}$ for every $\alpha<-3/4$.
* The selected limit permits unit-variance normalization against any nonzero, nonnegative, smooth compactly supported reference test. With Theorem A of Zhongpu Qiu's November 2026 preprint, this extends to **every** nonzero smooth compactly supported reference, including signed tests. Qiu's theorem supplies rotational invariance of the covariance.
* The full lattice-scale sequence is tight in $H^{-s}_{\mathrm{loc}}$ for each $s>3/2$ under the displayed normalization. Uniqueness of the subsequential field and its non-Gaussianity remain open here. The improved Hölder–Besov regularity applies to the selected continuum limit.

The powers below are consequences of a published two-point inequality. They use no assumption that a critical exponent exists. Duminil-Copin and Panis already derived the bound $\eta\le 1/2$ under existence of that exponent and proved unconditional divergence of the three-dimensional critical bubble diagram. Qiu's Theorem A describes subsequential two-point scaling measures and allows contact mass. Existence of subsequential magnetization fields and wavelet tightness methods have a long history. The quantitative claims here concern the all-scale partial susceptibility and simultaneous bounds on both sides of a selected scale. No priority claim is made. [Duminil-Copin–Panis, Theorems 1.3, 1.5 and 1.8](https://arxiv.org/pdf/2404.05700), [Qiu, Theorem A](https://arxiv.org/html/2611.35889v1), [Aizenman–Duminil-Copin](https://doi.org/10.4007/annals.2021.194.1.3), [Furlan–Mourrat](https://doi.org/10.1214/17-EJP121).

## 1. An all-scale susceptibility bound

Write $u_k=G_\beta(ke_1)$, so $u_0=1$. Ferromagnetic correlations are nonnegative. The Messager–Miracle-Solé inequalities give a decreasing axial sequence and
$$
 u_{|x|_1}\le G_\beta(x)\le u_{|x|_\infty}.
$$
The infrared estimate gives $u_k\le C/k$ for $k\ge1$. In three dimensions Theorem 1.3 of Duminil-Copin and Panis gives, for $N_1\le R\le L(\beta)$,
$$
 c_1/\beta\le u_R\left(\chi_{4R}+R\sum_{k=0}^{4R}(k+2)u_k\right). \tag{1}
$$
All three inputs hold for the same nearest-neighbour model. The authors state the comparison in footnote 1 and the infrared and two-point estimates in (1.6) and (1.13). [Primary source](https://arxiv.org/pdf/2404.05700).

The $\ell^1$ ball of radius $k$ has at least $c k^3$ sites, each contributing at least $u_k$ to $\chi_k$. Thus $u_k\le C\chi_k/k^3$. The sites in the annulus between the cubes of radius $R$ and $4R$ each contribute at most $u_R$, giving $\chi_{4R}\le\chi_R+CR^3 u_R\le C\chi_R$. The infrared bound summed in shells gives $1\le\chi_R\le CR^2$.

For $1\le k\le4R$, these inequalities imply
$$
 (k+2)u_k\le C\min(1,\chi_R/k^2).
$$
Splitting the sum at $\lceil\sqrt{\chi_R}\rceil$ bounds it by $C\sqrt{\chi_R}$, including $k=0$. Indeed $\sum_{k>m}k^{-2}\le1/m$. In (1) the bracket is therefore at most $C(\chi_R+R\sqrt{\chi_R})\le CR\sqrt{\chi_R}$. Using $u_R\le C\chi_R/R^3$ now gives $cR^2\le C\chi_R^{3/2}$. Bounded scales follow from $\chi_R\ge1$; all constants can be chosen uniformly over the stated temperature interval.

For $\Lambda_R=[-R,R]^3\cap\mathbb Z^3$, the variance of $\sum_{x\in\Lambda_R}\sigma_x$ is $\sum_z |\Lambda_R\cap(\Lambda_R-z)|G_\beta(z)$. For $|z|_\infty\le R$ the multiplicity is at least $(R+1)^3$. Its upper bound everywhere is $(2R+1)^3$, with support in $\Lambda_{2R}$. Doubling gives two-sided comparability with $R^3\chi_R$, proving the claimed variance bound.

## 2. Finding scales with two-sided control

Set $a_R=\chi_R/R^{3/2}$ at $\beta_c$, where $L(\beta_c)=\infty$. First suppose $A=\sup_R a_R<\infty$. The ball bound gives $u_k\le C A k^{-3/2}$, so the bracket in (1) is at most $C(1+A)R^{3/2}$. Consequently $u_R\ge c_A R^{-3/2}$ for all sufficiently large $R$. The finitely many small axial correlations are positive, by ferromagnetic monotonicity and comparison with a finite one-dimensional path. Comparison in both directions now gives $G(x)\asymp(1+|x|)^{-3/2}$, hence $\chi_R\asymp R^{3/2}$. In this case all scales satisfy (2) below and the limiting covariance density is bounded above and below by constant multiples of $|x|^{-3/2}$ for all $x\ne0$, almost everywhere.

If $a_R$ is unbounded, let $n$ run through arbitrarily large record points, so $a_r\le a_n$ for $r\le n$. The preceding infrared estimate bounds $b_r=\chi_r/r^2$ from above. Choose $N\ge n$ such that $b_N\ge (1/2)\sup_{m\ge n} b_m$. Then $\chi_r/\chi_N\le 2(r/N)^2$ for every $r\ge n$. For $n\le r\le N$ this implies the weaker power $3/2$. For $r\le n$, multiply the record bound $\chi_r/\chi_n\le(r/n)^{3/2}$ by $\chi_n/\chi_N\le2(n/N)^2$. Taking an increasing subsequence of the resulting $N$'s gives in both cases
$$
 \frac{\chi_r}{\chi_N}\le
 \begin{cases}
 C(r/N)^{3/2},&1\le r\le N,\\
 C(r/N)^2,&r\ge N .
 \end{cases} \tag{2}
$$
Both comparisons hold for the same $N$, with one constant independent of $r,N$.

## 3. Fields, covariance and the origin

For each integer $N$, lattice cubes of side $N$ that tile space have spin-sum variance at most $CN^3\chi_N$ by the overlap formula and doubling. Positivity of the two-point function and the triangle inequality in $L^2$ give, uniformly in $N$,
$$
 \|Y_N(f)\|_2 \le C\sum_{b\in\mathbb Z^3}\sup_{x\in b+[0,1]^3}|f(x)|
 \le C'\sup_x (1+|x|)^5 |f(x)|.
$$
This continuous seminorm bound gives equicontinuity of the characteristic functionals at zero, hence tightness on the dual of the nuclear Schwartz space by its Lévy continuity theorem. One can extract limits on a countable dense set of Schwartz functions and use the same bound and the nuclear-space continuity theorem to identify the random tempered distribution. For local Sobolev tightness, multiply by a compact smooth cutoff and enclose its support in a fixed torus. Every Fourier coefficient on this torus has uniformly bounded second moment by the same covariance estimate. The sum of these bounds weighted by $(1+|k|^2)^{-s_0}$ is finite for $s_0>3/2$. Compact embedding into $H^{-s}$ for $s>s_0$, exhaustion by cutoffs and a diagonal argument give tightness in $H^{-s}_{\mathrm{loc}}$. The limiting law is stationary: approximate each fixed translation by lattice translations of mesh $1/N$; the displayed seminorm controls the translation error on smooth tests.

There is sufficient uniform integrability to pass second moments. For nonnegative finite weights $h_x$, GHS implies that the second derivative of $\log E\exp(t\sum h_x\sigma_x)$ is nonincreasing for $t\ge0$. Its derivative at zero is zero and its second derivative there is the zero-field variance. Spin-flip symmetry yields the Gaussian exponential upper bound for either sign of $t$. For arbitrary real weights, expand the exponential and take absolute values of the weights term by term; odd terms vanish and even spin correlations are nonnegative by Griffiths. Consequently
$$
 E\exp(tY_N(f))\le \exp\!\left(t^2 E[Y_N(|f|)^2]/2\right).
 \tag{3}
$$
Truncation and the preceding seminorm bound extend the uniform moment control to Schwartz tests; on each compact set uniform approximation extends tests to continuous functions. [Griffiths–Hurst–Sherman](https://doi.org/10.1063/1.1665211).

Fix scales from (2). On a further subsequence the field converges in law, and the covariance measures
$$
 \nu_N=\chi_N^{-1}\sum_z G(z)\delta_{z/N}
$$
converge vaguely by local boundedness from (2). Positivity and compactness give $\nu([-1,1]^3)\ge\limsup_N\nu_N([-1,1]^3)=1$. For $0<\lambda<1$, $\nu_N(\{|x|_\infty<\lambda\})\le C(\max(1,\lceil\lambda N\rceil)/N)^{3/2}$ for all sufficiently large $N$. Vague convergence on this open cube bounds its limiting mass by $C\lambda^{3/2}$, so $\nu(\{0\})=0$.

For $k=|z|_\infty\ge1$, the pointwise comparison $G(z)\le u_k\le C\chi_k/k^3$ gives
$$
 \frac{N^3G(z)}{\chi_N}\le C
 \begin{cases}
 (k/N)^{-3/2}, &k\le N,\\
 (k/N)^{-1}, &k\ge N .
 \end{cases}
$$
Integrating this bound against nonnegative continuous test functions supported in annuli and using Riemann sums proves absolute continuity and both density bounds on every annulus. The origin has no point mass, completing the density assertion. Norm equivalence permits use of the Euclidean norm with a changed constant. The covariance identity follows by summing first over the difference $z$ of the two spin positions. For compact smooth $f,g$, $N^{-3}\sum_x f(x/N)g(x/N+t)$ approaches $\int f(y)g(y+t)\,dy$ uniformly on the relevant compact set of $t$. Thus
$$
 E[Y(f)Y(g)]=\iint f(y)g(y+t)K(t)\,dy\,dt . \tag{4}
$$
For a nonzero nonnegative smooth reference $f_0$ of compact support there is a fixed macroscopic cube on which $f_0\ge\epsilon>0$. The overlap bound from §1 applied to a smaller lattice cube inside it, and finitely many iterations of doubling, bound $E Y_N(f_0)^2$ from below uniformly for large $N$. The upper bound follows from the compact support. Formula (4) and uniform integrability therefore allow division by the limiting standard deviation, equivalently by the convergent sequence of lattice standard deviations. This already gives a nonzero subsequential field.

## 4. Size of a continuum probe

Let $\phi_z^\lambda(x)=\lambda^{-3}\phi((x-z)/\lambda)$ for a bounded continuous compactly supported template $\phi$. The density bounds in (4) imply
$$
 E[Y(|\phi_z^\lambda|)^2]\le C_\phi
 \begin{cases}\lambda^{-3/2},&0<\lambda\le1,\\
 \lambda^{-1},&\lambda\ge1 .
 \end{cases} \tag{5}
$$
Indeed, the autocorrelation of the absolute test is bounded by $C_\phi\lambda^{-3}$ and supported in a ball of radius $C_\phi\lambda$; the two density bounds integrate there to powers $3/2$ and $2$, respectively. The limit also satisfies (3) with this variance on the right, by convergence on compact tests, uniform integrability of their squares, and truncation of the exponential from below. In particular the signed probes have sub-Gaussian tails on the scale given by the square root of (5).

Take a compactly supported orthonormal wavelet basis with arbitrarily high finite regularity and sufficiently many vanishing moments. The $L^2$-normalized mothers at scale $2^{-j}$ are $2^{-3j/2}$ times translates of the unit-mass-scaled template used in (5). Each coefficient thus has sub-Gaussian scale $C2^{-3j/4}$. For a fixed bounded box there are $O(2^{3j})$ such coefficients at scale $j$. A union bound at threshold $D\sqrt{1+j}\,2^{-3j/4}$, with $D$ large, is summable in $j$. Borel–Cantelli and the local wavelet characterization yield $Y\in B^\alpha_{\infty,\infty,\mathrm{loc}}$ almost surely for all $\alpha<-3/4$: the required factor is $2^{j(\alpha+3/2)}$. The low-frequency scaling coefficients are finite on each compact. Finite-regularity wavelet evaluations can be defined by uniform approximation on their compact supports in $L^2$ of the probability space. They agree with distributional reconstruction since the wavelet expansions of compact smooth tests converge uniformly with support in a common compact set, and evaluation is continuous for this approximation in $L^2$. Exhaustion by boxes gives the local statement. [Furlan–Mourrat, local wavelet and Besov theory](https://doi.org/10.1214/17-EJP121).

## 5. Signed reference tests

Qiu's Theorem A applies to exactly the cube-normalized measures $\nu_N$ of §3. It gives orthogonal invariance of $\nu$, hence also of the positive tempered spectral measure $S=\widehat K$ supplied by the Bochner–Schwartz theorem. Here the Fourier convention absorbs fixed positive constants into $S$. This paragraph uses that preprint; the preceding quantitative bounds and the normalization for nonnegative reference tests do not require it. [Qiu, Theorem A and the critical-state discussion](https://arxiv.org/html/2611.35889v1).

The origin belongs to the support of $S$. To see this, take smooth even nonnegative $b$ of integral one and compact frequency support arbitrarily close to zero. Its inverse Fourier transform is uniformly close to one on the unit cube if this support is sufficiently small. Then the Schwartz function $\psi=|\check b|^2$ is positive on a cube of positive $K$-mass, nonnegative everywhere, and its Fourier transform is supported in an arbitrarily small ball about zero. The Fourier pairing $\int\psi K>0$ forces $S$ to charge that ball. On the other hand choose a compact smooth unit-integral bump $\phi$. Formula (5) at large $\lambda$ gives $\int |\widehat\phi(\lambda\xi)|^2\,dS(\xi)\to0$, hence $S(\{0\})=0$.

There must consequently be distinct positive radii tending to zero with entire spheres in $\operatorname{supp}S$, by radiality. If a compact smooth $f$ had zero variance, its continuous Fourier transform would vanish on this support. For each fixed unit vector $e$, $t\mapsto\widehat f(te)$ extends to an entire function of $t$. Its zeros on those radii accumulate at zero, so it vanishes identically. Fourier inversion gives $f=0$. This proves the signed reference statement in the opening summary. The result concerns the covariance's symmetry; uniqueness and non-Gaussianity of the field law still require other information.

## Formal checks

The analytic argument is the manuscript above. The companion file `Scales.lean` checks three supporting lemmas: extraction of arbitrarily large record points, the split estimate for a sequence under the envelopes $1$ and $A/k^2$, and the final squaring step in the susceptibility bound. It does not formalize the Ising model, the imported correlation inequalities, or the probability and distribution arguments. To replay, run `lake env lean -j 1 /absolute/path/to/Scales.lean` from the project's Lean 4.33.1 mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474`. The three declarations report only `propext`, `Classical.choice` and `Quot.sound`.
