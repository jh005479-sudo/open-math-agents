# Energy at the forced scales and in the high-frequency tail of every finite limiting structure function

Consider the proposal's three-dimensional torus, normalized spatial and angular measures, unit noise in every real solenoidal coordinate with wave number between 1 and 2, and its ordered Galerkin and viscosity limits. Write $B=\mathbb E\|u\|_2^2$ for mean squared speed, twice the usual kinetic energy. The main estimate is uniform over the choice of Galerkin invariant law. For every integer $K\ge2$, with $T(L)=\mathbb E\|P_{>L}u\|_2^2$,
$$
47\ \le\ 2\nu K^2 B+48\sqrt{2B}\,K^{5/2}T(K/2). \tag{1}
$$
It follows that every finite limiting structure function has a spectral representation of total mass $B$ for which
$$
 T(K/2)\ge\frac{47}{48\sqrt{2B}\,K^{5/2}},\qquad
 F\ge\left(\frac{189}{20B}\right)^2, \tag{2}
$$
where $F$ is the mass in the forced shell. A possible spectral mass at infinity is included in $T$. When that mass vanishes, (2) forces the physical spectrum to have infinite moment of order $5/2$. When it is positive, the limiting structure function has exponent zero. The estimates also bound the observable $4S_2(r)-S_2(2r)$ from below by an explicit multiple of $r^{5/2}$ at reciprocal integer scales. In all cases with a finite limiting structure function its lower logarithmic exponent can be calculated exactly from spectral moments. Existence for the specified forcing reduces to one uniform bound on the stationary mean squared speed. The common-exponent question and any departure from $2/3$ remain open.

## The stationary energy identity

Use normalized-volume Parseval and keep both complex conjugate Fourier coefficients in each sum. In the forced shell there are 6, 12, 8 and 6 signed integer vectors of squared lengths 1, 2, 3 and 4. Each opposite pair contributes four real orthonormal coordinates, two transverse polarizations times sine and cosine. Thus the identity covariance on the forced subspace has trace 64. Denote that orthogonal projection by $P_f$.

For the Galerkin energy $V=\|u\|_2^2$, the drift is $64-2\nu\|\nabla u\|_2^2$ and the rate of quadratic variation is $4\|P_f u\|_2^2$. These formulas follow from Itô's rule and the integrated convective cancellation. They give
$$
 \nu\mathbb E\|\nabla u\|_2^2=32,\qquad B\le 32/\nu. \tag{3}
$$
To justify (3) for an arbitrary invariant law, first apply stationarity to a smooth concave cutoff of $V$, constant above $2R$, with derivative in $[0,1]$, equal to one below $R$, and second derivative bounded in absolute value by $2/R$. Fatou's lemma gives $2\nu\mathbb E\|\nabla u\|_2^2\le64$. In the same cutoff identity the absolute correction from the second derivative is bounded by $8\mathbf1_{V\ge R}$. Dominated convergence gives equality. Mean-zero Poincaré gives the second assertion.

## Lower bound on energy above each cutoff

Let $v=P_{\le K}u$, $l=P_{\le K/2}u$, $h=v-l$, $w=u-v$, and $Y=\|v\|_2^2$. Orthogonal Fourier projection and incompressibility give the nonlinear drift of $Y$ as $2\Pi$, with
$$
 \Pi=\langle(u\cdot\nabla)v,u\rangle
 =\langle(h\cdot\nabla)v,w\rangle+\langle(l\cdot\nabla)h,w\rangle
 +\langle(w\cdot\nabla)v,w\rangle .
$$
Indeed, testing against $v$ gives zero before the split. The frequencies of $(l\cdot\nabla)l$ have length at most $K$, so its pairing with $w$ is zero. The identity holds with any Galerkin cutoff $N\ge2$, interpreting missing modes as zero.

By Cauchy–Schwarz over at most $(2K+1)^3$ integer vectors, $\|v\|_\infty\le 6K^{3/2}\|v\|_2$ and $\|\nabla v\|_\infty\le6K^{5/2}\|v\|_2$, using the matrix operator norm. The same bounds apply to $l$ with $\|v\|_2$ on the right. Also $\|\nabla h\|_2\le K\|h\|_2$. Thus
$$
 |\Pi|\le6K^{5/2}\sqrt Y\left(2\|h\|_2\|w\|_2+\|w\|_2^2\right)
 \le12K^{5/2}\sqrt Y\,\|P_{>K/2}u\|_2^2. \tag{4}
$$
Apply stationarity to the preceding cutoff function $\chi_R$ of $Y$, with $R=4B>0$. For $K\ge2$ its Itô identity is
$$
 0=\mathbb E\big[\chi_R'(Y)(64-2\nu\|\nabla v\|_2^2+2\Pi)
           +2\chi_R''(Y)\|P_f u\|_2^2\big].
$$
The two forcing terms have sum at least $64(1-B/R)-4B/R=47$, by Markov's inequality. The absolute viscous term is at most $2\nu K^2B$. On the support of $\chi_R'$, one has $Y\le2R$. Estimate (4) gives (1). First moments suffice for every remaining term by (3) and (4).

## Lower bound on the forced shell

Let $X$ be the 64-dimensional real coordinate vector of $P_f u$, $F=\mathbb E|X|^2$, and $b$ its instantaneous projected drift. The covariance in these coordinates is the identity, independent of the orthonormal basis originally used for the noise. For $f_\delta(X)=(|X|^2+\delta)^{1/2}$, its gradient has norm at most one and
$\Delta f_\delta\ge63(|X|^2+\delta)^{-1/2}$. By stationarity,
$63/(2\sqrt{F+\delta})\le \mathbb E|b|$, using Jensen's inequality. The test has at most linear growth and bounded derivatives for fixed $\delta>0$, so Itô's formula in the stationary process applies once $\mathbb E|b|<\infty$, as verified below.

For each pair of opposite forced vectors choose one $k$, put $p=k/|k|$, and use the normalized cosine and sine waves with two orthonormal polarizations perpendicular to $p$. Integration by parts represents all the projected convective drift coordinates as one vector-valued integral. At a point with velocity $a$, the four coordinates in this $k$-group have combined squared integrand norm
$2|k|^2(a\cdot p)^2(|a|^2-(a\cdot p)^2)$. The sine and cosine squares add to one. For a unit vector $s$, summing over the 16 chosen directions gives
$$
 \sum_k |k|^2(s\cdot p)^2=13,\qquad
 \sum_k |k|^2(s\cdot p)^4=7+\tfrac43\sum_{i=1}^3 s_i^4.
$$
For verification, the diagonal fourth coefficient is $5+2+4/3=25/3$ from the coordinate axes, face diagonals and body diagonals. The mixed $p_i^2p_j^2$ coefficient before the multinomial factor is $(13-25/3)/2=7/3$. Reflection symmetry cancels the odd terms. Since $\sum s_i^4\ge1/3$, the squared norm of the entire integrand is at most $100|a|^4/9$. The triangle inequality bounds the convective drift norm by $10\|u\|_2^2/3$. The viscous projection has norm at most $4\nu |X|$. Taking $\delta\downarrow0$ now gives
$$
 63/2 \le 4\nu F+(10/3)B\sqrt F. \tag{5}
$$

## Exact limiting spectra and existence criterion

Write $a_\kappa=\sum_{|k|=\kappa}\mathbb E|\widehat u(k)|^2$. Spatial averaging removes all distinct Fourier cross terms. For each $k$, azimuthal averaging at fixed $s=(k/|k|)\cdot\omega$ gives $(1-s^2)|\widehat u(k)|^2/2$ for the squared longitudinal projection, also for complex transverse polarizations. The squared increment supplies $2(1-\cos(r\kappa s))$. Consequently the proposal's exact normalization gives
$$
 S_{2,\nu,N}(r)=\sum_\kappa a_\kappa H(r\kappa),\qquad
 H(t)=\int_0^1 (1-s^2)(1-\cos(ts))\,ds
 =\frac23-2\frac{\sin t-t\cos t}{t^3}.
$$
The kernel obeys
$$
 \tfrac1{40}\min(t^2,1)\le H(t)\le\min(t^2/15,4/3),\quad
 H(t)/t^2\longrightarrow1/15\ (t\downarrow0),\quad H(\infty)=2/3. \tag{6}
$$
For $t\le\pi$ use $1-\cos(ts)\ge2t^2s^2/\pi^2$. For $t\ge\pi>3$ bound the oscillatory correction by $2/t^2+2/t^3$. The upper bounds use $1-\cos y\le\min(y^2/2,2)$.

Let the compact frequency space consist of the discrete torus shell radii and a point $\infty$. At any fixed $\nu$, (3) gives the tail bound $T(L)\le32/(\nu L^2)$. Thus subsequential Galerkin energy measures always converge weakly along a common subsequence to a finite measure with zero mass at infinity. Integrating the continuous kernel for each $r>0$ yields simultaneous convergence for every separation. At fixed $r\in(0,1)$, (6) gives $S_{2,\nu,N}(r)\ge r^2 B/40$. Hence any finite iterated limiting function gives uniformly bounded inner-limit masses along its viscosity sequence, by testing at just one separation in its interval. Extract further weakly convergent energy measures without changing any of those original function values. Inner subsequences may be chosen at each viscosity, or refined to a common Galerkin subsequence for a countable viscosity sequence by diagonal extraction when the original inner subsequence is common.

Write the outer limiting measure as $\sum a_\kappa\delta_\kappa+m_\infty\delta_\infty$, of mass $B$. Then
$$
 S_2(r)=\sum a_\kappa H(r\kappa)+(2/3)m_\infty. \tag{7}
$$
For fixed $K$, the forced shell and the tail $\{\kappa>K/2\}\cup\{\infty\}$ are both open and closed in the compact frequency space. Their masses, and the total mass, converge in each stage. Formulas (1) and (5) give (2) and $B^3\ge(189/20)^2$. If $m_\infty=0$, a finite $5/2$-moment would give $K^{5/2}T(K/2)\to0$ by summability, contrary to (2).

In particular, existence of a finite positive limit in the proposal is equivalent to the existence of a sequence $\nu_j\downarrow0$, choices of invariant laws and inner Galerkin subsequences whose limiting mean squared speeds stay bounded in $j$. When a common inner subsequence across viscosities is required, impose the same choice in this scalar criterion. In the sufficient direction use the two weak extractions just described. The limiting forced-shell inequality gives $F>0$, so (7) and (6) give strict positivity at all $r>0$. Necessity follows from the single-separation estimate. This criterion leaves a genuine dynamical bounded-energy question.

## The lower logarithmic exponent

Let $s_* =\sup\{s\ge0:\sum_\kappa \kappa^s a_\kappa<\infty\}$. Dominated convergence in (7) gives $S_2(0+)=(2/3)m_\infty$. If $m_\infty>0$, the full logarithmic exponent exists and equals zero. In the remaining case,
$$
 \liminf_{r\downarrow0}\frac{\log S_2(r)}{\log r}=\min(2,s_*),\qquad
 0\le\liminf\frac{\log S_2(r)}{\log r}\le\limsup\frac{\log S_2(r)}{\log r}\le2. \tag{8}
$$
Fixed positive normalizing values and separations in the proposal give the same limits since the displayed quotients are bounded. The lower bound $S_2(r)\ge r^2F/40$ and boundedness give the outside inequalities. If $0<s<\min(2,s_*)$, (6) gives $S_2(r)\le(4/3)r^s\sum\kappa^s a_\kappa$. Conversely, when $0<s<t<\liminf\log S_2(r)/\log r$, $S_2(r)\le r^t$ for small $r$. Hence its integral against $r^{-s-1}\,dr$ from 0 to 1 is finite, using (7) as its extension to this interval. For each $\kappa\ge2$, integration on $[1/\kappa,2/\kappa]$ using (6) supplies at least $(1-2^{-s})\kappa^s/(40s)$ per unit mass. Tonelli gives the finite $s$-moment and proves (8). In the case $m_\infty=0$ considered here, $s_*\le5/2$ from (2). If the proposed ordinary exponent exists and lies strictly between zero and two, it is exactly $s_*$.

## An observable constraint on deviations from quadratic scaling

Define $D(r)=4S_2(r)-S_2(2r)$ for $2r$ in the observation interval. Its finite-frequency kernel is exactly
$$
 L(t)=4H(t)-H(2t)=2\int_0^1(1-s^2)(1-\cos(ts))^2\,ds\ge3H(t)^2,
$$
where the inequality is Cauchy–Schwarz. Its value at infinity is $2$. Since $H(t)\ge1/40$ for $t\ge1$, (2) with cutoff $2K$ implies, for all sufficiently large integers $K$,
$$
 4S_2(1/K)-S_2(2/K)\ \ge\ \frac3{1600}T(K)
 \ \ge\ \frac{47}{204800\sqrt{B}}K^{-5/2}. \tag{9}
$$
In particular, no finite limiting function has the expansion $S_2(r)=a r^2+o(r^{5/2})$ for any finite $a$. This rules out exactly quadratic scaling over all sufficiently small separations as well.

For $m_\infty=0$, the lower logarithmic exponent of $D$ equals $s_*$, including when $s_*\ge2$. Indeed $L(t)$ is comparable above and below to $\min(t^4,1)$ by (6), the displayed square bound, and $1-\cos y\le\min(y^2/2,2)$. The Mellin argument for (8) therefore gives $\liminf_{r\downarrow0}\log D(r)/\log r=\min(4,s_*)$. Estimate (2) gives $s_*\le5/2$. Consequently this two-separation observable retains information about the spectrum when the ordinary second-order exponent reaches two. A positive $m_\infty$ instead gives $D(0+)=2m_\infty$.

The Fourier connection to second-order statistics and the use of scale-localized nonlinear energy flux have a long history. Constantin, Nie and Tanveer give upper bounds involving an averaged cubic velocity gradient. Vigneron analyzes the Wiener–Khinchin transform of second-order statistics and finite-range power laws. Cheskidov, Constantin, Friedlander and Shvydkoy analyze locality of the Littlewood–Paley energy flux for Euler flow. Bedrossian, Coti Zelati, Punshon-Smith and Weber prove a third-order averaged law under a weak anomalous dissipation condition. The estimates above apply directly to the proposal's stationary Galerkin measures, its 64 forced real coordinates, and its specified order of limits. They provide quantitative necessary conditions on any finite second-order limit. [Constantin, Nie and Tanveer](https://www.math.uci.edu/~qnie/Publications/pdf/pub7.pdf) · [Vigneron](https://doi.org/10.3390/axioms15030194) · [Cheskidov et al.](https://homepages.math.uic.edu/~acheskid/papers/onsager.pdf) · [Bedrossian et al.](https://arxiv.org/abs/1803.09695) · [Proposal](https://github.com/lefttosolve2/open-math-agents/pull/157708)
