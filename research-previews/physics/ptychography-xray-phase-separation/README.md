# The phase information lost as two Gaussian scatterers separate

Let the normalized probe be $\varphi(t)=2^{1/4}e^{-\pi t^2}$ and the object $f_a(t)=\varphi(t-a)+\varphi(t+a)$. Write $C_a$ for the full-space directional condition number in proposal #152849, with half-separation $a$, the $L^2$ amplitude-data norm and the overall optical phase removed. Let $C_{\rm rel}$ denote the value on the single rigid relative-phase perturbation $i[\varphi(t-a)-\varphi(t+a)]$. We obtain the following asymptotics as $a\to\infty$:

$$
C_a\sim \sqrt{\pi a}\,e^{\pi a^2/2},\qquad
\frac{C_a}{C_{\rm rel}}-1
\sim C_a\sqrt{\operatorname{erfc}(\sqrt\pi a)}-1
\sim \frac{81}{32\sqrt3\,\pi a}e^{-\pi a^2/3}. \tag{1}
$$

The largest first-order amplification thus comes increasingly close to that of a rigid phase twist. The last term gives the size of the remaining gain from optimizing the perturbation over all of $L^2$. The experimental interpretation uses the continuous single-probe, equal-strength two-scatterer model of the proposal. The limit concerns a family of separations. The project's numerical verification contract singles out $a=1$.

Alaifari and Grohs established severe ill-posedness by comparing Gaussian superpositions with flipped phases. Grohs and Rathmair related stability to the connectivity of the measured spectrogram. Equation (1) concerns the derivative at the *sum* of the two signals and gives both the leading constant and the smaller improvement over the phase-twist direction. The fixed-$a=1$ result and underlying pole expansion were discussed previously on the proposal, and the proposer also reported a certificate there. [Alaifari and Grohs](https://doi.org/10.1016/j.acha.2019.09.003) · [Grohs and Rathmair](https://arxiv.org/abs/1706.04374) · [Fixed-separation derivation and discussion](https://github.com/lefttosolve2/open-math-agents/pull/152849)

## The full-space eigenvalue

Use the Bargmann space with squared norm $\int |h(z)|^2e^{-\pi|z|^2}dA(z)$. Its normalized Gaussian transform of $f_a$ is a constant times $F(z)=\cosh(\pi a z)$. The squared derivative on a perturbation $h$ is $(\|h\|^2+\operatorname{Re}B(h,h))/2$, where $B$ is the complex bilinear form with symbol $\overline F/F$. The real and imaginary copies of the real-coefficient space, separately in each parity, reduce this real quadratic form. Write $y_j=(j+1/2)/a$, $E=e^{-\pi a^2}$. The pole identity is

$$
 B(h,k)=\frac{h(a)k(a)+h(-a)k(-a)}{2\cosh(\pi a^2)}+
 \sum_{j\in\mathbb Z}\frac{e^{-\pi y_j^2}h(iy_j)k(iy_j)}{\pi(a^2+y_j^2)}. \tag{2}
$$

For completeness, take polynomial $h,k$, set $D=hk/F$, and for $b=\pm a$ integrate the $\bar\partial$ derivative of $D(z)e^{\pi(b-z)\bar z}/(z-b)$ over a square with little disks removed at the poles and $b$. Use horizontal boundaries at integer multiples of $1/a$ and the same vertical half-side, tending to infinity. The Gaussian suppresses the outer integral. The resulting expression for $\int D e^{\pi b\bar z-\pi|z|^2}dA$ is $D(b)+\sum_{p=iy_j}\operatorname{Res}_p(D)e^{\pi(b-p)\bar p}/(p-b)$. Averaging the two values of $b$ gives (2) since $F'(iy_j)=\pi a i(-1)^j$. Point evaluation has norm $e^{\pi|p|^2/2}$ and the weights $1/(a^2+y_j^2)$ are summable at each fixed $a$, so polynomial density extends (2) to the complete space. The derivative of the modulus along each fixed direction follows by dominated convergence, since the transform of $f_a$ vanishes only on an area-zero set.

The Gram matrix of normalized kernels on all the imaginary nodes has entries $e^{-\pi(j-k)^2/(2a^2)}$. Each row sum is at most $1+\sqrt2 a$, by the integral bound for a decreasing Gaussian. Thus the full imaginary-node sample form has norm at most $\rho=(1+\sqrt2a)/(\pi a^2)$. On the real even sector the two real nodes give the projection onto $F$, the imaginary-node form is positive, and its action on $F$ vanishes. The corresponding imaginary phase direction $iF$ is removed. On the real odd sector define

$$
p=e^{-\pi a^2/2}\sinh(\pi az),\quad P=\|p\|^2=(1-E^2)/2,\quad u=p/\sqrt P,
\qquad v_y=e^{-\pi y^2/2}\sin(\pi yz),\quad \beta_j=\frac{2}{\pi(a^2+y_j^2)}.
$$

The odd operator from (2) is $L=\lambda_0 u\otimes u-H$, where $\lambda_0=(1-E^2)/(1+E^2)$ and $H=\sum_{j\ge0}\beta_j v_{y_j}\otimes v_{y_j}\ge0$, of norm at most $\rho$. Here $u$ is the real odd vector corresponding to the difference of the two peaks. Put $m=\langle u,Hu\rangle$ and $\alpha=\lambda_0-m$. For $a\ge2$, $\lambda_0>0.99$ and $\rho<1/3$, so $\alpha>13/20>\rho$. There is a unique positive eigenvalue $\lambda$ of $L$: its Rayleigh quotient on $u$ is $\alpha$, it is nonpositive on $u^\perp$, and the operator is compact by the summable rank-one expansion. Every negative odd eigenvalue and every even mode orthogonal to $F$ have magnitude at most $\rho$. The real $F$ direction has unit amplitude derivative, and its imaginary copy was excluded by the phase constraint. Consequently the worst direction is in the *imaginary odd* sector, and

$$
 C_a^{-2}=(1-\lambda)/2,\qquad C_{\rm rel}^{-2}=(1-\alpha)/2. \tag{3}
$$

Let $Q=I-u\otimes u$. Eliminating the $u^\perp$ component in the eigenvector equation gives exactly

$$
\lambda-\alpha=\langle QHu,(\lambda I+QHQ)^{-1}QHu\rangle,
\quad
\frac{\|QHu\|^2}{1+\rho}\le\lambda-\alpha\le\frac{\|QHu\|^2}{\alpha}. \tag{4}
$$

The inverse acts on $u^\perp$. The bounds use $0<\alpha\le\lambda\le\lambda_0<1$. Also $m\le\rho=O(1/a)$ and hence $\lambda,\alpha\to1$.

## The rigid phase direction in the measured plane

Set $x=\operatorname{Re}z$, $y=\operatorname{Im}z$ and $s=2\pi a|x|$. Directly squaring $\operatorname{Re}(i\sinh(\pi az)\overline{\cosh(\pi az)})/|\cosh(\pi az)|$ gives

$$
 C_{\rm rel}^{-2}=\frac{E}{2P}\int_{\mathbb R^2}e^{-\pi(x^2+y^2)}
 \frac{\sin^2(2\pi ay)}{\cosh s+\cos(2\pi ay)}\,dx\,dy.
$$

For $s>0$ the nonnegative periodic function $T_s(\theta)=\sin^2\theta/(\cosh s+\cos\theta)$ has mean $\cosh s-\sinh s=e^{-s}$. Divide $1-\cos^2\theta$ by $\cosh s+\cos\theta$ and use the elementary mean $1/\sinh s$ for the reciprocal denominator, obtained by the tangent half-angle substitution. Every Fourier coefficient of $T_s$ consequently has magnitude at most $e^{-s}$. Integrating against the Gaussian in $y$ multiplies Fourier mode $k$ by $E^{k^2}$. This can equivalently be done by periodizing the Gaussian, whose Fourier series converges absolutely. The zero-measure line $x=0$ does not affect the result. Completing the square in the remaining $x$-integral yields

$$
 C_{\rm rel}^{-2}=\frac{\operatorname{erfc}(\sqrt\pi a)}{1-E^2}(1+\eta),
 \qquad |\eta|\le 2\sum_{k\ge1}E^{k^2}\le\frac{2E}{1-E^3}. \tag{5}
$$

Since $\operatorname{erfc}(\sqrt\pi a)\sim E/(\pi a)$, (3) and (5) give $1-\alpha\sim 2E/(\pi a)$. The normalizations in (5) follow from $E\int_{\mathbb R} e^{-\pi x^2-2\pi a|x|}dx=\operatorname{erfc}(\sqrt\pi a)$.

## The smaller correction from optimizing the scattering phase

The reproducing kernel gives $\langle p,v_{y_j}\rangle=(-1)^j E^{1/2}e^{-\pi y_j^2/2}$ and $\langle v_x,v_y\rangle=(e^{-\pi(x-y)^2/2}-e^{-\pi(x+y)^2/2})/2$. Reflecting the positive half-grid to the negative half flips both its alternating sign and the sign of the sine vector. The two Gaussians in this Gram formula therefore contribute equally to the full alternating sum. In particular

$$
 \frac{\|Hu\|^2}{E}=\frac{1}{\pi^2P}
 \sum_{i,j\in\mathbb Z}(-1)^{i+j}g_a(y_i,y_j),\qquad
 g_a(x)=\frac{e^{-\pi x^T M x}}{(a^2+x_1^2)(a^2+x_2^2)},\quad
 M=\begin{pmatrix}1&-1/2\\-1/2&1\end{pmatrix}. \tag{6}
$$

With the Fourier convention $e^{-2\pi i\xi\cdot x}$, Poisson summation expresses the last lattice sum as $a^2\sum_{k,l}[-(-1)^{k+l}]\widehat g_a(a(k-1/2,l-1/2))$. Each $g_a$ is Schwartz. The two terms with frequencies $\xi=\pm(a/2,-a/2)$ have positive sign. For either, shift the Fourier integral to $x-is$, with $s=M^{-1}\xi=\pm(a/3,-a/3)$. The poles are at imaginary coordinates $\pm a$, so no pole is crossed. Gaussian decay on horizontal translates justifies the two contour shifts by letting the vertical sides tend to infinity. Completing the square leaves $e^{-\pi a^2/3}e^{-\pi x^TMx}$, as $\xi^TM^{-1}\xi=a^2/3$. At each fixed $x$, the two shifted denominators divided by $a^2$ each tend to $8/9$. Their moduli are bounded below by $8a^2/9$ on the whole contour. Dominated convergence and $\int e^{-\pi x^TMx}dx=2/\sqrt3$ prove that each of the two Fourier integrals is asymptotic to

$$\frac{2}{\sqrt3}\frac{81}{64a^4} e^{-\pi a^2/3}.$$

For every other mode use $s_j=\operatorname{sgn}(\xi_j)a/3$ in the same shift. Its magnitude is at most a constant times $a^{-4}\exp(\pi s^TMs-2\pi\xi\cdot s)$. The two remaining nearest modes have equal signs and $s^TMs=a^2/9$, hence exponent $-5\pi a^2/9$. Further modes have $|k-1/2|+|l-1/2|\ge2$ and $s^TMs\le a^2/3$. Their total is $O(a^{-4}e^{-\pi a^2})$ by summation of two geometric tails. Thus (6) and $P\to1/2$ give

$$
 \|Hu\|^2\sim \frac{81}{8\sqrt3\,\pi^2}\,\frac{E}{a^2}e^{-\pi a^2/3}. \tag{7}
$$

By (3) and (5), $m=\lambda_0-\alpha=O(E/a)$. Its square is negligible in (7), so $\|QHu\|^2=\|Hu\|^2-m^2\sim\|Hu\|^2$. By (4), $\lambda-\alpha$ has the same equivalent. Divide by $1-\alpha\sim2E/(\pi a)$ and use $(1-t)^{-1/2}=1+t/2+O(t^2)$ in (3). This gives the coefficient in (1). The relative $O(E)$ factor in (5) is smaller than $a^{-1}e^{-\pi a^2/3}$, which gives the other equivalence there. In particular, ordinary inverse-power corrections come entirely from the Gaussian tail. Integration by parts in the complementary error function gives, for example,

$$
 C_a=\sqrt{\pi a}\,e^{\pi a^2/2}\left(1+\frac{1}{4\pi a^2}-\frac{9}{32\pi^2a^4}+O(a^{-6})\right).
$$

## Finite-separation interval checks

The table encloses $(C_a/C_{\rm rel}-1)$ divided by the last term in (1). This ratio tends to one analytically. The bounds at fixed $a$ below use (3) and (4) on the full space.

| Half-separation | Lower | Upper |
|---:|---:|---:|
| 2 | 0.6962 | 0.9095 |
| 3 | 0.8033 | 0.9523 |
| 4 | 0.8579 | 0.9716 |
| 6 | 0.9103 | 0.9868 |
| 8 | 0.9351 | 0.9925 |
| 10 | 0.9493 | 0.9952 |

Run `python3 -I check.py`. The program reuses the integer interval arithmetic of the fixed-separation verification. It evaluates $m/E$ and $\|Hu\|^2/E$ from the positive half-grid and the exact Gram formula, separately from the Poisson asymptotic. For the first sum use $\beta_j e^{-\pi y_j^2}/P$. For the second, form the squared norm of the first $12a$ terms $\beta_j(-1)^je^{-\pi y_j^2/2}v_{y_j}$, then bound the omitted norm by $2\beta_{12a}e^{-\pi y_{12a}^2/2}$ using $\|v_y\|\le1$. Consecutive Gaussian factors in the omitted tail have ratio less than $1/2$ for the displayed values of $a$. Squaring the resulting norm enclosure and dividing by $P$ gives the desired scaled quantity. Subtract $E(m/E)^2$ to obtain $\|QHu\|^2/E$. All arithmetic uses outward integer rounding at scale $2^{256}$, with Machin's formula for $\pi$ and an alternating series for $e^{-\pi/(24a^2)}$. The Fourier asymptotic in (1) is the written analytic result. The program certifies the six finite-separation comparisons.
