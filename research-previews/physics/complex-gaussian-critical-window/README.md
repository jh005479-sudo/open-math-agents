# The same Gaussian transition window for complex-linear and independent real measurements

For a fixed sparse complex signal, complex basis pursuit minimizes the sum of the coordinate moduli subject to noiseless Gaussian measurements. One complex-linear measurement imposes two coupled real equations. In the comparison ensemble the same two real equations are sampled independently. The ensembles give different finite recovery probabilities. Nevertheless, at every fixed interior sampling fraction they have **the same limiting recovery curve throughout the transition window**, including its width.

In particular, at quarter sampling, take $n$ complex coordinates, $m=n/4+o(\sqrt n)$ independent complex Gaussian equations, and support size $s=n\rho_*+b\sqrt n+o(\sqrt n)$. The probability of unique recovery tends to
$$
 \Phi(-b/w),\qquad  0.13935746677796<w<0.13935746677797,\qquad
 \rho_*=0.08640823359468\ldots .
$$
Here $\Phi$ is the standard normal distribution function. The same formula holds for $2m$ independent real equations on the $2n$ real and imaginary coordinates. These are proportional-dimensional Gaussian models for a fixed signal. Exact finite calculations, for example, give success probabilities of approximately $57.70\%$ and $54.96\%$ for the two ensembles at $(n,s,m)=(256,22,64)$. The limiting formula supplies no finite-size error rate. [Finite complex probability and the two ensembles](https://github.com/jh005479-sudo/open-math-agents/tree/f35ff730c0c2d32095319801b3ac1902de030a77/research-previews/physics/complex-gaussian-zonotope-recovery).

Yang, Zhang and Xie identified the distinct Gaussian kernels and empirically compared their transition locations. Maleki, Anitori, Yang and Baraniuk obtained the complex transition location from approximate-message-passing state evolution. Alireza Karimi independently certified the high-precision location in proposal 152509. Goldstein, Nourdin and Peccati established a central limit theorem for real conic intrinsic volumes, which gives the real-row width after evaluation on the complex block norm. We derive the complex-linear fluctuation from a different finite probability law and compare its variance to the real one. Other rigorous frameworks include Bosch and Panahi’s Gaussian min–max theorem for repeated features in complex regression and Kunde et al.’s state evolution for complex AMP. Here the limiting distribution is obtained from the finite Gaussian recovery probability itself. [Yang et al.](https://arxiv.org/abs/1109.2275), [Maleki et al.](https://arxiv.org/abs/1108.0477), [Karimi’s threshold calculation](https://github.com/lefttosolve2/open-math-agents/pull/152509#issuecomment-7286856794), [Goldstein et al.](https://doi.org/10.1214/16-AAP1195), [real-row evaluation](https://github.com/jh005479-sudo/open-math-agents/tree/f92ccda9e50cdce8d94fa3f1c9db36858b5b4b57/research-previews/physics/complex-block-recovery-probabilities), [Bosch and Panahi](https://proceedings.mlr.press/v258/bosch25a.html), [Kunde et al.](https://arxiv.org/abs/2604.21115).

## A positive density with an integer score

Write $q=n-s$, $c=n-m$, with $1\le c\le q$. Let $G$ have $c$ rows and $q$ columns with independent complex entries of density $\pi^{-1}e^{-|z|^2}$, and independently draw a standard complex Gaussian column $g_0$ of dimension $c$. The convex body $Z=G(\mathbb D^q)$ is the image of the unit polydisk. For $\tau>0$ put $P(\tau)=\Pr(\sqrt\tau g_0\in Z)$. The dual strict-certificate calculation gives $P(s)$ as the finite fixed-signal success probability. Since $Z$ has interior almost surely and is bounded, $P(0+)=1$ and $P(\infty)=0$. Its negative derivative is the positive density of a random threshold. [Finite dual reduction and Gaussian boundary integral, equations (1)–(2)](https://github.com/jh005479-sudo/open-math-agents/blob/f35ff730c0c2d32095319801b3ac1902de030a77/research-previews/physics/complex-gaussian-zonotope-recovery/README.md).

Let $Y$ have density $2y e^{-y^2}$ on $y>0$ and independently let $U$ be uniform on $[0,1]$. At a level $a>0$ label each of $q$ independent copies as follows:
$$
 B:\ Y\le a,\qquad J:\ UY\le a<Y,\qquad I:\ a<UY .
$$
Set $X=2\mathbf1_B+\mathbf1_J$, $R=(Y-a)_+$, $S=\sum R_i$, $k=\#B$, $j=\#J$, $T=\tau+q-k$, $M_1=\sum_{i\in J}R_i$, $M_2=\sum_{i\in J}R_i^2$. The mark count condition in the integral below is $\sum X_i=2c-1$. It forces $j=2(c-k)-1\ge1$; write $d=c-k$ and
$$
 h_d=\frac1d\binom{2d-2}{d-1}4^{-(d-1)},\quad
 B_q=\left(1-\frac jT\right)M_2+\frac{M_1^2}T .
$$
Use the integrand only on that count event. Our first identity is
$$
 -P'(\tau)=\int_0^\infty 2a^2\,
  \mathbb E\left[\mathbf1_{\{\sum X_i=2c-1\}} h_d
    \frac{T^2}{\tau^2}\,S B_q\,
   \exp\!\left(-\frac{(S-\tau a)^2}{\tau}\right)\right]da.\tag{1}
$$
For a fixed sample the count condition selects just the interval between the $(2c-1)$th and the $(2c)$th order statistics of the $2q$ numbers $U_iY_i,Y_i$. Ties have probability zero.

To obtain (1), in the cited finite surface formula replace its alternating factor $D_{k,d+1}(T)$ by $\int_0^\infty t^d e^{-Tt}(1-e^{-t})^k dt/d!$. Set $t=a^2$ and use
$$
  -S^2/\tau-\tau a^2=-(S-\tau a)^2/\tau-2aS .
$$
Of the $q-k$ positive residuals, $j=2d-1$ are marked. Their original Rayleigh densities, with the product of $j$ reciprocal radii, become $2a e^{-(a+r)^2}dr$ on a marked residual and $2r e^{-(a+r)^2}dr$ on an unmarked residual. This uses $a^j$ from $t^d$, $e^{-a^2}$ per positive residual and $e^{-2ar}$. The remaining factor in $t^d dt$ is $2a^2da$. A discarded index has probability $1-e^{-a^2}$. These are exactly the unconditional category probabilities and densities under the two marks $(Y,U)$, since $\Pr(UY\le a\mid Y=y)=a/y$ for $y>a$. Summing the multinomial assignments gives the expectation. The original factorial coefficient, including $1/d!$, is $h_d$. All terms are nonnegative.

## Limit of the moving density

Write $E=e^{-a^2}$, $u=\int_a^\infty e^{-y^2}dy$ at the current level. Elementary Rayleigh integration gives
$$
 \mathbb E R=u,\quad
 \mu(a)=\mathbb E X=2(1-E+a u),\quad
 \mu'(a)=2(aE+u)>0,\quad u'(a)=-E.\tag{2}
$$
Thus for each $0<\kappa<1$ there is a unique $a>0$ satisfying $\mu(a)=2\kappa$. Define $t(a)=u/a$. Suppose $q\to\infty$ and $c/q\to\kappa\in(0,1)$. Let $a_q$ solve $\mu(a_q)=2c/q$ and let $a_*$ denote its limit. If $T_{q,c}$ has density $-P'$, then
$$
 \frac{T_{q,c}-qt(a_q)}{\sqrt q}\ \Longrightarrow\
 \mathcal N(0,V/a_*^2),\qquad
 V=\operatorname{Var}\!\left(R+\frac{X}{2a_*}\right)+\frac{t(a_*)}{2},\tag{3}
$$
with the variance evaluated at $a_*$. The convergence of the densities in the centered variable also holds in $L^1$.

Here are details including the lattice condition and the normalization. Write $a=a_q+z/\sqrt q$, $\tau=q t(a_q)+b\sqrt q$. In limiting constants in the remainder of this section use $a=a_*$ and $t=t(a_*)$. The covariance $\Sigma$ of $(X,R)$ is positive definite: each of the three values of $X$ has positive probability and the residual has positive conditional variance given a positive-residual category. Let $\varphi_\Sigma(x,y)$ denote its centered bivariate normal density. For each fixed $z$, the finite measures on the residual coordinate
$$
 \sqrt q\,\Pr\left(\sum X_i=2c-1,\ 
                  (S-q u(a_q+z/\sqrt q))/\sqrt q\in dy\right)
 \ \Longrightarrow\ \varphi_\Sigma(-\mu'(a_*)z,y)\,dy.\tag{4}
$$

For a proof, take Fourier transform in the residual coordinate at a fixed real frequency $h$, and the lattice Fourier inversion integral in the score coordinate on $[-\pi,\pi]$. Change the latter frequency to $l/\sqrt q$. Center the two variables by their current-level expectations. The integrand converges pointwise to the joint Gaussian characteristic function $\exp[-(l,h)\Sigma(l,h)^\mathsf T/2]$ multiplied by $e^{il\mu' z}$, since $(2c-1-q\mu(a_q+z/\sqrt q))/\sqrt q\to-\mu'z$. The individual characteristic functions have uniform third-order remainders near the origin (all moments involved are locally bounded), and their covariance matrices are uniformly positive definite near $a_*$. Hence for $|l|\le\epsilon\sqrt q$ their $q$th powers in absolute value are bounded by $e^{-c_0 l^2}$ for some $c_0>0$ and large $q$. For $\epsilon\le|l|/\sqrt q\le\pi$, the score has span one and its three probabilities are locally bounded below. The score characteristic function has modulus at most $1-c_1$ there, uniformly for the levels in question. Including the vanishing residual frequency changes that bound by at most $|h|\mathbb E|R-u|/\sqrt q$. The remaining integral therefore vanishes. Fourier inversion of the limiting score coordinate yields (4) at every residual frequency; use the continuity theorem after dividing by the convergent positive mass at frequency zero.

At these same levels the variable $d/q$ on the count event converges to $au$. In the sense of (4), $T/q$ converges to $D=t+E$, $S/q$ to $u$, and $B_q/q$ to
$$
 H=(1-2au/D)\,A_J+B_J^2/D,qquad
 A_J=\mathbb E[\mathbf1_J R^2]=au-a B_J,\quad
 B_J=\mathbb E[\mathbf1_J R]=aE-2a^2u .
$$
Indeed all the category counts and the necessary sample averages have uniformly bounded individual variances. The probability of deviating by a fixed positive amount from their means is $O(1/q)$ by Chebyshev, including for $R^2$. Multiplying by $\sqrt q$ still gives zero, even after restricting to the count event. The identity $D-2au=(B_J+u)/a$ simplifies the weight to $H=u^2/D$. On these typical events Stirling's formula gives $h_d\sim[\sqrt\pi(qau)^{3/2}]^{-1}$. The kernel in (1) converges on compact $y$ intervals to $\exp[-(y-(t+E)z-ab)^2/t]$.

Let $f_q(b)=\sqrt q[-P'(q t(a_q)+b\sqrt q)]$, extended by zero for nonpositive arguments of $P$. By positivity one can keep only these typical events and a compact $y$ interval, then enlarge that interval. Equation (4), the positive weight limits and Fatou's lemma in $z$ give for every fixed $b$
$$
 \liminf f_q(b)\ \ge\ C\int_{\mathbb R^2}
 \varphi_\Sigma(-\mu'z,y)e^{-[y-(t+E)z-ab]^2/t}\,dy\,dz,\qquad
 C=\frac{2a^2}{\sqrt\pi(au)^{3/2}}\left(\frac{D}{t}\right)^2uH .
$$
The powers of $q$ come from the $q^{1/2}$ growth of $h_d S B_q$, the $q^{-1/2}$ lattice mass and $da=dz/\sqrt q$. The final density has the additional factor $\sqrt q$ from changing $\tau$ to $b$. Substituting $x=-\mu' z$ in the integral shows that the Gaussian variable involved is $y+(t+E)x/\mu'$ plus independent normal noise of variance $t/2$. Since $\mu'=2a(t+E)$ its variance is $V$. The prefactor after Gaussian convolution is $C\sqrt{\pi t}/\mu'=a$, using $H=u^2/D$. Thus the lower bound is exactly the normal density of variance $V/a^2$ at $b$. Both the lower bounding density and every $f_q$ integrate to one. Applying dominated convergence to the minimum of $f_q$ with the limiting normal density yields convergence in $L^1$. This controls the entire domain of integration without assuming a uniform estimate in its tails.

## Comparing the two ensembles

Every interior critical pair can be parametrized by $a>0$. Set
$$
 t=u/a,\qquad \rho=\frac{t}{1+t},\qquad
 \kappa=1-E+au,\qquad \delta=1-(1-\rho)\kappa.
$$
As $a$ increases from zero to infinity, $\rho$ strictly decreases from one to zero and $\kappa$ strictly increases from zero to one, so $\delta$ strictly decreases from one to zero. Define $m=n\delta+h\sqrt n+o(\sqrt n)$ and $s=n\rho+b\sqrt n+o(\sqrt n)$. Differentiating (2) gives $dt/d\kappa=-1/a^2$. Thus the differential of $qt(a(c/q))$ in variables $q,c$ is $(t+\kappa/a^2)dq-dc/a^2$. Since $q=n-s$ and $c=n-m$, (3) and $P(s)=\Pr(T_{q,c}\ge s)$ yield
$$
 \Pr(\text{unique recovery})\ \longrightarrow\
 \Phi\!\left(\frac{h-B b}{a\sqrt{(1-\rho)V}}\right),\qquad
 B=\kappa+a^2(1+t)>0.\tag{5}
$$
This also identifies the zero-one threshold away from the critical curve, by convergence in probability of the rescaled threshold when $0<c/q<1$. Cases with fewer equations than nonzeros fail almost surely for fixed signals.

For comparison with the real-row ensemble, let $M_2=\mathbb E R^2=E-2au$, $M_4=\mathbb E R^4=2(1+a^2)E-2a(3+2a^2)u$. The real conic calculation uses $\psi=\rho(1+a^2)+(1-\rho)M_2$ and $v=\rho(1+2a^2)+(1-\rho)(M_4-M_2^2)$. The minimizer equation is $\rho a=(1-\rho)u$. Then $\psi=\delta$, $\psi'(\rho)=1+a^2-M_2=B$, and the intrinsic-volume variance per complex coordinate tends to $4(v-\psi)$. The real intrinsic-volume central limit theorem and Crofton interlacing give the real-row counterpart of (5) with denominator $\sqrt{v-\psi}$ when its numerator is written in *complex-equation units*. [Intrinsic variance and the projection model](https://github.com/jh005479-sudo/open-math-agents/blob/f92ccda9e50cdce8d94fa3f1c9db36858b5b4b57/research-previews/physics/complex-block-recovery-probabilities/README.md), [Goldstein et al., Theorem 1.1 and equation (23)](https://doi.org/10.1214/16-AAP1195).

The mark moments $\mathbb E X^2=4(1-E)+2au$ and $\mathbb E XR=aE-2a^2u$ give
$$
 a^2 V=2a^2 E-4a^3u+1-E+au-(\kappa+au)^2 .
$$
Using $\kappa+au=1-M_2$ and $\rho/(1-\rho)=u/a$ gives the exact identity $(1-\rho)a^2V=v-\psi>0$. This verifies the positive normalized intrinsic-variance hypothesis for every fixed interior fraction and proves that the normal curves agree. It does not identify the finite probability laws.

## Verification

Run `python3 -I -S -B check.py` with assertions enabled. The checker verifies the finite flux change of variables for rational summands, the full codimension-endpoint density against an independent beta integral, the local-limit normalization algebra and the equality of the variances. It encloses the complex quarter-sampling width by outward integer arithmetic. The local limit theorem, the deduction from the finite Gaussian surface integral and the large-dimension comparison are analytic.

The quarter-sampling calculation checks opposite signs at the endpoints of Karimi’s isolating interval for $a$. The program encloses $e^{-a^2}$ and $u=\sqrt\pi/2-\int_0^a e^{-y^2}dy$ by integrating the alternating Taylor series with its first omitted term. It encloses $\pi$ by Machin's identity and uses integer square roots with directed endpoint rounding. For the special finite case $c=q$ the rank condition requires one marked positive residual and $q-1$ discarded ones. Integrating the former in (1) leaves $q\int_0^\infty t e^{-(\tau+1)t}(1-e^{-t})^{q-1}dt$. The independent endpoint probability is $q!/\prod_{i=1}^q(\tau+i)$, so both sides of its derivative can be compared in exact rationals. For $c=1$ summing over the one marked disc and performing the $a$ integral recovers $\mathbb E[S^2e^{-S^2/\tau}]/\tau^2$ with unshifted Rayleigh radii.

An optional independent floating-point check samples (1) directly. Compile with `c++ -std=c++17 -O2 -Wall -Wextra -Werror sample.cpp -o sample` and run `./sample`. Draw all $2q$ marks, choose $a$ uniformly in the specified order-statistic interval of length $g$, and draw $x$ from $\mathcal N(0,1/2)$. Put $x=(a\tau-S)/\sqrt\tau$, with the unique positive solution $\sqrt\tau=(x+\sqrt{x^2+4aS})/(2a)$. The Jacobian for the exponentially weighted $\tau$ integral divided by the sampling density of $x$ is $2\sqrt\pi\,\tau/\sqrt{x^2+4aS}$. Multiplying this by $g$ and the remaining positive factors in (1) gives an importance weight of expectation one. Its product with the indicator $\tau\ge s$ has expectation $P(s)$. In the author's run the estimates at $(32,3,8)$ and $(256,22,64)$ were $0.5391\pm0.0048$ and $0.5806\pm0.0050$, compared with certified finite values $0.5410$ and $0.5770$. At $(4096,354,1024)$ the estimate was $0.5120\pm0.0087$. Each displayed uncertainty is one empirical Monte Carlo standard error. These samples check the transformed measure and supply no proof of a finite probability enclosure or convergence rate.
