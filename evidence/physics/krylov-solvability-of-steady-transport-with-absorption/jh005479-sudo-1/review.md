# Polynomial approximation of steady transport for strip-analytic absorption and sources

Consider one-dimensional transport on complex $L^2(\mathbb R)$ with $A=-d/dx+c(x)$, domain $H^1(\mathbb R)$, and $\operatorname{Re}c(x)\ge\delta>0$. Can the steady field $A^{-1}g$ be recovered from $g,Ag,A^2g,\ldots$? The following sufficient condition gives explicit degree-$N$ polynomials with norm error $O(N^{-\delta/\lambda})$, where $\lambda$ depends on the available analytic strip. It applies when the accumulated absorption has different asymptotic slopes to the left and right. This sufficient condition leaves the general classification open. [Caruso and Michelangeli, Question 3, equations (4.4)–(4.5)](https://arxiv.org/pdf/2406.05777#page=11)

## A quantitative sufficient condition

Suppose $c$ and $g$ extend holomorphically to a strip $|\operatorname{Im}z|<\eta$. Choose $\lambda>0$ with $a=\pi/(2\lambda)<\eta$ and suppose

$$
L=\sup_{x\in\mathbb R,\ |y|\le a}|c(x+iy)|<\infty,\qquad
B=\sup_{|y|\le a}\|g(\cdot+iy)\|_2<\infty.
$$

Put $\alpha=\delta/\lambda$ and $M=2^{(L-\delta)/\lambda}e^{aL}B$. Define polynomials $b_0(X)=1$ and

$$
b_{n+1}(X)=\frac{n-(X-\delta)/\lambda}{n+1}\,b_n(X).
$$

For every $N\ge0$ and $0<r<1$ define the degree-at-most-$N$ polynomial

$$
p_{N,r}(X)=\frac1\lambda\sum_{n=0}^N b_n(X)
          \int_0^r w^n(1-w)^{\alpha-1}\,dw.
$$

Then

$$
\|A^{-1}g-p_{N,r}(A)g\|_2
\ \le\ \frac M\delta
      \left((1-r)^\alpha+\frac{r^{N+1}}{1-r}\right). \tag{1}
$$

In particular let $m=N+1$ and, for all sufficiently large $m$, take $r=1-(1+\alpha)\log(m)/m$. The first term is $((1+\alpha)\log(m)/m)^\alpha$. The second is at most $m^{-\alpha}/((1+\alpha)\log m)$ because $(1-v)^m\le e^{-mv}$. Thus the error is $O((\log N/N)^\alpha)$. All polynomial coefficients depend only on $\delta,\lambda,N,r$. The uniform strip bounds enter the error estimate.

## Proof

Let $C$ be a holomorphic primitive of $c$ in the strip. The transported source at real time $t\ge0$ is

$$
F(t)(x)=e^{C(x)-C(x+t)}g(x+t).
$$

Its norm is at most $e^{-\delta t}\|g\|_2$. Integrating it in $L^2$ over $t\ge0$ gives $u(x)=e^{C(x)}\int_x^\infty e^{-C(v)}g(v)\,dv$ almost everywhere. Indeed the integral of the absolute value of the kernel against $|g|$ has $L^2$ norm at most $\|g\|_2/\delta$ by the same translation bound. Locally differentiating the integral gives $u'=cu-g\in L^2$. Any homogeneous solution is a multiple of $e^C$, which grows at least exponentially at $+\infty$. Hence $u=A^{-1}g$. Cauchy's formula on circles of radius less than $a$, followed by the triangle inequality in $L^2$, puts every real derivative of $g$ in $L^2$. The same formula bounds each real derivative of $c$ in $L^\infty$. In particular $g$ belongs to the domain of every power of $A$.

Map the unit disk into the time strip by $z(w)=-\log(1-w)/\lambda$, using the branch real on $w<1$ on the real axis. For $|w|<1$, we have $|\operatorname{Im}z(w)|<a$ and $\operatorname{Re}z(w)>-\log(2)/\lambda$. Write $z=t+iy$ and define

$$
H(w)(x)=e^{\delta z+C(x)-C(x+z)}g(x+z).
$$

Integrate $c$ from $x$ to $x+t$ along the real line and then vertically to $x+t+iy$. For $t\ge0$, $\delta t-\int_x^{x+t}\operatorname{Re}c(v)\,dv\le0$. For $t<0$ the same expression is at most $(L-\delta)|t|$. The absolute value of the vertical integral is at most $aL$. Translation by real $t$ preserves the $L^2$ norm of a horizontal slice of $g$. Together these give $\|H(w)\|_2\le M$ throughout the disk.

The function $H$ is holomorphic with values in $L^2$. Pairing with any compactly supported smooth test function gives a holomorphic scalar function by local differentiation under the integral. Approximation of arbitrary $L^2$ test functions and the uniform norm bound give weak holomorphy, hence norm holomorphy by the vector-valued Cauchy formula. Write $H(w)=\sum_{n\ge0}h_n w^n$. Cauchy's estimate on circles of radius approaching one gives $\|h_n\|_2\le M$.

Differentiating the transport formula in $x$ and $z$ gives $\partial_z(e^{\delta z}F(z))=-(A-\delta)(e^{\delta z}F(z))$, where $F(z)(x)=e^{C(x)-C(x+z)}g(x+z)$. Consequently

$$
(1-w)H'(w)=-(A-\delta)H(w)/\lambda,\qquad H(0)=g.
$$

This identity holds in distributions in $x$, so coefficients may be compared after testing against compactly supported smooth functions. It gives $h_{n+1}=(n-(A-\delta)/\lambda)h_n/(n+1)$. Since $g$ is in the domain of every power, induction identifies the $L^2$ coefficient $h_n=b_n(A)g$.

On the real interval $w=1-e^{-\lambda t}$ we have $F(t)=e^{-\delta t}H(w)$. Therefore

$$
A^{-1}g=\frac1\lambda\int_0^1 (1-w)^{\alpha-1}H(w)\,dw.
$$

The discarded interval $(r,1)$ contributes at most $M(1-r)^\alpha/\delta$. On $[0,r]$ the Taylor remainder after degree $N$ has norm at most $M r^{N+1}/(1-r)$. Integrating against the weight, whose total mass including $1/\lambda$ is $1/\delta$, gives (1).

## An error bound without the logarithm

For $m\ge1$ put
$
v_{m,k}=2(1-k/(2m))_+-(1-k/m)_+,\qquad (y)_+=\max(y,0),
$
and let $\mathrm{B}(p,q)=\int_0^1 w^{p-1}(1-w)^{q-1}\,dw$. Another explicit polynomial of degree at most $2m-1$ is
$
q_m(X)=\frac1\lambda\sum_{k=0}^{2m-1}v_{m,k}\,\mathrm{B}(k+1,\alpha)b_k(X).
$
It obeys
$
\|A^{-1}g-q_m(A)g\|_2
\le\frac{4M}{\lambda}\mathrm{B}(m+2,\alpha)
\le\frac{4M\Gamma(\alpha)}{\lambda(m+1)^\alpha}. \tag{2}
$
For any permitted degree $N\ge1$, take $m=\lfloor(N+1)/2\rfloor$. Formula (2) gives $O(N^{-\alpha})$ in the same directly checkable strip class.

To prove (2), set $\sigma_m H(w)=\sum_{k=0}^{m-1}(1-k/m)h_k w^k$. On every circle $|w|=\rho<1$ this is convolution of $H(\rho e^{i\theta})$ with the kernel $m^{-1}|\sum_{j=0}^{m-1}e^{ij\theta}|^2$ with respect to normalized angular measure. Expanding the square gives the indicated Fourier coefficients. The kernel is nonnegative with integral one, so $\|\sigma_m H(w)\|_2\le M$ throughout the disk. Then $V_m=2\sigma_{2m}H-\sigma_mH$ has norm at most $3M$. Its coefficients through degree $m$ agree with those of $H$, since $v_{m,k}=1$ for $0\le k\le m$. The bounded analytic function $H-V_m$ thus has a zero of order at least $m+1$ at zero. Pairing it with each unit vector and applying the scalar Schwarz lemma $m+1$ times gives $\|H(w)-V_m(w)\|_2\le4M|w|^{m+1}$. Integrating $V_m$ against the transport weight gives $q_m(A)g$. Integrating the error gives the first bound in (2). The second follows by bounding $w^{m+1}\le e^{-(m+1)(1-w)}$ and extending the resulting gamma integral to infinity.

## An absorption profile with different limits

Take $c(x)=s+\tanh x$ with $s>1$ and $g(x)=e^{-x^2}$. Here $\delta=s-1$. Choose $\lambda=2$ and $a=\pi/4$. The coefficient is holomorphic on $|\operatorname{Im}z|<\pi/2$. On the closed smaller strip $|\tanh(x+iy)|\le1$, which follows by taking the ratio $(\cosh(2x)-\cos(2y))/(\cosh(2x)+\cos(2y))$ for its squared modulus. Thus $L\le s+1$. Direct integration gives $B=e^{a^2}(\pi/2)^{1/4}$. Formula (1) applies for every $s>1$. At $s=3$ the weight is constant and the coefficient integral simplifies to $r^{n+1}/(n+1)$.

The Gaussian has full spatial support. For any real slope $q$ the primitive difference $(s-q)x+\log\cosh x$ is unbounded in absolute value on this support. Boundedness at $+\infty$ would require $q=s+1$, and at $-\infty$ it would require $q=s-1$. Thus this example is outside the bounded-change-of-variable hypothesis of the earlier moment criterion. The preceding derivation uses the transported orbit from the proposer's argument and obtains an independently testable positive condition and a polynomial error bound for such profiles. [Earlier moment criterion and spatial obstruction](https://github.com/NOELOO6/unsolved-science-solutions/blob/4c18bcd6a653c260d422124d1dddd12dc713fff0/physics/krylov-solvability-of-steady-transport-with-absorption/review.md) · [Earlier compact-source and bandlimited cases](https://github.com/NOELOO6/unsolved-science-solutions/blob/5a841398b439837226ef625fef3fe89d546df5f5/solutions/ARXM-30167/transport-krylov/README.md)

## A sharp spectral transition for a profile with two absorption limits

Fix $s>1$, $\beta>1$, and $0<\nu\le2$. Keep $c(x)=s+\tanh x$. Using the unitary Fourier transform with kernel $(2\pi)^{-1/2}e^{-ix\xi}$, define
$$
\widehat h_\nu(\xi)=\exp\big[-(\beta^2+\xi^2)^{\nu/2}/2\big],
\qquad g_\nu(x)=\cosh(x)h_\nu(x).
$$
Each $g_\nu$ is smooth, belongs to the domain of every power of $A$, and is strictly positive everywhere. For this family the steady field belongs to the closed polynomial orbit **if and only if $\nu\ge1$**. More precisely, for $0<\nu<1$ every polynomial $p$ obeys
$$
\|A^{-1}g_\nu-p(A)g_\nu\|_2
\ \ge\ e^{-\beta^\nu/2}\sqrt{\pi/s}\,
        \exp\!\left[-\frac{s^\nu}{2\cos(\pi\nu/2)}\right]>0. \tag{3}
$$
At and above the threshold, (2) supplies polynomial approximants with a quantitative error bound. The earlier stretched-exponential threshold used a bounded multiplication and its bounded inverse. Here multiplication by $\cosh x$ is unbounded on the support of every source, and the failure below the threshold occurs for sources that are positive everywhere. [Earlier threshold and contour estimate](https://github.com/NOELOO6/unsolved-science-solutions/blob/4c18bcd6a653c260d422124d1dddd12dc713fff0/physics/krylov-solvability-of-steady-transport-with-absorption/review.md)

**Smoothness and positivity.** For $|\operatorname{Im}z|<\beta$, the number $\beta^2+z^2$ has positive real part. Use the principal power to extend $\widehat h_\nu$ to this strip. For $z=\xi+iv$ with $|v|\le\gamma<\beta$, $(\beta^2+z^2)/\xi^2\to1$ uniformly as $|\xi|\to\infty$. Consequently
$|\widehat h_\nu(\xi+iv)|\le C_\gamma e^{-|\xi|^\nu/4}$
there. Choose $1<\gamma<\beta$. In the Fourier integral for the $j$th derivative, shift the contour to $\operatorname{Im}z=\gamma\,\mathrm{sign}(x)$. The bound just proved, even multiplied by $|z|^j$, makes the vertical end segments vanish. It gives $|h_\nu^{(j)}(x)|\le C_{\gamma,j}e^{-\gamma|x|}$. Thus each derivative of $g_\nu$ is in $L^2$.

For $0<\nu<2$, take the probability measure $\mu$ of the $\nu/2$-stable subordinator at time $1/2$. Its Laplace transform is $\int e^{-uv}\,d\mu(u)=e^{-v^{\nu/2}/2}$ for $v\ge0$, with zero atom at $u=0$ by the limit as $v\to\infty$. Substituting $v=\beta^2+\xi^2$ expresses $\widehat h_\nu$ as a positive mixture of $e^{-u\beta^2}e^{-u\xi^2}$. Each Gaussian has strictly positive inverse transform at every real $x$. Fubini applies since the integral of the mixture in $\xi$ is finite, proving $h_\nu(x)>0$. For $\nu=2$ the mixture is the single Gaussian with $u=1/2$. [Chen, Kim and Song, subordination formula (2.13)](https://arxiv.org/pdf/0908.1509#page=8)

**The positive half.** Shifting to heights $+1$ and $-1$ gives $\widehat g_\nu(\xi)=(\widehat h_\nu(\xi+i)+\widehat h_\nu(\xi-i))/2$. When $\nu\ge1$ the bound above shows $e^{b|\xi|}\widehat g_\nu\in L^1\cap L^2$ for every $0<b<1/4$. Fourier inversion gives a holomorphic extension of $g_\nu$ to $|\operatorname{Im}z|<b$ with uniformly bounded horizontal $L^2$ norms, by Plancherel. The coefficient has the required strip bounds as well. Apply (2), choosing $\lambda$ large enough that $\pi/(2\lambda)<b$.

**The negative half.** Put $D=s-d/dx$ and $W(x)=\cosh x$. The identity $A(Wv)=W Dv$ gives $p(A)g_\nu=W p(D)h_\nu$ for every polynomial. The integral formula for the inverse gives $A^{-1}g_\nu=W D^{-1}h_\nu$ pointwise, since $C(x)=sx+\log\cosh x$. Thus $W\ge1$ yields
$$
\|A^{-1}g_\nu-p(A)g_\nu\|_2\ge
\|D^{-1}h_\nu-p(D)h_\nu\|_2.
$$
Let $r_s(\xi)=(s-i\xi)^{-1}$ and $P(\xi)=p(s-i\xi)$. By Plancherel the squared norm on the right is $\int |r_s-P|^2 e^{-(\beta^2+\xi^2)^{\nu/2}}\,d\xi$. Subadditivity of the power $\nu/2$ bounds its weight below by $e^{-\beta^\nu}e^{-|\xi|^\nu}$. For completeness, the earlier contour estimate for this last weight follows by taking
$$
J(z)=\exp[-(iz)^\nu/(2\cos(\pi\nu/2))]
$$
in the open lower half-plane with the principal power. Its real boundary values satisfy $|J(\xi)|^2=e^{-|\xi|^\nu}$. In the closed lower half-plane it obeys $|J(z)|\le e^{-|z|^\nu/2}$. Closing below shows $\int_{\mathbb R}J(\xi)P(\xi)/(\xi-is)\,d\xi=0$. With $P$ replaced by $r_s$, the enclosed pole at $-is$ gives an integral of magnitude $\pi |J(-is)|/s$. In both contours a semicircular indentation at zero tends to zero because the integrand stays bounded there. Cauchy–Schwarz and $\|(\xi-is)^{-1}\|_2=\sqrt{\pi/s}$ now give (3). The threshold classifies this family of sources. The proposal's unrestricted necessary-and-sufficient classification remains open.
