# A rational enclosure of the maximum soft-lubrication lift

For the dimensionless Winkler model in proposal #156623, the supremum over every positive compliance satisfies

$$
\boxed{0.5187\ \leq\ L_{\max}\ \leq\ 1.8762.}
$$

At the single compliance $\eta=2$, a two-sided enclosure is **$0.51870 < L(2) < 0.51897$**. The upper endpoint 1.8762 bounds the full physical family. Both endpoints improve the proposal's benchmark interval $[0,2.161]$. The maximizing compliance and the exact supremum remain open. Skotheim and Mahadevan's numerical Figure 5(a) places the maximum near $\eta=2.06$. [Proposal #156623](https://github.com/lefttosolve2/open-math-agents/pull/156623) · [Skotheim and Mahadevan, *Physics of Fluids* 17, 092101 (2005)](https://doi.org/10.1063/1.1985467) · [Open manuscript](https://arxiv.org/abs/cond-mat/0412509)

## A bound for every compliance

Write $c=H_*$, $u(x)=1+x^2$, $H=u+\eta P$ and $g_c(H)=6(H-c)/H^3$. The problem asks for positive-gap solutions of $P'=g_c(H)$ with $P(\pm\infty)=0$. At both ends $g_c(H)\sim6/x^4$. Hence $P$ starts positive on the left, ends negative on the right, and decays in magnitude like $2/|x|^3$.

The function $H-c$ starts and ends positive and must become negative somewhere since $\int P'=0$. At any zero its derivative equals $2x$. All crossings at negative $x$ go down and all at positive $x$ go up. A zero at $x=0$ would be a strict local minimum since $H''(0)=2$ there. It cannot occur alongside the required negative interval. Thus there are exactly two crossings $x_-<0<x_+$. Pressure increases, decreases, and then increases on the three successive intervals. It has one zero $x_0$ between its maximum and minimum. There $H(x_0)=1+x_0^2<c$, so $c>1$ and $x_0<a=\sqrt{c-1}$.

Discard the negative part of $P$. For $x\leq x_0$, bound $P(x)$ by its accumulated positive derivative from the left. Integrating in the opposite order gives

$$
 L \leq \int_{-\infty}^{x_-} (x_0-s)\,g_c(H(s))\,ds.
$$

On this integration region $P\geq0$, so $H\geq u$. Also $H\geq c$. The maximum of $g_c(H)$ on $H\geq c$ is $8/(9c^2)$ at $H=3c/2$. Beyond this value $g_c$ decreases. Write $b=\sqrt{3c/2-1}$. For $s\leq-b$ one therefore has $g_c(H(s))\leq g_c(1+s^2)$ wherever $s\leq x_-$. For the rest use $8/(9c^2)$. Extending these nonnegative bounds to $s=0$ and using $x_0<a$ gives

$$
 L\leq U(c)=
 \frac{8}{9c^2}\left(ab+\frac{b^2}{2}\right)
 +6\int_b^\infty (a+t)\frac{1+t^2-c}{(1+t^2)^3}\,dt .
$$

Keeping the last integral gives the improvement over the elementary envelope in the proposal. Put $\theta=\arctan(1/b)$. The first and zeroth moments of the rational integrand, before multiplication by 6, are

$$
 \int_b^\infty \frac{t(1+t^2-c)}{(1+t^2)^3}\,dt=\frac{2}{9c},\qquad
 \int_b^\infty \frac{1+t^2-c}{(1+t^2)^3}\,dt=
 \frac{4-3c}{8}\theta+\frac{c-1}{4}\sin(2\theta)
                         -\frac{c}{32}\sin(4\theta).
$$

The first identity follows by substituting $1+t^2$. The second follows by substituting $t=\cot\theta$. The code computes $\sin(2\theta)=2b/(1+b^2)$ and $\sin(4\theta)=4b(b^2-1)/(1+b^2)^2$ algebraically. For $1\le c\le3$, it proves $U(c)<1.8762$ by subdividing into 976 verified intervals. It evaluates $\theta=\pi/4+\arctan((1-b)/(1+b))$ using the alternating Taylor series with an absolute first-omitted-term bound. Machin's identity $\pi/4=4\arctan(1/5)-\arctan(1/239)$ uses the same interval evaluation.

For $c\ge3$, $a\le\sqrt c$, $b\le5\sqrt c/4$, $b^2/2\le3c/4$ and $a/b\le5/6$. The first term in $U$ is at most $16/(9c)$. For $t\ge b$, replace $a+t$ by $(1+a/b)t$ in the nonnegative integral. Its contribution is at most $22/(9c)$. Thus $U(c)\le38/(9c)\le38/27<1.8762$. This proves the global bound independently of uniqueness of a maximizing compliance.

## A validated solution at compliance two

For the lower bound fix $\eta=2$ and $R=40$. We solve the two pressure equations starting at the two infinite ends and check that their values at $x=0$ coincide for some flux in

$$
 c\in [1.9765845,\ 1.9765855].
$$

For $1\le c\le2$, the left tail is the fixed point of $P(x)=\int_{-\infty}^x g_c(1+s^2+2P(s))\,ds$. The right tail uses $P(x)=-\int_x^\infty g_c(1+s^2+2P(s))\,ds$. Each map preserves the closed ball $\|P\|_\infty\le3/R^3$ of continuous bounded functions on its tail. Indeed $s^2\le H\le s^2+2$ there, and $0\le g_c(H)\le6/|s|^4$. The absolute Lipschitz constant of the integrand in $P$ is at most $42/|s|^6$, as follows from $2|g'_c(H)|=12|3c-2H|/H^4$. The integral map therefore has contraction constant at most $42/(5R^5)<1$. The fixed points exist uniquely and depend continuously on $c$. On both tails,

$$
 6|s|^{-4}(1-6/s^2)\ \leq\ g_c(H)\ \leq\ 6|s|^{-4}.
$$

For the lower bound use $(1+h)^{-2}\ge1-2h$ with $h=2/s^2$ and use $c/H^3\le 2/|s|^6$. Integrating gives the initial enclosure $2/R^3-36/(5R^5)\le |P(\pm R)|\le2/R^3$, with positive sign on the left and negative on the right.

At either trial value of $c$, integrate from $-R$ or $R$ to zero in dyadic steps of absolute length $1/1024$. For a step of signed length $h$ and initial pressure interval $I$, first enclose $P$ on the step in $I+[-8|h|,8|h|]$. The program checks $H>0$ and $|P'|<8$ throughout that rectangle. This strict inequality prevents a first exit. At each initial endpoint the code then applies Taylor's theorem through second order, bounding the third derivative on the rectangle. With $v=2x+2g_c(H)$ the derivatives used are

$$
 P''=g'_c(H)v,\qquad P'''=g''_c(H)v^2+g'_c(H)(2+2P''),\qquad
 g'_c(H)=\frac{6(3c-2H)}{H^4},\qquad
 g''_c(H)=\frac{36(H-2c)}{H^5}.
$$

Uniqueness of the scalar pressure initial-value problem preserves order in the initial pressure in either time direction. Thus the two endpoint images enclose the entire one-step image. The validated positive gaps also ensure continuation until zero.

For $c_2>c_1$, subtract the two pressure equations. Their difference $y=P_2-P_1$ satisfies $y'=A(x)y-6(c_2-c_1)/H_1^3$, with $A$ a divided difference in the pressure argument at fixed $c_2$. It is continuous on positive-gap compact pieces and integrable on the tails since $A=O(|x|^{-6})$. An integrating factor then shows that the solution from the left strictly decreases with $c$ and the solution from the right strictly increases with $c$. For every intermediate flux the shot stays between the two endpoint shots. In particular the validated rectangles and the order bounds keep these intermediate solutions away from zero gap. Both shots consequently extend to zero and depend continuously on $c$ there. The verifier checks that left minus right is strictly positive at the lower trial flux and strictly negative at the upper one. The intermediate value theorem gives a match, and the same difference equation proves its uniqueness. Any other whole-line positive-gap solution at this compliance would have the same vanishing tails. Integrating the difference equation over the whole line rules out a different flux. For equal flux the difference solves its homogeneous equation and vanishes identically.

## From pressure values to lift

Integration gives $\int H'P'=0$, since $g_c(H)\,dH$ has primitive $-6/H+3c/H^2$ and $H\to\infty$ at both ends. Substitution of $H'=2x+\eta P'$ and integration by parts yield

$$
 L=\frac{\eta}{2}\int_{\mathbb R}(P')^2\,dx .
$$

At $\eta=2$ the prefactor is one. Enclose the matched pressure at every spacing $d=1/64$ using both trial fluxes. The value at zero belongs to the intersection of the left and right enclosures. Cauchy–Schwarz on each finite panel gives $\int (P')^2\ge(\Delta P)^2/d$. Summing the outward-rounded lower bounds gives the rational lower bound $9344240942482141/18014398509481984>0.51870$.

There is also an upper estimate at this single compliance. On a panel where $|P''|\le M$,

$$
 \int (P')^2\le (\Delta P)^2/d+d^3 M^2/12 .
$$

Indeed the residual after subtracting $(\Delta P)^2/d$ is $(2d)^{-1}\iint(P'(s)-P'(t))^2\,ds\,dt$, bounded by integrating $M^2(s-t)^2$. The code checks $|P'|<8$ on a coarse panel rectangle, uses the integral equation once to tighten it, and bounds $P''$ there. The two omitted tails add at most $72/(7R^7)$ by $|P'|\le 6/|x|^4$. The rational upper bound is $299163026855348487/576460752303423488<0.51897$.

A separate floating-point check integrated pressure itself and its squared derivative with fourth-order Runge–Kutta shooting from both sides. At radius 30 and 4,800 steps per half-line it gave $c=1.976584975$ and $L(2)=0.518826614$ by either integral. A direct Simpson quadrature of the global rational tail, after substituting $v=1/t$, gave a sampled envelope maximum of 1.876128 near $c=1.16675$. The interval bounds above use integer arithmetic.

## Reproduction

Run the supplied Python program in isolated mode with Python 3.12. It uses the standard library. Interval endpoints are integers in units of $2^{-60}$. Every product, quotient, square and square root rounds outward using integer arithmetic. All Taylor bounds, flux comparisons and endpoint claims use these integer enclosures. The global proof bounds every positive compliance directly, without needing to locate the maximizing value. The fixed-compliance calculation supplies the lower endpoint of the claimed supremum interval.
