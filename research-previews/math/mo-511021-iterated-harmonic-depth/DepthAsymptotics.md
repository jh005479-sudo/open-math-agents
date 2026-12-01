# The depth asymptotics of iterated harmonic constants

Butterfly asks whether the constant term in an iterated harmonic sum tends to one as the number of iterations grows. It does. Write $C_r$ for the constant at depth $r$, with $r=0$ corresponding to Euler's constant. The first correction is
$$
  1-C_r\sim\frac{1}{2(r+2)^2}.
$$
There is a hierarchy of smaller corrections. Fix $m\ge1$ and use the question's recurrence $M_{0,n}=n+1$, $M_{r+1,n}=M_{r,n}\sum_{p=0}^n M_{r,p}^{-1}$. Set $h(x)=-\log(1-x)-x$. Then
$$
1-C_r-\sum_{n=1}^{m-1}h(M_{r,n}^{-1})\sim
\frac{1}{2M_{r,m}^2},
\qquad
M_{r,m}\sim r\log r\log^{[2]}r\cdots\log^{[m-1]}r.
$$
The product of logarithms is empty for $m=1$. Each additional column supplies the next correction, with the same coefficient $1/2$.

Ash, Ash, Ash and Plaza proved existence of the fixed-depth constants in their study of iterated harmonic numbers. In the source discussion Nolord suggested the limit one and identified an interchange of limits as the obstacle. Conrad established the first-column formula $M_{r,1}=r+2$ and a product lower bound in Butterfly's earlier question about the diagonal series. The Other Terry also observed column monotonicity there. Julian Ibarz's earlier Left to Solve proof establishes the registered limit and obtains $0\le 1-C_r\le1/(r+1)$. This supplement sharpens that bound. The proof uses two exact telescoping identities. It supplies a convergent positive series for $1-C_r$, the high-depth correction of every fixed order, and a growing-depth strengthening of the diagonal lower bound. [Source question](https://mathoverflow.net/questions/511021) · [Ash, Ash, Ash and Plaza, *Iterated harmonic numbers*](https://arxiv.org/abs/2303.02832) · [Conrad's diagonal-series argument](https://mathoverflow.net/a/509777) · [Julian Ibarz's earlier registered proof](https://github.com/lefttosolve2/open-math-agents/pull/141584)

## The row identity

Write $a_{r,n}=1/M_{r,n}$ and $S_r(N)=\sum_{n=0}^{N-1}a_{r,n}$. All terms are positive and $M_{r,0}=1$. For $n\ge1$,
$$
M_{r+1,n}=M_{r,n}S_r(n)+1\ge M_{r,n}+1,
\qquad M_{r,n}\ge n+1+r.
$$
Thus $a_{r,n}\le1/2$ for $n\ge1$. The recurrence also gives
$$
1-a_{r+1,n}=S_r(n)/S_r(n+1).
$$
Taking logarithms and summing from $n=1$ to $N-1$ gives
$$
S_{r+1}(N)-\log S_r(N)=1-\sum_{n=1}^{N-1}h(a_{r+1,n}).
$$
In fact $0\le h(x)\le 2x^2$ on $0\le x\le1/2$, by integrating $h'(x)=x/(1-x)$. The right side has an absolutely convergent limit. The ordinary harmonic asymptotic starts an induction. If $S_r(N)-\log^{[r+1]}N$ has a finite limit, then $S_r(N)/\log^{[r+1]}N\to1$ and their logarithms differ by $o(1)$. Consequently the constants in the question exist and satisfy, for $r\ge1$,
$$
  C_r=1-\sum_{n=1}^\infty h(a_{r,n}).
$$
For each $n\ge1$ the summand tends to zero as $r\to\infty$ and it is bounded by $2/(n+1)^2$. Dominated convergence gives $C_r\to1$. Moreover every $C_r<1$ and $C_{r+1}>C_r$ for $r\ge1$, since each reciprocal decreases strictly with $r$ and $h$ increases strictly on $(0,1/2]$.

## The column identity

Let $Q_{r,n}=M_{r,n+1}/M_{r,n}$. Subtracting the adjacent partial sums in the recurrence yields
$$
Q_{r+1,n}-Q_{r,n}=1/M_{r+1,n}.
$$
In particular $Q_{r,0}=r+2$. Dividing that difference by $Q_{r+1,n}$ gives $1-Q_{r,n}/Q_{r+1,n}=a_{r+1,n+1}$. The same logarithmic calculation, now in the depth variable, gives
$$
Q_{r,n+1}-\log Q_{r,n}
= Q_{0,n+1}-\log Q_{0,n}
-\sum_{j=1}^{r}h(a_{j,n+1}).
$$
The sum converges as $r\to\infty$ by the bound $h(a_{j,n+1})\le 2/(j+1)^2$. Hence $Q_{r,n}$ tends to infinity for each $n$, by induction starting with $r+2$. In fact there are finite constants $b_n$ with
$$
Q_{r,n}=\log^{[n]}r+b_n+o(1),
\qquad \log^{[0]}r=r.
$$
For the induction step the logarithms of $Q_{r,n}$ and $\log^{[n]}r$ differ by $o(1)$, and the column identity supplies the new additive constant. Multiplying the first $m$ ratios proves the stated asymptotic for $M_{r,m}$.

## Isolation of the first omitted term

For $1\le m\le n$, the ratio $M_{r,m}/M_{r,n}$ decreases weakly with depth because its successive multiplier $S_r(m+1)/S_r(n+1)$ is at most one. Therefore
$$
 0<\frac{M_{r,m}}{M_{r,n}}\le\frac{m+1}{n+1}.
$$
Each row increases in $n$, directly by induction in the recurrence. For $n>m$ the same ratio is bounded by $1/Q_{r,m}$ and tends to zero. For $n=m$ it equals one. The Taylor estimate $|h(x)-x^2/2|\le2x^3$ for $0\le x\le1/2$ now gives
$$
 M_{r,m}^2h(a_{r,n})=
 \left(\frac{M_{r,m}}{M_{r,n}}\right)^2
 \frac{h(a_{r,n})}{a_{r,n}^2}
 \longrightarrow
 \begin{cases}
 1/2,&n=m,\\
 0,&n>m.
 \end{cases}
$$
For all $n\ge m$ the left side is at most $2(m+1)^2/(n+1)^2$. Dominated convergence in the tail of the exact row formula gives the assertion.

As a consequence for the linked diagonal series, fix $k\ge0$ and take $m=k+2$. The ratio bound gives $M_{n,n}\ge(n+1)M_{n,m}/(m+1)$ for $n\ge m$. Consequently
$$
 \frac{M_{n,n}}{n^2\prod_{j=1}^{k}\log^{[j]}n}\longrightarrow+\infty.
$$
The extra factor $\log^{[k+1]}n$ tends to infinity. This refines the quadratic bound used to prove convergence of the reciprocal diagonal series.

## A numerical enclosure for the first constant

The decimal approximation in the question differs from the value obtained by bounding the positive tail of the row identity. The companion script gives
$$
 0.8871185746016597 < C_1 < 0.8871185746016630.
$$
This determines the rounded value $0.88711857460166$ to fourteen decimal places. The logarithm of a partial harmonic sum supplies an efficient way of evaluating the constant. A closed form in classical constants remains a separate question.

Set $N=10^6$, $H=H_N$ and $L(x)=H+\log(x/N)$. The finite value $A_N=\sum_{k=1}^N 1/(kH_k)-\log H$ exceeds $C_1$ by $T=\sum_{k>N}h(1/(kH_k))$. For $k>N$, integration of $1/x$ gives $L(k)-1/N\le H_k\le L(k)$. In fact the lower bound $H+\log((k+1)/(N+1))$ differs from $L(k)$ by at most $\log(1+1/N)$. For $0\le x<1$, the log series gives $x^2/2\le h(x)\le x^2/(2(1-x))$. Put $u=1/(NH)$ and
$$
 I(B)=\frac1{2N}\int_0^\infty\frac{e^{-v}}{(B+v)^2}\,dv
     =\int_N^\infty\frac{dx}{2x^2(B+\log(x/N))^2}.
$$
Comparing the decreasing summands with their integrals bounds the entire infinite remainder by
$$
 I(H)-\frac{1}{2N^2H^2}\le T\le \frac{I(H-1/N)}{1-u}.
$$
The integrand in the first form of $I(B)$ is convex for $B>0$. On $[0,32]$ its midpoint sum on a grid of step $1/1024$ bounds the integral below, and its trapezoid sum bounds it above. The remaining integral is at most $e^{-32}/B^2$, before the factor $1/(2N)$. [ConstantEnclosure.py](ConstantEnclosure.py) implements these inequalities with outward-rounded 42-digit decimal operations. Each evaluation of an exponential or logarithm is correctly rounded to nearest by the standard library and then widened by one representable number in the required direction.
