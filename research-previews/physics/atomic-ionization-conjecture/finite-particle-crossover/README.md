# Joint particle-number and large-weight asymptotics of the Coulomb configuration constant

For $N\ge3$ let $\alpha_{N,s}$ denote the infimum of the classical weighted Coulomb quotient in Hundertmark, Pattakos and Schulz, equation (3.9). With the natural logarithm, set $L=\log s$. Uniformly in all integers $N\ge3$ as $s\to\infty$,
\[
\boxed{\quad
 \alpha_{N,s}=\frac12+\frac{\tfrac32L+\min\{\log N,\tfrac32L\}}{4s}
      +O\!\left(\frac{\log L}{s}\right).\quad}                         \tag{1}
\]
For fixed $N\ge3$ the coefficient of $(\log s)/s$ is $3/8$. If $N=s^{\gamma+o(1)}$, it is $3/8+\min(\gamma,3/2)/4$. Beyond particle number $s^{3/2}$ in this logarithmic comparison the coefficient equals the continuum value $3/4$. HPS already give $\alpha_{2,s}=1/2$. Their large-$N$ limit for each fixed $s\ge2$ transfers (1) to a quantitative $O((\log\log s)/s)$ remainder for the unrestricted mean-field constant. These are classical configuration constants in the excess-charge method. The number of bound electrons of a quantum atom remains a separate question. [HPS, (3.9), Lemmas 3.2–3.3 and Remark 5.6](https://arxiv.org/html/2504.18487v1) · [Continuum argument](https://github.com/jh005479-sudo/open-math-agents/tree/bf9bfb648c7386b0c4de279120ae34b2ae1bb8dd/research-previews/physics/atomic-ionization-conjecture/large-weight-asymptotic)

## Pair law without replacement

For distinct points $x_i\in\mathbb R^3$, let $r_i=|x_i|$, $p_i=r_i^{s-1}/\sum_j r_j^{s-1}$. Write $\mu$ for the uniform law on the labels and $\nu$ for the $p_i$ law. Draw $i$ according to $\nu$, then choose $j$ uniformly among the other $N-1$ labels. Let $\pi$ be this ordered pair law. The configuration quotient is
\[
 Q=\mathbb E_\pi w_s(x_i,x_j),\qquad
 w_s(x,y)=\frac{r^s+t^s}{(r^{s-1}+t^{s-1})|x-y|},\quad r=|x|,\ t=|y|.
\]
This follows by summing the two orders of each pair. A possible point at the origin has $p_i=0$. The expression for $w_s$ extends there with value one if the other point is nonzero. The denominator of the configuration quotient is positive.

For $s\ge2$ and $\Delta=|\log(r/t)|$ we will use
\[
 w_s-\tfrac12\ge\tfrac12\tanh((s-1)\Delta/2)\tanh(\Delta/2),
 \qquad w_s-\tfrac12\ge\frac{|x+y|^2}{4(r+t)^2}.                    \tag{2}
\]
The first is obtained by bounding the distance by $r+t$; either inequality also holds when a radius vanishes by continuity. For the second, $w_s\ge(r^2+t^2)/[(r+t)|x-y|]$ since increasing $s$ weights the larger radius more. Put $D=|x-y|/(r+t)\le1$ and $h=(r-t)/(r+t)$. Then $w_s\ge(1+h^2)/(2D)$, $|x+y|^2/(r+t)^2=1+h^2-D^2$, and $2(1+h^2-D)-(1+h^2-D^2)=(1-D)^2+h^2\ge0$.

## Two uniform upper constructions

For $N\le s^{3/2}$ place one point at the north pole of the unit sphere. Place the other $m=N-1$ points on the sphere of radius
\[
 r=\exp[-(\log m+\tfrac32L)/(s-1)] .
\]
Choose their directions independently and uniformly in the cap about the south pole of area fraction $1/s$. The exceptional collision event has probability zero. The inverse-chord self integral of a probability uniformly distributed on that cap is at most $\sqrt{s}$ by the layer-cake argument in the continuum proof: among sets of the prescribed area the cap centered at the evaluation point maximizes the integral, and full-sphere chord lengths have density $z/2$ on $[0,2]$. At radius $r$ this bound becomes $\sqrt{s}/r$. Each distance to the north-pole point is at least $1+r(1-2/s)$.

The denominator is $m(1+m r^{s-1})$ and the expected numerator is at most
\[
 \frac{m(1+r^s)}{1+r(1-2/s)}+m(m-1)r^{s-1}\sqrt{s}.
\]
At least the infimum is bounded by this expectation divided by the fixed denominator. Since $m r^{s-1}=s^{-3/2}$, the second term contributes $O(1/s)$. The first contributes at most $(1+r)^{-1}+O(1/s)$. Uniformly for $m\le s^{3/2}$, put $v=(\log m+\tfrac32 L)/(s-1)=O(L/s)$. Then $1/(1+e^{-v})=1/2+v/4+O(v^2)$, giving the upper side of (1) with error $O(1/s)$. Replacing $\log m$ by $\log N$ costs $O(1/s)$.

For $N>s^{3/2}$ use HPS Lemma 3.3, $\alpha_{N,s}\le\beta_s$, and the explicit continuum two-cap construction (4) in the linked companion. With $\alpha=1/s$, $u=s^{-3/2}$, $r=s^{-3/(s-1)}$ its right side is $1/2+3L/(4s)+O(1/s)$. The constants are independent of $N$.

There is also an explicit deterministic placement at every $N$, including above the crossover. A cap for $m'$ distinct points can be populated using the first $m'$ sites of a centered $k\times k$ square grid, $k=\lceil\sqrt{m'}\rceil$, spacing $1/(k\sqrt{s})$. Map the grid by inverse stereographic projection to a unit sphere about the south pole, or reflect it for a north cap. The planar vectors have squared length at most $1/(2s)$, so all directions have axial coordinate of magnitude at least $1-2/s$. The chord between the images of $z,z'$ is $2|z-z'|/\sqrt{(1+|z|^2)(1+|z'|^2)}\ge |z-z'|$ for $s\ge2$. At each grid site at most $8\ell$ other sites have maximum coordinate offset $\ell$. The sum of inverse chords over all ordered distinct pairs is thus at most $8m' k^2\sqrt{s}\le32(m')^2\sqrt{s}$. For $m'=1$ the sum vanishes. This estimate controls the true pair energy on the configuration, including incomplete square grids.

In the small-$N$ construction above this deterministic estimate replaces the expected inner-shell contribution by at most $32m^2r^{s-1}\sqrt{s}$, again contributing $O(1/s)$ to $Q$. When $N>s^{3/2}$, put $k=\lfloor Ns^{-3/2}\rfloor\ge1$ on an outer north grid and $m=N-k$ on an inner south grid. Choose $r^{s-1}=(k/m)^2$. The denominator is $(N-1)(k+m r^{s-1})$. The combined same-side cost in the numerator is at most $32(k^2+m^2r^{s-1})\sqrt{s}$. After normalization this is $O((k/N)\sqrt{s})=O(1/s)$. Cross pairs have distance at least $(1+r)(1-2/s)$. Their normalized cost is at most $(1+r^s)/[(1+r)(1-2/s)]$, using $m\le N-1$ and $k+m r^{s-1}\ge k$. Since $Ns^{-3/2}/2\le k\le Ns^{-3/2}$ and $m/N=1-O(s^{-3/2})$, one has $\log(m/k)=\tfrac32 L+O(1)$ and $r^s=O(s^{-3})$. This gives the claimed continuum-regime upper bound with the same uniform error.

## Lower bound at all particle numbers

It suffices to consider a configuration within $1/s$ of its infimum. Its excess $e=Q-1/2$ lies between zero and $C L/s$, with an absolute $C$ from the upper bound. Put $\eta=L\sqrt{L/s}$. The second inequality in (2) yields
\[
 \pi\{ |x_i+x_j|>\eta(r_i+r_j)\}\le4e/\eta^2=O(L^{-2})=:\delta .
\]
Choose $i_0$ from the positive-weight labels whose conditional bad fraction is at most $2\delta$. Set $R=|x_{i_0}|>0$. For every good pair with first point $x_{i_0}$, the second point lies in $B_0$, the ball of radius $3\eta R$ about $-x_{i_0}$: first use $|y|\le(1+\eta)R/(1-\eta)$. Hence $\mu(B_0)\ge(1-1/N)(1-2\delta)$. If $y\in B_0$ and $(x,y)$ is good, the same norm-ratio estimate gives $|x+y|\le3\eta|y|$ and $|x-x_{i_0}|\le8\eta R$ for large $s$.

Let $A,B$ be the balls of radius $8\eta R$ about $x_{i_0},-x_{i_0}$, respectively. They are disjoint for sufficiently large $s$. For any label, the probability of the second law landing in $B_0$ given that first label is at least $(\mu(B_0)-1/N)/(1-1/N)\ge1/3$ for large $s$, uniformly because $N\ge3$. Thus $\nu(A^c)\le3\delta$. We also know $\mu(B)\ge(1-1/N)(1-2\delta)$. Conditional on a first point in $A$, every label in $B$ is eligible as a second point. Therefore $\pi(A\times B)\ge1-O(\delta)$, including when $N$ stays fixed.

For either one of the two balls $E=A,B$, a pair inside $E$ has $w_s-1/2\ge1/(32\eta)$ for large $s$, since the distance is at most $16\eta R$ and the smaller radius at least $(1-8\eta)R$. The exact same-ball probability is
\[
 \pi(E\times E)=\nu(E)\frac{\mu(E)-1/N}{1-1/N}
\]
when $E$ is nonempty. Applying this to each ball gives, with absolute constants,
\[
 \mu(A)\le 1/N+O(b),\qquad \nu(B)\le O(b),\qquad
 b=\eta L/s=L^{5/2}s^{-3/2}.                                       \tag{3}
\]
For the first inequality use $\nu(A)\ge1-O(\delta)$. For the second use $\mu(B)-1/N\ge 1/4$ for large $s$ uniformly over $N\ge3$.

The likelihood ratio on labels is $f_i=Np_i$. Put $H=\min(N,s^{3/2})/L^5$ and $J=L^5s^{-3/2}$. By (3),
\[
 \nu(A\cap\{f<H\})\le H\mu(A)=O(L^{-5/2}),\qquad
 \mu(B\cap\{f>J\})\le \nu(B)/J=O(L^{-5/2}).
\]
The second marginal of $\pi$ is bounded by $N/(N-1)\le3/2$ times $\mu$. Thus with $\pi$-probability $1-O(L^{-2})$, both points are in their respective balls and $f_i\ge H$, $f_j\le J$. These balls have positive radii bounded away from zero relative to $R$. On this event,
\[
 \log(r_i/r_j)\ge\frac{\log(H/J)}{s-1}
 =\frac{\tfrac32L+\min(\log N,\tfrac32L)-10\log L}{s-1}.
\]
Writing $W=\log(H/J)$, uniformly $L\le W\le3L$ for large $s$. The radial bound (2) on this event becomes $\frac12\tanh(W/2)\tanh(W/(2(s-1)))$. Since $1-\tanh(W/2)=O(e^{-W})$ and $\tanh z=z+O(z^3)$ at zero, this is $W/(4s)+O(1/s)$ uniformly. The bad mass costs at most $O(L^{-2}L/s)$ in this lower bound, since $w_s-1/2\ge0$ everywhere. This proves (1) with the stated uniform error.

## Replay

Run `python3 -B check.py` with Python 3.8 or newer. The standard-library checker enumerates 3,048 finite-subset probabilities under the actual ordered law and 2,848 individual grid chords. For $s=9$ it encloses the exact energies of the explicit constructions at $N=3,8,27,28,60$, on both sides of the crossover $s^{3/2}=27$. The algebraic shell radii are enclosed by rational bisection and reciprocal square roots by directed integer rounding. These are trial energies. The proof of the limiting infimum is analytical.

`Distinct.lean` in Lean 4.33.1 with mathlib `0df444a360eaa60ab8c11dca51a86af692955474` checks three supporting lemmas: the same-set sum with the diagonal removed, the second-marginal numerator, and the uniform inner-ball margin down to $N=3$. The axioms reported are `propext`, `Classical.choice`, and `Quot.sound`.
