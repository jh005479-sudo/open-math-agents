# Arbitrarily correlated candidate directions near maximal entanglement

**For $1/2<p\le18/35$, the hemisphere-response protocol fails even if the two candidate directions have an arbitrary joint law.** Alice can choose the index and her outcome using her setting and arbitrary shared or private randomness. The candidate pair itself is drawn independently of the settings. Bob's response to his axis $y$ and the selected direction $\lambda$ is $\operatorname{sign}(y\cdot\lambda)$, with arbitrary measurable tie handling. The unrestricted one-bit question allows other response functions. The independent-candidate obstruction in the accompanying manuscript reaches the larger interval $1/2<p\le3/5$. [Definitions, hemisphere-response uniqueness and independent case](../README.md)

Use the notation of that manuscript, with $C=2p-1$, $s=\sqrt{1-C^2}$, $D=\operatorname{diag}(s,s,1)$, and $\eta$ the uniform probability measure on the northern hemisphere. The steering masses on the two hemispheres have densities $q_x$ in the south and $q_x+2Cz$ in the north in antipodal coordinates, where $q_x=(|x\cdot D\lambda|-Cz)_+$ and $z=\lambda_z\ge0$. The southern envelope is $m=\sqrt{s^2+C^2z^2}-Cz$.

## Labeling the pair and bounding its northern marginal

No point of the joint support can have two strictly southern components. If it did, a measurement $x$ perpendicular to both transformed directions would put open neighborhoods of both components in the southern zero set. The pair visits their product with positive probability. This argument uses the support of the joint distribution directly.

On the event of exactly one strictly southern component, denote its antipode by $S$, and the other, closed-northern component by $N$. Write $J$ for the resulting joint subprobability in northern coordinates. The complementary event, of probability $b$, has two closed-northern components and includes any possible pairs with no strictly southern member. The marginal $J_S$ dominates $m\,d\eta$, since it must supply every southern steering law. Supremizing the density uses a countable dense set of settings as in the independent case. The chord bound on $m$ therefore gives
$$
 b\le C/2+2(1-s)/3.
$$
For the north the measure $J_N$ plus the two counting marginals on the complementary event dominates every northern steering law. Its density therefore dominates the envelope $m+2Cz\ge s$. The two extra counting marginals have total mass $2b$, so for $0<r<1$,
$$
 L=J\{z_N\le r\}\ge sr-2b\ge sr-C-4(1-s)/3. \tag{1}
$$
Moreover $J_N$ assigns zero mass to the equator. For each setting $x$, the event that $N$ is exactly equatorial and $S$ belongs to the open southern zero wedge forces selection into a target-null union. A countable dense set of settings covers every strictly southern point by such open wedges.

## Averaging the simultaneous zero wedges

Fix a northern Borel set $B$. At setting $x$, consider the event under $J$ that $N\in B$ and both directions satisfy $|x\cdot D\lambda_i|<Cz_i$. The target assigns zero mass to the southern wedge. On its northern wedge its density is $2Cz$. The probability of this event is consequently at most $2C\int_{B\cap\{|x\cdot D\lambda|<Cz\}} z\,d\eta$.

Average this inequality over uniform measurement directions $x$. Put $a_i=Cz_i/\|D\lambda_i\|\le C$ and take $C\le1/35$. For two unit axes, the probability of satisfying both strip constraints $|x\cdot u_i|<a_i$ is at least $2a_1a_2/\pi$. To see this, fix the radius of the projection of $x$ into their plane. The projection angle is then uniform. Modulo $\pi$, the two allowable sets are arcs whose lengths are fixed by the radius and the two widths. At every radius their intersection is minimized when their centers are antipodal on this circle: the attained intersection length is the maximum of zero and the sum of the lengths minus the circumference. This applies also if a strip gives the full circle. Antipodal arc centers here correspond to perpendicular physical axes. At perpendicular axes the projected coordinates have density $1/(2\pi\sqrt{1-u^2-v^2})$ on the unit disk. The rectangle of half-widths $a_1,a_2$ fits because $a_1^2+a_2^2<1$, and its mass is at least its area divided by $2\pi$. Parallel axes can use any plane containing both. A single strip has probability exactly $a_i$.

Substitution gives the following domination of measures on $N$:
$$
 \int_{N\in B}\frac{z_N z_S}{\|DN\|\,\|DS\|}\,dJ
 \ \le\ \pi\int_B\frac{z_N^2}{\|DN\|}\,d\eta .
$$
Multiply the measures by the nonnegative weight $\|DN\|/z_N$ on $z_N>0$, using bounded truncations followed by monotone convergence. The equator is null for both relevant marginals. Since $\|DS\|\le1$, this proves
$$
 \int_{N\in B}z_S\,dJ\le\pi\int_B z_N\,d\eta. \tag{2}
$$

## The vertical measurement contradicts (2)

At $x=e_z$ the two densities are $(1-C)z$ in the south and $(1+C)z$ in the north. If $z_N\le r$ and $z_S\le t$, the output must lie in one of those two latitude bands. Hence
$$
 J\{z_N\le r,\ z_S\le t\}\le (1+C)r^2/2+(1-C)t^2/2 .
$$
Integrate the complementary bound on $J\{z_N\le r,\ z_S>t\}$ from zero to any $T\in[0,1]$, and use (1). By the layer-cake identity and (2), a necessary condition is
$$
 \frac{\pi r^2}{2}\ge
 T\left(sr-C-\frac43(1-s)-\frac{1+C}{2}r^2\right)-\frac{1-C}{6}T^3 .
$$
Take $r=1/9$ and $T=2/5$. For every $0<C\le1/35$ one has $s>99959/100000$. Replacing $C$ by $1/35$ in the parentheses, $s$ by this lower bound, $1-C$ in the final subtraction by one and $\pi$ on the left by $22/7$ still leaves the right side larger by more than $1/6000$. This contradiction proves the stated exclusion. [Exact rational endpoint check](verify.py)
