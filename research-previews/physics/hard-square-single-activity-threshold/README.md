# Phase coexistence above activity 5.237 for the hard-square model

For the nearest-neighbor hard-core lattice gas on the infinite square lattice, at least two Gibbs measures exist whenever
$$
\lambda>(15803/10000)^4-1=5.2367474826266481.
$$
Blanca, Chen, Galvin, Randall and Tetali proved coexistence for $\lambda>5.3506$. We use their Peierls construction and bound the number of its actual interfaces more tightly. A finite calculation checks a uniform estimate for interfaces of **every sufficiently large length**. Whether there is a single transition separating all uniqueness activities from all coexistence activities remains open. [Problem proposal](https://github.com/lefttosolve2/open-math-agents/pull/145431) · [Blanca et al., §§3.1–3.4](https://academicweb.nd.edu/~dgalvin1/pdf/taxi_final.pdf) · [Journal publication](https://doi.org/10.1017/S0963548318000238)

## The interfaces being counted

We use the even exterior boundary condition from the paper. Complete an independent set $I$ by adjoining every odd site with no occupied neighbor, producing $I'$. Let $R$ be the component containing the central box $U_m$ in the union of the odd sites of $I'$ and their neighbors. For the configurations entering the Peierls estimate this component exists, is connected and is finite. The contour uses precisely those bonds $uv$ with $u\in R$ and $v$ in the unbounded component of its complement. Every such $u$ is even and every such $v$ is odd. The polygon $\Gamma$ passes through their midpoints. Lemmas 3.1–3.3 give a simple polygon around $U_m$ whose length is a multiple of four.

Two restrictions on a fragment of that polygon are important.

1. Call both endpoints of each crossed primal bond **touched**. Every touched even site can travel inside $R$ to any site of $U_m$, avoiding all touched odd sites. Every touched odd site can travel to infinity outside $R$, avoiding all touched even sites. In particular every touched site has an untouched neighbor. When $m$ is large, a path of either type can reach distance at least six, in the coordinates below, even if we inspect it only after an even number of primal steps. For the interior assertion use two widely separated sites of the same parity in $U_m$. Testing against just the sites touched by the fragment gives a necessary condition.
2. An **original unit plaquette** with two contour segments in it has its center on the interior side of both segments. To see this, use the edge-pairing rule of §3.1. A single segment joins the midpoints of perpendicular crossed bonds. Two segments in one plaquette use all four bonds, since at any crossed midpoint the polygon uses one segment in each incident plaquette. The two original even corners are then inside $R$ and both odd corners are outside. Case iv of the construction pairs the two bonds at each exterior odd corner. These two segments cut off those corners, leaving the center on the interior side. Consequently an original unit plaquette on the exterior side of a segment can occur there only once.

## Coordinates and turn words

Map an original point $(x,y)$ to $(x+y+1/2,x-y-1/2)$. The crossed midpoints become vertices of the ordinary unit grid. On this grid direct even rows east, odd rows west, even columns north and odd columns south. A face is indexed by its lower-left corner $(i,j)$. Faces with $i,j$ of opposite parity have original sites as centers. Faces with equal parities have original plaquette centers. Primal nearest-neighbor steps between sites become the four diagonal steps $(\pm1,\pm1)$.

The boundary arrows of the face for an even original site form a clockwise cycle, and those around an odd original site form a counterclockwise cycle. Each segment of $\Gamma$ joins midpoints around a common original corner. If that corner is even, it is inside; if odd, it is outside. Traversing the polygon with bounded interior on the right therefore follows the directed grid. The paper proves that the interface takes no consecutive turns (Lemma 3.9). Specifying the initial directed edge and the subsequent straight/turn bits determines the walk. We use the restrictions above on this particular polygon ensemble.

Any directed initial edge can be put in a chart where its tail is $(0,0)$ and the edge points east. In fact, at a tail $(a,b)$ first map $(x,y)$ to $((-1)^b(x-a),(-1)^a(y-b))$, then interchange the axes for an initially vertical edge. These are isomorphisms of the directed grid, and they preserve the two face types because a directed cycle around a face is intrinsic. A reflection can exchange the interior sides. We record one bit $p$, equal to one when the inside is on the right in the current chart.

After a straight step the next edge, viewed in the previous chart, runs east from $(1,0)$. Its chart map $(x,y)\mapsto(x-1,-y)$ reverses orientation. After a turn the next edge points south from $(1,0)$, with chart map $(x,y)\mapsto(-y,x-1)$ preserving orientation. Thus a straight decision switches $p$ and a turn retains $p$. Encode each decision by the four-letter symbol $2p+t$, with $t=0$ for straight and $t=1$ for turn. Any factor inherits exactly the phase obtained by this update. When constructing a factor in a fixed chart, geometric inside/outside is fixed by its initial phase throughout.

## Generating and checking forbidden factors

The verifier starts with the two words for consecutive turns. In increasing order of length up to 34, it follows the directed grid from the canonical east edge in both initial phases. It skips factors already excluded by a shorter forbidden word. For each new candidate, it checks vertex self-avoidance, the necessary untouched-neighbor condition, and the exterior-plaquette rule. It tries **all** possible six-edge continuations at each end, including their mutual avoidance. The backward continuation uses incoming arrows and respects the first turn of the factor. On the combined path, every touched site must be able to escape the coordinate box of radius six around it while avoiding all touched sites of the opposite primal parity.

For that last test, two successive primal diagonal steps go first to an opposite-parity site, then to a site of the starting parity. Only the intermediate site must be untouched. A straight six-step ray sometimes witnesses escape immediately. Otherwise a breadth-first search on the paired steps tests the whole box. Any path reaching coordinate displacement at least six in one coordinate succeeds. The preliminary one-neighbor test follows from this same connectivity. A rejected factor has no compatible padded fragment. Every sufficiently long physical contour supplies such padding for each of its factors, so it avoids every word in the dictionary. The Peierls argument lets $m$ grow, ensuring both adequate contour length and the required interior diameter.

Let $A$ give the two possible extensions of the finite suffix automaton that avoids this dictionary, with each forbidden transition removed. The state includes the current phase. The verifier finds positive integer weights $w$ and checks **each row** of
$$
10000(Aw)_i\le15803 w_i.
$$
It constructs its trial weights by integer rescaling. Only the displayed final integer comparisons are used as a certificate. Since $\mathbf1\le w$, induction bounds $A^n\mathbf1$ by $(15803/10000)^n w$ for every $n$. Omitted transitions can equivalently enter a dead state with weight and endpoint indicator zero. The automaton is allowed to accept additional paths and the count is an upper bound.

## Infinite-volume consequence

Write $r=15803/10000$. A contour of length $4\ell$ encloses the origin, so its initial grid point has $O(\ell^2)$ possible positions. The first directed edge, phase and endpoint weight contribute a uniform factor. The number of eligible contours is therefore at most $C\ell^2 r^{4\ell}$. In §3.2, equation (9), Blanca et al. bound the unfavorable-phase flow by four times the sum of the contour counts divided by $(1+\lambda)^\ell$ for $\ell\ge m/\sqrt2$. With our bound the series tail is at most
$$
4C\sum_{\ell\ge m/\sqrt2}\ell^2\left(\frac{r^4}{1+\lambda}\right)^\ell .
$$
When $1+\lambda>r^4$ this tends to zero as $m$ grows. Taking it below $1/3$ gives distinct even and odd boundary-condition Gibbs limits by the cited argument. The geometric restrictions concern the phase-separating polygons in this proof. The connective constant of general taxi walks is a separate quantity.

## Replay

Compile and run the standard-library C++17 verifier.

```sh
c++ -std=c++17 -O2 -Wall -Wextra -Werror check.cpp -o check
./check
```

The verified run generated 50,182 forbidden factors, constructed 338,974 trie states and checked 677,948 integer transfer rows. It took 50.28 seconds with 26.9 MiB maximum resident memory on the test machine. The certificate rebuilds its dictionary and weights from the stated geometry. It uses one thread and reads no external data. The accompanying Lean file proves the general transfer induction and the inequality on the geometric-series ratio. The lattice-to-automaton correspondence and the use of the published Peierls argument are proved in this manuscript. The Lean file checks with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
