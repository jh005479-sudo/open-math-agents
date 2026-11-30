# An upper bound for the entropy of the classical real Hénon map

For $H(x,y)=(1+y-7x^2/5,3x/10)$, let $K$ consist of the points with bounded two-sided orbit. With natural logarithms, the topological entropy per iteration satisfies

$$
\boxed{0.46469\ \le h_{\rm top}(H|_K)\ \le 0.657.}
$$

The lower endpoint is the rigorous result of Newhouse, Berz, Grote and Makino. The new calculation addresses the upper endpoint. Its domain contains every bounded real orbit, including ones outside an observed attracting set. The resulting upper bound is strictly below $\log 2$. The exact entropy remains open. The Banff problem list describes the obstruction to obtaining a quantitative upper bound. Anikushin and Romanov develop enclosure graphs and adapted metrics for upper estimates on volume growth. Our certificate uses a constant metric, exact bounds on overlapping three-step derivatives, and separate treatment of the isolated negative-coordinate components. [Newhouse et al., primary lower-bound paper](https://www.bmtdynamics.org/pub/papers/HenonEntExp07/HenonEntExp07.pdf), [Banff problem list, §7.2.1](https://amj.math.stonybrook.edu/html-articles/Files-2015-2024/23-70/index.html), [Anikushin and Romanov, §§2, 7](https://arxiv.org/abs/2503.11150)

## All bounded orbits lie inside the grid

Conjugate by the invertible linear map $(x,y)\mapsto(x,10y/3)$. In the new coordinates the orbit has states $(x_t,x_{t-1})$ and the map is

$$
T(u,v)=(1+3v/10-7u^2/5,u).
$$

For any bounded two-sided orbit, put $M=\sup_{t\in\mathbb Z}|x_t|$. The recurrence implies $7M^2/5\le1+13M/10$, hence $M\le10/7<3/2$. Thus the full bounded set is the intersection of all forward and backward images of the closed square $[-3/2,3/2]^2$, and is compact.

Set $Q=512$ and let $I_i=[i/Q,(i+1)/Q]$. The grid has $1536^2$ squares $I_i\times I_j$. An orbit in square $(i,j)$ can move only to $(k,i)$ when we use the same deterministic interval assignment for each occurrence of a scalar coordinate. Choose the interval with index $\lfloor Qx\rfloor$ at boundaries. All orbit points lie strictly inside the outer square. The first image coordinate times $Q$ has exact minimum and maximum

$$
\ell=Q+3j/10-7\max(i^2,(i+1)^2)/(5Q),\qquad
u=Q+3(j+1)/10-7\min(i^2,(i+1)^2)/(5Q).
$$

Every integer interval $[k,k+1]$ meeting $[\ell,u]$ is retained, including endpoint contacts. Since zero is a grid boundary, the minimum of the square on any interval is attained at an endpoint. The graph therefore contains the itinerary of every orbit in $K$. The code removes vertices having no incoming or no outgoing edge until the set stabilizes. Inductively, no vertex on a two-sided itinerary is lost.

The verifier finds three strongly connected components containing a directed cycle. Their sizes are $22999,1,1$. For an invariant probability measure, almost every itinerary stays within one such component for all time. To see this, the components of a finite directed graph form a directed acyclic graph. A trajectory can cross between components only a bounded number of times. Invariance makes the expectation of the number of crossings in $n$ steps equal to $n$ times the one-step crossing probability. That probability must be zero. Countably many time shifts prove the claim, and ergodicity puts the measure within a single component. This argument allows both the outer graph's extra edges and the discontinuities of the interval assignment.

In each of the two one-square components, the code verifies that $x_t\le-1$ for any orbit staying in that square. There is at most one two-sided orbit staying there. Indeed, if $x_t$ and $x'_t$ are two such sequences and $D=\sup_t|x_t-x'_t|$, subtraction gives

$$
\tfrac75|x_t+x'_t|\,|x_t-x'_t|\le |x_{t+1}-x'_{t+1}|+\tfrac3{10}|x_{t-1}-x'_{t-1}|.
$$

Taking suprema yields $14D/5\le13D/10$, hence $D=0$. Shifting the unique orbit by one step gives the same sequence, so it is a fixed point. Any invariant measure in either square has zero entropy.

## Exact weights for a three-step derivative

The one-step derivative at $(x,v)$ and the constant change of tangent coordinates are

$$
J(x)=\begin{pmatrix} -14x/5&3/10\\1&0\end{pmatrix},\qquad S=\operatorname{diag}(1,\sqrt{3/10}).
$$

A graph edge $(i,j)\to(k,i)$ covers $x_{t-1}\in I_j$, $x_t\in I_i$, $x_{t+1}\in I_k$. Let $A=J(x_{t+1})J(x_t)J(x_{t-1})$. This is $DT^3$ at time $t-1$. Measure its operator norm in the metric $\|v\|=\|Sv\|_2$, so that $\|A\|\le\|SAS^{-1}\|_{\rm F}$. Each entry of $A$ is affine in each of the three input variables separately. With the other two fixed, a norm of this affine matrix is convex. Taking the two endpoints successively in all three variables bounds the norm on the entire box by its maximum at the eight corners. This enclosure remains valid even when the chosen corner triple does not form a true orbit.

At a grid endpoint $r/Q$, the numerator matrix of $J(r/Q)$ over $d=10Q$ is $\left(\begin{smallmatrix}-28r&3Q\\10Q&0\end{smallmatrix}\right)$. Write the triple product as $A=d^{-3}\left(\begin{smallmatrix}a&b\\c&e\end{smallmatrix}\right)$. Its squared Frobenius norm in the new tangent coordinates is

$$
\|SAS^{-1}\|_{\rm F}^2=\frac{30(a^2+e^2)+100b^2+9c^2}{30d^6} .
$$

The code takes the maximum integer numerator $U$ over the eight corners, with common denominator $V=30d^6$. It then finds an integer $m$ such that $U\le V\exp(6m/1024)$. This proves $\frac13\log\|A\|\le m/1024$. For the comparison, it rounds down $V\sum_{j=0}^{31}(6m/1024)^j/j!$ to an integer. Taylor's theorem with Lagrange remainder gives a lower bound for the exponential for every real argument since the first omitted power is even. The threshold table is checked to be strictly increasing. All 70,243 edges in the large component receive a weight this way.

## From the graph to topological entropy

Let $r=657/1000$. The verifier constructs an integer potential $P$ on the vertices of the large component and checks every edge $v\to w$ of integer weight $m$ satisfies

$$
1000m+P(w)-P(v)\le657\cdot1024 .\tag{1}
$$

Only the final edge inequalities matter. A monotone iteration starting from zero finds the potential in ten passes. For any invariant measure supported on orbits coded in this component, the expectation of $P(w)-P(v)$ is zero. Time invariance and the three-step derivative bound therefore imply

$$
\tfrac13\int \log\|DT^3(z)\|\,d\mu(z)\le r .\tag{2}
$$

The one-step shift between the derivative's starting point and the source vertex does not change the integral. The norm is the fixed tangent norm above.

For any ergodic invariant probability measure in this component, subadditivity of $\log\|DT^n\|$ gives the largest Lyapunov exponent $\lambda_1=\inf_{n\ge1} n^{-1}\int\log\|DT^n\|\,d\mu$. The derivative and its inverse are bounded on the compact set. Taking $n=3$ in (2) gives $\lambda_1\le r$. The two exponents satisfy $\lambda_1+\lambda_2=\log(3/10)<0$ because the determinant is constant. There is at most one positive exponent. Ruelle's inequality yields $h_\mu(T)\le\max(0,\lambda_1)\le r$. For the compact-manifold formulation one may multiply the coordinate expression for $T$ by a smooth cutoff equal to one on a neighborhood of $K$ and extend the resulting map on a larger flat torus. This preserves the measure, the derivative on $K$ and its metric entropy. The small components were settled separately. The variational principle for the continuous map on the compact invariant set, together with ergodic decomposition, now gives $h_{\rm top}(T|_K)\le r$. Linear conjugacy transfers this to $H$. [Kingman, subadditive ergodic theorem](https://www.cmat.edu.uy/~lessa/tesis/Kingman.pdf), [Ruelle, entropy inequality](https://www.ihes.fr/~ruelle/PUBLICATIONS/%5B51%5D.pdf)

## Replay

Run `python3 -I run.py`. The checker reconstructs the full box graph, identifies recurrent components, derives all derivative bounds and verifies the potential by integer arithmetic. Its final output gives both endpoints as exact rationals. No orbit data or optimized vector is loaded. The lower endpoint is imported from the cited rigorous lower-bound theorem.
