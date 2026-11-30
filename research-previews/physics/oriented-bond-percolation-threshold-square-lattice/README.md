# A finite-drift lower bound for oriented bond percolation on the square lattice

For independent bonds oriented from $(r,t)$ to $(r\pm1,t+1)$, we obtain the enclosure

$$
\boxed{\frac{3193}{5000}=0.6386\ \leq\ p_c\ \leq\ \frac23.}
$$

The lower endpoint follows from an exhaustive integer calculation with a width-20 strengthened edge. It increases the $0.636893$ lower bound in Couronné's 2023 preprint by $0.001707$. Liggett's published upper endpoint appears explicitly in the publisher-deposited abstract. The value of $p_c$ remains undetermined. [Couronné](https://arxiv.org/abs/2308.11259), [Liggett's article](https://doi.org/10.1214/aoap/1177004698), [deposited abstract](https://api.crossref.org/works/10.1214/aoap/1177004698)

We use the strengthened oriented-percolation process of Belitsky and Ritchie, Definition 2.1. Their deterministic calculations reached width nine and yielded $0.63328$. Their Table 1 also gives simulation estimates for wider strips. Here a matrix-free calculation checks all $2^{20}=1,048,576$ states with a rigorous bound on the drift. [Belitsky and Ritchie](https://arxiv.org/abs/math/0412348)

## A finite criterion for extinction

Start with all even sites $r\leq0$ occupied at time zero. Given the occupied set in a time slice, first form every child reached by an open bond. Let $R'$ be the rightmost such child. Force all sites strictly more than $2m$ to its left to be occupied. The state is now the rightmost site and a mask of the next $m$ sites to its left. A half-line occupied outside the retained window gives infinitely many independent chances of a child, so the rightmost child exists almost surely. Coupling this process and ordinary percolation with the same bonds shows by induction that the strengthened set contains every site reached from the origin.

Let $R$ be the old rightmost site. Write $x_{-1}=0$, $x_0=1$, let $x_1,\ldots,x_m$ be the mask, and put $x_i=1$ for $i>m$. Number the prospective children $j=0,1,\ldots$ at locations $R+1-2j$. Conditional on the old state their indicators $Y_j$ are independent. Distinct children use disjoint incoming bonds, and their success probabilities are

$$
b_j=1-(1-p)^{x_{j-1}+x_j}.
$$

If $S$ is the first success, the displacement is $1-2S$ and the next mask is $(Y_{S+1},\ldots,Y_{S+m})$. For any real function $f$ on masks define
$$
(Tf)(x)=\mathbb E[1-2S+f(Y_{S+1},\ldots,Y_{S+m})\mid x].
$$
A uniform bound $Tf-f\leq-\varepsilon<0$ implies extinction. Indeed, the increments of $Z_t=R_t+f(X_t)$ have conditional mean at most $-\varepsilon$. They have uniformly bounded conditional second moments because $f$ is bounded and, from $j=m+2$ onward, the wait is geometric with constant success probability $B=1-(1-p)^2$. Subtracting the conditional means from the increments gives martingale differences. The sum $M_t$ of these differences has second moment at most $Ct$ by orthogonality, while $Z_t\leq Z_0-\varepsilon t+M_t$. Consequently $\Pr(R_t\geq0)\to0$ by Chebyshev's inequality.

Reflect the same construction to obtain a strengthened left edge $L_t$ starting from the right half-line. Then $\Pr(L_t\leq0)\to0$. Any surviving ordinary cluster at time $t$ has a site on at least one side of zero, so its probability is at most $\Pr(R_t\geq0)+\Pr(L_t\leq0)$. Thus $\theta(p)=0$. Monotonicity in $p$ gives $p_c\geq p$.

## Computing the drift

Use the integer scale $D=10^6$ and write $h=Df$. The program constructs an integer vector $u$ satisfying $u\geq D T(h/D)$ componentwise, then checks $\max_x(u(x)-h(x))<0$. Rows and columns of every tensor use the nearest-to-edge bit first, as the most significant binary digit.

Write $G_s=\mathbb E[h(Y_{s+1},\ldots,Y_{s+m})\mid x]$. Whenever $S=s$ has positive probability, the same value is the conditional expectation given that event, since all its incoming bonds follow the first success. Let $G_\infty$ be the corresponding mean for $m$ independent Bernoulli($B$) bits. Starting a scan at child $s$, its expected terminal potential plus the displacement cost of the subsequent failures obeys

$$
V_s=b_sG_s+(1-b_s)(V_{s+1}-2D),\qquad
V_{m+2}=G_\infty-2D\frac{1-B}{B}.
$$

Here $G_{m+1}=G_\infty$. The desired value is $D+V_0$. This recursion sums the unbounded wait analytically. The code rounds $V_{m+2}$ upwards and evaluates each mixture with upwards rounding.

The function `after_success` obtains $G_s$ by eliminating independent bits of the proposed new mask. For $s>0$, its final $s-1$ bits have both parents forced occupied. After averaging those bits, the next bit towards the edge, $Y_{m+1}$, has parents $x_m,1$ and hence success probability $p$ or $B$. For $s=0$ the attached boundary bit $x_m$ is initially only a duplicate index. For each ordinary position $j$ the value conditional on $x_{j-1},x_j$ is a Bernoulli mixture of the two rows $Y_j=0,1$ with weight $1-(1-p)^{x_{j-1}+x_j}$. This converts a table indexed by the unresolved child bits and $(x_j,\ldots,x_m)$ into one indexed by the remaining child bits and $(x_{j-1},\ldots,x_m)$. Continuing to $j=s+1$ yields all required values. The largest arrays are split by fixing a short prefix of old bits and averaging the corresponding child bits first. This changes the order of averages and preserves the upper enclosure.

For denominator $d=5000^2$ and numerator $w\in\{0,3193\cdot5000,d-1807^2\}$, each integer mixture uses
$$
a+\left\lfloor\frac{(b-a)w+d-1}{d}\right\rfloor.
$$
Monotonicity of each conditional expectation propagates all one-sided bounds through the recursion. The ceiling of a convex mixture of two integers remains between its inputs. At each operator call the verifier checks $|h|\leq 100D$. Success averages stay in the same range. Each failed site costs $2D$, at most $m+2$ explicit failures are charged, and the geometric tail costs less than $2D$. All probability mixtures performed on 32-bit entries therefore have absolute operands bounded by $150D$. Their numerator products are computed in 64-bit signed integers and have magnitude below $300D\cdot5000^2+5000^2<2^{63}$. Differences and the normalization step also fit in 32 bits.

## Replay

Run `python3 -I run.py` with Python 3.12 and NumPy. The proposal's sandbox specifies NumPy 2.2.6. The computation uses integer array operations and the standard library. No random samples, downloaded data, matrix eigensolver, or input certificate are needed. The coarser widths and relative value iterations generate a candidate potential. Only the final width-20 inequalities enter the proof.

The separate `direct_lower` routine enumerates the exact rational probability of each first-success position for a fixed predecessor, contracts each new-mask expectation with downwards rounding, and includes the remaining geometric tail exactly. It checks every mask for widths zero through five and selected width-20 masks, including the one with the largest certified drift. The all-state upper bound is checked on the full width-20 vector.

On Python 3.12.14 with the locally available NumPy 2.3.5, the final all-state check gave $\max_x(u-h)=-55$ at mask $1{,}048{,}575$. The potential ranged from $-17{,}831{,}272$ to $0$ before division by $10^6$. The full run, including the direct checks, took 18.11 seconds and peaked at 62.5 MiB in the local resource monitor. A separate run initialized with the zero potential at width 20 also established negative drift for all states.
