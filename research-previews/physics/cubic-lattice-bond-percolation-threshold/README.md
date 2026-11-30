# Lower-bounding the bond-percolation threshold of the simple cubic lattice

For independent nearest-neighbor bonds on $\mathbb Z^3$, the percolation threshold satisfies

$$
\boxed{0.2208\ \le p_c^{\rm bond}(\mathbb Z^3)\ \le 0.347297.}
$$

The lower endpoint comes from an exact contraction at $p=138/625$. The upper endpoint is the published bound of Yu and Wierman. The proposal uses $p_c\ge1/\mu_3$ and a published upper bound on the cubic self-avoiding-walk connective constant to obtain a numerical lower endpoint near $1/4.7387\simeq0.21103$. Here we count shortest open paths and bound the probability that neighboring bonds would allow a shortcut. Pönitz and Tittmann use finite-memory automata for self-avoiding walks. Ashton's work on **site** percolation uses shortest paths and preferred parents. The independent random variables in the present proof are **bonds**, and the six-bond calculation below handles dependence between possible shortcuts. [Pönitz and Tittmann](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v7i1r21), [Ashton's site-percolation research](https://kaust-a-laut.github.io/), [Yu and Wierman](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/an-upper-bound-for-the-bond-percolation-threshold-of-the-cubic-lattice-by-a-growth-process-approach/C1FB01EDD1DB4B08DA84153F79FF2B20)

## Which paths must exist

If the origin lies in an infinite open cluster, for every even $n$ there is a vertex at chemical distance $n$, the minimum number of open bonds in a path from the origin. The cluster is locally finite, so its balls in chemical distance are finite. To a given reachable endpoint assign one shortest open path, choosing the earliest among tied paths as follows. At any common prefix, rank the coordinate axes by most recent use, followed by as-yet-unused axes in fixed $x,y,z$ order. Rank the two signs on each axis by a fixed convention. Compare the next directions at the first difference. This defines a total order on paths of fixed length and endpoint.

Fix a deterministic candidate $v_0,\ldots,v_n$ for this chosen path. It must be self-avoiding. Condition on its $n$ bonds being open, an event of probability $p^n$. A bond joining nonconsecutive path vertices must be closed. Moreover, if $v_i$ and $v_j$ have a common neighbor $h$, the two bonds through $h$ cannot both be open when $j-i>2$. When $j-i=2$, $h\ne v_{i+1}$, and the initial direction to $h$ is preferred over that to $v_{i+1}$, those two bonds cannot both be open either. In the latter case the replacement is an open walk of the same shortest length. Such a walk cannot repeat a vertex because deleting the loop would shorten the path.

## Independent stars and their exact probabilities

Partition all lattice bonds into stars of six bonds centered on the parity class opposite $v_0$. Every bond belongs to exactly one star. The path visits a star center at odd times, and both endpoints are in the other parity class because $n$ is even. After conditioning on the path bonds, all remaining bonds are still independent. At a given center $h$, list the even times $i$ with $v_i$ adjacent to $h$, omitting the incidence when the bond $v_i h$ is a path bond. These are the auxiliary bonds under consideration. Distinct entries are distinct bonds.

First imagine that the center is off the path. Among $m$ auxiliary bonds at most one can be open, except for a pair from times $i,i+2$ for which the midpoint $h$ is allowed by the tie-breaking rule. No three may be open, since the first and last would shorten the path. Let $e$ count these allowed pairs. With $q=1-p$ and $x=p/q$, the exact probability of the necessary star condition is

$$
P_m=q^m(1+mx+ex^2).\tag{1}
$$

This follows by summing the probabilities of the empty subset, the $m$ singleton subsets, and the $e$ allowed pairs. Appending another auxiliary bond when $k$ have been listed and $e$ pairs allowed so far gives the ratio

$$
R(k,e,t)=q\left(1+\frac{x(1+tx)}{1+kx+ex^2}\right),\tag{2}
$$

where $t=1$ if its predecessor in path time exactly two steps earlier is present and the pair is allowed, and $t=0$ otherwise. The complete sequence of ratios telescopes to (1). Each true ratio is at most one. Formula (2) decreases in $k,e$ and increases in $t$.

For the finite calculation, use the ten-step window $a_0,\ldots,a_{10}$ ending at the newest path vertex. When its global time is odd, the interior point $a_9$ has even global time. For each neighbor $h$ of $a_9$ other than $a_8,a_{10}$, collect auxiliary incidences of $h$ at window indices $1,3,5,7$. Both path bonds at each such index are visible. Let $k'$ be the count and $e'$ the number of consecutive-in-time pairs among them that the visible prefix **proves allowed**. For the possible newest pair at indices $7,9$, set $t'=1$ whenever index 7 is present and the prefix **does not prove it forbidden**. If the two candidate axes had not yet appeared within the visible prefix, an older direction or the fixed tie order could decide. The code then omits that pair from $e'$ and permits it in $t'$. Where either candidate axis has appeared, the most recent appearance decides. Alternative two-step routes have distinct first axes, since collinear endpoints at distance two have only one midpoint. These choices give $k'\le k$, $e'\le e$, $t'\ge t$. Thus $R(k',e',t')$ bounds the true ratio from above. With no collected contacts the upper factor is one.

Initial and terminal even-time vertices for which the entire ten-step window is unavailable receive factor one. This only removes true ratios at most one. Multiplying the emitted upper factors at a star therefore gives at least (1) for its entire auxiliary list. For an off-path center, this proves the required probability bound directly.

## The correction for a star centered on the path

If $h$ itself belongs to the path, it is an internal vertex with exactly two prescribed open path bonds. It therefore has at most four auxiliary bonds, and **all** of them must be closed as chords. Their exact conditional probability is $q^m$. Apply the same fictitious list and allowed-pair rule from (1) to these $m$ bonds. The finite ratio product still bounds $q^m(1+mx+ex^2)$ from above. This leaves room to account for the stronger requirement $q^m$ through additional factors.

When the newest vertex has even global time, $a_5$ is a star center on the path. Let $c$ be the number of its chord neighbors among $a_0,a_2,a_8,a_{10}$, at offsets $-5,-3,3,5$. Multiply the path weight by $1/(1+cx)$. Each center receives this grouped correction at most once. On either parity step, count edges from $a_{10}$ to $a_1$ and $a_3$. These are chords of lengths nine and seven, respectively. For each, multiply by

$$\alpha=\frac{1+3x}{1+4x}.$$

These longer chords are each assigned to their unique star center and counted only when the later vertex arrives. If the total number counted at that center is $b$, then $c+b\le m\le4$. Since $(1+(j-1)x)/(1+jx)$ increases with $j$, telescoping gives

$$
\frac{\alpha^b}{1+cx}\ge\frac{1}{1+(c+b)x}\ge\frac{1}{1+mx} .\tag{3}
$$

Consequently the product of the finite star factors and the two kinds of chord corrections remains at least $q^m$. Overlap between a possible shortcut and an already forced closed bond is thereby accounted for. Centers near the ends may receive fewer corrections and still satisfy (3). Multiplication over all centers is valid because the actual necessary events concern disjoint stars. This proves that $p^n$ times the emitted product bounds the probability that any fixed self-avoiding candidate is the chosen open geodesic.

## Transfer to arbitrary length

The state is the last nine signed unit steps. Generate every self-avoiding word of length nine on the cubic lattice and identify states under signed coordinate permutations by labeling each new axis on its first occurrence with a positive direction. The finite factors above, including all resolved recency tests, are invariant under this relabeling. The unresolved recency comparisons were deliberately bounded in both directions, so no state needs to store the fixed background order of unused axes. From each representative test all six actual unit directions, reject a new vertex already in the current window, drop the oldest step and normalize. Distinct directions leading to the same normalized state are counted with their full multiplicity. A walk revisiting a site outside the window can be present in this graph. Every true candidate is represented and all weights are nonnegative, so summing over this larger class gives an upper bound.

The checker encodes coordinates by $X+64Y+4096Z$. Coordinate differences inside a ten-step window, including a one-step neighbor check, have magnitude at most 11 in each coordinate. Balanced base-64 encoding is therefore injective on these differences, and adjacency is equivalent to a difference in $\{\pm1,\pm64,\pm4096\}$.

Let $M_o$ and $M_e$ be the nonnegative transition matrices for an extension ending at an odd and even time. Their entries include the new bond factor $p$. The first nine steps are covered by a finite multiplicative constant. Thereafter the extensions alternate in parity, starting at even time 10. The verifier checks a strictly positive vector $h$ with $M_o M_e h<h$ coordinatewise. Indeed it rounds each entry and every matrix-vector operation upward in units of $10^{-14}$. The final inequality for these upper bounds proves that there is a $\rho<1$ with $M_oM_e h\le\rho h$. Powers of that product contract. The reverse order has the same conclusion for the required row sums, by stripping one factor from each end, or directly from $(M_eM_o)^k=M_e(M_oM_e)^{k-1}M_o$. The finite initial histories and a possible unpaired step do not change exponential decay. Thus the probability of any chosen geodesic of even length $n$ from the origin tends to zero as $n\to\infty$. There is almost surely no infinite open cluster through the origin at $p=138/625$, proving the lower endpoint.

## Replay

Run `python3 -I run.py`. The program reconstructs 39,640 states and 188,332 directed extensions with 412 distinct local signatures. The contraction is certified on iteration seven, with minimum coordinate decrease 1,826,362,010 in integer units. The program uses the Python standard library and exact integer and rational arithmetic. The upper endpoint is imported from Yu and Wierman's theorem.
