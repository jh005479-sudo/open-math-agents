# Gap frequencies in the intersection of two Beatty sequences

Let A list the common positive terms of the Beatty sequences for the square roots of two and three. Consecutive terms differ by one, two, three or four. Each gap has a limiting frequency that is uniform in the starting index.

| Gap | Exact fraction of all gaps | Approximate percentage |
|---|---|---|
| 1 | \(4-2\sqrt3-2\sqrt2+\sqrt6\) | 15.6961% |
| 2 | \(-2+2\sqrt3+\sqrt2-\sqrt6\) | 42.8825% |
| 3 | \(-4+2\sqrt3+4\sqrt2-2\sqrt6\) | 22.1976% |
| 4 | \(3-2\sqrt3-3\sqrt2+2\sqrt6\) | 19.2237% |

Put \(a=1/\sqrt2\) and \(b=1/\sqrt3\). On each block of three consecutive sites the first sequence hits at least two, by telescoping the floor increments of slope \(a\). The second hits at least one of each pair. If the two sequences had disjoint hit sets on four sites, the second would have to hit one of each outer pair. Those hits cannot be at distance one or two since the first sequence misses both. The only remaining possibility is the two endpoints, leaving the middle pair without a hit of the second sequence. Thus every four sites contain a common hit. The first gap, from 1 to 5, attains the bound.

For the frequency calculation, use the rotation by \((a,b)\) on the unit square modulo one. For either slope \(s\), the five bits at positions zero through four are the differences of the six successive floors \(\lfloor x+js\rfloor\), \(0\le j\le5\). Partition the unit interval at \(\{-js\}\) for those six j. Each binary word is constant on the interior of a resulting interval. In the product of the two partitions select the rectangles where both words hit at zero and their next common hit is at the requested gap. Summing their areas in the basis \((1,a,b,ab)\) gives the following four rows respectively.

| Gap | 1 | a | b | ab |
|---|---:|---:|---:|---:|
| 1 | 1 | −2 | −2 | 4 |
| 2 | −1 | 2 | 1 | −2 |
| 3 | −2 | 2 | 4 | −4 |
| 4 | 2 | −2 | −3 | 3 |

The [integer-arithmetic program](gap_law.py) verifies the table by sorting the at most six intervals on each axis, taking their midpoints, evaluating the five bits, and summing their areas exactly. Signs of \(u+vs\) are resolved by squaring integer magnitudes when the summands have opposite signs. The [Lean certificate](GapLaw.lean) checks the four-site covering lemma, both floor-increment bounds, all twelve lists of floors on the two axis partitions, the endpoint order, and the four sums of rectangle areas. The four areas add to \(ab\), the total density of hits. Their gap-weighted sum is one.

The rotation is uniquely ergodic since \(1,a,b\) are rationally independent. For every rectangle above, upper and lower continuous approximations to its indicator give frequencies converging to its area uniformly in the starting point. The same holds for the rectangle of all common hits, of area \(ab\). On an interval from \(A_{u+1}\) through the site just before \(A_{u+L+1}\), exactly L common hits begin gaps. Physical lengths are at least L, so dividing the two uniform frequency estimates yields the claimed uniform fraction in gap-index windows. Dividing the four area rows by \(ab\) yields the displayed radicals. Partitioning at finitely many more orbit endpoints gives the same method for any prescribed finite string of gaps. These frequencies describe local spacing. The long-range question of infinitely many exact matches with \(\lfloor n\sqrt6\rfloor\) remains open. [OEIS A346308](https://oeis.org/A346308)
