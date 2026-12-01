# How often a 460-position sieve pattern occurs

Take Thomas Engelsma’s 460 offsets in the interval from 0 through 3242. Translate the interval by a nonnegative integer and cross out every multiple of a prime at most B. How often do exactly the 460 specified positions survive, while every integer in the interval is composite? At every fixed cutoff B, the answer is the same as if one omitted the requirement that every integer be composite. [Engelsma’s original data at MIT](https://math.mit.edu/~primegaps/tuples/admissible_460_3242.txt) · [Earlier exact-depth certificate](https://github.com/jh005479-sudo/open-math-agents/blob/394f67327111ddf0215dfcf0576275f0f1d37c37/research-previews/math/mo-30590-sharp-sieve/README.md)

## The exact answer at a fixed cutoff

Write H for the offsets, M for the product of the primes through B, and ν(p) for the number of distinct residue classes occupied by H modulo p. For B below 113 the exact pattern is impossible. For B at least 113 the natural density of starts is

$$
D(B)=\prod_{p\le B}\left(1-\frac{\nu(p)}{p}\right)>0.
$$

Indeed, a shift must avoid the negatives of the occupied residues for each prime. Conversely, at these cutoffs keeping the desired sites suffices. Every unwanted site is already crossed out at 113 for every permissible shift. The Chinese remainder theorem therefore gives precisely the product of the numbers of local choices as the count in a complete period of length M. The density follows by dividing by M. Within the first N starts, imposing that the interval consist entirely of composites removes at most two starts plus 3243 times the number of primes through N+3242. Chebyshev’s bound makes this loss negligible compared with N for fixed B.

There is also an explicit error estimate for finite samples. Let T=M D(B) be the number of allowed classes. For B at least 113, the all-composite count below N differs from N D(B) by at most T + 2 + 3243π(N+3242). The unfinished period costs at most one count per residue. This bound allows both B and N to vary.

At B=113 the density is exactly 1/31610054640417607788145206291543662493274686990. There is precisely one permissible residue class per period at every cutoff from 113 through 136. The additional primes 127 and 131 each permit a single residue, respectively 64 and 66. At 137, the residues 1 and 97 both work, giving precisely two classes in the new period. This is the first cutoff that allows two classes preserving all 460 sites. Every larger prime permits at least one choice by admissibility, so the number of classes can only increase. The *proportion* can decrease even when the number of classes increases.

## When the cutoff grows

There is a bound at the other end. If B is at least 3242 and an all-composite interval starting at x realizes the pattern, the interval of primes strictly above B and at most the square root of x+3242 must contain at least 460 primes. Each surviving composite has a least prime factor in that interval. A shared factor would divide the difference of two distinct offsets, a positive integer at most 3242.

The following asymptotic for a growing cutoff is a written corollary. Let N grow, let B be an integer at least 113, and assume that log B is little-o of log N divided by log log N. Then the number of starts below N with exactly this pattern and all 3243 entries composite is asymptotic to N D(B). This includes every fixed power of log N as a cutoff. Here is an elementary truncated inclusion–exclusion proof, including the estimate for the exceptional prime sites.

For a large real Y, consider local exclusions at primes through Y. Below B exclude the residues prescribed by H. Above B either exclude none or exclude one residue for a fixed offset. In either case, for νₚ forbidden residues the product V of the local factors is bounded below by a positive constant times (log Y)⁻⁴⁶⁰. For primes above 3242 we have νₚ≤460, and the logarithms of the factors 1−460/p and (1−1/p)⁴⁶⁰ differ by O(1/p²). The small primes contribute uniformly positive factors by admissibility. Mertens’ product theorem gives the claim. It also gives S = ∑νₚ/p ≤ 460 log log Y + O(1). [Mertens’ theorems and proofs](https://terrytao.wordpress.com/2013/12/11/mertens-theorems/)

For a set of j distinct primes, the intersection of their exclusions consists of the product of the νₚ residue counts by the Chinese remainder theorem. Each residue contributes its expected count among N starts with absolute error at most one. Truncate inclusion–exclusion at consecutive even and odd levels K and K−1, with K the least even integer above A log log Y. Over all intersections through level K, the total counting error is at most (1+460Y)ᴷ, by bounding level j by the jth power of 460Y and summing. The same two Bonferroni sums enclose V in the independent product model. Their difference is at most Sᴷ/K! ≤ (eS/K)ᴷ. Choose A large enough that this is o((log Y)⁻⁴⁶⁰). If log Y log log Y = o(log N), the counting error is N to the power o(1). Thus the actual number avoiding the exclusions is N V (1+o(1)), uniformly for these choices of residues.

For the cutoff in the claim take log Y to be the geometric mean of max(log B, log log N) and log N / log log N. Then log B / log Y tends to zero and log Y log log Y = o(log N). With no exclusions above B, the estimate counts all starts realizing the exact pattern. Remove the first Y+1 starts at negligible cost. Any prime left in a block now lies at a specified offset, since each omitted offset has a prime divisor at most 113. For a fixed specified offset that prime exceeds Y. Apply the same estimate with one residue excluded at that offset for every prime between B and Y. Relative to the count of pattern starts, the resulting upper bound is asymptotic to the product of (1−1/p) on this extra prime range. Mertens’ theorem bounds this by O(log B / log Y), uniformly also for bounded B. Summing over the 460 offsets shows that the proportion of exceptional starts tends to zero.

Finally, when B itself tends to infinity, all offsets are distinct modulo every prime greater than 3242. The convergent positive singular series
$$
\mathfrak S(H)=\prod_p\frac{1-\nu(p)/p}{(1-1/p)^{460}}
$$
therefore gives D(B) asymptotic to 𝔖(H) exp(−460γ)/(log B)⁴⁶⁰, where γ is Euler’s constant. This counts specified finite-sieve outcomes, including ones on entirely composite intervals. The second Hardy–Littlewood conjecture about actual prime counts remains open. [Original problem](https://mathoverflow.net/questions/30590) · [Richards on the prime-tuples connection](https://doi.org/10.1090/S0002-9904-1974-13434-8)

## Verification

The companion Lean module proves the fixed-cutoff density, the equality of the all-composite density, the first two-class threshold, the finite-sample error bound, exclusion of exactly 460 residues at every prime above 3242, and the least-prime-factor window. The growing-cutoff inclusion–exclusion and Mertens arguments above are written proofs. Use Lean 4.33.1 and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. With the two Lean sources together in this directory in the project’s Lake environment, run

```sh
lake env lean -o ExactRoughPatterns.olean ExactRoughPatterns.lean
lake env sh -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean -DautoImplicit=false -DrelaxedAutoImplicit=false SieveDensity.lean'
```
