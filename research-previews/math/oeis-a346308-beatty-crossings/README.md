# A level crossed downward by the intersection of two Beatty sequences

Let A be the increasing list of positive integers occurring in both Beatty sequences for √2 and √3. Write Bₙ=⌊n√6⌋ and dₙ=Aₙ−Bₙ, with indexing from one. If the discrepancies take values strictly above and strictly below an integer k arbitrarily far out, then dₙ=k infinitely often. In particular, the two unboundedness assertions in OEIS A346308 imply its entire infinite-zero assertion. There is also an unconditional result that the absolute discrepancies are unbounded. [OEIS A346308](https://oeis.org/A346308) · [Reference Beatty sequence](https://oeis.org/A022840)

## A finite return to equality

At a downward jump over k with neither endpoint equal to k, the difference must go from k+1 to k−1. Indeed A grows by at least one and the comparison sequence grows by at most three. The jump can therefore skip just one integer. Put m=Aₙ. The common sequence has consecutive hits at m and m+1. The translated comparison sequence B+k has hits at m−1 and m+2 and misses m and m+1. At position m the counts of the two sequences up to and including that position are both n. This also holds for negative k if the count of B+k includes its finitely many nonpositive translates.

The finite assertion is that within distance 117 of m there is a position at which both sequences hit, and both have the same event rank relative to their rank at m. If m exceeds 118+|k|, the three membership words throughout this window are ordinary two-sided mechanical words. The common absolute rank at m then turns the local match into Aⱼ=Bⱼ+k. When the differences take both signs relative to k arbitrarily late, there are arbitrarily late downward passages. Each passage either hits k directly or contains the skipped jump just analyzed. Its accompanying match occurs at start positions tending to infinity.

For example, A₁₆₆=407 and A₁₆₇=408, while the comparison terms are 406 and 409. The difference skips zero in one step. Both sequences have 360 as their 147th term, 47 places below 407.

Write a=1/√s, for s equal to 2, 3 or 6. At a positive integer v, membership of v in the Beatty sequence for √s is ⌊(v+1)a⌋−⌊va⌋: it counts the integers between va and (v+1)a, whose endpoints are irrational. After a translation, each word in the window has bits w(t)=⌊x+(t+1)a⌋−⌊x+ta⌋, for an arbitrary phase x in [0,1). For t from −R through R its bits are constant on the half-open cells with left endpoints {−ea}, for integers −R≤e≤R+1. The floor convention includes the left endpoint. At that endpoint the two integer-part terms cancel, and w(t)=⌊(t+1−e)a⌋−⌊(t−e)a⌋. Thus a list of only 2R+2 words per slope exhausts all phases. For h≥0 the exact floor ⌊h/√s⌋ is the integer square root of ⌊h²/s⌋. For h<0 it is −1 minus the same integer square root, because √s is irrational.

The standard-library verifier forms the two words having hits at 0 and 1, intersects them, and lists its hits as pairs of physical position and event rank relative to position zero. It does the same for every comparison word with the pattern 1,0,0,1 centered at positions −1 through 2. The code then checks that the two sets of pairs intersect. At radius 117 all 155918 phase triples allowed by the central patterns pass. At radius 116, 15 of 150156 triples lack a match. For example, take endpoint indices 30, −116 and −103 in the three words respectively. Thus 117 is the smallest symmetric window forced by these local word and rank conditions. Whether a failing radius-116 phase triple occurs with the required global ranks in the specific unshifted problem is a separate question.

## Unconditional absolute unboundedness

Put α=1/√2, β=1/√3 and γ=αβ=1/√6. The vectors 1, α, β, γ are linearly independent over the rationals, by the independent sign changes of √2 and √3 in the biquadratic field. Count common hits by the orbit of the torus translation T by (α,β) in the rectangle [1−α,1) × [1−β,1) of area γ. The zero-time endpoint contributes at most a bounded term. Kronecker equidistribution gives the common sequence density γ.

If |dₙ| were bounded, the number of common hits up to any integer m would be γm+O(1), by inverting the increasing sequence Aₙ=n/γ+O(1). The count on any interval of a given length would then have bounded error, uniformly in its starting place and length. Every finite word at every phase is constant on a half-open phase rectangle with nonempty interior. Density of the integer orbit realizes that finite word. Hence the rectangle would be a bounded remainder set for T. The standard necessary volume condition says its area belongs to ℤ+ℤα+ℤβ, contradicting the independence just proved. [Grepstad and Lev, *Sets of bounded discrepancy for multi-dimensional irrational rotation*, §2.2](https://arxiv.org/abs/1404.0165)

For completeness, let f be the rectangle indicator minus its area. For uniformly bounded sums, g(x)=supₙ≥₀∑ⱼ₌₀ⁿ⁻¹ f(Tʲx) is a bounded measurable function with g≥f+g∘T. Integration and invariance give equality almost everywhere. Exponentiating gives a nonzero square-integrable eigenfunction of T with eigenvalue exp(2πiγ). Its nonzero Fourier coefficient at some integer frequency forces that eigenvalue to equal exp(2πi(hα+lβ)), proving the necessary condition.

In fact for almost every starting phase the count discrepancies are separately unbounded in both directions. For the upper assertion, boundedness from above is a T-invariant event. If it had positive measure it would have full measure by ergodicity. The same one-sided supremum g would then be finite almost everywhere, though possibly nonintegrable. Its difference g−g∘T is bounded: the identity g=max(0,f+g∘T) bounds the difference between f and max(0,f) since g∘T≥0. The integrals of min(g,K)−min(g∘T,K) vanish by invariance, and these differences are dominated by |g−g∘T|. Dominated convergence therefore gives zero integral for g−g∘T. The same inequality and zero mean of f give g−g∘T=f almost everywhere, contradicting the eigenvalue condition. Applying this argument to −f gives the lower assertion. These measure statements permit exceptional phases, including the particular phase in the OEIS question. Its two directions of unboundedness remain open.

Run `python3 -I -S verify.py` for the exact finite enumeration.

## Complete Lean verification of the zero-recurrence implication

The accompanying [Recurrence.lean](Recurrence.lean) proves, against the registered
OEIS A346308 definitions, that unboundedness in both directions implies
infinitely many exact zeros. Lean checks the complete finite window certificate
as part of the theorem. The original directional-unboundedness assertions
remain open. The unconditional absolute-unboundedness argument and the result
for translated levels above are written arguments.

The file imports the project's OMAStatements.S_oeis_a346308 module.
Lean 4.33.1 with mathlib 0df444a360eaa60ab8c11dca51a86af692955474 verified its
main theorem with propext, Classical.choice and Quot.sound. The full check
took 117.54 seconds on one core.

## Frequency of approximate matches

For any fixed tolerance, the fraction of discrepancies within that tolerance
of a chosen value tends to zero in every sufficiently long block. Both the
block and the value can be chosen freely. [UniformEscape.md](UniformEscape.md)
gives the written proof. [BandTransfer.lean](BandTransfer.lean) verifies the
finite intersection, floor bounds and transfer from integer positions to
sequence indices. The torus occupation lemma is proved in the manuscript.

## Exact frequencies of the gaps

Successive common terms differ by one, two, three or four. [GapLaw.md](GapLaw.md)
gives the exact frequency of each, uniformly over long blocks of the sequence.
[GapLaw.lean](GapLaw.lean) verifies the finite partitions and area sums.
[Volume.lean](Volume.lean) also verifies the irrational-volume obstruction
used in the uniform discrepancy argument above.
