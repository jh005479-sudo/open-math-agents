# A sharp return bound for upward jumps in the Beatty discrepancy

Let A(n) be the nth common positive term of the Beatty sequences for √2 and √3. Put B(n) = ⌊n√6⌋ and d(n) = A(n) − B(n), with n starting at 1. OEIS A346308 asks, among other things, whether d(n) vanishes infinitely often. This result concerns an integer level skipped in an upward jump. [OEIS A346308](https://oeis.org/A346308)

**Theorem.** Whenever d(n) = k − 1 and d(n + 1) = k + 1, there is a positive index t for which d(t) = k and |A(t) − A(n)| ≤ 112. The constant 112 is best possible. Distance is measured between the integer values A(t) and A(n). The zero-recurrence and unboundedness questions remain open.

## An upward jump that needs 112 sites

| Index | Common term A | Comparison B | Difference |
|---:|---:|---:|---:|
| 21,245 | 52,041 | 52,039 | 2 |
| 21,291 | 52,153 | 52,152 | 1 |
| 21,292 | 52,157 | 52,154 | 3 |

In the entire interval [52,041, 52,265], the first row is the only common term whose difference from the comparison of the same rank is 2. Its distance from the center 52,153 is 112. The local scan, all 52,040 preceding sites needed for the rank count, and the floor characterization of Beatty membership are certified in Lean 4.33.1. [Rank and witness theorems](./Witness.lean) · [Beatty membership](./Membership.lean) · [Definitions and local scan](./BeattyUpCore.lean)

## Why the bound holds for every upward skip

Successive common terms have gaps at most four, and successive values of B differ by two or three. An upward jump of two therefore forces a common gap of four and a comparison gap of two. Write m = A(n) and translate the B sequence by k. In offsets 0 through 4 from m, the common terms occur exactly at 0 and 4. The translated B terms occur exactly at 1 and 3. The terms at 0 and 1 have the same rank n. [Common-gap proof](../GapLaw.md)

For n ≥ 114 the radius-112 window lies in the positive range of all the sequences in use. Each of the three hit patterns in this window is a difference of consecutive floors of a rotation of step 1/√p, with p equal to 2, 3 or 6. More explicitly, membership of an integer v in the p sequence is detected by the difference ⌊(v+1)/√p⌋ − ⌊v/√p⌋. A translation changes only the starting phase. [Proof of the floor test](./Membership.lean)

At radius R the floor functions can change only at phases {−e/√p} for e running from −R through R+1. The functions are right-continuous, so evaluation at these endpoints covers every possible word, including boundary phases. At endpoint e the hit at offset j is the difference between the floors of (j+1−e)/√p and (j−e)/√p. These are computed exactly with integer square roots. The three phases can be enumerated independently, which includes every actual triple of words.

Intersect the first two words, then retain only triples with the required central patterns. To compare ranks, enumerate common hits from 0 to the right and translated comparison hits from 1 to the right. Pair them in order. Perform the same pairing in reverse order on the two left-hand parts. Coincidence at an offset gives a common term and a translated comparison term of the same rank, exactly the condition d(t) = k.

| Radius | Compatible phase triples | Triples without a return |
|---:|---:|---:|
| 111 | 198,000 | 75 |
| 112 | 201,300 | 0 |

The complete rank-pair enumeration gives the upper bound. A second computation by successive interval refinement gave the same failure counts. For 1 ≤ n ≤ 113 the checker constructs the actual sequences directly. There are 17 upward skips in this finite prefix, and each has a return at distance at most 45. The example above proves sharpness for the actual sequences as well. [Runnable exact enumeration](./check_radius.py)

## Reproducing the checks

Run `python3 check_radius.py` in this directory to check the phase counts and positive-index prefix. It uses the Python standard library. The universal phase enumeration and small-index coverage are established by that integer computation and the argument above. The actual sharpness example and the membership test have a separate Lean kernel verification.

With the project's pinned Lean 4.33.1 and compiled mathlib on LEAN_PATH, add this directory to LEAN_PATH, compile BeattyUpCore.lean, then the 34 BeattyUpPart files in any order, and finally Witness.lean and Membership.lean. For example, `lean -o BeattyUpCore.olean BeattyUpCore.lean` compiles the first module. The count modules keep each kernel computation small and can be built serially.
