# Four signed weights with ten uses

The computed value of OEIS A383580(10) is **2,135**. Up to permutations and changing weight signs, the unique quadruple that covers every integer from zero through 2,135 is **(1, 11, 355, 416)**. That quadruple misses 2,136. The argument below establishes one value of the sequence. The conjecture for arbitrary budgets remains open. [OEIS A383580](https://oeis.org/A383580)

A total is allowed when it can be written as a signed sum of at most ten weights, with repetition. Any weight can be replaced by its absolute value, and the weights can then be sorted. For any quadruple reaching the predicted endpoint, the Lean reduction bounds the largest weight by 1,561. It also bounds the sum of the two largest by 1,561. The second bound follows by reducing modulo their sum, where their residues are opposites. [Lean reduction and bounds](https://github.com/lefttosolve2/open-math-agents/pull/162397/commits/7a8c1c3ad7a08334198af3baa5feb2c81b7f3e03)

| Exhaustive search | Sorted quadruples considered | Quadruples covering 0 through 2,135 |
|---|---:|---:|
| Signed bitsets, largest weight at most 1,561 | 248,988,825,415 | 1 |
| Minimum costs, two largest weights summing to at most 1,561 | 31,243,117,752 | 1 |

The first program stores attainable sums as bitsets, one layer per budget. It combines the first three weights and tests whether adding the fourth fills each consecutive block of 64 target values. The second program stores the minimum cost of each absolute sum made with the first three weights. It checks missing targets by subtracting signed multiples of the fourth weight within the remaining budget. Both searches cover zero and repeated weights. The two totals in the table count overlapping searches of different domains.

For the unique surviving quadruple, a separate Python calculation starts from zero and repeatedly adds or subtracts each weight. After ten rounds it finds 5,411 distinct signed totals. The first missing positive integer is 2,136. Every quadruple covering 2,136 would also cover 2,135. That proves optimality given the exhaustive computation.

The search bounds and the central quadruple's interval theorem passed the upstream Lean checker. The two exhaustive counts are reproducible C++ computations. The accompanying Python program also compares both algorithms with direct enumeration on small domains.

## Reproducing the calculation

Run `python3 replay.py` for the small comparisons and the two complete four-use searches. Run `python3 replay.py --ten` to include both ten-use searches. The runner uses a C++20 compiler and Python's standard library. It compiles the source in a temporary directory and checks the candidate counts, number of winners, winning quadruple and first missing value. The recorded results include SHA-256 hashes of the two source files.
