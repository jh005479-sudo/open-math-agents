# When does one row sort finish a random binary matrix?

Let a uniform random binary matrix have independent fair entries. Sort its rows in increasing lexicographic order, keeping the original column order. Let $p_n$ be the probability that the columns of the resulting square matrix are already sorted, reading each column from top to bottom. Thus $p_n=\Pr(T=1)$ for the stopping time in Arlo's question. This note proves a bound on its first step and computes two more exact values of its mean. The asymptotic growth of the mean is still open. [Original question](https://mathoverflow.net/questions/513971/mean-convergence-time-of-alternating-lexicographic-row-and-column-sorting)

## First-step probability

For every $n\ge4$,
$$
0\le \log p_n+\log(n!)\le 1+2\lceil\log_2 n\rceil\log n .
$$
In particular $\log p_n=-n\log n+n+O((\log n)^2)$, by Stirling's formula. The inequality is proved in Lean as `log_factorial_error`. It controls the logarithm of the probability. The ratio of $p_n$ to $1/n!$ can exceed one.

For the lower bound, consider all row and column permutations of a fixed matrix. The least in row-major lexicographic order has both its rows and columns sorted. A row inversion can be swapped to improve the row-major word. For a column inversion, locate the first row distinguishing the two columns. Swapping them improves that row and preserves all previous rows. Fix a column permutation giving that least matrix after row sorting. The original input can be recovered from this permutation and the column-permuted input. There are at most $n!$ permutation choices, so $p_n\ge1/n!$. The existence of doubly ordered representatives has a long history. [Mader and Mutzbauer reference in OEIS A089006](https://oeis.org/A089006) · [DoubleLex literature](https://www.ijcai.org/proceedings/2019/0154.pdf)

For the upper bound, take an $n\times(k+m)$ matrix. If it finishes after row sorting, record three objects.

1. Record the permutation that sorted its rows, choosing a fixed convention for ties.
2. Record the multiset of the $n$ row prefixes in the first $k$ positions.
3. Record the multiset of the last $m$ columns, each read after the row sort.

The sorted prefixes are nondecreasing. The last columns are also nondecreasing because the input finished in one step. Sorting each recorded multiset therefore reconstructs both blocks in full. Undoing the recorded row permutation recovers the input. Stars and bars gives the following upper bound for the number of successful inputs.
$$
n!\binom{2^k+n-1}{n}\binom{2^n+m-1}{m}.
$$
Dividing by the number of input matrices and bounding each factor $1+j/B\le e^{j/B}$ gives
$$
\Pr(T=1)\le \frac1{m!}\exp\left(\frac{n(n-1)}{2\cdot 2^k}
                         +\frac{m(m-1)}{2\cdot2^n}\right).
$$
In the square case choose $k=\min(n,2\lceil\log_2 n\rceil)$ and $m=n-k$. For $n\ge4$, both $2^k$ and $2^n$ are at least $n^2$. The exponent is at most one, and $n!/m!\le n^k$. This proves the logarithmic bound. [Lean proof](FirstSort.lean)

## Exact mean and distribution

Each complete row or column sort counts as one step. An already stable matrix has $T=1$ under the question's convention.

| Size | Number of inputs | Exact mean | Approximation |
| --- | ---: | ---: | ---: |
| 5 × 5 | 33,554,432 | 36,573,599 / 16,777,216 | 2.17995638 |
| 6 × 6 | 68,719,476,736 | 168,401,367,693 / 68,719,476,736 | 2.45056254 |

The question reports exact means up to $n=4$, all reproduced here. Its simulation estimate for $n=5$ is 2.18. The attached counts give the entire distribution, including 720 labelled 5 × 5 matrices that take seven steps and 17,280 labelled 6 × 6 matrices that take nine. [Full histograms](histograms.txt) · [Source data through size four](https://mathoverflow.net/questions/513971/mean-convergence-time-of-alternating-lexicographic-row-and-column-sorting)

The first implementation enumerates each row multiset once. It assigns multiplicity $n!/\prod_a c_a!$ to a multiset with row counts $c_a$, because all those labelled inputs give the same result after the first sort. Adding a new row with new multiplicity $s$ changes that weight by the exact ratio $(j+1)/s$, where $j$ rows were present before insertion. It then alternates transposition and sorting until the opposite orientation is sorted. [First enumeration](enumerate.cpp)

The second implementation refines ordered partitions of the column indices one row at a time. Columns have the same key until a distinguishing row splits their block. It visits every labelled input through size five. At size six it enumerates row multisets using stars and bars and computes the weight directly from factorials. Its stopping-time counts agree at every step for sizes three through six. The numerical enumerations are independent C++ computations. The general probability inequalities above are Lean kernel theorems. [Independent enumeration](crosscheck.cpp)

Both programs use the C++17 standard library. To reproduce the table, compile each source with a C++17 compiler, pass `6` as the sole argument to the first executable, and run the second executable without arguments.
