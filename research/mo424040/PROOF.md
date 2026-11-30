# Counting parity-alternating permutations avoiding 321 or 123

Let $a_n$ count permutations of $\{0,\ldots,n-1\}$ that preserve parity and have no decreasing subsequence of length three. Let $b_n$ count the parity-preserving permutations with no increasing subsequence of length three. Shifting the indices and values by one gives the usual one-based convention. We give an exact recurrence for both sequences with time and memory $O(\operatorname{poly}(n)\,\varphi^n)$, where $\varphi=(1+\sqrt 5)/2$. For the first sequence we prove

$$
  2.21\ \le\ \lim_{n\to\infty}a_n^{1/n}\ \le\ \varphi^2=(3+\sqrt5)/2.
$$

Per Alexandersson asked for efficient enumeration and mentioned both patterns. Michael Albert computed initial terms on MathOverflow, Peter Taylor published a memoized algorithm and longer tables, and Jay Pantone reported 65 terms for the 321 case and numerical evidence for growth near 2.31. The exact growth constant, its subexponential correction and the nature of the generating function remain open. The registration by @Genbox covers seven initial 321 counts. The question, the previously computed terms and the two-increasing-subsequence description all predate this companion. [Original question](https://mathoverflow.net/questions/424040/321-avoiding-and-parity-alternating-permutations) · [Alexandersson, Fufa, Getachew and Qiu](https://cs.uwaterloo.ca/journals/JIS/VOL26/Getachew/get3.html) · [Taylor's implementation](https://gist.github.com/pjt33/395944ea3fc5dd6b02eca4d7e45c2f58) · [Pantone, Oberwolfach problem session, §3.3](https://publications.mfo.de/bitstream/handle/mfo/4019/OWR_2022_57.pdf) · [Left to Solve registration](https://github.com/lefttosolve2/open-math-agents/pull/88253)

## Two increasing pieces

For a permutation $p$, mark the positions $i$ with $i<p(i)$ and mark their images among the values. Call the two subsets $P$ and $V$. A permutation avoids 321 exactly when its marked positions and its unmarked positions each have increasing images. Indeed, if $i<j$ are marked and $p(i)>p(j)$, some value below $p(j)$ must occur after $j$, since $p(j)>j$. This yields a decreasing triple. If $i<j$ are unmarked and $p(i)>p(j)$, some value above $p(i)$ occurs before $i$. There are $i$ earlier positions, at most $p(i)$ values below $p(i)$, and one of them, $p(j)$, is reserved for later. The converse follows since a decreasing triple would include two positions from one piece.

Given $P,V$ of equal size, match the $k$th member of $P$ to the $k$th member of $V$, and match their complements in the same way. This gives exactly one candidate permutation. At integer $t$ let $h=|P\cap[0,t)|-|V\cap[0,t)|$. Its marked matches are strict excedances and its unmarked matches are nonexcedances exactly when $h$ stays nonnegative, ends at zero, and a simultaneous marked position and marked value requires $h>0$ before the event. To see this, the $k$th marked value must have seen its $k$th marked position *strictly earlier*. The $k$th unmarked position must have seen its $k$th unmarked value by its own time, inclusively. The unmarked-value surplus before each event is also $h$. At zero, a simultaneous unmarked position and value gives a fixed point.

## The recurrence

Write $d=0$ when matched positions and values must have the same parity, and $d=1$ when they must have opposite parities. The latter is used with 123. At time $t$, let $c=t\bmod2$. Keep two first-in, first-out lists of bits, $A$ and $B$, of common length $h$. List $A$ stores parities of marked positions waiting for their values. List $B$ stores parities of unmarked values waiting for their positions. When a head is consumed it must equal $c\mathbin{\mathrm{xor}}d$. The four choices of membership at time $t$ give these events.

| $t\in P$ | $t\in V$ | Operation |
|---|---|---|
| yes | no | Append $c$ to both queues. |
| no | yes | Consume the head of each queue. |
| yes | yes | Consume the head of $A$, then append $c$ to $A$. |
| no | no | At positive height consume the head of $B$, then append $c$ to $B$. At zero height perform an idle step precisely if $d=0$. |

A failed head test forbids the transition. Start with both lists empty and accept if both end empty. The queue conditions enforce the two sorted matches, their parity relations and the strictness of the marked matches. Event words determine the two membership masks, so each accepted word represents exactly one permutation. Consecutive events may lead to the same state and must retain their multiplicities. To compute $b_n$, replace every value $v$ by $n-1-v$. This exchanges the two forbidden patterns and changes the parity condition by $(n-1)\bmod2$. Consequently odd $b_n=a_n$ and even $b_n$ use $d=1$.

Let $G_k(s)$ count length-$k$ prefixes from empty ending at $s$, with the first time bit zero. Initialize $G_0(\varnothing)=1$ and use the four transitions for each layer. Put $k=\lfloor n/2\rfloor$ and $\ell=n-k$. Define $M_{n,d}$ to reverse each queue and complement all its bits if $((n-1)\bmod2)\mathbin{\mathrm{xor}}d=1$. Then the desired count at length $n\ge1$ is

$$\sum_s G_k(s)\,G_\ell(M_{n,d}s).$$

Reversing an edge interchanges append-both and consume-both and fixes each horizontal event. With the original time bit, reverse each queue and apply bitwise XOR by $d$ to turn the forward head condition into the backward append condition. Reading the suffix from the other end starts at time parity $(n-1)\bmod2$. Changing that initial bit to zero complements both queues if this parity is one. The transformation is involutive, so the construction counts every matching pair of halves exactly once. The empty word contributes $a_0=b_0=1$.

## Complexity and the growth bounds

For a nonempty state at the current time assign weight $\varphi^m$, where $m$ of its two heads pass the parity test. Give the empty state weight one. The sum of successor weights is at most $\varphi^2$ times the current weight. When $m=0$ there is only an append and its two old heads become eligible on the next tick. When $m=1$ the append has weight $\varphi$, and the one possible horizontal step has weight at most $\varphi^2$. When $m=2$ the append has weight one, each horizontal step has weight at most $\varphi$, and the down-step has weight at most $\varphi^2$. The three upper bounds are respectively $\varphi^2$, $\varphi+\varphi^2=\varphi^3$ and $1+2\varphi+\varphi^2=\varphi^4$. From empty there are two children of weight one for $d=0$, and one child of weight $\varphi^2$ for $d=1$. All weights are at least one, so the number of legal prefixes of length $k$ is at most $\varphi^{2k}$. Each half-layer takes at most that many states. Queue and integer operations, and ordered-map lookup, have polynomial cost in $n$. The same inequality directly implies $a_n\le\varphi^{2n}$.

For a lower bound use $d=0$, normalize every stored bit by XOR with the current time bit and identify states differing by exchange of the two queues. After each step complement the stored bits because the clock advances. At positive height exchanging queues transposes the two horizontal labels and preserves the other two. At zero retain the one idle label. We restrict to a subgraph of 460 normalized states of height at most six. The Lean file gives each state a positive integer weight $w_i$, a distance $r_i\le35$ and a list of distinct outgoing event labels and destinations. Direct integer checks give

$$221\,w_i\le100\sum_{i\to j} w_j,\qquad w_i\le10^{12},\qquad w_0=372093136681.$$

Each listed edge is an allowed normalized transition up to exchanging queues. Every nonroot state has a listed edge to a state of strictly smaller distance. State 0 is empty and has distance zero. Induction gives at least $(w_0/10^{12})(221/100)^k$ length-$k$ subgraph paths starting at empty, counting event multiplicity. Each such path lifts to a distinct queue word. Track the current choice of orientation, resolving ties deterministically, and exchange the two horizontal labels when the orientation is swapped. From its final state choose a decreasing-distance return path and pad with empty idle steps to obtain exactly 35 more events. Distinct prefixes remain distinguishable in the resulting closed words. Thus

$$a_{k+35}\ge0.372093136681\,(2.21)^k.$$

The direct sum of two parity-preserving 321-avoiders again has these two properties. The block boundary at specified lengths recovers the factors, so $a_{m+n}\ge a_m a_n$. Applying the superadditive limit lemma to $\log a_n$ gives existence of the growth constant and the stated bounds.

## Verification and reproduction

The standalone Lean file `ParityEnumeration.lean` checks the avoidance decomposition, ordered-mask reconstruction and uniqueness, the preserving queue's exact parity-stream characterization, reversal, the prefix upper bound, value complementation, and the finite certificate. The correspondence between the height rule and coordinate inequalities, the meet-in-the-middle counting identity, the lifting of the finite graph paths and the limiting argument are given above. The finite checks use kernel reduction.

`enumerate.cpp` is a C++17 standard-library implementation. Compile with `c++ -std=c++17 -O2 enumerate.cpp -o enumerate`. Run `./enumerate same` and `./enumerate opposite` for the two parity relations on 321-avoiders. Use the same-parity column for all $a_n$ and odd $b_n$, and the opposite-parity column for even $b_n$. The implementation checks integer overflow and caps its row buffers at 205 MiB. `counts.txt` gives both sequences through 55. The results agree with all 51 available entries through 50 for A354208 and all 43 through 42 for A355089. [OEIS A354208](https://oeis.org/A354208) · [OEIS A355089](https://oeis.org/A355089)
