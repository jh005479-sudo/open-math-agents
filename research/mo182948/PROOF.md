# Windows in a uniform balanced word

Fix positive integers $a$ and $b$. Give each of the $a$ letters exactly $b$ copies. Draw one of the $D_b=(ab)!/(b!)^a$ distinct words uniformly. Let $P_{a,b,L}$ be the probability that **some** contiguous window of length $L$ contains every symbol. The two lengths asked about on MathOverflow are $L=a$ and $L=2a$. The formulas below apply to every positive window length and give the sharp exponential failure rate for fixed $a\ge3$ and $L\ge a$. [Original question](https://mathoverflow.net/questions/182948)

## Exact probability

For the avoidance count, construct a word one letter at a time. Store its remaining multiplicities $u=(u_1,\ldots,u_a)$ and the last $L-1$ letters $s$, or all letters when the prefix is shorter. Write $s\cdot c$ for appending a symbol. Set $F(0,s)=1$. Otherwise sum $F(u-e_c,\operatorname{suffix}_{L-1}(s\cdot c))$ over letters $c$ for which $u_c>0$, excluding a choice when $s\cdot c$ is a full length-$L$ window that contains every symbol. Then

$$
P_{a,b,L}=1-\frac{F((b,\ldots,b),\varnothing)}{D_b}.
$$

Each term counts a disjoint class by its next letter. Only the newly completed window can disqualify an extension. At termination each surviving path is one word in the uniform sample. The companion Lean proof gives the equivalent recursion that prepends letters, records used multiplicities and tests the prescribed counts at its leaves. It proves exact equality with the ratio of cardinalities of successful and balanced words. The usual multinomial count follows by permuting the labelled copies and forgetting their labels.

For $a=b=2,L=2$, all six words succeed. The expected number of successful windows is two. For $a=3,b=2,L=3$, the probability is $13/15$. For $a=b=3,L=3$ it is $129/140$. For $a=4,b=2,L=4$ it is $71/105$. Direct enumeration agrees with the dynamic program in each case.

The mean also has a short formula. If $1\le L\le ab$, inclusion–exclusion and exchangeability give

$$
\mathbb E[\#\text{ successful windows}]
=(ab-L+1)\sum_{j=0}^a(-1)^j{a\choose j}
  \frac{{(a-j)b\choose L}}{{ab\choose L}}.
$$

For $L=a$ the success probability at a given position is $a!b^a/(ab)_a$, where the denominator is a falling factorial. This counts all possible completions of the specified window. When $L>ab$, the success probability and expectation are zero.

## Exact exponential rate

Let $W_m$ be the number of all length-$m$ words avoiding a complete length-$L$ window, with arbitrary multiplicities. Write $A_b=D_b(1-P_{a,b,L})$ for the balanced avoidance count. For $a\ge3,L\ge a$,

$$
\lambda=\lim_{m\to\infty} W_m^{1/m},\qquad
\lim_{b\to\infty}(1-P_{a,b,L})^{1/b}=(\lambda/a)^a.
$$


Splitting an avoiding word gives two avoiding words, so $W_{m+n}\le W_mW_n$, and the first limit exists by subadditivity of the logarithm. Words restricted to $a-1$ letters give $\lambda\ge a-1$. In disjoint blocks of length $L$, exclude at least the fraction $a!/a^a$ whose first $a$ positions give a permutation of the alphabet. Consequently $\lambda\le a(1-a!/a^a)^{1/L}<a$.

For a finite lower bound take any $m\ge L$ and partition the $W_m$ words by their multiplicities and first and last letters. There are at most $H_m=a^2(m+1)^{a-1}$ such classes, since the first $a-1$ counts determine the last. A largest class $S$ has size at least $W_m/H_m$. In each word of $S$, prepend $L$ copies of its first letter and append $L$ copies of its last. These padded words still avoid a complete window. A window that touches one padded end uses a subset of the letters in the first or last original length-$L$ window. No window can touch both ends across a word of length $m\ge L$.

Choose $a$ members of $S$ **independently**, with repetitions permitted, and pad them. In block $i$, cyclically relabel the alphabet by adding $i\bmod a$, then concatenate all $a$ blocks. The inner histogram of each original block was the same, so rotation distributes exactly $m$ unpadded letters to each symbol across the blocks. Each symbol also receives $L$ left-buffer and $L$ right-buffer occurrences. A window crossing a block boundary meets at most two symbols from the pads, which omits a symbol since $a\ge3$. Fixed block lengths allow recovery of every selected original word by undoing the rotation and deleting its buffers. Thus

$$
\left(\frac{W_m}{a^2(m+1)^{a-1}}\right)^a\le A_{m+2L},\qquad A_b\le W_{ab}.
$$

Putting $m=b-2L$ gives $A_b^{1/b}\longrightarrow\lambda^a$. The largest multinomial class among the $a^{ab}$ words is balanced, since moving a unit between counts differing by at least two increases the multinomial coefficient. There are at most $(ab+1)^{a-1}$ count vectors. Hence $D_b^{1/b}\longrightarrow a^a$, proving the probability limit. The argument handles every sufficiently large $b$.

The constant is computable from a finite integer matrix. Use all words of length $L-1$ as states. Count a transition from $s$ to the last $L-1$ letters of $s\cdot c$ when that length-$L$ word omits at least one symbol. Write $T$ for this matrix. Then $W_{L-1+k}=\mathbf{1}^{\mathsf T}T^k\mathbf{1}$, so the spectral radius $\rho(T)$ equals $\lambda$ by the matrix spectral-radius formula. This argument allows reducible matrices and requires no aperiodicity assumption.

For $L=a$, a smaller matrix records the length $j$ of the longest terminal run of pairwise distinct letters. From state $j\in\{1,\ldots,a-1\}$ each of the $j$ recently seen letters leads once to a different state in $\{1,\ldots,j\}$. Each of the $a-j$ other letters leads to $j+1$, with that transition discarded when $j=a-1$. Starting at length one gives $a$ choices in state one. Any state reaches state one and state one reaches every state. Thus the growth constant is its Perron eigenvalue. In particular $a=L=3$ gives $\lambda=1+\sqrt2$, and failure has exact exponential rate $((1+\sqrt2)/3)^3$ per repetition $b$.

For $a=1$, success occurs precisely when $b\ge L$. For $a=2,L\ge2,b\ge1$ and $2b\ge L$, every balanced word has an adjacent change contained in a length-$L$ window and success is certain.

## Provenance and verification

Will Schaefer raised the source probability question in 2014. Per Alexandersson proposed using linearity of expectation in answer #182959. Its fixed-position count omits the ways to fill the rest of the word. The project registration #97519 and subsequent proofs establish the adjacent-change observation used in the binary case. The transfer-matrix method for enumerating forbidden patterns and its weighted forms is classical. The direct balancing argument above explains why conditioning on exactly equal multiplicities preserves the exponential rate in this particular model. [Original question and answer](https://mathoverflow.net/questions/182948) · [Project registration](https://github.com/lefttosolve2/open-math-agents/pull/97519) · [Bassino et al., counting occurrences of a finite set of words](https://www-lipn.univ-paris13.fr/~bassino/publications/talg2010.pdf)

The Lean file checks the finite probability recursion, the safety of joining padded blocks, the recovery of all independently chosen words, and the exact multiplicity sum after cyclic relabeling. The asymptotic argument above is a mathematical proof in prose. This companion addresses the full source probability question.
