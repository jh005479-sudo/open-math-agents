# A diagonal-cylinder upper bound for the four-colouring entropy of the square lattice

Let $W$ be the exponential growth constant per vertex for proper four-colourings of square grids. We obtain

$$2\le W\le 2.336059638.$$

The zero-temperature entropy per site of the four-state square-lattice Potts antiferromagnet is $\log W$. The lower endpoint follows by giving the two sublattices disjoint pairs of colours. The upper endpoint improves the published axis-aligned strip bound $2.33606820555777$ and the subsequent public circumference-18 certificate $2.33606022655545835815$. The improvement over the latter is approximately $5.89\times10^{-7}$. The exact value remains open. The proposal requests the elementary lower endpoint for a one-sided contribution. For comparison, Lundow and Markström's published lower bound is $2.336056640723116$. [Lundow and Markström, Section 4](https://doi.org/10.1112/S1461157000000498) · [calgulbenkian's circumference-18 certificate](https://github.com/elder-plinius/V3R1T4S/pull/460) · [Left to Solve proposal](https://github.com/lefttosolve2/open-math-agents/pull/154857)

## Transfer across a diagonal

Fix $k\ge1$. A diagonal slice on the cylinder with period $(k,-k)$ has $k$ sites and no edges inside the slice. Its states are all words $a\in\{0,1,2,3\}^k$. Index coordinates modulo $k$ and set

$$T_k(a,b)=\prod_{i=0}^{k-1}\mathbf1\{b_i\ne a_i\}\mathbf1\{b_i\ne a_{i+1}\}.$$

Use $u=x+y$ and $v=x-y$. Even $u$ slices have $v=2i$, odd slices $v=2i+1$. The transition from an even slice to an odd slice is $T_k$, and the reverse parity transition has matrix $T_k^\top$. Transposing $T_k$ rotates the coordinate indices on one side by one position, since the old neighbours of site $i$ then have indices $i-1,i$. A simultaneous cyclic rotation on both sides preserves the matrix. Hence $T_k^\top$ is the product of $T_k$ with a commuting permutation matrix, $T_k$ is normal and its Euclidean operator norm equals its spectral radius $\rho_k$.

Write $Z(k,m)$ for the number of proper colourings of the torus with periods $(k,-k)$ and $(m,m)$. It has $2km$ sites. Reflection across the horizontal coordinate axis exchanges the two cylinder directions, so $Z(k,m)=Z(m,k)$. Closing the $2m$ alternating transfers gives

$$Z(k,m)=\operatorname{tr}[(T_k T_k^\top)^m].$$

The eigenvalues of $T_k T_k^\top$ are nonnegative and their largest is $\rho_k^2$. Using the trace in both directions gives

$$\rho_m^{2k}\le Z(k,m)\le 4^k\rho_k^{2m}.$$

Consequently $\limsup_{m\to\infty}\rho_m^{1/m}\le\rho_k^{1/k}$ for each fixed $k$. To relate this to free-square entropy, let $D_r$ count proper colourings of the axis-aligned square $[0,r]^2\cap\mathbb Z^2$. Among them at least $D_r/4^{4r}$ have one common boundary colouring. The diagonal torus with $k=m=2r$ decomposes into eight axis-aligned squares of side $r$, indexed by the eight cells of $r\mathbb Z^2$ modulo the two periods. Reflect alternately in the vertical and horizontal grid lines, and choose each square's interior independently from the common-boundary class in its prescribed reflected orientation. Adjacent edges agree, and both torus periods shift by even numbers of cells in both directions. Distinct choices give distinct colourings. Therefore

$$(D_r/4^{4r})^8\le Z(2r,2r)\le4^{2r}\rho_{2r}^{4r}.$$

Taking $1/(8r^2)$ powers and letting $r$ grow, the left side tends to $W$. The boundary factors have limiting root one. This proves $W\le\rho_k^{1/k}$.

## Integer certificate for width 13

For any positive integer vector $f$, a componentwise bound $T_k^\top f\le Lf$ implies $\rho_k\le L$, by the maximum row sum after diagonal rescaling. The verifier generates $f$ and recomputes the entire product in exact integer arithmetic. Its final upward ratio and the integer comparison give

$$\rho_{13}\le\frac{16562691552217}{268435456}\le\left(\frac{2336059638}{10^9}\right)^{13}.$$

**States.** The vector is invariant under simultaneous relabelling of the four colours. Set the first new colour $b_0=0$. Read the other twelve colours from the most significant base-four digit to the least significant. Label their previously unseen nonzero colours $1,2,3$ in order of occurrence. This gives 2,798,251 representatives. Their ranks are their ordinals in increasing order of the base-four words. The code precomputes ranks in two halves. The image and partial relabelling of the leading six digits determine a starting offset and the rank table for the six trailing digits.

**Product.** Initially fix the old colour $a_0=1$ and the last old colour $a_{12}=s$. The permutation $c\mapsto c\mathbin{\mathrm{xor}}1$ changes the old anchor to zero for the input lookup. Exclude $a_1=0$, since it would coincide with $b_0$. For $i=1,\ldots,11$, replace the index $a_i$ by the new colour $b_i$ by summing over the three $a_i\ne b_i$, then set the entry to zero if $b_i=a_{i+1}$. The last neighbour in this sweep is the fixed $s$. The remaining new colour $b_{12}$ must differ from both $s$ and $1$. Summing over $s$ accounts for all old words having $a_0=1$. To include the other two possible old anchors, sum over the three cyclic permutations of the nonzero colours in the output lookup. They fix $b_0=0$ and send each of the three admissible $a_0$ to 1 exactly once. Thus the result for each representative is the full component of $T_k^\top f$.

**Arithmetic.** Each output has at most $3^{13}$ input terms. Compute it twice, modulo $2^{32}$ by unsigned word arithmetic and modulo $M=2^{24}-1$ by explicit remainders. In the latter sweep each four-term sum is below $4M$. Each final sum of up to twelve sector contributions is below $12M$, so both fit in an unsigned 32-bit word. Given residues $a,b$, reconstruct $a+2^{32}t$ with $t=(b-a)(2^{32})^{-1}\bmod M$. The modular product fits in 64 bits. Before each sweep the verifier checks $3^{13}\max f<2^{32}M$, so reconstruction gives the unique true nonnegative count. It also checks the reconstructed entries against that bound.

Starting from a constant vector, perform 26 multiplications followed by rounding to nearby integers on a common binary scale. These steps select a positive witness. The last multiplication uses its exact integer coordinates and omits normalization. Compute each upward ratio in units of $2^{-28}$, splitting off its integer quotient to keep all products within 64 bits. The final comparison with the thirteenth power of the claimed rational uses unbounded Python integers.

Run `python3 run.py` with Python 3.12 and NumPy. The program uses one temporary file of 11,193,004 bytes for the first set of residues. It generates the witness locally, uses no external data and emits the rational interval as JSON. An independent development check compared 516 modular outputs with direct enumeration over all old words for widths 3 through 6. Direct graph-colouring backtracking also agreed with the trace on seven small diagonal tori, including 6,861,276 colourings for $k=m=3$.
