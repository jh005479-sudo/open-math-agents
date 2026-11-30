# Independent sets on the honeycomb lattice at activity one

Let $\kappa$ be the per-vertex exponential growth constant for independent sets of free honeycomb-lattice rectangles. The following rational interval has width $4.30\times10^{-13}$.

$$1.546440708787171\ \le\ \kappa\ \le\ 1.546440708787601.$$

The independent-set count is the partition function of the hard-core lattice gas at activity one, so the entropy per site is $\log\kappa$. Deng, Ding, Heal and Tarokh give $1.546440708536001\le\kappa\le1.5513$; their published interval is about $1.13\times10^{10}$ times wider. Baxter's numerical corner-transfer-matrix estimate $1.54644070878756141849\ldots$ lies in our interval. The exact value remains open. [2017 bounds](https://doi.org/10.1109/ISIT.2017.8007062) · [Baxter's calculation](https://arxiv.org/abs/cond-mat/9811264) · [Problem proposal](https://github.com/lefttosolve2/open-math-agents/pull/155910)

## Two ways to count a cylinder

Use zero-based indices in the brick-wall honeycomb graph. There are horizontal edges between neighbours and vertical edges from $(i,j)$ to $(i+1,j)$ when $i+j$ is even. Write $Z_m(2n)$ for the number of independent sets on $m$ rows of horizontal period $2n$, with top and bottom free.

For fixed $m$, the permissible binary columns alternate between two sets $E_m,O_m$ according to the positions of the vertical edges. The matrix $V_m(e,o)$ is one for disjoint occupation masks and zero otherwise. The two column transfers are transposes, so

$$Z_m(2n)=\operatorname{tr}(B_m^n),\qquad B_m=V_mV_m^\top.$$

Let $\lambda_m=\rho(B_m)$. All eigenvalues of $B_m$ are nonnegative. Hence $\lambda_m^n\le Z_m(2n)$, and $Z_m(2n)/Z_m(2n-2)\le\lambda_m$ for $n\ge2$. For a free strip with $2s$ columns the count is $\mathbf1^\top B_m^{s-1}V_m\mathbf1$. The empty column is compatible with every state, so both endpoint vectors are strictly positive. The sum of the entries of a nonnegative matrix power is between its largest row sum and the dimension times that row sum. The spectral radius formula therefore gives $\lambda_m^{1/(2m)}$ as the per-site growth rate of this free strip. The joint limit of free rectangles implies $\lambda_m^{1/(2m)}\to\kappa$ as $m\to\infty$.

For a row transfer, use $b_j$ for the occupation of column $2j-i$ in row $i$, and $c_j$ for the intervening site at $2j-i+1$, indexing $j$ modulo $n$. If $a_j$ is the occupation immediately above $c_j$, its neighbours have occupations $a_j,b_j,b_{j+1}$. Site $c_j$ can be empty for every choice and can also be occupied precisely when all three neighbours are empty. The $c_j$ can be summed independently, giving the positive matrix

$$T_n(b,a)=\prod_{j=0}^{n-1}\bigl(1+\mathbf1\{a_j=b_j=b_{j+1}=0\}\bigr).$$

Fixing the artificial row above the top to be completely empty enforces the free boundary. With $e_0$ the unit vector at that empty mask, $Z_m(2n)=\mathbf1^\top T_n^m e_0$. Since $T_n e_0$ is strictly positive, $Z_m(2n)^{1/m}\to \tau_n=\rho(T_n)$. Taking limits in the two trace inequalities gives

$$\sqrt{\tau_n/\tau_{n-1}}\ \le\ \kappa\ \le\ \tau_n^{1/(2n)}.$$

## A binary tensor transform

Set $J(b)=\{j:b_j=b_{j+1}=0\}$. For any vector $f$, define
$$g(S)=\sum_a 2^{|S\setminus a|}f(a),$$
identifying a binary occupation word with the set of its occupied positions. Then $(T_n f)(b)=g(J(b))$. The complete array $g$ is the tensor product of $n$ local transformations with matrix
$$\begin{pmatrix}1&1\\2&1\end{pmatrix}$$
applied to $f$. The checker needs only two arrays of $2^n$ integer entries and small temporary blocks. It never stores a dense transfer matrix.

For fixed-width arithmetic, divide each local gate by two. Its exact output on a pair $(x,y)$ is $((x+y)/2,\,x+y/2)$. Rounding each division down or each division up bounds the true output in the same direction at every stage, since all coefficients are nonnegative. The final mask lookup preserves these inequalities. Multiplication by $2^n$ restores the bound for $T_n$. The program checks the current maximum at every gate to rule out overflow in the sums, including the upward rounding increment.

Forty-four downward-rounded power iterations with common binary rescaling produce a positive integral witness $f$. Any strictly positive witness is valid. Recompute both a lower product and an upper product from this same $f$ without rescaling it. If $Lf\le T_n f\le Uf$, then $L\le \tau_n\le U$ by iteration and the spectral radius formula. The verifier rounds component ratios outwards in units of $2^{-48}$ before restoring the $2^n$ factor. It performs binary long division eight bits at a time with checked ranges. The resulting spectral bounds have the following numerators, all over $2^{48}$.

| $n$ | Lower numerator | Upper numerator |
| ---: | ---: | ---: |
| 20 | 10538304340330031349760 | 10538304340335302541312 |
| 21 | 25202132111218842796032 | 25202132111245810073600 |

For the claimed rational endpoints $l,u$, the last two checks use unbounded Python integers and rational arithmetic:
$$l^2\le\frac{25202132111218842796032}{10538304340335302541312},\qquad
u^{42}\ge\frac{25202132111245810073600}{2^{48}}.$$

Run `python3 run.py` with Python 3.12 and NumPy. The program constructs its own witnesses and needs no files or network data. Independent development checks compared 1,016 downward, upward and exactly divisible tensor components with direct enumeration of the full cyclic row for $n=1,\ldots,7$. Direct independent-set counts also reproduced the proposal's four free-rectangle examples. On eight cylinders, direct graph recursion agreed with both the column trace and full-row enumeration.
