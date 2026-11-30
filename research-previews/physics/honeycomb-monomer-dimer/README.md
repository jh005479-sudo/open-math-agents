# Honeycomb monomer–dimer entropy at unit activity

Let $h$ be the limiting natural logarithm of the number of matchings divided by the number of vertices of the free brick-wall honeycomb grid. At unit monomer and dimer activities we obtain

$$0.58170036637956912\ \le h\le\ 0.58170036637956959.$$

The width is $4.7\times10^{-16}$. Abért, Csikvári and Hubai reported $0.58170036638$ with a rigorous error bound $1.56\times10^{-9}$. The new interval is about $6.64$ million times narrower. It lies inside the numerical uncertainty band $0.581700366379569\pm10^{-15}$ reported by Li, Liu and Wang. The first fifteen digits after the decimal point agree throughout the new interval when truncated. The exact value remains open. [Rigorous matching-measure bound, Table 1](https://arxiv.org/pdf/1405.6740) · [Tensor-network estimate, Tables 1–2](https://arxiv.org/pdf/2609.07899#page=6) · [Problem proposal](https://github.com/lefttosolve2/open-math-agents/pull/155925)

## Strip theorem for matchings

Use zero-based indices. A vertical edge joins rows $i,i+1$ in column $j$ when $i+j$ is even; all horizontal nearest-neighbour edges are present. Let $Z_{2n,m}$ count matchings on the vertically periodic cylinder of $2n$ rows and $m$ free columns.

First transfer across a single row of $m$ vertices. An incoming vertical matching occupies a subset $A$ of one parity of the columns and an outgoing vertical matching occupies a subset $B$ of the other parity. Given these subsets, the remaining horizontal choices are exactly the matchings of the path $P_m$ with $A\cup B$ deleted. Write $R_m(A,B)$ for this count. Each edge of a matching is accounted for exactly once by its seam subset or its horizontal row choice. The next row uses $R_m^\top$ since the parity sets switch. Thus, with $\lambda_m=\rho(R_mR_m^\top)$,

$$Z_{2n,m}=\operatorname{tr}\bigl[(R_mR_m^\top)^n\bigr],\qquad
\frac{Z_{2n,m}}{Z_{2n-2,m}}\le\lambda_m,\qquad
\lambda_m^n\le Z_{2n,m}.$$

The inequalities follow from the nonnegative eigenvalues of $R_mR_m^\top$. For a free rectangle with $2s$ rows, the count is the empty-to-empty entry of $(R_mR_m^\top)^s$. Every entry of $R_m$ is positive because the empty horizontal matching is admissible. The Perron–Frobenius theorem therefore gives $\log\lambda_m/(2m)$ as the free-strip entropy per site. This tends to $h$ as $m\to\infty$ by the joint free-rectangle limit.

Next transfer across a column on the same cylinder. Left and right seam states record subsets of the $2n$ vertices incident to occupied horizontal crossing edges. These two subsets must be disjoint. The vertical edges inside the column partition its vertices into $n$ disjoint pairs, either $(0,1),(2,3),\ldots$ or $(1,2),(3,4),\ldots,(2n-1,0)$. Within each pair, take the left and right subsets as local states $0,1,2,3$ for the empty subset, its two singletons and the full pair. The local matrix is

$$K=\begin{pmatrix}2&1&1&1\\1&0&1&0\\1&1&0&0\\1&0&0&0\end{pmatrix}.$$

When both local states are empty one can include or omit the vertical edge. For every other disjoint pair of local states only omission is possible. Let $E_n,O_n$ be the products of the $n$ local gates on the two pairings, and put $r_n=\rho(O_n E_n)$. For even $m$, the required cylinder count is the empty-to-empty entry of $(O_n E_n)^{m/2}$, up to reversing the order of the two transfers. The products in both orders have the same spectral radius. Both are strictly positive since every crossing mask can pass through the intermediate empty mask. Hence $Z_{2n,m}^{1/m}\to\sqrt{r_n}$ along even $m$. Substituting in the two row-transfer inequalities gives

$$\boxed{\frac14\log(r_n/r_{n-1})\ \le h\le\ \frac{1}{4n}\log r_n.}$$

## Certified strip radii

For a seam mask $S$ use the diagonal scaling $D(S,S)=2^{|S|}$. Diagonal similarity preserves the eigenvalues and the same global $D$ works for both column parities. On each local pair it is $\operatorname{diag}(1,2,2,4)$. Thus the scaled local matrix acts on four entries $(a,b,c,d)$ by

$$\left(2a+\tfrac12b+\tfrac12c+\tfrac14d,\quad 2a+c,\quad 2a+b,\quad4a\right).$$

Each gate additionally divides its output by $2^p$, using $p=1$ if the maximum input is at most $2^{57}$ and $p=2$ otherwise. The code records the sum of all $p$ across both columns; multiplying by the resulting power of two recovers the original similarity-transformed product. This rule keeps the vectors within unsigned 64-bit range. The largest raw numerator before division, including an upward-rounding offset, is at most $13\max(a,b,c,d)+15$. The program checks this bound at every gate.

Starting with a constant vector, 26 pairs of transfers, each rounded to nearest and rescaled after each column, select a positive integer witness $f$. The verifier then applies both columns again to this fixed witness, once rounding down at each division and once rounding up. Each direction records its own scale. The matrix entries are nonnegative, so each restored downward component is at most its true value and each restored upward component is at least its true value.

For the scaled product $M=D O_n E_n D^{-1}$, componentwise $Lf\le Mf\le Uf$ implies $L\le r_n\le U$ by iteration and the spectral radius formula. The component ratios are rounded outwards with denominator $2^{60}$ using five-bit long division. Word-range checks precede the divisions and the final scale restoration uses unbounded Python integers. The computed fractions are

| $n$ | Lower bound on $r_n$ | Upper bound on $r_n$ |
| ---: | ---: | ---: |
| 10 | $854968781009267049/67108864$ | $1709937562018536619/134217728$ |
| 11 | $136863398476484591/1048576$ | $273726796952969723/2097152$ |

The final logarithms are also enclosed in rational arithmetic. Write the argument as $2^k y$ with $1\le y\le2$ and set $t=(y-1)/(y+1)$. Sum the first 32 terms of $\log y=2\sum_{j\ge0}t^{2j+1}/(2j+1)$. The remaining tail is between zero and $2t^{65}/[65(1-t^2)]$. The same calculation bounds $\log 2$. Substitution in the strip inequality and outward comparison with the two claimed decimals complete the certificate.

Run `python3 run.py` with Python 3.12 and NumPy. It requires no downloaded data and uses one temporary file of at most 32 MiB to retain the unmodified witness for both directed sweeps. Independent development checks compared 2,720 directed and exactly divisible column outputs against enumeration of the vertical matchings at small widths. Direct matching enumeration reproduced all four example counts in the proposal. For eight other cylinders it also matched both the row trace and the column product.
