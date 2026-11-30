# A two-sided bound for the square-lattice monomer–dimer entropy

How many ways can pieces covering one site or two neighboring sites fill a large square grid? At unit activity every arrangement has weight one. Its entropy per site, $h_2$, is the limiting natural logarithm of the number of arrangements divided by the number of sites. The certificate proves
$$
0.662798972833295\ \le h_2\le\ 0.662798972833751 .
$$
The interval has width $4.56\times10^{-13}$. Butera and Pernici tabulated $[0.66279897190,0.662798972844913]$, about 2,072 times wider. Kong reported the narrower numerical range $(0.662798972831,0.662798972845)$ from interpolated strip data. Both endpoints here follow from an infinite-lattice strip theorem with directed integer arithmetic. The exact value remains open. [Butera and Pernici, Table VII](https://arxiv.org/pdf/1206.0872#page=13) · [Kong, Section IV](https://arxiv.org/pdf/cond-mat/0610690#page=7)

An October 19 public certificate by calgulbenkian reports the tighter interval $[0.6627989728337138109756,0.6627989728337490653104]$ using strip widths 22 and 24. Its documented verifier uses about 6.5 GB of memory. Our independent computation uses strip widths 20 and 22 and peaked at 69.3 MiB on Python 3.12.14 with NumPy 2.3.5. This provides a reproducible option for machines with limited memory. [Earlier certificate and reproduction details](https://github.com/elder-plinius/V3R1T4S/pull/487)

## From a finite cylinder to the infinite grid

For a row of $n$ cells with periodic horizontal boundary, let masks $S,T\subseteq\{0,\ldots,n-1\}$ specify the vertical dimers arriving from the preceding row and leaving for the next one. If $S$ and $T$ intersect, the matrix entry $B_n(S,T)$ is zero. Otherwise it counts all matchings of the cycle $C_n$ after removing $S\cup T$. This allows a monomer on any remaining unmatched site. Write $\beta_n$ for the spectral radius of $B_n$.

Friedland and Peled's Theorem 6.6 gives, for positive integers $p,r$ and $q\ge0$ with the strip widths used here,
$$
\frac{\log\beta_{p+2q}-\log\beta_{2q}}{p}
\ \le h_2 \le\ \frac{\log\beta_{2r}}{2r}.
$$
We take $2q=20$, $p=2$, and $2r=22$. Thus the lower endpoint needs a lower bound on $\beta_{22}$ and an upper bound on $\beta_{20}$. The upper endpoint needs the opposite bound on $\beta_{22}$. This use of periodic strips controls the entropy of the full lattice as stated in the proposal. [Friedland and Peled, Theorem 6.6 and Section 8](https://arxiv.org/pdf/math/0402009#page=24)

## Applying the transfer matrix without storing it

Let $F=\begin{pmatrix}1&1\\1&0\end{pmatrix}$. The entry of $F^{\otimes n}$ at $(S,T)$ equals one exactly when $S$ and $T$ are disjoint. For a horizontal edge $e=\{i,j\}$ define
$$
(L_e y)_S=y_S+\mathbf{1}_{S\cap e=\varnothing}\,y_{S\cup e}.
$$
Applying $L_e$ either omits or includes that horizontal dimer. A second chosen edge touching the first one cannot be included. Expansion of the product over all $n$ cycle edges, including the edge from $n-1$ to zero, gives $B_n=(\prod_e L_e)F^{\otimes n}$. Each matching is counted once.

Use the diagonal matrix $D_{SS}=2^{|S|}$ and apply $Q_n=2^{-n} D B_n D^{-1}$. On a pair of entries $(a,b)$ whose masks differ only in bit $i$, with $a$ corresponding to a zero bit, the conjugated single-site $F$ divided by two sends
$$
(a,b)\longmapsto ((2a+b)/4,\ a).
$$
For a horizontal edge, a mask with both bits zero receives one quarter of the value at the mask with both bits one. All other entries keep their values in this edge update. These formulas give a sweep using $n$ single-site and $n$ edge operations per mask.

## Integer bounds for each spectral radius

Start with a positive integer vector. The code applies 36 downward-rounded sweeps and rescales by powers of two to construct a test vector $d$. Its precise entries need only be positive. The proof checks positivity and uses the final vector directly, without an assumption about convergence of the iteration.

Every elementary update above has nonnegative coefficients. Rounding each division by four down, or separately up, encloses the exact image entry by entry. Apply the two directed sweeps to the same $d$ and call the outputs $y^-$ and $y^+$. Then
$$
2^n\min_S\frac{y^-_S}{d_S}\ \le\ \beta_n\
\le\ 2^n\max_S\frac{y^+_S}{d_S}.
$$
These are the Collatz–Wielandt bounds for $Q_n$ followed by its spectral scaling. In particular $B_n^2$ is strictly positive since every mask can transition through the empty mask. All ratios are compared by cross multiplication in arbitrary-precision integers. The exact values obtained are

| Width | Lower bound on $\beta_n$ | Upper bound on $\beta_n$ |
| --- | --- | --- |
| 20 | $667169407081500901376/1167447590984115$ | $6343161797809297424384/11099593119038379$ |
| 22 | $1896000521553424941056/881332629337055$ | $11374816412040484093952/5287444145023707$ |

The sweep uses unsigned 64-bit words. From a positive integer bound $b$ on the input entries, the single-site updates preserve that bound, since $\lceil3b/4\rceil\le b$. Their numerator plus the ceiling offset is at most $3b+3$. A horizontal-edge update increases the maximum bound to at most $b+\lceil b/4\rceil$. The program checks with arbitrary-precision integers that each numerator, sum and ceiling offset fits before the corresponding sweep. Rescaling the trial vector always puts its largest entry below $2^{56}$. The downward and upward divisions, the spectral bounds and the output use no floating-point arithmetic.

## Rounding the logarithms

For rational $1\le x\le2$, put $t=(x-1)/(x+1)$, so $0\le t\le1/3$. The first 32 terms of
$$
\log x=2\sum_{j\ge0}\frac{t^{2j+1}}{2j+1}
$$
give a lower bound, and $2t^{65}/(65(1-t^2))$ bounds the remaining tail. For a larger argument use $\log x=k\log 2+\log(x/2^k)$ with the integer $k$ chosen so that $1\le x/2^k<2$. Rational arithmetic and outward rounding at 15 decimal places give the stated enclosure.

## Reproduction

Run `python3 -I run.py` with Python 3.12 and NumPy, which the physics checker already supplies. At width 22 one working vector has 4,194,304 entries. Tiles bound the temporary array sizes. A 32 MiB temporary file preserves the witness for the second directed sweep and closes at the end of the strip calculation. All numerical inputs are in the program.

During development, we compared both directed sweeps with direct enumeration of ring matchings at widths three through seven, checking all 496 component inequalities. We independently enumerated whole-cylinder matchings at widths three, four and five and heights one, two and three. All nine cylinder counts agreed with the transfer matrices.
