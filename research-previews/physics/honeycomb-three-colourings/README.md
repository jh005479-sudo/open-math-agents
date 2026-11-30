# A certified interval for three-colouring the honeycomb lattice

The per-site exponential growth constant $W$ for proper **vertex** three-colourings of the honeycomb lattice satisfies

$$1.66003086\le W\le 1.66009301.$$

The interval has width $0.00006215$. Both endpoints concern the infinite brick-wall lattice with free rectangular boundary conditions in the statement. Its zero-temperature Potts entropy per site is $\log W$. The exact value remains open. [Problem statement](https://github.com/lefttosolve2/open-math-agents/pull/155912)

Shrock and Tsai proved the upper bound $\sqrt3$ and, in subsequent work, the lower bound $\sqrt{11}/2$. Our interval is about 1,186 times narrower than this classical pair. Chang and Shrock subsequently improved the lower bound using compatibility matrices. For example, their width-three, width-two strip ratio at three colours is $\sqrt{\lambda/11}\simeq1.65971875$, where $\lambda$ is the largest root of $x^3-32x^2+52x-16$. Each longitudinal repeat has two columns. Salas's Monte Carlo study estimated the entropy density as $0.506844\pm0.000012$. The bounds below use integer counts, with no estimates as input. [Classical upper bound, equation (14)](https://arxiv.org/pdf/cond-mat/9701162#page=4) · [Classical lower bound](https://arxiv.org/abs/cond-mat/9706162) · [Improved lower bounds, Sections III, VI and Appendix C](https://arxiv.org/pdf/1502.07254) · [Monte Carlo study](https://arxiv.org/abs/cond-mat/9802145)

## A two-sided strip inequality

Number rows and columns from zero. A vertical edge joins rows $i,i+1$ at column $j$ when $i+j$ is even. Let $Z_m(2n)$ count colourings of $m$ rows with a horizontal cycle of length $2n$ and free top and bottom.

Consider first a strip of fixed height $m$, transferring from left to right. Let $E_m,O_m$ be the legal column colourings for the two alternating patterns of vertical edges. Let $V_m$ have rows in $E_m$ and columns in $O_m$, with entry 1 exactly when the two columns differ at every site. Transferring in the opposite parity uses $V_m^\top$. With $B_m=V_m V_m^\top$ and $\lambda_m$ its largest eigenvalue, closing the horizontal direction gives $Z_m(2n)=\operatorname{tr}(B_m^n)$. All eigenvalues of $B_m$ are nonnegative, so for $n\ge2$,

$$\frac{Z_m(2n)}{Z_m(2n-2)}\le\lambda_m,\qquad \lambda_m^n\le Z_m(2n).$$

For a free strip of $2s$ columns the count is $\mathbf1^\top B_m^{s-1}V_m\mathbf1$. Each legal old column admits a legal next column because the required vertical edges of the new column form a matching, and each new vertex has at least two choices before checking its partner. Thus $V_m\mathbf1$ is strictly positive. For a nonnegative matrix the sum of all entries of its $r$-th power is between its maximum row sum and the matrix dimension times that maximum. Its $r$-th root tends to the spectral radius, and fixed strictly positive endpoint vectors give the same limit. The free-strip growth constant per site is therefore $\lambda_m^{1/(2m)}$. As $m\to\infty$ this converges to $W$ by the joint free-rectangle limit in the question.

Now transfer from one cyclic row to the next. On row $i$ write $b_j$ for the colour at column $2j-i$ and $c_j$ for its neighbour at column $2j-i+1$, with subscripts $j$ modulo $n$. The sites $b_j$ send vertical edges to the next row, and the sites $c_j$ receive vertical edges from the preceding row. If $a_j$ denotes the previous outgoing colour immediately above $c_j$, the three neighbours of $c_j$ have colours $a_j,b_j,b_{j+1}$. Summing over $c_j$ independently gives the row matrix

$$T_n(b,a)=\prod_{j=0}^{n-1}\left(3-\lvert\{a_j,b_j,b_{j+1}\}\rvert\right).$$

At the first row one may introduce an artificial predecessor, sum over it, and divide by $2^n$, since each actual first row admits exactly two choices at each artificial site. Thus $Z_m(2n)=2^{-n}\mathbf1^\top T_n^m\mathbf1$. In particular $Z_m(2n)^{1/m}\to\tau_n=\rho(T_n)$. Taking $1/(2m)$ powers in the ratio bound and $1/(2mn)$ powers in the trace bound yields

$$\boxed{\sqrt{\tau_n/\tau_{n-1}}\ \le W\le \tau_n^{1/(2n)}.}$$

## A short witness excluding $5/3$

The first part of the verifier uses just the preceding product formula and ordinary integers. For $n=5$, classify ternary words of length five under simultaneous colour relabelling, cyclic rotation and reversal. In increasing lexicographic order, their least representatives and the positive witness are

| Word | 00000 | 00001 | 00011 | 00012 | 00101 | 00102 | 00112 | 00121 | 01012 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Weight | 54242 | 14557 | 13212 | 4731 | 4442 | 3400 | 4999 | 2784 | 1276 |

Assign each word the weight of its representative to form $f$. Direct summation over all $243$ inputs for each of the $243$ outputs gives $\max_b(T_5 f)_b/f_b=725647/4442$. Diagonal rescaling by $f$ bounds $\tau_5$ by this maximum row sum. The strip theorem gives $W\le(725647/4442)^{1/10}<5/3$. The last inequality is an integer comparison. The value $5/3$ was discussed in an early simulation study. [Shrock and Tsai](https://arxiv.org/abs/cond-mat/9608095)

## Circumferences 26 and 28

For the sharper enclosure, the program constructs a positive integer witness for each matrix. Given its minimum and maximum component ratios, any nonnegative matrix has spectral radius between them. For the lower inequality, iterate $Tf\ge Lf$ and use the spectral radius formula. For the upper inequality, apply the rescaled maximum-row-sum bound. The following integers are in units of $2^{-28}$.

| $n$ | Lower numerator for $\tau_n$ | Upper numerator for $\tau_n$ |
| ---: | ---: | ---: |
| 13 | 142008303667257 | 142008348535224 |
| 14 | 391332758676740 | 391334042817121 |

Consequently the verifier checks the rational inequalities

$$1.66003086^2\ \le\ \frac{391332758676740}{142008348535224},\qquad
1.66009301^{28}\ \ge\ \frac{391334042817121}{268435456}.$$

To apply $T_n$, fix the new anchor $b_0=0$ and separately sum over the three old values $a_0$. Subtract $a_0$ modulo three from every old colour to look up the old vector, which is invariant under colour relabelling. Eliminate $a_{n-1},a_{n-2},\ldots,a_1$ in that order. At each step its clockwise new neighbour has an assigned colour $t$. If the new colour is $t$ the three coefficients of the input are $2,1,1$, with the 2 at $t$. If the new colour is $s\ne t$, the nonzero coefficients are the two ones at $s$ and $t$. After these eliminations multiply by the remaining anchor weight $3-|\{a_0,0,b_1\}|$ and add the sectors.

The additional permutation interchanging 1 and 2 preserves the anchor 0. A canonical remaining ternary word is either zero or has most significant nonzero digit 1. For each digit position $j$ these nonzero representatives form the contiguous interval $[3^j,2\cdot3^j)$. The program ranks them consecutively; the circumference-28 vector has 797,162 entries. The matrix products start from a constant vector and preserve permutation invariance, including the common rescaling of the witness.

Every local elimination sums at most four input weights counting multiplicity. The row sum for a fixed $b$ is at most $4^n$, also bounding each positive partial sum by $4^n\max f$. The verifier checks this fits in its 64-bit unsigned word. Forty iterations with common binary rescaling select the witness. Rounding those trial iterates affects only the choice of $f$. The final products are evaluated without rounding. The program divides into integer quotient and remainder before multiplying by $2^{28}$, checks the word-size bounds, and takes the componentwise minimum of downward ratios and maximum of upward ratios. It uses unbounded integers for the final rational comparisons.

Run `python3 run.py` with Python 3.12 and NumPy. No external data are required. Independent development checks compared 62 reduced row components at half-widths 2 through 5 with enumeration of all legal full rows. Direct graph-colouring enumeration also reproduced the four counts in the proposal. On seven small periodic strips it agreed with both the row enumeration and the column trace.
