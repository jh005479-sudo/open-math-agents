# A lower bound for the critical coupling of the simple-cubic Ising model

For the nearest-neighbor Ising ferromagnet on $\mathbb Z^3$, with spins $\pm1$ and each bond counted once, we obtain the rigorous interval

$$0.21658791 < K_c < 0.2293910295.$$

The upper endpoint and the self-avoiding path estimate used below are due to Zhongpu Qiu. His November 2026 preprint gives $K_c>0.2164203058$. The lower endpoint rises by 0.0001676042. We strengthen his lower estimate by computing local bond correlations on a 144-site graph and giving a new allocation of that gain along every path. This addresses the proposal’s enclosure criterion. The exact value of the critical point remains open. [Qiu, Theorem 1.1](https://arxiv.org/html/2611.31872v1#S1.SS3) · [proposal #146876](https://github.com/lefttosolve2/open-math-agents/pull/146876)

## How the local correlations bound the critical coupling

Set $u=\tanh K$ and $u_0=29/136$. Work in an even cubic torus with side at least 12. For each self-avoiding nearest-neighbor path $P$, write $n$ for its length and $D(P)$ for the set of **all** nearest-neighbor bonds between its vertices, including its chords. Qiu’s shortest-path inequality bounds the spin two-point function by a sum of $u^n\exp[-I(P,u)]$. To compute the cost $I$, reduce the high-temperature weights on $D(P)$ to a common value $s$ while retaining $u$ on all other bonds. For each $e=vw\in D(P)$ let $C_e(s)$ be the correlation of its endpoints in this model with $e$ removed. Then

$$ I(P,u)=\sum_{e\in D(P)}\int_0^u\frac{C_e(s)}{1+s C_e(s)}\,ds. $$

Griffiths monotonicity permits deleting bonds or decreasing their weights to lower-bound each integrand. Comparisons for different path bonds may use overlapping graphs. [Qiu, Lemmas 3.2 and 3.3 and Corollary 3.4](https://arxiv.org/html/2611.31872v1#S3)

Choose coordinates so that $v=(0,0,0)$ and $w=(0,0,1)$. Use the induced nearest-neighbor graph on the following sites, with $vw$ removed.

* The axial tube has $|x|,|y|\le1$ and $-3\le z\le4$.
* At $z=0,1$ include four transverse tubes. In each, one transverse coordinate has absolute value $2,3$ or $4$ with fixed sign, and the other is $-1,0$ or $1$.

This gives 144 sites and 314 bonds. Mark the four transverse neighbors and the opposite axial neighbor of each hub according to whether the site belongs to $P$. Mark all remaining sites, including the hubs, as occupied. At $0\le s\le u_0$ assign weight $s$ to a bond whose two ends are marked and weight $u_0$ otherwise. The assigned weight never exceeds its true weight when $u\ge u_0$. In particular, both ends of any bond in $D(P)$ are marked. The ten true indicators form $2^{10}$ patterns, with 123 orbits under square symmetries and exchange of the two hubs. Let $N_h(s),E_h(s)$ be respectively the two-source and even high-temperature graph polynomials at pattern $h$. They have nonnegative coefficients as polynomials in $s$. The graph provides a cost of at least

$$\ell_h=\int_0^{u_0}\frac{N_h(s)}{E_h(s)+sN_h(s)}\,ds$$

for any induced bond of this pattern. This extends the original 28-site prism while retaining its ten-site pattern classification. [Qiu, Definitions 3.5–3.6 and Lemma 3.7](https://arxiv.org/html/2611.31872v1#S3.SS3)

## Integrating every pattern with exact arithmetic

Put $D(s)=E_h(s)+sN_h(s)$. On a panel $[a,b]$ write $m=(a+b)/2$, $d=(D(a)+D(b))/2$ and $w=b-a$. Convexity puts $D(s)$ below the line through its endpoint values. The function $x\mapsto1/x$ lies above its tangent at $d$. Hence

$$\frac{1}{D(s)}\ge\frac1d-\frac{(s-m)(D(b)-D(a))}{w d^2}.$$

The average of $N_h$ is at least $N_h(m)$ by convexity. On the positive half of $s-m$ bound $N_h(s)$ by $N_h(b)$, and on the negative half bound it from below by $N_h(a)$. This yields

$$\int_a^b\frac{N_h(s)}{D(s)}\,ds\ \ge\ w\left[\frac{N_h(m)}d-\frac{(D(b)-D(a))(N_h(b)-N_h(a))}{8d^2}\right].$$

At each rational evaluation point the verifier sums the spin weights $\prod_{ij}(1+t_{ij}\sigma_i\sigma_j)$ with both hub spins fixed. If $Z_{++}$ and $Z_{+-}$ are the two results, $Z_{++}+Z_{+-}$ and $Z_{++}-Z_{+-}$ give $E_h$ and $N_h$ up to the same positive factor. This follows by summing the high-temperature expansion over the remaining spins and using global spin-flip symmetry. The denominators of all variable bonds are restored as $s$ changes. Denominators of fixed bonds and the common factor from summing spins are constant for that pattern and cancel throughout the panel formula. Global spin-flip symmetry lets the first hub be fixed to $+1$. Variable elimination sums the interior spins in an order of width 11. All NumPy arrays containing partition-function values use arbitrary-precision Python integers. There are 27 panels of width $1/128$ and a final panel ending at $29/136$. The verifier rounds each nonnegative panel lower bound down in units of $10^{-12}$.

## From the 123 integrals to a path estimate

Assign two nonnegative ten-entry arrays, one for path bonds and one for chords. At one endpoint of a bond, let $j$ be the number of its four transverse neighbors on $P$, and $o$ the indicator that its opposite axial neighbor lies on $P$. The corresponding half-edge charge has index $j+5o$. The five shape charges $w_\tau$ are exactly those in Qiu’s Table 3, for the directions of the path immediately before and after its middle bond. The submitted arrays `PATH` and `CHORD` and the integers `GAMMA` and `THETA` are in units of $10^{-12}$. Write $\gamma={\tt GAMMA}/10^{12}$ and $\theta={\tt THETA}/10^{12}$. The checker verifies each required inequality directly.

1. At a path bond with interior endpoints, its two path charges plus its shape charge are at most the certified cost for its pattern. All 6,400 choices of pattern and incident directions are checked.
2. At a chord with interior endpoints, at least two of the other five neighbors of each endpoint are occupied. Its two chord charges are at most the certified cost plus $\theta$. There are 676 such patterns.
3. At each interior path vertex choose any subset of its six directions occupied by neighbors and choose two occupied directions for the path itself. The six-direction allocation, summed over the occupied directions, pays at least $\gamma$. There are 240 choices.

Qiu’s Proposition 3.13 now gives $I(P,u)\ge\gamma(n-13)_++\sum_i w_{\tau_i}-\theta c(P)$, where $c(P)$ counts the chords. The exceptional 13 in the length estimate accounts for endpoint neighborhoods. The proposition’s proof only uses the local cost comparison and the three allocation inequalities above. [Qiu, Definition 3.11 and Proposition 3.13](https://arxiv.org/html/2611.31872v1#S3.SS4)

The unchanged shape weights allow us to invoke Qiu’s 16-step weighted path estimate with $U_2=1182583/250000$ and its chord-moment interpolation. His Lemma 4.7 applies since $(5/U_2)^4<5/4$ and $0<\theta<1/5<\log(5/4)$. Consequently the susceptibility is bounded uniformly in torus size whenever $u\ge u_0$ and

$$ u\,U_2\exp[-(\gamma-\theta/4)]<1. $$

The thermodynamic criterion in his Proposition 2.3 then rules out spontaneous magnetization there. The path-growth certificate itself is imported from Qiu’s preprint. The local graph, integrals, allocation and final endpoint are checked by the present verifier. [Qiu, Lemmas 4.6–4.7 and proof of Theorem 5.4](https://arxiv.org/html/2611.31872v1#S5.SS3) · [Qiu’s archived certificate code and data](https://github.com/whyihaveyou/ising3d-critical-interval)

The final arithmetic uses the degree-four positive Taylor sum for $\exp(\gamma-\theta/4)$ and the first eight positive terms of the series for $\operatorname{atanh}u$. The checker verifies that the chosen $u$ exceeds $u_0$ and that its critical-coupling lower bound exceeds the printed rational endpoint. The upper endpoint comes from Qiu’s Theorem 1.1.

## Replay

Run `python3 -I run.py` with Python 3.10 or later and NumPy. It prints the interval in `claim.json` after checking the graph, the 123 integrals, all allocation inequalities and endpoint arithmetic. The analytic thermodynamic and path-counting inputs are the cited results.
