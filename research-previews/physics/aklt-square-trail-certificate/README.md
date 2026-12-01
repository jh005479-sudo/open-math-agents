# A fourteen-bond trail certificate and explicit constants for the square-lattice spin-2 AKLT comparison

This note independently certifies a weighted lattice-trail inequality used in the Aronow–Lopatto gap proof. Tracking the last fourteen bonds gives
\[
Q_n\le 1.707(0.9703)^n\quad(n\ge0).
\tag{1}
\]
Their six-bond estimate was \(10(0.9996)^n\). We also independently reproduce the short-return entries of their Table C.1 by enumerating 8,715,478 trails. Together with **their** local estimates and long-return bounds, (1) implies pinned classical response at most \(20000(1-1/2500)^d\) at boundary distance \(d\). Following their quantum comparison gives the explicit lower bound
\[
\inf_{L\ge4,\ L\ \mathrm{even}}\gamma_L\ \ge\
\exp[-\exp(\exp(5\cdot10^9))].
\tag{2}
\]
Here \(H_L\) is the sum of one orthogonal projector onto total spin four on each of the \(2L^2\) unoriented nearest-neighbor bonds of the periodic square. There is spin two (local dimension five) at each site. The gap is the smallest strictly positive eigenvalue, above the entire kernel. The number in (2) is extremely small. The previous Appendix D gave \(\exp[-\exp(\exp(10^{41}))]\) for rectangular tori with both sides at least \(2\lceil\exp(10^{40})\rceil+5\).

Aronow and Lopatto established a uniform gap on sufficiently large doubly periodic rectangles in their preprint. Zhong's subsequent Theorem 6.1 covers *all* simple tori, including rectangles with an arbitrarily long side and a fixed short circumference, using the classical hard-boundary coupling of the former paper. The original existence question for even squares is already a consequence of the earlier claimed theorems. This work contributes a different exact transfer certificate and makes a quantitative refinement within the first proof. Its quantum consequence imports substantial results from that preprint. The [original proposal](https://github.com/lefttosolve2/open-math-agents/pull/146914) requests a Lean formalization. This manuscript and executable verification provide analytic and computational evidence for review. [Aronow and Lopatto, version 1](https://hexagonmath.org/2611.00580v1), [Zhong, version 2](https://hexagonmath.org/2611.00644v2).

## The trail calculation

Fix the starting site and direction of arrival. A trail on the square grid never uses the same unoriented edge twice. The first departure cannot reverse the incoming direction. This restriction on the incoming bond applies to the first step only. At a site from which the trail is departing, charge \(w_r=1/5\) if that site has been visited earlier on the trail. On a first visit charge \(w_s=1000/2883\) for a straight step and \(w_t=200/561\) for a turn. These are the weights of §§6.6 and 8.1 at the published thresholds \((961/1000,187/200)\). \(Q_n\) sums the products for allowable trails of length \(n\), with \(Q_0=1\).

For memory \(m\), enumerate all length-\(m\) words of grid directions traversing distinct bonds. Up to rotation, fix the first direction east and encode the remaining turns in base three. Given such a word, extend to any neighboring site along an edge absent from all its \(m\) edges, then discard the first edge and rotate the new first edge east. If the departure site occurs in the previous \(m\) positions, apply \(w_r\). Otherwise apply \(w_s\) or \(w_t\). Let \(A\) sum these weighted successor entries with multiplicity. Every genuine continuation is included, since it avoids all past edges. A forgotten visit can only increase the transfer weight, because \(w_r<\min(w_s,w_t)\). Thus this is an upper transfer in the direction required by Hypothesis (H2). This construction follows Definition 8.3 of Aronow and Lopatto. It changes the length of memory and the proof of contraction.

To initialize, sum the first-step weights over the three allowed orientations, giving \(w_s+2w_t\). The other steps are relative turns whose weights and legality are independent of that first rotation. Write \(p\) for the resulting row of length-\(m\) prefix masses. For \(n=m+b\), \(Q_n\le p A^b\mathbf1\). The program encloses \(A^b\mathbf1\) between lower and upper vectors by outward integer rounding, starting at the exact ones. At each row it compares the unrounded weighted sum of its successor upper bounds to \(\gamma\) times its current lower bound. If this comparison succeeds everywhere, \(A^{b+1}\mathbf1\le\gamma A^b\mathbf1\). Positivity gives the same shortening comparison at every later power. Zero rows are allowed. It remains to check the finite list \(0\le n\le m+b\) against \(C\gamma^n\); exact integer cross-multiplication does that. Initial products are rounded upward with denominator \(10^{16}\), and transfer powers use denominator \(10^9\). The coordinate stride \(2m+5\) separates every position of the history and every proposed new endpoint. Every legal shorter word appears once at its zero-padded code, including cases in which taking all the padded steps would be illegal.

| Memory | Rotation classes | Directed transitions | Shortening exponent \(b\) | Upper bound for the largest checked \(Q_n/\gamma^n\) |
|---|---:|---:|---:|---:|
| 6 | 229 | 657 | 11 | 1.295345 for \(\gamma=2499/2500\) |
| 14 | 928,811 | 2,589,909 | 25 | 1.706548683706 for \(\gamma=9703/10000\) |

The rotation action is free on nonempty histories, so the full six-step count is 916. An independent Python control constructs all \(4^6\) absolute words with unordered coordinate-pair edge sets, checks the 916 legal words and their 2,628 transitions, and verifies shortening at exponent 11 with exact unrounded integers. It also enumerates the original trails through nine steps with the fixed arrival. The fourteen-step maximum occurs at \(n=14\). As one direct consequence of (1), \(\sum_{n\ge0}Q_n\le 1.707/(1-0.9703)<57.48\), compared with 25,000 from the earlier constants.

## Independent check of the short-return mass

The two pair types have center \(c=(0,0)\), starting site \(u=(-1,0)\), and endpoint \(v=(1,0)\) or \((0,1)\). A return trail avoids \(c\), first reaches \(v\) at its terminal step, and repeats no bond. The second worker enumerates such trails up to 20 steps by depth-first traversal. A branch can end when its Manhattan distance to the target exceeds the number of steps left. At each first departure, remove the arrival neighbor to obtain the other three neighbors. In (7.3), a pair of these neighbors is dead if it contains the center or a site already departed at least twice. A live pair has coefficient \(9/25\) if it contains the next site and \(1/6\) otherwise, multiplied by one for a collinear pair or \(5/4\) for a diagonal pair. Their sum \(\kappa_j\) is an integer multiple of \(1/600\).

For a completed trail of length \(n\) with \(f\) first departures, order them as in Definition C.1, by increasing \((1-c_j)/\kappa_j\), where \(c_j=961/1000\) (straight) or \(187/200\) (turn). Put zero coefficients last and break ties chronologically. Evaluate the nonnegative sum
\[
 3^{-f}5^{-(n-f)}\sum_{k=1}^{f}\kappa_{j_k}
                       \prod_{q=1}^{k}c_{j_q}^{-1}.
\]
This is the original (7.4), including the prefix factors through the marked step. Each product is rounded both ways at scale \(10^{20}\); summing the integer-valued coefficient numerators is exact before the final outward division. For overflow control, even the unscaled product is below \((200/187)^{20}<4\), and there are at most 20 coefficients of at most 810 in numerator units. Before summation over paths every scaled integer is below \(10^{26}\). There are fewer than \(4\sum_{j=0}^{19}3^j<10^{10}\) possible trails, so 128 signed bits suffice even under this coarse bound. All counts in the table include every first direction.

| Pair | Number of returns, lengths 1–20 | Enclosed sum of unnormalized masses |
|---|---:|---|
| Collinear | 4,664,344 | [0.58235273342937674476, 0.58235273342942338820] |
| Diagonal | 4,051,134 | [0.82364341255086319306, 0.82364341255090370440] |

This reproduces both entries of the first row of Table C.1 under its upward rounding to six decimal places. Another implementation reconstructs all trails through length eight, computes the masses by exact fractions, and checks every summand ordering against all permutations through length six.

## From trail mass to the pinned classical response

The following steps use Aronow–Lopatto Theorem 8.5 for (H1) and Proposition C.7, Table C.1 for (H3). The 7,962 local certificates and the long-return entries in that table remain imported. The short entries are independently established above. For pair type \(t\) (collinear or diagonal), let \(p_n=m_t(n)/h_t\) be the normalized nonnegative mass from (7.4), where \(h_t=1\) or \(5/4\), respectively. Equations (7.5), (7.7), and (1) give
\[
K_t(\theta)=\sum_{n\ge1}p_n\theta^{-n-1},\qquad
p_n\le 2nC\gamma^n,\qquad (C,\gamma)=(1707/1000,9703/10000).
\]
Let \(S,T\) bound the normalized mass for \(n\le20\) and \(n>20\). From the upward-rounded entries in Table C.1 their values before division by \(h_t\) are \((0.582353,0.340845)\) and \((0.823644,0.300541)\). Set \(J=393\), \(F_J(x)=x^{J+1}[(J+1)/(1-x)+x/(1-x)^2]\). Using \(\theta^{-J-1}\) on the whole long mass, and summing the positive excess for \(n>J\), yields
\[
K_t(\theta)\le S\theta^{-21}+T\theta^{-J-1}
 +2C\left(\theta^{-1}F_J(\gamma/\theta)-\theta^{-J-1}F_J(\gamma)\right).
\tag{3}
\]
Indeed the coefficient of \(p_n\) in that excess is \(\theta^{-n-1}-\theta^{-J-1}\ge0\). The subtraction accounts for its baseline already included in \(T\). All parameters in (3) are rational. Theorem 7.4, with Appendix D (D.5), permits \(A=(5/4)\max(2, 2C/[(1-\gamma)(1-\max_t K_t(\theta))])\), or any larger value.

| \(\theta\) | Collinear upper bound | Diagonal upper bound | Admissible \(A\) |
|---|---:|---:|---:|
| 3999/4000 | 0.964982545 | 0.931140130 | 4,200 |
| 2499/2500 | 0.992162636 | 0.951814747 | 20,000 |

These bound the difference of a classical pair's dot-product expectations under the two boundary laws in (5.12). They concern this worst-case response, rather than a measurement of the physical bulk correlation length. Since the integrand has magnitude at most one, the difference also has magnitude at most two. At nonnegative depth \(d\) the second line now gives
\[
\min(2,20000\theta^d)\le2\,(10000)^{1/10}\theta^{d/10}
\le 6(1-1/25000)^d .
\tag{4}
\]
Here the first bound is the weighted geometric mean, \(3^{10}\ge10000\), and concavity gives \(\theta^{1/10}\le1-(1-\theta)/10\).

## Window, block dynamics and periodic quantum squares

Use (4) in Theorem 5.9 with \(A=6\), \(\theta_c=1-1/25000\). Equation (5.31) gives
\[
 C_{\mathrm{cut}}=\log(8192)+480\cdot6(7+25000)+60<73{,}000{,}000 .
\]
Consequently the window minorization probability satisfies \(p_0\ge e^{-146{,}000{,}000}\). In (4.2), \(\epsilon_{192}=3072^{-768}/2\ge 2^{-8899}>e^{-9000}\), so the per-trial success probability \(\delta=p_0\epsilon_{192}\) is greater than \(e^{-147{,}000{,}000}\).

Take \(U=2\cdot10^9\), \(M=\lceil e^U\rceil\), \(b=2M+1\), \(\ell=M^{1/4}\), \(J_0=\lfloor M^{1/8}\rfloor\). The window estimate (5.32) holds for *every* \(M'\ge (256\cdot25000)^8\): writing \(v=(M')^{1/4}\), the left side is bounded by \(72v^8e^{-v/(12\cdot25000)}\) since \(\theta_c^{-7}<8\). In this range \(\sqrt v\ge256\cdot25000\) and \(\log72+8\log v\le9\sqrt v\le v/(12\cdot25000)\). Our \(M\) exceeds this threshold and \(M_g=734\). This checks the geometric condition in Theorem 5.9 and Appendix D.2.

As in (4.6), the two contributions to the block discrepancy are bounded by \(9M^{1/2}(J_0+5)^2\le36M^{3/4}\le M/8\) and \(b^2(1-\delta)^{J_0}\le9M^{-2}\le M/8\). For the second bound use \(J_0\ge e^{U/8}/2\) and \(\delta J_0\ge e^{103000000}/2\ge4\log M\). Here \(\log M\le U+1\), and \(b\le3M\). Thus \(\Delta_M\le M/4<b/8\). Proposition 4.5, (4.10), gives classical **block dynamics** gap at least \(1/2\). This gap belongs to the auxiliary Markov generator.

For **doubly periodic rectangles with both sides at least \(b+4\)**, (8.11) gives quantum gap at least \(g_b/4\). Here \(g_b\) is the first positive eigenvalue of the auxiliary patch consisting of all bonds meeting the square of side \(b\). The patch has \(b^2+4b\) sites, including the exterior neighboring sites. Lemma D.3 gives
\[
g_b\ge [140b(b+1)]^{-5^{b^2+4b}}.
\tag{5}
\]

For **square tori with \(4\le L<b+4\)**, apply the arithmetic behind (D.16) directly to the full torus Hamiltonian. In the tensor monomial basis, a two-site spin-four projection has coefficients \(\binom4i\binom4j/\binom8{i+j}\) within each weight sector. Their reduced denominators divide 70. Thus \(70H_L\) is an integer matrix in this basis and is similar to a positive semidefinite Hermitian matrix. There are \(2L^2\) projector terms, its dimension is \(D_L=5^{L^2}\), and its positive eigenvalues are at most \(140L^2\). At least one is positive since every term has positive trace. The product of the positive eigenvalues, with multiplicity, is the magnitude of a nonzero integer coefficient of the characteristic polynomial. It is at least one. With \(r\ge1\) positive eigenvalues this gives
\[
\gamma_L\ge 70^{-1}(140L^2)^{-(r-1)}
       \ge(140L^2)^{-D_L}.
\tag{6}
\]
This argument needs no ground-state uniqueness hypothesis. The proposal specifies the nonzero ground space and the least positive eigenvalue. Rectangles with a fixed short side and arbitrarily long other side require a different argument for uniformity; those rectangles are outside the proposed square family.

For both square-size regimes, (5)–(6) imply the common lower bound \([4(140(b+3)^2)^{5^{(b+3)^2}}]^{-1}\). To simplify, \(b+3\le6e^U\), so its negative logarithm is at most
\[
\log4+(2U+\log5040)\exp(36\log5\,e^{2U}).
\]
The logarithm of this last expression is at most \(72e^{2U}+\log(2U+20)\le 73e^{2U}<e^{5\cdot10^9}\). This gives (2). All three exponential scales are retained.

## Reproduction

Use a C++17 Clang or GCC compiler with signed 128-bit integer support and Python 3.9 or newer, with assertions enabled. From the directory containing the four files, run

```sh
c++ -std=c++17 -O2 -Wall -Wextra -Werror trails.cpp -o trails
c++ -std=c++17 -O2 -Wall -Wextra -Werror returns.cpp -o returns
python3 -I -S -B check.py ./trails ./returns
```

The fourteen-step worker checked all 928,811 rows at every power. A single-core Apple Silicon run took under one second and used approximately 52 MiB of resident memory in the worker. The short-return worker took about six seconds and used under 2 MiB on the same machine. The Python program also checks the exact rational bounds in (3), the integer comparisons underlying the coupling estimate and the two-site projection denominators. The physical reduction in the last two sections is an analytic application of the cited paper. No Lean proof, third-party package, or upstream executable is used here.
