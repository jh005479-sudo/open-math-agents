# Spectral instability of every planar Newtonian relative equilibrium of eight equal masses

**Theorem.** Every collision-free planar Newtonian relative equilibrium of eight equal positive masses has an eigenvalue with nonzero real part on the reduced phase space. The argument applies to every central configuration, including collinear and asymmetric configurations. It does not require a classification of eight-body configurations.

Roberts's necessary spectral-stability condition uses the second trace of the reduced linearization. A fourth-trace condition distinguishes configurations that the second trace alone can leave unresolved. Moczurad and Zgliczyński reported numerical instability for selected eight-body configurations. The certificate below establishes the universal eight-body statement. A separate contribution by NOELOO6 reports instability for five, six, seven, and at least ten bodies. The separate nine-body manuscript covers nine. Together these results cover the proposal's integer range. [Proposal](https://github.com/lefttosolve2/open-math-agents/pull/147502) · [Roberts, Corollary 2.1](https://doi.org/10.1088/0951-7715/12/4/302) · [Moczurad and Zgliczyński, Section 8](https://arxiv.org/abs/2006.06768) · [NOELOO6's argument](https://github.com/lefttosolve2/open-math-agents/pull/147502#issuecomment-7276850910) · [Nine-body argument](https://github.com/lefttosolve2/open-math-agents/pull/147502#issuecomment-7281533614)

## The two reduced traces

Work in units in which $G=1$, each mass is $1/8$, and the angular speed is one. To pass from the catalog's unit masses and speed $\omega>0$ to these units, multiply all positions by $(\omega^2/8)^{1/3}$ and use time $\tau=\omega t$. The eigenvalues change by the positive factor $1/\omega$. The virial identity gives $\omega^2>0$ for every collision-free central configuration in the catalog. A reflection interchanges the two senses of rotation.

Let $q_i$ be the centered positions, $r_{ij}=|q_i-q_j|$, $S_k=\sum_{i<j}r_{ij}^{-k}$ and $w_{ij}=1/(8r_{ij}^3)$. The central equations give

$$\sum_iq_i=0,\qquad \sum_{j\ne i}\frac{q_i-q_j}{r_{ij}^3}=8q_i,\qquad S_1=8\sum_i|q_i|^2=\sum_{i<j}r_{ij}^2.$$

The first equality for $S_1$ follows by dotting the central equations with $q_i$ and summing. The second uses the center of mass.

Write $J$ for counterclockwise rotation by $\pi/2$ on every position plane and $H$ for the derivative of the gravitational acceleration. An edge $ij$ contributes the two-by-two block $Q_{ij}=w_{ij}(3e_{ij}e_{ij}^{T}-I)$ to each of the two diagonal blocks, and $-Q_{ij}$ to the two off-diagonal blocks, where $e_{ij}=(q_j-q_i)/r_{ij}$. In rotating position/velocity coordinates the linearization is

$$A=\begin{pmatrix}0&I\\ K&-2J\end{pmatrix},\qquad K=I+H.$$

The translation block has characteristic polynomial $(\lambda^2+1)^2$. On the position span of $q,Jq$, homogeneity and rotation equivariance give $Hq=2q$ and $H(Jq)=-Jq$, so its position/velocity block has characteristic polynomial $\lambda^2(\lambda^2+1)$. Centering makes the two blocks independent, and the symmetric $H$ and skew-symmetric $J$ preserve their common position-space orthogonal complement. The corresponding complement in position/velocity coordinates gives the same reduced spectrum as the Hamiltonian reduction. In particular, changing to canonical momenta uses an invertible linear shear by $J$ which preserves this splitting.

The eight trivial eigenvalues contribute $-6$ to the second trace and $6$ to the fourth. Direct block multiplication gives $\operatorname{tr}A^2=2\operatorname{tr}H-32$ and $\operatorname{tr}A^4=2\operatorname{tr}K^2-16\operatorname{tr}K+256$. Thus the reduced traces are

$$T_2=2\operatorname{tr}H-26=S_3/2-26,\qquad T_4=2\operatorname{tr}(H^2)-12\operatorname{tr}H+26.$$

Here $\operatorname{tr}H=2\sum_{i<j}w_{ij}=S_3/4$. Purely imaginary reduced eigenvalues, counted with algebraic multiplicities, require $T_2\le0$ and $T_4\ge0$. This implication also includes zero eigenvalues and Jordan blocks.

Suppose both inequalities hold. Then $S_3\le52$, so every distance exceeds $53/200$ because $(53/200)^3<1/52$. Hölder's inequality gives $S_1^3\le28^2S_3\le40768<35^3$. Hence $r_{ij}^2\le2\sum_i |q_i|^2=S_1/4<35/4<9$. All distance variables below can therefore be restricted to $[0.265,3]$.

## Two scalar functions of a triangle

A triangle here means any unordered triple of distinct bodies. It may be collinear. There are 56 triples, and each of the 28 unordered edges belongs to six triples. Write $x,y,z$ for its positive side lengths. For a vertex with incident side lengths $x,y$ and opposite side length $z$, use $c=(x^2+y^2-z^2)/(2xy)$. Let a side sum run over the three sides and a vertex sum run over the three vertices. Define $w(x)=1/(8x^3)$ and

$$P=\tfrac13\sum_{\rm sides}x^{-3},$$

$$Q=\sum_{\rm sides}\frac{24w(x)-40w(x)^2}{6}-\frac{26}{56}
-4\sum_{\rm vertices} w(x)w(y)(9c^2-4).$$

The average of $P$ over the 56 triples is $S_3/28\le13/7$. The sum of $Q$ over the triples is $-T_4\le0$. To check the latter identity, $\operatorname{tr}Q_{ij}^2=5w_{ij}^2$ and $\operatorname{tr}(Q_{ij}Q_{ik})=w_{ij}w_{ik}(9c^2-4)$. Expanding the block Laplacian gives

$$\operatorname{tr}(H^2)=20\sum_{i<j}w_{ij}^2+
2\sum_{\rm triangles}\sum_{\rm vertices}w(x)w(y)(9c^2-4).$$

An edge's square occurs twice on diagonal blocks and twice on off-diagonal blocks. The mixed terms occur only on a shared diagonal block, with both orders in the product. Substituting this expression and $\operatorname{tr}H=2\sum w_{ij}$ yields the stated formula for the sum of $Q$.

## Force identities and angular squares

Set $F(x)=x^{-2}-x$. For a body $i$, write $e_{ij}$ as a unit complex number, with argument $\theta_{ij}$. The central equations and centering imply $\sum_{j\ne i}F(r_{ij})e_{ij}=0$. Indeed, both $\sum_{j\ne i} r_{ij}^{-2}e_{ij}$ and $\sum_{j\ne i}r_{ij}e_{ij}$ equal $-8q_i$.

Bodies may optionally have types $A,B$. For a center type $a$, neighbor type $b$ and chosen radial function $h_{ab}$, the following function on a triple has total sum zero over all triples. At a vertex $i$ of type $a$, let the incident sides $x,y$ lead to neighbors of types $b,d$. Include

$$\frac{h_{ab}(x)F(x)+h_{ad}(y)F(y)}{6}
+\bigl(h_{ab}(x)F(y)+h_{ad}(y)F(x)\bigr)c,$$

and sum over the three vertices. This is the real part of the dot product of the force identity with the weighted vector $\sum_{j\ne i}h_{a,\mathrm{type}(j)}(r_{ij}) e_{ij}$, summed over sites. Each same-neighbor term is counted in six triples, and each distinct-neighbor cross term occurs once. With a single body type this formula is the one used for the unmarked triples. The other signed identity is $V=\sum_{\rm sides}(x^2-1/x)$, whose total sum vanishes by the virial identity.

Each angular certificate row specifies a center type $a$, a nonnegative weight, an order $m$ and a radial function $b_d$ for each neighbor type $d$. At a vertex of the specified center type, with incident sides $x,y$ leading to types $d,e$, include

$$b_d(x)b_e(y)T_m(c)+\frac{b_d(x)^2+b_e(y)^2}{12}.$$

Here $T_m(\cos\theta)=\cos(m\theta)$. Sum over eligible vertices. The sum of this triple function over all triples equals

$$\frac12\sum_{i:\,\mathrm{type}(i)=a}\left|\sum_{j\ne i}b_{\mathrm{type}(j)}(r_{ij})e^{im\theta_{ij}}\right|^2\ge0.$$

The diagonal divisor 12 is twice the number of triples containing an oriented edge. These identities hold for both possible orientations of every triangle, including both collinear endpoints $c=\pm1$.

## The three distance ranges

Write $d$ for the least pair distance. All radial functions are linear between their listed knots. The verifier embeds their knot values and multipliers as integers with denominator $10^7$. Knots are integers in thousandths of the normalized length unit. Signed identity multipliers may have either sign. Angular square weights and the multipliers for implications of $T_2\le0$ and $d\le0.445$ are nonnegative.

| Certificate | Domain | Pointwise conclusion after subtracting the specified signed identities and nonnegative-sum terms |
|---|---|---|
| Short | $0.265\le d\le0.445$ | $P$ exceeds $13/7$ after subtraction, on every triple |
| Marked | $0.440\le d\le0.490$ | $P$ exceeds $13/7$ after subtraction, on every triple of each of the three types |
| Long | $d\ge0.485$ | $Q$ is strictly positive after subtraction, on every triple |

For the short certificate, the additional term is a nonnegative multiple of $\tfrac13\sum_{\rm sides}\mathbf1_{x\le0.445}-1/28$. Its average is nonnegative because at least one of the 28 edges is at most $0.445$. For the long certificate, the additional term is a nonnegative multiple of $13/7-P$, whose average is nonnegative since $T_2\le0$.

For the marked certificate choose an edge attaining $d$, assign its two endpoints type $A$, and assign the remaining six bodies type $B$. The only triangle types are $AAB,ABB,BBB$, with counts $6,30,20$. The unique $AA$ edge has length in $[0.440,0.490]$. All other edges lie in $[0.440,3]$. Additional signed identities in this certificate are the indicators of $AAB$ and $ABB$ minus $6/56$ and $30/56$, respectively, together with

$$\sum_{AB\text{ sides }x} h_{AB}(x)(\mathbf1_{AAB}-1/6),\qquad
\sum_{BB\text{ sides }x} h_{BB}(x)(\mathbf1_{ABB}-1/3).$$

Each $AB$ edge lies in one $AAB$ triple and five $ABB$ triples. Each $BB$ edge lies in two $ABB$ triples and four $BBB$ triples. Hence the total of either marked-side identity is zero. The choice of a shortest edge works even when minimum distances tie.

The short and marked certificates give $S_3/28>13/7$. The long certificate gives $-T_4>0$. Since the three ranges cover every possible $d$, each possibility contradicts a necessary condition for spectral stability.

## Exact verification on the continuous triangle domain

The scalar residual is the chosen $P-13/7$ or $Q$ minus all listed terms. On a box of radial knot intervals each residual is a Laurent polynomial in three positive side lengths. The force factors, dot products and $T_m(c)$ are rational in the side lengths. The code uses the exact recurrence $T_{m+1}(c)=2cT_m(c)-T_{m-1}(c)$ and groups same-order weighted squares into Gram matrices over the knot values. Bilinear interpolation on a pair of knot intervals evaluates a cross term. Two uses of the same variable evaluate a diagonal term.

The short-edge indicator is constant in the interior of a knot interval. The cutoff is one of the knots. At equality assign the side to the lower interval. For every allowed triple there is a box with the correct indicator assignment, including triples with more than one edge equal to the cutoff. Sorted cells suffice for unmarked and $BBB$ triples by permutation symmetry. For $AAB$ the first side is the marked $AA$ edge and the two $AB$ intervals may be sorted. For $ABB$ the middle side is $BB$ and the first and last intervals may be sorted. Ties are included. Cells that cannot contain a triangle are discarded only upon a strict triangle-inequality violation.

For each box, multiply by positive monomials or their reciprocals to shift the minimum exponent of each variable to zero, and clear all rational coefficient denominators by a common positive factor. This preserves the pointwise sign. On an axis with coordinates $x=(a+(b-a)t)/1000$, $t\in[0,1]$, expand every resulting monomial by the binomial theorem. At axis degree $d$ the Bernstein control of $t^j$ at index $i$ is $\binom{i}{j}/\binom{d}{j}$ for $j\le i$, and zero otherwise. The matrix in the checker computes these controls times one common positive integer for the whole axis. The three successive matrix products use Python integers.

The tensor-product Bernstein basis is nonnegative and sums to one. For storage the verifier divides all controls of a root box by the same power of two and rounds down. Their magnitudes are then at most $2^{50}$. Midpoint de Casteljau subdivision averages neighboring lower controls and rounds down, giving valid lower controls on both children. Every sum before division has magnitude at most $2^{51}$ and fits in signed 64-bit arithmetic. A box succeeds when its smallest stored control is strictly positive, or when the lower bound on a side strictly exceeds the two other upper bounds combined. All comparisons, rational coefficients, polynomial construction, and subdivision in the replay are exact. The search that produced the rational certificate used floating point.

## Replay

The single Python block below contains the complete coefficients and verifier. Save it as `verify.py` and run `OPENBLAS_NUM_THREADS=1 python3 -I verify.py` with Python 3.12 and NumPy. To replay one part, append `short`, `AAB`, `ABB`, `BBB`, or `long`. A complete run checks 29,631 boxes across the five parts.


```python
"""Verify the three distance certificates for eight equal Newtonian masses.

Run with Python 3.12 and NumPy. Arithmetic is rational or integer throughout.
The optional argument short, AAB, ABB, BBB, or long checks one part.
"""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb, lcm
import sys

import numpy as np

SCALE = 10**7
GRID = 2**24
ONE = {(0, 0, 0): 1}

CERTIFICATES = [
    {
        'kind': 'short',
        'knots': [265, 400, 445, 550, 650, 750, 900, 1050, 1300, 1700, 2100, 3000],
        'force': [0, -2311564, -3696536, 1774523, 2304526, 2542405, 2081690, 2639668, 3479004, 5434346, 10962966, 0],
        'virial': -739038,
        'second': 0,
        'short': 45819522,
        'cut': 445,
        'squares': [
            [0, 3, 23295, [0, -1150450, -274940, 1767900, 5349530, 5660540, 4251880, -494680, -1347780, 3658690, -1168770, 0]],
            [0, 2, 29177996, [119490, 3854200, 1434940, -4210000, -4890600, -4019460, -2606300, -1270450, -830470, 1417940, 4028120, 0]],
            [0, 3, 4057613, [-216560, -2475950, -1754780, -72050, 1579930, 3701730, 4273070, 5078320, 5682510, 1131020, 0, 0]],
            [0, 3, 14111711, [-466470, -2052080, -1579240, -475960, 4424830, 4863210, 4520900, 3755850, 2872600, 3052560, 0, 0]],
            [0, 1, 20594035, [-5842290, -984540, 419430, 3695360, 4090450, 3772430, 2159630, 231940, -2533500, -3023780, -170, 0]],
            [0, 0, 387718, [3753550, -1917480, -3347820, -6685270, -3626340, 478000, 3858850, 2044330, -1055240, 1886390, -648500, 0]],
            [0, 2, 1351482, [218730, -4942480, -2749690, 2366810, 2850830, 3898990, 4059920, 3917940, 1247050, -2768090, -2354200, 0]],
            [0, 6, 185281, [1654120, 8002550, 5922210, 1068080, 273990, 1977400, -3550540, 2672180, 772660, -2778330, -184830, 0]],
            [0, 7, 282383, [396520, -1690150, -1108390, 249030, 859310, 38670, 1370840, -2088680, -2229480, -9218020, 0, 0]],
            [0, 3, 1408707, [1494760, 378540, -595190, -2867240, -5658560, -4467710, -3066270, 1646340, 2518320, -4355140, 0, 0]],
            [0, 1, 6420918, [-8082720, -1542910, -1041180, 129540, 3242210, 3219470, 1240150, -33260, -1927530, -2478070, 0, 0]],
            [0, 3, 2143452, [553180, 3247000, 1376070, -2989430, -2626360, -4892470, -1329910, -3743510, -5261950, -2430970, 0, 0]],
            [0, 1, 27019631, [-8376160, -1099360, -210450, 1863690, 3051780, 2541840, 1427500, -34870, -1625940, -2168200, 0, 0]],
            [0, 0, 38322, [0, 0, -4858900, -948050, -2089680, -1156800, 7104580, 4202770, -1278160, 123890, 0, 0]],
            [0, 3, 876419, [0, 0, 6816720, 332500, 2604930, 5382780, 2440240, -860190, 322530, 3295920, 0, 0]],
            [0, 3, 78132, [0, 0, 1908080, 1023660, 1660200, -286460, 3721290, 698260, -8839430, -44870, 0, 0]],
            [0, 8, 19477, [0, 0, -2771380, -1131360, -1889710, -1565610, 2271710, -2845260, 8219810, -2048390, 0, 0]],
            [0, 5, 3154357, [0, 0, -2760800, -102520, 1456260, 1024580, 3837560, 3285160, 5930320, 5339400, 0, 0]],
            [0, 3, 24800, [0, 0, -2458240, -555020, 2060920, 1401410, 3270190, -336710, 8429030, 2362540, 0, 0]],
            [0, 4, 243027, [0, 0, 1816710, 1352470, 1968600, -6306450, -3322600, -3746290, -3921280, -3282210, 0, 0]],
            [0, 5, 2169226, [0, 0, 510430, -2150460, 1371700, 2526940, -362660, 7162410, 4324370, 4088540, 0, 0]],
            [0, 6, 256615, [0, 0, 16610, -1980470, -4163460, 2110530, -1327380, 4204960, 2843950, 6837910, 0, 0]],
            [0, 1, 8290351, [0, 0, -4870730, 0, 3705180, 3302980, 3154790, 1576320, -1366720, -6110040, 0, 0]],
            [0, 1, 469591, [0, 0, -4661500, 0, 3499320, 3799270, 5111460, -2329840, -2435460, -3755540, 0, 0]],
            [0, 3, 624426, [0, 0, -7263720, 0, -371160, -1630110, 1512080, 1876540, 6012560, -1576290, 0, 0]],
            [0, 4, 7144102, [0, 0, 2539250, 0, -3441670, -4826270, -5012870, -4831480, -2411740, -2031160, 0, 0]],
            [0, 5, 1704639, [0, 0, 6102150, 0, 3037460, -3297330, -3516480, -2982440, -4268370, -1784820, 0, 0]],
            [0, 6, 27769, [0, 0, 1088250, 0, -4894920, 4144740, -6405120, -491840, 2661440, -3053830, 0, 0]],
        ],
    },
    {
        'kind': 'tag',
        'knots': [440, 490, 500, 550, 650, 750, 900, 1050, 1300, 1650, 2100, 3000],
        'force': [[[-9651109, -22113244, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [12052816, 5634454, 7265203, 9315509, 5703270, 3449700, 548292, -726460, -1273898, -2758754, 595921, 0]], [[-8207155, -7195810, -7290041, -2929156, -55906, 634782, 1324953, 565916, -890937, 0, -768955, 0], [3347897, 1950573, 1693302, 1010570, 1854024, 1728330, 1145751, 500226, 432585, 0, -2174628, 0]]],
        'ab': [-20752833, -29167091, -20419140, 0, 2024872, 3238611, 1622023, 0, 878093, 5478629, -6430558, 0],
        'bb': [-2303656, -396098, 0, 0, 2732525, 5264755, 7277669, 7091249, 3823822, -3910183, -8787878, 0],
        'type_shift': [19622488, -6458698],
        'virial': -3933939,
        'cut': 490,
        'squares': [
            [0, 4, 6373257, [0, 199580, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 465800, 196360, 0, 4104030, 1579030, 3561850, 4854300, 5516190, 3659780, -542980, 0]],
            [0, 6, 6693565, [0, -906600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -786980, 284320, -1404670, -903330, -3016910, -5629290, -7395260, -456350, 0]],
            [0, 2, 4178543, [0, -523730, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 266630, 496100, 3771620, 936770, 3897530, 4400720, 4784890, 515190, -4825240, -1818030, 0]],
            [1, 2, 2945488, [0, 111530, -1271210, 214040, -952650, -2504980, -3664210, -2726200, -446890, 3196560, 754150, 0, 0, 0, 0, -1772430, -2955760, -5008660, -2910930, -3585700, 608470, 795300, 0, 0]],
            [0, 3, 2882513, [0, 1445580, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3062800, -65020, 752590, -4192480, -769040, -4360370, -4834630, -5157160, 24020, 898440, 0]],
            [0, 4, 1183606, [0, -3520000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1588830, -41440, -832380, -1305980, 2197300, 2416940, 3130580, 5641200, 5501310, -356700, 0]],
            [0, 2, 23261553, [0, 1417580, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1335040, -1860690, -3092090, -4664380, -5955400, -3239920, -3607440, -443930, 911430, 1193010, 0]],
            [1, 2, 6803355, [0, 296620, 521420, 836300, 1762680, 2817430, 2922660, 2430760, -1804030, 178990, -905620, 0, 0, 0, 70420, 1790140, 5127330, 3782470, 4421230, 2037710, 644340, -1189290, 57460, 0]],
            [1, 3, 917505, [0, 537380, -1234600, -9500, 1277890, 3260460, 3001530, 793260, 450150, 1612910, -60760, 0, 0, 0, 1063020, 1657050, 4418020, 3392640, 4556560, 2410510, -158810, 3460250, 29420, 0]],
            [0, 4, 3753899, [0, -757630, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3981380, 998550, -347800, 1280010, 3008860, 870670, 4855250, 5728130, 3807970, -348220, 0]],
            [0, 0, 9077241, [0, 2267700, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5249620, 4060820, 4081820, 1865020, 436680, -1802460, -4169610, 242790, 3076690, 564850, 0]],
            [0, 3, 8999349, [0, 1587270, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1288590, 4077010, -1713230, -1542630, -1668090, -4037760, -6566480, -2923670, -378410, 1728460, 0]],
            [0, 3, 14433413, [0, -1773430, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -396780, 1853940, 2558000, 3389760, 4951100, 5146490, 3445490, 3198750, 93540, -1454200, 0]],
            [1, 1, 6819920, [0, 1216360, 822120, -1316840, -1119400, 140110, -1938650, -3131100, 708780, 4660270, 1170100, 0, 0, 0, 1732790, 4459240, -1506700, -2717500, -2941340, -1026840, 2020990, 3369470, 0, 0]],
            [0, 5, 1328380, [0, -1108030, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1358470, 481420, 829510, -572040, -459630, -4637880, -4537120, -6212370, -3705310, -1024740, 0]],
            [1, 2, 1834528, [0, -1921090, 1205450, -732350, -2219430, -2320000, -2735160, -3311750, 1187400, 1168260, 1295440, 0, 0, -1250090, 0, -2755430, -5024640, -4574460, -544800, -2012420, 155510, 1003360, 636050, 0]],
            [1, 3, 2650932, [0, -154970, 412270, 3591510, 3315900, 3368710, 1531140, 337080, 66150, 2102790, -410520, 0, 0, 1341710, 0, 1527270, 5044910, 3901010, 2600850, -546030, 863400, 2202480, -224470, 0]],
            [1, 3, 9563164, [0, -1199150, -1405150, 950590, 2439500, 2305790, 3330260, 3326540, 397240, 2901630, -329590, 0, 0, 475860, 618300, 844490, 2290770, 3225820, 3707970, 3032960, 2942230, 1628790, -1529950, 0]],
            [0, 5, 2732243, [0, -2248980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1537310, -1193190, -555110, 1162950, 2450460, 2844430, 2322420, 2724960, 7908850, -172990, 0]],
            [0, 6, 950643, [0, -2000140, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 160680, -557480, 156380, 1266490, -2614430, 2161400, 681550, -2398180, 8676350, -1016210, 0]],
            [0, 2, 9670432, [0, 461690, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1263530, -7830, -672460, -4986150, -3949740, -5786670, -3090510, -883950, 3515650, 1047850, 0]],
            [1, 2, 6841529, [0, 1568300, 1496410, 570160, 3786350, 2912070, 2565540, 1748680, 1424390, -2667200, -889740, 0, 0, 0, 1485580, 2286300, 3757380, 3912850, 3430010, 505760, 745350, -1558210, -847640, 0]],
            [1, 4, 2173073, [0, -718290, -1343250, 352110, 4158990, 3157200, 3838500, 2588960, 1415990, 1196110, 386560, 0, 0, 0, -860710, -369650, 1418870, 2127310, 2478420, 3241990, 4585110, 419460, 19270, 0]],
            [1, 6, 138054, [0, 448890, -1384520, 5750, 1253790, -1018320, -1200480, 2214620, -785670, -737800, 87930, 0, 0, 0, 395900, 290070, -175890, -1310150, -1978470, -1381790, -4941790, -7445780, -290750, 0]],
            [1, 4, 396857, [0, 80550, -1734690, -1410640, 1052580, 720150, 665120, 1665170, 3088230, 1432230, 523260, 0, 0, 0, 0, 743840, 3022610, 4273970, 5623360, 3109660, 1127680, 2771720, 296540, 0]],
            [1, 6, 1790383, [0, 301860, 132550, -1791170, 2051640, -1363480, -1998200, 1593110, -679360, -2873000, -517870, 0, 0, 0, 0, -68770, -1691790, -984180, -1882540, -3640410, -4052940, -6029930, -1296730, 0]],
            [0, 0, 228191, [0, -41250, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6156960, 2298360, 2379480, -5653930, 2494030, 3071830, 1811300, -491590, 0]],
            [0, 1, 310330, [0, -1400170, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3695130, 1832250, -8249140, 1800460, 2989300, 696920, -545630, -138270, 0]],
            [0, 2, 12891603, [0, -6086950, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5188830, 3414980, 1353230, 2558370, 3324780, 2172510, -156540, -433680, 0]],
            [0, 6, 283713, [0, -2550310, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4748160, -880110, 1594480, 2335320, 7656810, 1813750, 490680, 151750, 0]],
            [0, 4, 4440135, [11240, 2617260, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -198170, 184710, 1669980, -1126050, -1130380, -1025410, -3498230, -3584840, -7826220, -516560, 291820, 0]],
            [1, 5, 716343, [16890, 275990, 712890, 2275060, -533170, -3312730, -165430, -2393520, -5084460, -490780, 222850, 0, -36220, -36860, 61020, 79110, 1789780, -1887340, -2311980, -1822620, -5834340, -1253480, 162670, 0]],
            [0, 3, 8818388, [-76410, 1652880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -52450, -392870, -1551340, -4157520, -3683740, -3453560, -1615180, -4284030, -5482870, 58000, 943080, 0]],
            [0, 4, 389116, [35770, 1124360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -203770, 115630, -479790, -2112530, 464550, -7782380, -5183050, 2392260, -299580, -718590, -111550, 0]],
            [0, 5, 461898, [-8040, 1729920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 56530, -5640, 1299500, 3544020, 4408840, 541350, 1704520, 7179470, 1913770, 2216110, 23310, 0]],
            [1, 0, 334397, [-98000, 120210, -182630, -3227180, -3165200, 2940590, 2293160, -1277000, 2995340, 1736860, 19250, 0, -48650, 35420, -35120, 23650, 5180820, -2814000, 168890, -120550, -1111970, 3992090, -51350, 0]],
            [1, 2, 1862218, [6100, 424430, 475590, 4287190, 3596500, 2949180, 2807240, -470090, -1820500, 1985260, -305740, 0, -89820, -78960, -55090, -54260, 4620310, 4499830, 86620, -1118150, -922820, 598460, -217210, 0]],
            [1, 4, 707227, [-149270, -241050, -202050, -447850, 40230, 1751870, 5185630, 616760, 1319650, -381170, 240880, 0, -35160, -5720, -5760, -2980, 229270, 5520990, 4387570, 3116350, -2433360, -1373530, 293560, 0]],
            [1, 6, 136859, [49170, -116260, -558360, -1411090, -3004610, 3026050, -3009390, 1987770, 4282650, 1052260, -313140, 0, 65120, -2490, 39690, -8250, -633310, 2801540, -244940, 1687430, 5376460, 2618160, 135370, 0]],
            [0, 1, 2925922, [-101880, 2791580, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 63240, -107240, -707610, -5354070, 536350, 6545810, 898250, -3201180, -1292040, 2674880, 21080, 0]],
            [0, 2, 2407881, [167240, -1444120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -196000, -15370, 884710, 6033750, 3577580, 4789590, 2864090, -550010, 4026120, -451040, 34370, 0]],
            [0, 3, 372031, [-58880, 15640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -53950, -151590, 58120, -4467280, -5026090, -4284580, 2940700, 5194090, -230420, 429540, -726160, 0]],
            [0, 5, 1121298, [64770, -2066500, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -168840, -67780, -111890, 4043010, -3070250, -4596360, -747490, -6040000, -3369670, -467400, 409260, 0]],
            [1, 0, 512234, [209470, 218630, 299500, 1687010, 3406410, 1929140, -4850640, 1342330, 484500, -1992730, -1027740, 0, 127970, -13030, -82500, -55010, -2520800, -863330, 5817810, 1973410, 1048420, -2234940, -305470, 0]],
            [1, 2, 2799719, [176060, -67890, -763610, -3337050, -2924800, -3220420, -2216160, -779710, -273420, 662030, 1108240, 0, 117950, 144000, 158520, -177200, -5624050, -3851140, -3199490, -887850, 1982850, -741020, 34130, 0]],
            [1, 3, 551308, [-171420, 6410, 267530, 2241450, 1353110, 3959600, -106330, 1608820, 5285000, 115710, -1058920, 0, 4970, 20300, 20780, 1009970, 2254940, 4742160, 1758550, -24930, 1097950, 3529010, -594720, 0]],
            [0, 0, 522733, [41380, -1027610, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 87300, 287140, -748440, -2122170, -4610200, -2074900, 7535500, 708580, -3152580, -1001710, 35260, 0]],
            [0, 1, 5371108, [-143340, 2513440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -583960, -753330, -1615430, -4327370, 2958580, 5602770, 3094060, -2130410, -3996660, 926600, 574270, 0]],
            [0, 2, 3180841, [-113470, 2207410, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -201910, -430030, -1042030, -5936690, -6923760, -2423750, -1620540, 760140, -1067820, -192360, -603720, 0]],
            [0, 3, 1798474, [-47950, -3146120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -266130, -198740, 504950, -3982970, -6030980, -2166970, 2840180, 3633750, 3250410, 862980, -470270, 0]],
            [0, 4, 4849864, [35400, 2456600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -375410, 273770, 888180, -2514540, -1366450, -2404830, -3197510, -5375280, -4439580, -4422860, 772320, 0]],
            [0, 6, 602373, [-6600, 2665580, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -87280, 32520, 335660, 3580740, 1433270, 2391920, -5546650, -3321910, -4604680, -3023260, -180230, 0]],
            [1, 0, 427278, [251210, 138990, -263600, 5168510, 2684380, -898210, -959910, -2856550, -1790730, -2879100, -246250, 0, 54030, 42600, -600, -862610, -5646820, 2559440, 291560, 1470490, -903520, -1491800, -93950, 0]],
            [1, 1, 732697, [-330920, -464320, -475020, -858940, -835850, -708260, 3018250, 3241740, 586770, -5940260, -1154440, 0, -223920, -102090, -139260, -1318310, -1369570, 3221330, 3830910, -1527470, -2953110, -1061990, -22930, 0]],
            [1, 3, 2628564, [-75400, -36770, -450320, 398310, 1628460, 4804270, 1287740, 2081260, 2075030, 2645940, -680880, 0, -20980, -14490, -27730, 936410, 2371430, 3924250, 1558010, 4165560, 2010600, 3220150, -213260, 0]],
            [1, 5, 596405, [-28280, -142320, -674120, 1689640, 1697150, -679750, 1976720, -1427040, 5165080, 496370, -9400, 0, 8970, -1320, 14130, -222030, -1358570, 2309320, 2714800, 2814060, 5837140, 1967030, 13870, 0]],
        ],
    },
    {
        'kind': 'long',
        'knots': [485, 550, 650, 750, 900, 1050, 1300, 1700, 2100, 2950, 3000],
        'force': [26093800, 18076536, 32026719, 29019624, 19635059, 10029751, 0, 377894, 8709965, 0, 0],
        'virial': -24427774,
        'second': 75927704,
        'short': 0,
        'cut': 0,
        'squares': [
            [0, 2, 14034802, [2047890, 1324530, 4927650, 5436780, 3481300, 2685600, 1901720, -4126980, -90, 0, 0]],
            [0, 3, 20669902, [-2012230, -4953280, -3417150, -4409020, -3251100, -3071150, -3403960, -2999780, 756000, 0, 0]],
            [0, 4, 7702050, [-1894340, 1928960, 2432510, 3131870, 3917370, 4442790, 4903520, 4020550, -686030, 0, 0]],
            [0, 4, 10261049, [1042070, 539670, -3008400, -3329160, -3381020, -1636710, 3248280, 2952400, -6710370, 0, 0]],
            [0, 4, 21044430, [-2248330, -1242240, 4290740, 4656860, 5347560, 4120180, 1911300, 837720, 1738940, 0, 0]],
            [0, 2, 21084703, [-2738030, -2130500, -6541090, -5239240, -2785840, -1387750, -659520, 2710880, 0, 0, 0]],
            [0, 1, 22596205, [-6620260, -6012000, 1427120, 2107190, 2714280, 747440, -1312820, -1811060, 10, 0, 0]],
            [0, 3, 47408621, [-5217580, -659600, 2128150, 2557900, 4947580, 4047450, 3382180, 1201470, -1935270, 0, 0]],
            [0, 5, 15394738, [-3723140, -1112060, 1295390, 2306810, 4303900, 4244020, 4861190, 3386700, 2174880, 0, 0]],
            [0, 3, 86001143, [-1059690, -710560, -4835340, -4955960, -4439210, -3396890, -3226190, -2934660, 326280, 0, 0]],
            [0, 5, 20136121, [3935040, 1984020, -1546810, -2467580, -4475460, -4918420, -4296700, -1822420, -2211430, 0, 0]],
            [0, 3, 20124852, [4689140, 5827250, 4671790, 3525810, 1546760, 394340, -826650, 2708140, 215090, 0, 0]],
            [0, 3, 1544987, [1009140, -3683920, -3395190, -3898170, -4447090, -3902960, -4281600, -1859640, 1014100, 0, 0]],
            [0, 2, 3860415, [-1995990, -4063490, -4224020, -5319210, -2709900, -2706510, -1835700, 3722620, 1442530, 0, 0]],
            [0, 1, 99737897, [7875300, 4266420, -641520, -1787090, -2338930, -945240, 1080130, 1246690, -1624020, 0, 0]],
            [0, 3, 15577782, [7083060, 3728840, 3697790, 3455580, 250380, 558270, 757010, 2361000, 260530, 0, 0]],
            [0, 4, 31482208, [-2104980, -3313660, 3064450, 3737050, 4495560, 4212120, 3608880, 3033860, 1197800, 0, 0]],
            [0, 3, 4531630, [6527180, 4784040, 4254360, 1124310, 249950, -2141910, -2897360, 573780, 51970, 0, 0]],
            [0, 3, 3512235, [8192570, 4055160, 409970, 1641470, -1332150, -1455430, -1668180, 1254460, 97960, 0, 0]],
            [0, 6, 4353756, [-2709330, 901850, -1196380, 1074080, 2322150, 974070, 4686090, 7705700, -17810, 0, 0]],
            [0, 3, 665838, [-4299390, 667350, 6035270, 2424130, 5045730, 2810450, 1080340, 810710, -394180, 0, 0]],
            [0, 6, 4760583, [-4002010, -473490, 959800, 1125500, 3125690, 4087300, 4700730, 5545520, 9330, 0, 0]],
            [0, 6, 3608045, [-3281880, -268790, -472670, 1414560, 2707920, 2682740, 5187700, 6621990, 254150, 0, 0]],
            [0, 2, 3572180, [-394740, -2661090, -2215840, -4948910, -4123620, -4310460, -1988290, 4367150, 2204260, 0, 0]],
            [0, 3, 7283721, [5870950, 1678330, -522830, -1683790, -3343460, -4459490, -4782070, -396760, 1274480, 0, 0]],
            [0, 4, 21778422, [-1479220, 1187830, 1280710, 2205400, 2883930, 3675660, 6188860, 5115750, -1716820, 0, 0]],
            [0, 5, 1584846, [3766720, 4817460, -2065970, -3294320, -1681370, -5155770, -2894810, 2803140, -1561740, 0, 0]],
            [0, 1, 6510866, [-6952360, -1955710, 4523120, -285880, 3343660, 795150, 383310, -3136180, -111490, 0, 0]],
            [0, 2, 25749710, [-2273820, -2830890, -5829100, -4857140, -2818500, -2270960, -1320110, 3810150, 278320, 0, 0]],
            [0, 4, 1708519, [2054940, -883270, -2586260, -5995120, -5853200, -3993580, 776600, 691230, -311890, 0, 0]],
            [0, 5, 516528, [2845000, 388350, -474950, 390300, -4225230, -280340, -3851920, -7582420, 69750, 0, 0]],
            [0, 7, 660436, [2406050, -2791930, 4753290, -2085410, -870430, 121650, -4136880, -6285160, -1040, 0, 0]],
            [0, 3, 13001383, [4670490, 5125330, 5159600, 3540850, 2422920, 1842680, 961850, 1695790, -130940, 0, 0]],
            [0, 8, 981168, [5856170, 6210870, 1842270, 3181380, -3592000, -78110, -493710, -245850, -849290, 0, 0]],
            [0, 0, 12232, [4730, 370690, 6635050, -3091570, 772440, -2634210, 4354610, -4447040, -75830, 0, 0]],
            [0, 2, 7909263, [-3900210, -2449490, -7583370, -4067340, -995270, 1013530, 73860, 1277130, 447640, 0, 0]],
            [0, 6, 870372, [3915920, 1540100, -5065710, 512610, -2710620, -4182100, -3156110, -4483550, 63440, 0, 0]],
        ],
    },
]


def monomial(axis, exponent):
    return {tuple(exponent if index == axis else 0 for index in range(3)): 1}


def add(*polynomials):
    result = defaultdict(int)
    for poly in polynomials:
        for key, value in poly.items():
            result[key] += value
    return {key: value for key, value in result.items() if value}


def scale(poly, factor):
    if not factor:
        return {}
    return {key: value * factor for key, value in poly.items()}


def constant(value):
    return scale(ONE, value)


def multiply(first, second):
    result = defaultdict(int)
    for (a, b, c), p in first.items():
        for (d, e, f), q in second.items():
            result[a + d, b + e, c + f] += p * q
    return {key: value for key, value in result.items() if value}


def shift(poly, axis, exponent):
    result = {}
    for key, value in poly.items():
        new_key = list(key)
        new_key[axis] += exponent
        result[tuple(new_key)] = value
    return result


def linear(values, cell, axis, knots):
    slope = (values[cell + 1] - values[cell]) / (knots[cell + 1] - knots[cell])
    return add(constant(values[cell] - knots[cell] * slope),
               scale(monomial(axis, 1), slope))


def bilinear(matrix, i, j, axis_i, axis_j, knots):
    left = linear(matrix[:, j], i, axis_i, knots)
    right = linear(matrix[:, j + 1], i, axis_i, knots)
    slope = scale(add(right, scale(left, -1)), 1 / (knots[j + 1] - knots[j]))
    return add(left, scale(slope, -knots[j]), shift(slope, axis_j, 1))


@lru_cache(maxsize=None)
def angle_polynomial(x, y, opposite, order):
    if order == 0:
        return ONE
    numerator = add(monomial(x, 2), monomial(y, 2), scale(monomial(opposite, 2), -1))
    cosine = scale(shift(shift(numerator, x, -1), y, -1), Fraction(1, 2))
    if order == 1:
        return cosine
    previous = angle_polynomial(x, y, opposite, order - 1)
    earlier = angle_polynomial(x, y, opposite, order - 2)
    return add(scale(multiply(cosine, previous), 2), scale(earlier, -1))


def rational(value):
    if not isinstance(value, int):
        raise ValueError("A certificate coefficient is not an integer")
    return Fraction(value, SCALE)


def prepare(data):
    knots = [Fraction(x, 1000) for x in data["knots"]]
    assert knots == sorted(set(knots)) and knots[0] > 0 and knots[-1] == 3
    type_count = 2 if data["kind"] == "tag" else 1
    raw = data["force"] if type_count == 2 else [[data["force"]]]
    force = [[[rational(x) for x in row] for row in group] for group in raw]
    assert all(len(row) == len(knots) for group in force for row in group)
    grams = [{} for _ in range(type_count)]
    size = len(knots) * type_count
    for center, order, weight, row in data["squares"]:
        assert 0 <= center < type_count and 0 <= order <= 8
        assert len(row) == size and weight >= 0
        if order not in grams[center]:
            grams[center][order] = np.zeros((size, size), dtype=object)
        vec = np.array([rational(x) for x in row], dtype=object)
        grams[center][order] += rational(weight) * np.outer(vec, vec)
    assert data.get("second", 0) >= 0 and data.get("short", 0) >= 0
    return knots, force, grams


def triple_polynomial(data, prepared, cells, types):
    knots, force, grams = prepared
    n = len(knots)
    inverses = add(*(monomial(i, -3) for i in range(3)))
    mean_inverse_cube = scale(inverses, Fraction(1, 3))
    if data["kind"] == "long":
        result = constant(Fraction(-26, 56))
        for i in range(3):
            j, k = (i + 1) % 3, (i + 2) % 3
            cosine = angle_polynomial(i, j, k, 1)
            angular = add(scale(multiply(cosine, cosine), 9), constant(-4))
            result = add(result, scale(monomial(i, -3), Fraction(1, 2)),
                         scale(monomial(i, -6), Fraction(-40, 6 * 64)),
                         scale(shift(shift(angular, i, -3), j, -3), Fraction(-4, 64)))
    else:
        result = add(mean_inverse_cube, constant(Fraction(-13, 7)))

    virial = add(*(add(monomial(i, 2), scale(monomial(i, -1), -1)) for i in range(3)))
    result = add(result, scale(virial, -rational(data["virial"])))
    if data.get("second"):
        result = add(result, scale(add(constant(Fraction(13, 7)),
                                       scale(mean_inverse_cube, -1)), -rational(data["second"])))
    if data.get("short"):
        cutoff = Fraction(data["cut"], 1000)
        assert cutoff in knots
        short_sides = sum(knots[i + 1] <= cutoff for i in cells)
        result = add(result, constant(-rational(data["short"]) *
                                      (Fraction(short_sides, 3) - Fraction(1, 28))))

    if data["kind"] == "tag":
        ab = [rational(x) for x in data["ab"]]
        bb = [rational(x) for x in data["bb"]]
        aab = types == (0, 0, 1)
        abb = types == (0, 1, 1)
        result = add(result,
                     constant(-rational(data["type_shift"][0]) * (aab - Fraction(6, 56))),
                     constant(-rational(data["type_shift"][1]) * (abb - Fraction(30, 56))))
        for i, center_type in enumerate(types):
            neighbor_type = types[(i + 1) % 3]
            if center_type != neighbor_type:
                result = add(result, scale(linear(ab, cells[i], i, knots),
                                           Fraction(1, 6) - aab))
            if center_type == neighbor_type == 1:
                result = add(result, scale(linear(bb, cells[i], i, knots),
                                           Fraction(1, 3) - abb))

    # Side i joins vertices i and i+1. Sides previous and i meet at vertex i.
    for i in range(3):
        previous, following = (i - 1) % 3, (i + 1) % 3
        center = types[i]
        old_type, new_type = types[previous], types[following]
        old_cell, new_cell = cells[previous], cells[i]
        old_force = add(monomial(previous, -2), scale(monomial(previous, 1), -1))
        new_force = add(monomial(i, -2), scale(monomial(i, 1), -1))
        old_h = linear(force[center][old_type], old_cell, previous, knots)
        new_h = linear(force[center][new_type], new_cell, i, knots)
        cosine = angle_polynomial(previous, i, following, 1)
        result = add(result,
                     scale(add(multiply(old_h, old_force), multiply(new_h, new_force)),
                           Fraction(-1, 6)),
                     scale(multiply(add(multiply(old_h, new_force),
                                        multiply(new_h, old_force)), cosine), -1))
        old_indices = slice(old_type * n, (old_type + 1) * n)
        new_indices = slice(new_type * n, (new_type + 1) * n)
        for order, matrix in grams[center].items():
            cross = bilinear(matrix[old_indices, new_indices], old_cell, new_cell,
                             previous, i, knots)
            diag_old = bilinear(matrix[old_indices, old_indices], old_cell, old_cell,
                                previous, previous, knots)
            diag_new = bilinear(matrix[new_indices, new_indices], new_cell, new_cell,
                                i, i, knots)
            result = add(result,
                         scale(multiply(cross, angle_polynomial(previous, i, following, order)), -1),
                         scale(add(diag_old, diag_new), Fraction(-1, 12)))
    return result


@lru_cache(maxsize=512)
def basis_change(a, b, degree):
    # One common positive factor clears all denominators for this axis.
    denominator = lcm(*(comb(degree, i) for i in range(degree + 1)))
    matrix = np.zeros((degree + 1, degree + 1), dtype=object)
    for i in range(degree + 1):
        for k in range(degree + 1):
            total = 0
            for j in range(min(i, k) + 1):
                total += (comb(k, j) * a**(k - j) * (b - a)**j * comb(i, j)
                          * (denominator // comb(degree, j)))
            matrix[i, k] = 1000**(degree - k) * total
    return matrix


def lower_controls(poly, box):
    low = [min(key[i] for key in poly) for i in range(3)]
    high = [max(key[i] for key in poly) for i in range(3)]
    degrees = [b - a for a, b in zip(low, high)]
    denominator = lcm(*(Fraction(value).denominator for value in poly.values()))
    coefficients = np.zeros(tuple(degree + 1 for degree in degrees), dtype=object)
    for key, value in poly.items():
        value = Fraction(value)
        index = tuple(key[i] - low[i] for i in range(3))
        coefficients[index] = value.numerator * (denominator // value.denominator)
    for axis, (a, b) in enumerate(box):
        transform = basis_change(a, b, degrees[axis])
        coefficients = np.moveaxis(np.tensordot(transform, coefficients, axes=(1, axis)),
                                   0, axis)
    largest = max(-int(coefficients.min()), int(coefficients.max()))
    shift_bits = max(0, largest.bit_length() - 50)
    return (coefficients // (2**shift_bits)).astype(np.int64)


def split(controls, axis):
    row = np.moveaxis(controls, axis, 0)
    left = np.empty_like(row)
    right = np.empty_like(row)
    left[0] = row[0]
    right[-1] = row[-1]
    for level in range(1, len(left)):
        row = (row[:-1] + row[1:]) // 2
        left[level] = row[0]
        right[-1 - level] = row[-1]
    return np.moveaxis(left, 0, axis), np.moveaxis(right, 0, axis)


def outside_triangle(box):
    return any(box[i][0] > box[(i + 1) % 3][1] + box[(i + 2) % 3][1]
               for i in range(3))


def check_box(poly, root):
    controls = lower_controls(poly, root)
    initial = tuple((a * GRID, b * GRID) for a, b in root)
    stack = [(controls, initial, 0)]
    visited = 0
    while stack:
        controls, box, depth = stack.pop()
        visited += 1
        if int(controls.min()) > 0 or outside_triangle(box):
            continue
        if depth >= 56:
            raise ArithmeticError(("unresolved box", box))
        axis = max(range(3), key=lambda i: box[i][1] - box[i][0])
        a, b = box[axis]
        assert (a + b) % 2 == 0
        mid = (a + b) // 2
        left, right = split(controls, axis)
        stack.append((right, box[:axis] + ((mid, b),) + box[axis + 1:], depth + 1))
        stack.append((left, box[:axis] + ((a, mid),) + box[axis + 1:], depth + 1))
    return visited


def cases(data, part):
    knots = data["knots"]
    indices = range(len(knots) - 1)
    if part == "AAB":
        assert data["cut"] in knots
        return ((i, a, b) for i in indices if knots[i + 1] <= data["cut"]
                for a, b in combinations_with_replacement(indices, 2))
    if part == "ABB":
        return ((a, i, b) for a, b in combinations_with_replacement(indices, 2)
                for i in indices)
    return combinations_with_replacement(indices, 3)


def run(part, data, types):
    prepared = prepare(data)
    knots = data["knots"]
    cells_checked = boxes = 0
    for cells in cases(data, part):
        box = tuple((knots[i], knots[i + 1]) for i in cells)
        if outside_triangle(box):
            continue
        boxes += check_box(triple_polynomial(data, prepared, cells, types), box)
        cells_checked += 1
    print(f"{part}: {cells_checked} cells, {boxes} boxes", flush=True)
    return boxes


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    short, tagged, long = CERTIFICATES
    assert short["knots"][0] == 265 and short["cut"] == 445
    assert tagged["knots"][0] <= short["cut"] and tagged["cut"] >= long["knots"][0]
    assert tagged["knots"][0] == 440 and tagged["cut"] == 490 and long["knots"][0] == 485
    parts = [("short", short, (0, 0, 0)), ("AAB", tagged, (0, 0, 1)),
             ("ABB", tagged, (0, 1, 1)), ("BBB", tagged, (1, 1, 1)),
             ("long", long, (0, 0, 0))]
    chosen = None if len(sys.argv) == 1 else sys.argv[1]
    if len(sys.argv) > 2 or (chosen is not None and chosen not in [p[0] for p in parts]):
        raise SystemExit("Expected one of short, AAB, ABB, BBB, long or no argument")
    total = sum(run(part, data, types) for part, data, types in parts
                if chosen is None or chosen == part)
    print(f"Exact verification passed for {total} boxes.")


if __name__ == "__main__":
    main()
```
