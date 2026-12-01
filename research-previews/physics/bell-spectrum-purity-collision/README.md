# Stabilizer purity at a bipartite Bell spectrum

For a bipartite pure state in two finite qubit registers, write its sorted Schmidt amplitudes as $\mu_0\ge\mu_1\ge\cdots\ge0$, with $\sum_i\mu_i^2=1$. Denote the full stabilizer purity by $F=2^{-n}\sum_{P}|\langle\psi|P|\psi\rangle|^4$, where $n$ counts both registers and $P$ ranges over Hermitian Paulis without global signs. Let $F_{\rm opt}$ be the maximum over local bases and $F_{\rm CB}$ the value when the sorted amplitudes multiply matching computational words. Define
\[
 q=(\mu_0+\mu_1)^2/2,\quad r=(\mu_0-\mu_1)^2/2,\quad
 s=1-q,\qquad
 C=r^2+\frac12\sum_{i\ge2}\mu_i^4+
       3\sum_{j\ge1}\mu_{2j}^2\mu_{2j+1}^2 .
\]
Missing amplitudes are set to zero. In particular $s=r+\sum_{i\ge2}\mu_i^2$, and $C\le s^2$. For $0\le s\le1/256$ we obtain
\[
 q^4+14q^2 C\ \le\ F_{\rm CB}\ \le\ F_{\rm opt}\ \le\
 q^4+14q^2C+
 \left(\frac{28}3 q s+\frac8{\sqrt7}\sqrt q\,s^{3/2}\right)(s^2-C)+s^4 .\tag{1}
\]
Thus the ordered computational placement agrees with the optimum through second order in $s$, uniformly in both register dimensions, Schmidt rank and relative proportions of the smaller Schmidt values. The absolute possible gain is less than $10s^3$ for $s>0$ in this interval. Formula (1) gives the actual second-order coefficient for each spectrum. It allows unequal top amplitudes. For the rank-seven proposal this controls a neighborhood of a Bell pair with five arbitrary smaller modes. Exact optimality throughout that neighborhood is still open.

For example, let the top two squared amplitudes equal $(1-s)/2$ and each of five smaller ones equal $s/5$. Then $C=17s^2/50$. In the sorted placement the four nonreference Bell probabilities are $2s/5,2s/5,s/10,s/10$ on binary words $2,4,6,7$. Of their distinct triples, only $2,4,6$ has XOR zero; the four do not form an affine plane. Counting the rank-one and rank-two affine cubes gives
\[
 F_{\rm CB}=q^4+\tfrac{119}{25}q^2s^2+
             \tfrac{336}{125}qs^3+\tfrac{313}{625}s^4 .
\]
In this non-dyadic family (1) bounds the possible gain by
$(434/125)qs^3+(132/(25\sqrt7))\sqrt q\,s^{7/2}+(312/625)s^4$. In particular the cubic coefficient of this upper gap is below $3.5$ as $s\downarrow0$.

Sierant proved exact computational-placement optimality at rank at most six and for dyadic-staircase spectra. His Theorems 3 and 4 give arbitrary-spectrum entropy bounds via dyadic shells and comparator spectra. Our earlier rank-seven spectral and rank-six-boundary estimates used his exterior-power compression. Here we use a different measurement inequality, quantitative stability of a rank-two overlap, and the earlier fourth-moment cube estimate. The separate closest-fidelity result in [Closest.md](Closest.md) determines an extremal pure-state curve; (1) does not require that refinement. [Sierant, Theorems 1–4](https://arxiv.org/html/2609.13106v2) · [Rank-seven proposal](https://github.com/lefttosolve2/open-math-agents/pull/159552) · [Preceding spectral estimate](https://github.com/jh005479-sudo/open-math-agents/tree/12e6c025d15878a12aa41190a9cd1a263a19adbb/research-previews/physics/rank-seven-pfaffian-bound) · [Pauli-moment cube estimate (F1)](https://github.com/jh005479-sudo/open-math-agents/blob/63307800bdea6f52f7405deaf3d39268a43fa20e/research-previews/physics/rank-seven-spectral-boundary/Fidelity.md)

The dyadic single-vector fidelity used below was solved exactly over local bases by Sierant and by Viscardi, Leone and Hamma. Liu and Cui prove nonnegative second variation of the stabilizer Rényi entropy at the sorted placement for integer orders at least two. Equation (1) bounds the **global** fourth-moment optimization at fixed spectrum near one Bell pair. The extremization in (2) is instead over the entire outcome distribution of a single Bell-basis measurement. [Sierant, Theorem 1](https://arxiv.org/abs/2608.28563) · [Viscardi, Leone and Hamma](https://arxiv.org/abs/2609.04119) · [Liu and Cui, Eq. (5)](https://arxiv.org/html/2609.01993v2)

## Exact measurement collision with one Bell pair

A complete stabilizer basis is the common eigenbasis of a maximal commuting Pauli group. Its members are Pauli translates of each other. If a member has one Bell pair across the cut, local Clifford changes put it in the form of a Bell pair times fixed local auxiliary qubits. Its Pauli translates form the four-element Bell basis independently on every pair of local auxiliary labels. This use of the bipartite stabilizer normal form follows Fattal, Cubitt, Yamamoto, Bravyi and Chuang and Audenaert and Plenio. [Fattal et al.](https://arxiv.org/abs/quant-ph/0406168) · [Audenaert and Plenio](https://arxiv.org/abs/quant-ph/0505036)

Let $M$ be a complex rectangular coefficient matrix. Its squared Hilbert–Schmidt norm is the unnormalized state's total weight. In any such basis let $p_i$ be the squared overlaps with its members. The exact maximum for fixed singular values $\mu_i$, allowing arbitrary Schmidt frames, is
\[
    \max\sum_i p_i^2=B(\mu)
      :=\tfrac12\sum_i\mu_i^4+3\sum_j\mu_{2j}^2\mu_{2j+1}^2 .\tag{2}
\]
This is the collision probability for one measurement. Equation (1) concerns the entire fourth Pauli moment.

Group rows and columns by pairs differing in their Bell bit. In each $2\times2$ block $D$ with singular values $u,v$, the four Bell probabilities sum to $u^2+v^2$. Each is at most $(u+v)^2/2$ by the trace singular-value inequality for a normalized unitary Bell matrix. This cap is at least half the total, so concentrating the weights up to the cap bounds the sum of their squares by $\frac12(u^4+v^4)+3u^2v^2$. Also
\[
  \sum_D\operatorname{tr}[(D^*D)^2]\le\operatorname{tr}[(M^*M)^2].
\]
Indeed for fixed input column pair $\beta$, the diagonal block of $M^*M$ equals $\sum_\alpha D_{\alpha\beta}^*D_{\alpha\beta}$. Products of two positive matrices have nonnegative trace. Summing over $\beta$ discards only the squared Hilbert–Schmidt norms of the off-diagonal blocks of $M^*M$.

We need a matching bound for determinants,
\[
        \sum_D|\det D|^2\le\sum_j\mu_{2j}^2\mu_{2j+1}^2 .\tag{3}
\]
On every input pair take the skew unitary $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ with an independent random sign, and form their block sum $J_\epsilon$. In the skew matrix $K=M J_\epsilon M^{\mathsf T}$, the distinguished entry on output pair $\alpha$ is $\sum_\beta\epsilon_\beta\det D_{\alpha\beta}$. By averaging the absolute square, the left side of (3) is at most $\mathbb E\|K\|_{\rm HS}^2/2$. The strictly positive singular values of any complex skew matrix occur in pairs $k_0,k_0,k_1,k_1,\ldots$. For completeness, on each nonzero eigenspace of $KK^*$ of eigenvalue $k^2$, the conjugate-linear map $v\mapsto K\bar v/k$ is an antiunitary whose square is $-I$ since $\bar K=-K^*$. Such an eigenspace splits into orthogonal pairs $v,K\bar v/k$.

Submultiplicativity of the $2h$th exterior-power norm and the unitarity of $J_\epsilon$ give
\[
       \prod_{j<h}k_j^2\le\prod_{i<2h}\mu_i^2 .
\]
These ordered partial-product bounds imply $\sum_j k_j^2\le\sum_j\mu_{2j}^2\mu_{2j+1}^2$. Indeed for $x_j=k_j^2$, $y_j=\mu_{2j}^2\mu_{2j+1}^2$ they imply $\sum_j[\log(x_j/t)]_+\le\sum_j[\log(y_j/t)]_+$ at each $t>0$ by taking the maximum over all prefix lengths. Integrate in $t$ and use $\int_0^x\log(x/t)\,dt=x$; zero terms contribute zero. This proves (3), hence the upper bound in (2). The rectangular diagonal $M$ with sorted entries attains equality: a pair $u,v$ gives the two nonzero probabilities $(u+v)^2/2,(u-v)^2/2$.

In the sorted placement the first entry in this Bell basis has weight $q$, the other nonzero entry in its block has weight $r$, and the remaining probabilities have squared sum $B(\mu_2,\mu_3,\ldots)$. Transform this Bell basis to computational words by its Clifford measurement circuit, using the same real Bell-vector convention on every block. The diagonal matrix gives nonnegative amplitudes $(u+v)/\sqrt2,(u-v)/\sqrt2$ in those coordinates. In the nonnegative affine cube expansion of $F$, the all-reference term is $q^4$, and the fourteen rank-one terms for each other word contribute fourteen times the product of its squared probability and $q^2$. This proves the first inequality in (1).

## Locating a high-weight Bell outcome

It suffices to bound states whose purity is at least $F_{\rm CB}$. Since $F_{\rm CB}\ge q^4\ge1-4s$, such a state has a stabilizer outcome of probability $p\ge 1-8s$. To see this, put $m_P=|\langle P\rangle|^2$. The Paulis with $m_P>1/2$ commute pairwise by the anticommuting-pair uncertainty inequality. They extend to a maximal commuting Pauli group. Since $2^{-n}\sum_Pm_P=1$ and $0\le m_P\le1$, the $2^{-n}$-normalized total $m_P$ on those heavy Paulis is at least $2F-1$. The normalized sum on the whole commuting group is the measurement collision $\sum_j p_j^2$, which is at most $\max_j p_j$.

A bipartite stabilizer vector has flat Schmidt rank $k$ a power of two. Its overlap with $M$ is at most $\sum_{i<k}\mu_i/\sqrt k$. For $k=1$ this is bounded by $(1+\sqrt s)/\sqrt2$, since $\mu_0=(\sqrt q+\sqrt r)/\sqrt2$. For $k\ge4$ it is bounded by $\sqrt{2/k}\sqrt q+\sqrt{1-2/k}\sqrt s\le1/\sqrt2+\sqrt s$. Both are strictly smaller than $\sqrt{1-8s}$ throughout $s\le1/256$. Thus the identified state has exactly one Bell pair. In the corresponding measurement basis its block is distinguished. Its probability satisfies $p\le q$ by the same singular-value bound. Put $\delta=q-p$, $e=1-p=s+\delta$; then $0\le\delta\le7s$ and $e\le8s$. If $s=0$, the result follows directly from $F\le1$.

Write the top-two part of $M$ in singular frames $U_L,U_R$, let $U=U_LU_R^*$, and let $R$ be the remaining matrix with operator norm $\mu_2$. The distinguished Bell state has coefficient matrix $V/\sqrt2$, where $V$ is a rank-two partial isometry; choose its phase so $\operatorname{tr}(V^*M)=\sqrt{2p}$. Set $X=2-\operatorname{Re}\operatorname{tr}(V^*U)=\|V-U\|_{\rm HS}^2/2$, and let $P,Q$ denote the range and initial projections of $V$. The loss in the real overlap from the first two singular directions is at least $\mu_1 X$ because each diagonal matrix element of the contraction $U_L^* V U_R$ has real part at most one. The tail can offset at most $2\mu_2 X$: writing $V=V_LV_R^*$, both $\|(I-U_LU_L^*)V_L\|_{\rm HS}$ and $\|(I-U_RU_R^*)V_R\|_{\rm HS}$ are bounded by $\|V-U\|_{\rm HS}$. Cauchy–Schwarz and the operator bound of $R$ give the claim. Consequently
\[
       X\le\frac{\sqrt 2\,\delta}
            {(\mu_1-2\mu_2)(\sqrt q+\sqrt p)}\le\tfrac32\delta .\tag{4}
\]
For the final inequality one can use $\mu_1=(\sqrt q-\sqrt r)/\sqrt2>13/20$, $\mu_2\le1/16$, and $\sqrt q+\sqrt p>31/16$. Also $\mu_0<19/25$ and $\mu_0+\mu_2<5/6$.

## The other probabilities in the same measurement

Let $T$ be the sum of the squared probabilities of every outcome except the distinguished one. We claim
\[
                         T\le C+48s\delta . \tag{5}
\]
The remaining three probabilities in the distinguished block $PMQ$ sum to at most $\mu_0^2+\mu_1^2-p=r+\delta$, by singular-value contraction under orthogonal projections. Their contribution to $T$ is at most $r^2+9s\delta$.

Each mixed strip $PM(I-Q)$ or $(I-P)MQ$ has Hilbert–Schmidt norm at most $(\mu_0+\mu_2)\sqrt{2X}$. For the top part, bound the wrong-side projection of its singular frame by $\|V-U\|_{\rm HS}$. For $R$, use its vanishing on the top singular spaces to bound its projection on the indicated distinguished frame by the same number, and apply $\|R\|_{\rm op}\le\mu_2$. Hence the total of both strips' probabilities is at most $4(\mu_0+\mu_2)^2 X$. Each individual probability is at most $e\le8s$. These strips contribute at most $(100/3)s\delta$ to $T$.

In the outer matrix $(I-P)M(I-Q)$, the top part has Hilbert–Schmidt norm at most $2\mu_0X$ by using the left and right wrong-side frame bounds together. The projected $R$ has singular values bounded termwise by those of $R$. Its Bell coefficients have fourth-power sum at most $B(\mu_2,\ldots)$ by (2) and positivity of that polynomial. If an exterior register has dimension zero, this term vanishes; otherwise the paired-block proof of (2) works on the complement. The $\ell^4$ triangle inequality, $\ell^4\le\ell^2$, and (4) bound the fourth root of the total outside collision by
\[
  B(\mu_2,\ldots)^{1/4}+(7/3)\delta .
\]
Here $B^{1/4}\le\sqrt s$ and $(7/3)\delta\le(49/48)\sqrt s$. The difference of fourth powers is therefore bounded by $4(97/48)^3s^{3/2}(7/3)\delta\le5s\delta$. Adding the three bounds proves (5). This block argument prevents a first-order loss in the square root of $\delta$ from altering the second-order coefficient.

## Applying the fourth-moment cube estimate

The real-absolute cube bound (F1), before its final relaxation, applies in any stabilizer frame, including complex states. It gives
\[
 F\le p^4+14p^2T+D(p,e)(e^2-T)+e^4,\qquad
 D(p,e)=\tfrac{28}3pe+\tfrac8{\sqrt7}\sqrt p\,e^{3/2} .
\]
In this range $D(p,e)\le13e<14p^2$. Substitute the upper bound (5) for $T$, and put $D_0=D(q,s)$. The excess over the right-hand side of (1) is at most
\[
 -\tfrac72\delta+14\cdot48s\delta+
 (D(p,e)-D_0)(s^2-C)+D(p,e)(e^2-s^2)+e^4-s^4 .
\]
Here $q^4-p^4\ge4p^3\delta\ge(7/2)\delta$. The derivative in $e$ of $D(q,e)$ on $[0,1]$ is at most $28/3+12/\sqrt7<14$, so $D(p,e)-D_0\le14\delta$. Also $D(p,e)\le104s$, $e^2-s^2\le9s\delta$, $e^4-s^4\le2048s^3\delta$. The combined coefficient on $\delta$ is at most $-7/2+672s+950s^2+2048s^3<0$ on $[0,1/256]$. This proves (1). Finally $[(28/3)+(8/\sqrt7)\sqrt s+s]s^3<10s^3$ there.

## Verification and replay

The main arguments in this manuscript and the closest-fidelity companion are analytic. Run `python3 -I check.py` with Python 3.10 or later. It uses only the standard library. There are 280 exact complex-integer matrix tests with known singular values and rectangular local dimensions up to 8 by 16. Of these, 196 directly evaluate the full stabilizer purity in the regime of (1), with 46 positive defects within the range needed for (5). The checker examines determinant matching and the skew sign average, evaluates five exact seven-mode quartics, and checks the scalar bounds. The closest-fidelity tests also enumerate all 60 two-qubit and 1,080 three-qubit stabilizer states when checking 412 test vectors. The examples test the formulas and constants. The arbitrary-register results use the written proofs.

In mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1, run `lake env lean /path/to/Bell.lean`. The four supporting Lean declarations prove a four-probability concentration bound, the paired Bell collision identity, the scalar absorption estimate at the stated radius, and the polynomial phase margin in the closest-fidelity argument. Each uses only propext, Classical.choice and Quot.sound.
