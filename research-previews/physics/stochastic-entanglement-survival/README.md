# Entanglement survival under repeated noise with postselected filters

Projecting a noisy $d$-level system onto a fixed two-dimensional subspace after each transmission attains the longest possible survival of entanglement under depolarizing noise. We prove the optimum for every dimension, every finite number of stages and every choice of depolarizing strengths. We also prove that three arbitrary PPT noise stages in the Piani–Mora family destroy entanglement on every postselected branch. For two stages the same conclusion holds under a dimension condition below. These results address the probabilistic filter model of Lami and Giovannetti and extend the earlier deterministic two-stage result for Piani–Mora noise. [Lami–Giovannetti, Eq. (96) and the question directly following it](https://arxiv.org/pdf/1411.2517#page=16) · [Piani–Mora, Eq. (27)](https://arxiv.org/pdf/quant-ph/0607061#page=8) · [Prior deterministic companion](https://github.com/jh005479-sudo/open-math-agents/tree/aa04fb5a58d0fbee2091e1c10b2df54bc2fb85cc/research-previews/physics/piani-mora-filtered-schmidt)

A single finite-dimensional system passes through each noise stage. An arbitrary quantum instrument may act between stages and change the transmitted dimension. Its classical outcomes may determine later operations. The reference may undergo local operations coordinated by classical communication, including separable operations on the two parties. Each selected branch must have positive probability to exhibit surviving entanglement. Local ancillary systems used to implement each instrument are discarded or measured at that operation. The only coherent system passed across a noise stage on the noisy side is its declared input. The theorems are single-stream statements in this model.

## Exact criterion for depolarization

Stage $j$ has dimension $d_j\ge2$ and map
\[
 D_j(X)=\lambda_j X+(1-\lambda_j)\operatorname{tr}(X)I_{d_j}/d_j.
\]
If any admissible $\lambda_j\le0$, that stage is already entanglement breaking by the one-site isotropic criterion. For $0<\lambda_j\le1$, define $s_j=(1-\lambda_j)/(d_j\lambda_j)$. After $n$ stages every selected branch destroys entanglement with every reference if and only if
\[
                     \prod_{j=1}^n (1+2s_j)\ge3. \tag{1}
\]
For a fixed channel with $0<\lambda<1$, the least such $n$ is
\[
 \left\lceil\frac{\log3}{\log(1+2(1-\lambda)/(d\lambda))}\right\rceil .
\]
The identity channel can retain entanglement at every finite depth. The one-stage threshold in (1) is $\lambda\le1/(d+1)$. For $d=2$, (1) recovers Lami–Giovannetti’s Eq. (96). The two-stage, equal-dimension criterion, including different strengths, also follows from Lami–Huber’s Corollary 8: the two-sided output $(D_1\otimes D_2)(|K\rangle\!\rangle\langle\!\langle K|)$ is the Choi operator of the channel with a filter of Kraus matrix $K$ between the two depolarizing stages, after using the self-transpose of depolarization. Their Eq. (21) rearranges to (1) at $n=2$, so their result already implies some higher-dimensional instances with a probabilistic advantage. Lee also exhibited improvements over Bell measurements for remote preparation from two isotropic links. The product criterion here supplies the all-depth converse and matching transmission protocol. [Lee, 2012](https://doi.org/10.1103/PhysRevA.85.052311) With $d=3,\lambda=1/2$, direct iteration breaks entanglement after two uses, while a selected branch preserves it through two uses and every branch breaks it after three.

At fixed $0<\lambda<1$ and increasing $d$, the index in (1) grows as $d\lambda\log3/[2(1-\lambda)]$ while the direct index is $\lceil\log(d+1)/\log(1/\lambda)\rceil$. The survival guarantee allows the success probability to decrease with depth. These are finite-depth statements for a single transmitted register. The recent asymptotic work on parallel channels between stations studies the resources needed to maintain a nonzero amount of entanglement in a different transmission model. [Lami–Giovannetti, Eqs. (33), (96)](https://arxiv.org/pdf/1411.2517) · [Lami–Huber, Corollary 8 and Eq. (21)](https://arxiv.org/pdf/1603.02158#page=14) · [Asymptotic Limits of Entanglement Transmission](https://arxiv.org/abs/2605.23443)

### A separable noise estimate for each path through the filters

Use the unnormalized vectorization $|A\rangle\!\rangle=\sum_i|i\rangle\otimes A|i\rangle$ of a rectangular matrix. The operator
\[
 |A\rangle\!\rangle\langle\!\langle A|+cI
\]
is separable whenever $c\ge\|\wedge^2 A\|=\sigma_1(A)\sigma_2(A)$, with a missing second singular value interpreted as zero. This is the pure-state random robustness formula of Vidal and Tarrach, in unnormalized units. A direct proof uses Schmidt form $|A\rangle\!\rangle=\sum_i\sigma_i|ii\rangle$. Average the product projectors on $v\otimes\bar v$ with $v_i=\sqrt{\sigma_i}e^{i\theta_i}$ over independent phases. The average equals this pure projector plus $\sum_{i\ne j}\sigma_i\sigma_j|ij\rangle\langle ij|$. Add nonnegative diagonal product terms to reach $cI$. The negative antisymmetric eigenvector on the leading two Schmidt labels gives the converse. We also use
\[
 2\|\wedge^2 L\|\le\|L\|_F^2,\qquad
 \|\wedge^2(L_k\cdots L_1)\|\le\prod_j\|\wedge^2 L_j\|.
 \tag{2}
\]
The first follows from $2\sigma_1\sigma_2\le\sigma_1^2+\sigma_2^2$. The second is submultiplicativity of the operator norm on exterior powers. [Vidal–Tarrach, Appendix B, Eq. (B.29)](https://arxiv.org/pdf/quant-ph/9806094)

It suffices to consider a single Kraus matrix at each filter. A selected coarser branch sums the operations on its fine branches. A fine separable operation has product Kraus form, and its reference-side factor commutes with all noisy-side operations; the reference factors combine into one local operation at the end. The same argument applies after conditioning on any adaptive history. For a noisy-side branch, separability of its unnormalized Choi operator implies entanglement breaking for arbitrary inputs and arbitrary finite-dimensional references, including on normalization of positive-probability outputs.

Drop the overall factor $\prod\lambda_j$. Expand each stage as $\mathrm{id}+s_jR_j$, with $R_j(X)=\operatorname{tr}(X)I_{d_j}$. The branch that takes the identity every time has Choi operator $P=|K\rangle\!\rangle\langle\!\langle K|$, where $K$ is the product of all filter matrices in time order. For a nonempty subset $S$ of $k$ replacement times, split this product into $K=L_kL_{k-1}\cdots L_0$. The two end matrices contain filters before the first and after the last replacement, and the $k-1$ internal matrices contain the filters between consecutive replacements. Empty end products are identities. Apart from the scalar $s_S=\prod_{j\in S}s_j$, the path has Choi operator
\[
 T_S=\left(\prod_{h=1}^{k-1}\|L_h\|_F^2\right)
       (L_0^*L_0)^{\mathsf T}\otimes L_kL_k^*. \tag{3}
\]
Here $*$ means adjoint. The coefficient is the sequence of scalar traces created by consecutive replacements. Put $A=L_{k-1}\cdots L_1$, using the identity in the single-replacement case. Equation (2) bounds $\|\wedge^2 A\|$ by $2^{1-k}\prod_{h=1}^{k-1}\|L_h\|_F^2$. Apply the pure-state estimate to $A$ and the local map $L_0^{\mathsf T}\otimes L_k$ on vectors. This turns $|A\rangle\!\rangle$ into $|K\rangle\!\rangle$. Thus
\[
                         2^{k-1}P+T_S\quad\text{is separable}. \tag{4}
\]
All identities hold for rectangular or singular filters, even when an internal product vanishes.

Let $W=\sum_{S\ne\varnothing}2^{|S|-1}s_S=(\prod_j(1+2s_j)-1)/2$. If $W\ge1$, combine the separable operators $s_S(2^{|S|-1}P+T_S)/W$ with the separable remainders $s_S(1-1/W)T_S$. Their sum is exactly the Choi operator $P+\sum_{S\ne\varnothing}s_ST_S$. This proves the sufficient direction including equality.

### A matching selected branch

Begin with a Bell pair supported on two levels. Between stages keep the component in that same logical two-dimensional subspace and isometrically route it into the next physical register. Project the final output onto its corresponding two levels to test entanglement. The conditional operation induced by stage $j$ on that subspace is qubit depolarization with multiplier $\mu_j=1/(1+2s_j)$ and state-independent success probability $\lambda_j+2(1-\lambda_j)/d_j>0$. Their product on the Bell state is a two-qubit isotropic state; the antisymmetric partial-transpose eigenvalue is $(1-3\prod_j\mu_j)/4$. It is strictly negative when (1) fails. The final testing projection is local, so the successful branch was already entangled before that last test. This proves necessity.

## Three postselected PPT stages for the Piani–Mora noise model

For stage $j$, take any register with site sizes $d_{ji}\ge2$. Set $H_j=\prod_i(d_{ji}+1)$, $m_j=\max_i d_{ji}$. The noise either acts as the identity on all sites or applies an independently uniform nonidentity Weyl error on every site:
\[
 E_j=a_j\mathrm{id}+(1-a_j)F_j,\quad F_j=\bigotimes_i N_{d_{ji}},\quad
 N_d(X)=\frac{d\operatorname{tr}(X)I-X}{d^2-1}.
\]
This is the channel of Piani–Mora Eq. (27), whose exact PPT odds bound is $a_j/(1-a_j)\le(m_j+1)/[(m_j-1)H_j]$. The separable endpoint $a_j=0$ immediately destroys entanglement, so take $a_j>0$. Define $u_j=(1-a_j)/(a_j H_j)$; PPT implies $u_j\ge(m_j-1)/(m_j+1)\ge1/3$. We prove that **three PPT stages always destroy entanglement on every successful branch**. Already two suffice when the ordered maximum site dimensions $m\le M$ of the two stages satisfy $(m-2)(M-3)\ge6$. In particular, this includes every pair in which both registers have a site of dimension at least five. Some two-stage cases outside the test remain undecided by this argument. The earlier companion proves two-stage loss in all dimensions for deterministic noisy-side intermediate channels.

Each $F_j$ is entanglement breaking, and $F_j-H_j^{-1}R_j$ is positive by the one-site positive difference and tensor telescoping; the previous manuscript supplies a full argument. The term with replacements at the times in $S$ is itself entanglement breaking. For $k=|S|\ge2$, replacing every $F_j$ on that path by $R_j/H_j$ also leaves an entanglement-breaking difference. Indeed, telescope one change at a time. In each difference term one factor is positive, and at least one other factor is entanglement breaking. If the latter precedes the positive factor, the intervening part has already prepared positive output operators. If the latter follows the positive factor, its measurement effects pull back to positive effects by the adjoint of the intervening positive map. All remaining completely positive maps preserve an entanglement-breaking composition. These statements apply to unnormalized operations.

Thus (4) can be used on every path with $k\ge2$, with $s_S$ replaced by $u_S=\prod_{j\in S}u_j$. Singleton noise paths still supply separable Choi operators. The same allocation argument gives the sufficient test
\[
                    \sum_{|S|\ge2}2^{|S|-1}u_S\ge1. \tag{5}
\]
We next strengthen the pair coefficient in (5).

### A two-dimensional marginal estimate

Put $H=\prod_i(d_i+1)$, $m=\max_i d_i$ and $c=1/(m-1)$. For $F=\bigotimes_i N_{d_i}$ we show
\[
        HF(B)\succeq [\operatorname{tr}B+c(\operatorname{tr}B-\|B\|_{\infty})]I,\qquad B\succeq0. \tag{6}
\]
On each site $(d+1)N_d=R+(R-\mathrm{id})/(d-1)$. The reduction map $R-\mathrm{id}$ is completely copositive: the Choi matrix of its composition with transpose is identity minus swap, a positive matrix. Hence all subset terms in the tensor expansion are positive on any positive input. Indeed, after tracing out the complementary sites and appending identities, the subset acts by a full transpose followed by a completely positive tensor product. For a pure unit input $y$, retaining the empty and singleton terms now gives
\[
 HF(|y\rangle\langle y|)\succeq G=I+c\sum_i(I-\rho_i)_{(i)},
\]
where $\rho_i$ is the one-site marginal, and $1/(d_i-1)\ge c$. Write $v_i=1-\lambda_{\max}(\rho_i)$. Then $v_i\le\sum_{j\ne i}v_j$. Indeed, the product of the dominant eigenprojections on the other sites has probability at least $1-\sum_{j\ne i}v_j$ by the union bound. That probability is at most the largest eigenvalue of the joint marginal on those sites, equal by purity to $1-v_i$. In the one-site case $v_i=0$ directly. For qubits this is the familiar marginal polygon inequality. [Higuchi–Sudbery–Szulc](https://doi.org/10.1103/PhysRevLett.90.107902)

In the simultaneous local eigenbasis, $G$ has smallest eigenvalue at least one. A basis vector differing at site $i$ from the chosen product $z$ of dominant labels contributes at least $1-v_i$ to the sum at that site, since every other local eigenvalue is at most $v_i$. Its other sites contribute at least $\sum_{j\ne i}v_j$. Thus
\[
 HF(|y\rangle\langle y|)\succeq(1+c)I-c|z\rangle\langle z|.
\]
This also holds for degenerate dominant marginals. Testing against $B$ and using Hilbert–Schmidt self-adjointness of $F$ proves (6).

For a path containing two noise replacements with intervening rectangular filter product $L$, set $B=L^*L$, $C=H_1 F_1(B)$ and $c=1/(m_1-1)$. Let $b_1\ge b_2$ be the largest eigenvalues of $B$, and $e_1\le e_2$ the smallest eigenvalues of $C$. Equation (6) implies $e_1\ge b_1+(1+c)b_2=:l$. For any rank-two projection $Q$, it also implies $H_1 F_1(Q)\succeq(2+c)I$. By self-adjointness and the variational formula for the sum of the two smallest eigenvalues,
\[
 e_1+e_2\ge(2+c)\operatorname{tr}B\ge(2+c)(b_1+b_2)=:v .
\]
Since $l\le v/2$, these inequalities give $e_1e_2\ge l(v-l)$. For $e_1\le v/2$ use monotonicity of $x(v-x)$ on that interval, and otherwise use $e_1e_2\ge v^2/4$. Multiplication gives
\[
 l(v-l)=(2+c)^2b_1b_2+(1+c)(b_1-b_2)^2\ge(2+c)^2b_1b_2. \tag{7}
\]

The first telescoping step subtracts $H_2^{-1}R_2\operatorname{Ad}_L F_1$ from $F_2\operatorname{Ad}_L F_1$ with an entanglement-breaking remainder. Its exact Choi operator is $C^{\mathsf T}\otimes I/(H_1H_2)$. If $L\ne0$, (6) gives $C\succ0$. By (7),
\[
 \|\wedge^2(LC^{-1/2})\|\le\frac{\sqrt{b_1 b_2}}{\sqrt{e_1 e_2}}\le\frac1{2+c}.
\]
The pure-state noise estimate applied to $LC^{-1/2}$, followed by local congruence on the input with $(C^{1/2})^{\mathsf T}$, makes $(2+c)|L\rangle\!\rangle\langle\!\langle L|+C^{\mathsf T}\otimes I$ separable. This remains true at $L=0$. Exterior filters before and after the pair give local congruences as in (4). Applying the same argument to the adjoint branch exchanges the two stages; adjoint preserves the entanglement-breaking cone by interchanging the measured and prepared positive operators. Consequently the usable coefficient on a pair $i,j$ in (5) is improved from $2$ to $2+\max(c_i,c_j)$, where $c_j=1/(m_j-1)$.

For two stages, order their maximum site dimensions as $m\le M$. Their coefficient at the PPT endpoints is at least
\[
 (2+1/(m-1))\frac{m-1}{m+1}\frac{M-1}{M+1},
\]
which is at least one exactly when $(m-2)(M-3)\ge6$. Thus all pairs with $m,M\ge5$ are covered, as are $m=4,M\ge6$ and $m=3,M\ge9$. For three stages, $0<c_j\le1$ and $u_j\ge1/(1+2c_j)$. On any pair put $c=\max(c_i,c_j)$. Its available coefficient is at least $(2+c)/(1+2c)^2\ge1/3$, because $3(2+c)-(1+2c)^2=(1-c)(4c+5)\ge0$. The three pair terms alone therefore cover the entangled identity path. The other terms remain as separable Choi operators. This proves the three-stage result for every allowed register.

## Verification and scope

The proofs above are analytic. Run `python3 -I check.py` with Python 3.10 or later to check all 1,215 entries from 15 distinct rectangular filter paths, strict and equality instances in the projected branch, 1,584 comparisons with Lami–Huber, four qubit matrix inequalities and the two smallest marginal eigenvalues for rectangular and square qudit examples. The script uses only the standard library. At mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, run `lake env lean /path/to/Depth.lean`. Its four scalar lemmas check the replacement-weight recurrence, product identity in the two-eigenvalue bound, three-stage pair bound and two-stage dimension condition. The operator inequalities, channel decompositions and arbitrary-length optimality are proved in this manuscript.

All stages of the two- and three-stage Piani–Mora statement are PPT. The exact depolarizing survival formula also quantifies channels outside the PPT interval. The manuscript concerns these two families. The unrestricted two-PPT-channel counterexample is established independently of this work. [OpenAI, Theorem 1.2](https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Entanglement-with-zero-distillable-secret-key-in-local-dimension-ten-September-27-2026/paper.pdf)
