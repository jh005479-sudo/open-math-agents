# Distilling Bell pairs from the antisymmetric state

For the two-qutrit state $\alpha_3=(I-F)/6$, a two-way local protocol distills at least **one half ebit per copy**. One half is also the largest probability of extracting an exact Bell pair from one copy using a separable instrument. The largest deterministic overlap with a two-qubit Bell state is $3/4$. An arbitrary collective protocol on unprocessed copies may do better. The resulting interval for its rate is $[1/2,\log_2(5/3)]$.

The same construction shows that $d E_D(\alpha_d)$ converges as $d\to\infty$, proving the existence part of a further question posed in Open Quantum Problems E17. The value of the limit and the exact qutrit rate remain open. [E17](https://open-quantum-problems.vercel.app/p/E17) · [Left to Solve proposal #157834](https://github.com/lefttosolve2/open-math-agents/pull/157834)

## A local filter in any dimension

Write $F$ for the swap, $w_{ij}=|ij\rangle-|ji\rangle$, and $E_d=E_D(\alpha_d)$ for the two-way LOCC distillation rate in ebits per copy. In any common orthonormal basis of Alice's and Bob's input spaces,

$$
\alpha_d=\frac{I-F}{d(d-1)}
=\frac{1}{d(d-1)}\sum_{i<j}|w_{ij}\rangle\langle w_{ij}|.
$$

Fix $2\le k\le d$. For every $k$-element set $S$ of basis letters, let $P_S$ be its coordinate projection. Alice uses the measurement with Kraus operators $P_S/\sqrt c$, where $c=\binom{d-1}{k-1}$. Each letter occurs in exactly $c$ sets, so the effects sum to the identity. She sends $S$ to Bob. Bob measures $P_S,I-P_S$ and announces success in the first outcome. Both parties identify the retained coordinates in increasing order with $1,\ldots,k$.

The unnormalized state at a particular success outcome is

$$
\frac{1}{c d(d-1)}\sum_{i<j\,\in S}|w_{ij}\rangle\langle w_{ij}|.
$$

Its normalized state is exactly $\alpha_k$. Its trace is $k(k-1)/(c d(d-1))$. Summing over all $\binom dk=dc/k$ announcements yields

$$
p_{d\to k}=\frac{k-1}{d-1}.
$$

For $k=2$ each success gives one singlet. In the qutrit case each of the three announcements succeeds with unconditional probability $1/6$. The failure state is separable since Alice keeps a letter in $S$ and Bob keeps a letter outside $S$, leaving only product vectors in the displayed wedge decomposition.

For completeness, independently applying the filter to $n$ copies produces a binomial number $X$ of successes of mean $np$. For any $0<s<p$, its probability of falling short of $\lfloor sn\rfloor$ is at most $p(1-p)/(n(p-s)^2)$. Keep that many copies of $\alpha_k$ when available and use a fixed fallback otherwise. For $k=2$ the trace-norm error is bounded by twice that probability, after a local change from singlet to the desired Bell vector. For general $k$, append a code on $\lfloor sn\rfloor$ successful copies at any achievable rate $t<E_k$. The output approaches $\lfloor t\lfloor sn\rfloor\rfloor$ Bell pairs in trace norm. Discard surplus pairs to obtain any rate below $st$. Taking suprema gives $E_d\ge p_{d\to k} E_k$. In particular $E_d\ge 1/(d-1)$.

## The dimension-scaled limit exists

It follows that $(k-1)E_k\le(d-1)E_d$ for all $2\le k\le d$. For the other direction, the partial transpose of $\alpha_d$ equals $(I-d\Phi_d)/(d(d-1))$, where $\Phi_d$ is the unit-trace maximally entangled projector. Its trace norm is $1+2/d$. The logarithmic-negativity upper bound gives $E_d\le\log_2(1+2/d)$. Hence $(d-1)E_d$ is monotone and bounded above by $2/\ln 2$, and $E_d\to0$. Thus

$$
\lim_{d\to\infty} d E_d=\sup_{k\ge 2}(k-1)E_k
\quad\in [1,2/\ln 2].
$$

This characterization does not evaluate the supremum. [Vidal and Werner, *Computable measure of entanglement*](https://arxiv.org/abs/quant-ph/0102117)

## A converse for separate compression of each copy

Consider a product Kraus operator $A\otimes B$ of a separable instrument. Write $P=A^*A$, $Q=B^*B$ on the identified input spaces. Suppose at least one of $A,B$ has rank at most two. Let $\sigma=(A\otimes B)\alpha_d(A\otimes B)^*$ have trace $q$. For $q>0$ we claim

$$
q E_F(\sigma/q)\le \frac{\operatorname{Tr}(PQ)}{d(d-1)},
$$

where $E_F$ is the convex roof of the entropy of a pure bipartite state, in bits. Use zero for the left hand side of a zero branch.

By symmetry take $\operatorname{rank}A\le2$. For rank at most one the output is separable. Otherwise choose a common input basis in which the support of $P$ is $S=\operatorname{span}(e_1,e_2)$. With this basis the wedge decomposition of $\alpha_d$ provides an ensemble for the output. Every term except $w_{12}$ maps to a product vector or zero. The exceptional vector is

$$v=Ae_1\otimes Be_2-Ae_2\otimes Be_1.$$

Write $s_1,s_2$ for its unnormalized Schmidt coefficients, allowing zeros. Then $s_1s_2=\sqrt{\det P_S\det Q_S}$, with $P_S,Q_S$ the two-dimensional compressions. Indeed its coefficient matrix is $A_S J B_S^{\mathsf T}$, where $J$ has entries $J_{12}=1, J_{21}=-1$ and zeros on the diagonal. Factor the two column maps as local isometries times square roots of their Gram matrices. Local isometries preserve the nonzero singular values, and the absolute determinant of the remaining $2\times2$ matrix is the stated product. The formula extends to deficient column rank by continuity, or directly because $v$ then has Schmidt rank at most one.

For $u=s_1^2+s_2^2>0$ the weighted pure-state entropy satisfies $u h_2(s_1^2/u)\le2s_1s_2$. To check the scalar inequality $h_2(t)\le2\sqrt{t(1-t)}$, use $x=|2t-1|$. The function $\sqrt{1-x^2}-h_2((1+x)/2)$ is zero at both endpoints. Its derivative on $(0,1)$ is $\operatorname{arctanh}(x)/\ln2-x/\sqrt{1-x^2}$. Substituting $x=\tanh y$ reduces its sign to that of $1/\ln2-\sinh(y)/y$. The second term increases strictly from one to infinity, so the function first increases and then decreases. Finally the eigenvalue arithmetic–geometric mean inequality gives

$$
2\sqrt{\det P_S\det Q_S}
\le\operatorname{Tr}(P_S^{1/2}Q_SP_S^{1/2})=\operatorname{Tr}(PQ).
$$

Only $v$ costs any entanglement in the stated ensemble, proving the claim.

For a complete instrument, refine Kraus labels so each leaf is $A_i\otimes B_i$. Completeness gives $\sum_iP_i\otimes Q_i=I\otimes I$. Multiplying by the swap and taking the trace gives $\sum_i\operatorname{Tr}(P_iQ_i)=d$. Every summand is nonnegative. Therefore the sum of $q_i E_F(\sigma_i/q_i)$ over any collection of leaves with at least one local rank at most two is at most $1/(d-1)$. Discarding labels inside such a collection cannot increase the average convex-roof bound.

Three consequences follow.

1. **Exact one-copy heralding.** A success outputting an exact two-qubit Bell state contributes one ebit times its probability. Each successful Kraus map to the retained qubits has local rank at most two. Discarding auxiliary outputs before refining the instrument also has a product Kraus refinement. The total success probability is at most $1/(d-1)$ and the filter attains it.
2. **The full one-copy success–fidelity tradeoff.** Take output spaces of dimension two and define fidelity as the overlap $\langle\Phi_2|\rho|\Phi_2\rangle$. A subnormalized two-qubit vector with Schmidt coefficients $s_1,s_2$ contributes at most $(s_1+s_2)^2/2$ to that overlap, by the singular-value trace bound. Each product vector contributes at most half its squared norm. In the preceding wedge ensemble the exceptional vector therefore adds at most $s_1s_2/[d(d-1)]$ above half the branch trace. Sum over the selected leaves of total success probability $q>0$. Their conditional Bell fidelity satisfies $qF\le q/2+1/[2(d-1)]$. Write $p=1/(d-1)$. For $q\le p$, accept a random fraction $q/p$ of the exact singlets. For $q>p$, accept all singlets plus a fraction $(q-p)/(1-p)$ of the failures, preparing $|00\rangle$ on accepted failures and rotating each singlet to the target $(|00\rangle+|11\rangle)/\sqrt2$. Thus $F_{\max}(q)=\min\{1,\tfrac12+p/(2q)\}$ for the whole range, including the deterministic endpoint at $q=1$. For $d=2$ only the first case is needed. [Rozpędek et al., success–fidelity optimization framework](https://arxiv.org/abs/1803.10111)
3. **Independent preprocessing followed by collective LOCC.** Suppose each copy first undergoes an independent complete separable instrument and every refined leaf has at least one local factor of rank at most two. The instruments may differ by copy. Keep all flags locally and allow arbitrary collective LOCC after this step. The preceding ensembles, their product over copies, and the additivity of entropy on pure-product tensors give $E_F\le n/(d-1)$ for the joint flagged state. LOCC cannot increase $E_F$. To see that this bounds the distillation rate, an output at trace distance $\epsilon=\|\rho-\Phi_2^{\otimes m}\|_1/2$ satisfies $E_F(\rho)\ge S(B)-S(AB)\ge (1-3\epsilon)m-2h_2(\epsilon)$ for small $\epsilon$. The first inequality is concavity of conditional entropy applied to every pure-state ensemble. The second follows from entropy continuity on dimensions $2^m$ and $4^m$. This yields the sharp restricted rate $1/(d-1)$. The proof uses the independent compression hypothesis before the collective stage. [Bennett, DiVincenzo, Smolin and Wootters](https://arxiv.org/abs/quant-ph/9604024) · [Audenaert's entropy continuity bound](https://arxiv.org/abs/quant-ph/0610146)

## Baseline and verification

Christandl, Schuch and Winter recorded the $1/d$ lower bound in Section III. The QIQC Open Problem Zoo credits Naixu Guo for its disjoint-pair measurement, giving $1/d$ for odd $d$ and $1/(d-1)$ for even $d$. The overlapping measurement improves that recorded odd-dimensional lower bound and reproduces the even-dimensional value. The converse above concerns separable instruments with product Kraus operators. Relaxations such as PPT-preserving or separability-preserving channels define different optimization problems. These comparisons are with the identified sources and proposal. [Christandl, Schuch and Winter](https://arxiv.org/abs/0910.4151) · [QIQC catalog, Eq. (3)](https://qiqc-op.com/problem/op_09dc815c8a194fb7/) · [Regula, Fang, Wang and Gu](https://arxiv.org/abs/1906.01648)

`QutritFilter.lean` checks the qutrit pair embeddings, their Gram matrices, completeness of Alice's effects, the entries of each accepted two-qubit density matrix against an explicit singlet projector, and each branch and total success probability. It uses rational entries throughout. At the pinned Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1, run `lake env lean QutritFilter.lean` in the configured environment. The printed axiom lists can be checked on replay. The asymptotic LOCC deduction, unrestricted-dimension filter, and single-copy converse above are analytic proofs in this manuscript.

`check.py` independently checks exact compressed-state entries and probabilities for every $2\le k\le d\le 7$. It also checks the complex branch determinant identity and the rank-two trace inequality on concrete Gaussian-integer examples. Run `python3 check.py` with the Python standard library.
