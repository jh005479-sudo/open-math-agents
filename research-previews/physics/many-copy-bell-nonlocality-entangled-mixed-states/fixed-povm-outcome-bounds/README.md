# How rare must outcomes be to reveal many-copy Bell nonlocality?

Fix the local collective POVMs used on any finite number of independent copies. For a two-qubit Werner state with singlet fraction $51/100$, a Bell test using binary POVMs can violate a Bell inequality only if some nondeterministic setting has a marginal outcome probability **below $191/500$**. For an explicit pair of 100-dimensional systems, every violation with arbitrary finite-outcome collective measurements requires some positive marginal probability **below $1/30$**. If all settings have uniform probabilities on their active outcomes, at least one setting must therefore have **31 active outcomes**.

Both examples have a local model for all single-copy POVMs and are known to be Bell nonlocal on some finite tensor power. The result here restricts the measurements capable of revealing that nonlocality. The general question whether every entangled mixed state admits a many-copy Bell violation remains open. [Almeida et al., equation (24)](https://arxiv.org/pdf/quant-ph/0703018) · [Cavalcanti, Acín, Brunner and Vértesi, Results 1 and 2](https://arxiv.org/pdf/1207.5485) · [Proposal](https://github.com/lefttosolve2/open-math-agents/pull/158045)

## A local model for the joint outcome probabilities

Fix a finite-dimensional bipartite state $\rho$, a positive integer $n$, and any finite sets of local POVMs on $A^{\otimes n}$ and $B^{\otimes n}$. Each POVM has finitely many outcomes. Trials use the product state $\omega=\rho^{\otimes n}$ and the specified local POVMs directly. Private randomness can be included in the effects. Classical mixtures of entire experiments satisfy the conclusion if their components satisfy the criterion. Marginals averaged over a shared random choice of measurement alone do not certify its hypotheses. All probabilities here are unconditional on the other party's output. Both parties retain all outcomes.

For one setting on Alice's side, write $E_i$ for its effects and $p_i=\operatorname{Tr}\omega_A E_i$ for its marginal. Discard zero-probability labels, whose joint probabilities all vanish. A setting with a single active label can be appended deterministically to any local model. On every remaining setting $x$, put
$$
t_x=\min_i p_i,\qquad c_x=1/(1-t_x),\qquad D_{ir}=E_i/p_i-E_r/p_r.
$$
Use $F_j,q_j,c_y,K_{js}$ for Bob's analogous quantities. Write $\|D\|_A^2=\operatorname{Tr}\omega_A D^2$ for Hermitian $D$, and define
$$
H_A=\max_{x,i<r}\frac{\|D_{ir}\|_A}{c_x},\qquad
H_B=\max_{y,j<s}\frac{\|K_{js}\|_B}{c_y}.
$$
Let $\mu(\rho)$ be quantum maximal correlation in Beigi's convention, and $\kappa=2\log(1+\sqrt2)/\pi$. **If $\mu(\rho)H_AH_B\le\kappa$, the full joint outcome law of every input pair has one common Bell-local model.** If all settings on one side are deterministic, the conclusion follows directly.

**Factoring the covariances.** On real centered Hermitian operators use inner product $\tfrac12\operatorname{Tr}\omega_A(DD'+D'D)$ on Alice's side and likewise on Bob's side. Zero-norm operators can be quotiented out, including for singular marginals. For $C(D,K)=\operatorname{Tr}\omega(D\otimes K)$, Beigi's definition gives $|C(D,K)|\le\mu(\omega)\|D\|_A\|K\|_B$, and Theorem 2(a) gives $\mu(\omega)=\mu(\rho)$. This is an upper bound on the Hermitian subspaces, which only uses admissibility of Hermitian operators in the defining supremum. The Riesz representation theorem gives a real linear map $T$ between the two quotient spaces such that $C(D,K)=\langle TD,K\rangle_B$ and $\|T\|\le\mu(\rho)$. When $\mu H_A H_B=0$, every pair difference has zero covariance with its opposite-side partners. Weighted summation as below gives the product law, so assume all three factors are positive. [Beigi, definition (1)–(3) and Theorem 2(a), revised version](https://arxiv.org/pdf/1210.1689)

**Simultaneous signs for every pair of labels.** Krivine's explicit rounding supplies unbiased signs $h_a,k_b$ with cross expectation $\kappa\langle u_a,v_b\rangle$ for any finite families of real vectors of norm at most one. Pad them to unit norm in orthogonal side-specific directions. Put $z=\log(1+\sqrt2)$ and lift each vector into the direct sum of its odd tensor powers with coefficients $\sqrt{z^{2l+1}/(2l+1)!}$ for $l\ge0$. For the second family multiply the coefficient by $(-1)^l$. Each lifted vector has squared norm $\sinh z=1$. A cross inner product becomes $\sin(z\langle u_a,v_b\rangle)$. On the finite-dimensional span of the lifted vectors sample a standard normal and take signs of its projections. Rotational symmetry in the plane of two unit vectors makes their sign correlation $2\arcsin(\langle U,V\rangle)/\pi$, including the coincident and antipodal limits. Since $z<\pi/2$, this gives the claimed correlation. [Krivine](https://doi.org/10.1016/0001-8708(79)90017-3) · [Braverman, Makarychev, Makarychev and Naor, §2](https://arxiv.org/abs/1103.6161)

For each setting and increasing label pair apply this rounding to $u_{ir}=TD_{ir}/(\mu c_x H_A)$ and $v_{js}=K_{js}/(c_y H_B)$. Multiply all Alice signs by one independent sign with mean $\mu H_AH_B/\kappa$. All signs remain unbiased and now satisfy
$$
\mathbb E[h_{ir}k_{js}]=C(D_{ir},K_{js})/(c_xc_y).
$$
Give reversed label pairs opposite signs and put the diagonal signs equal to zero as a summation convention. Antisymmetry extends the formula to every ordered pair. The Gaussian draw and extra sign are shared before the inputs arrive.

**Choosing an output.** For setting $x$, privately sample one of these events, independently of the signs and of Bob's event:

| Event | Probability | Output |
| --- | --- | --- |
| Singleton $i$ | $p_i[1-c_x(1-p_i)]$ | $i$ |
| Unordered pair $\{i,r\}$, $i<r$ | $2c_xp_ip_r$ | $i$ if $h_{ir}=1$, otherwise $r$ |

The singleton weights are nonnegative since $p_i\ge t_x$. The lost singleton mass $c_x\sum_i p_i(1-p_i)$ is exactly the total pair mass. Given the signs, the conditional output probability is $p_i+c_x p_i\sum_r p_rh_{ir}$. Bob independently uses the same rule. The zero means preserve the marginals. Taking the expected product gives the correction to $p_iq_j$ as
$$
p_iq_j\sum_{r,s}p_rq_s C(D_{ir},K_{js})
 =C(E_i-p_i I,F_j-q_j I)
 =\operatorname{Tr}\omega(E_i\otimes F_j)-p_iq_j.
$$
Here $\sum_r p_rD_{ir}=E_i/p_i-I$ on the marginal support. To see this also after deleting zero labels, compress each POVM first to the support of its marginal, where every removed positive effect vanishes. The joint state is supported on the product of the marginal supports. This proves exact reproduction of the full table, including marginal terms in any Bell functional. Any further local stochastic relabeling, splitting or merging of outcomes preserves the resulting local model.

## Marginal bounds and explicit examples

For distinct $i,r$, the isometry $V\psi=(\sqrt{E_k}\psi)_k$ dilates the measurement to orthogonal projections $P_k$ onto the summands. Set $J=P_i/p_i-P_r/p_r$. Because $VV^*\le I$,
$$
D_{ir}^2=V^*JVV^*JV\le V^*J^2V=E_i/p_i^2+E_r/p_r^2.
$$
Thus $\|D_{ir}\|_A^2\le1/p_i+1/p_r$ even for noncommuting effects and nontracial marginal states. If every positive probability on both sides is at least $t$, then $H_A^2,H_B^2\le 2(1-t)^2/t$. For binary settings the sharper bound is $(1-t)/t$, using $p_r=1-p_i$ and the minimum probability for the actual setting. A marginal floor is sufficient. A very rare label can also be added by classical random splitting after a local simulation; rarity alone cannot imply a violation.

Take $\rho_{d,v}=v|\Phi_d\rangle\langle\Phi_d|+(1-v)I/d^2$, where $|\Phi_d\rangle=d^{-1/2}\sum_i|ii\rangle$. The two marginals are $I/d$. On centered operators its covariance map is $v$ times the transpose isometry in normalized Hilbert–Schmidt norm, so $\mu=v$ (also for Beigi's definition with complex operators, by Cauchy–Schwarz, with equality on a real diagonal traceless unit vector). Its fully entangled fraction is $v+(1-v)/d^2$. The qubit singlet convention is carried to $|\Phi_2\rangle$ by a local unitary.

* **Noisy singlet.** For singlet fraction $51/100$, $v=26/75$. With $t=191/500$ the binary cost is $(26/75)(309/191)=2678/4775<0.561<\kappa$. Hence a binary violation requires a marginal below $191/500$ on at least one nondeterministic setting of one party. The unrestricted finite-power existence follows from Cavalcanti et al. The familiar relation between Grothendieck rounding and noisy-qubit correlations goes back to Acín, Gisin and Toner. [Acín, Gisin and Toner](https://doi.org/10.1103/PhysRevA.73.062105)
* **A high-dimensional example with single-copy locality.** Set $d=100$ and $v=1/100$. The fully entangled fraction $10099/1000000$ exceeds $1/100$. Almeida et al.'s single-copy arbitrary-POVM local-model visibility in their equation (24), $(3d-1)(d-1)^{d-1}/[(d+1)d^d]$, exceeds $1/100$ at $d=100$. Some finite tensor power nevertheless violates a Bell inequality by Cavalcanti et al. The general marginal cost at $t=1/30$ equals $841/1500<0.561$. Hence every finite-power violation has a positive marginal below $1/30$. For uniform probabilities on each setting's active labels, some setting must have at least 31 active outcomes. An unbalanced measurement may use fewer. [Almeida et al., equation (24)](https://arxiv.org/pdf/quant-ph/0703018) · [Cavalcanti et al., Results 1 and 2](https://arxiv.org/pdf/1207.5485)
* **Dimension scaling.** For any $d\ge2$ choose $v=1/d$, so the fully entangled fraction again exceeds $1/d$. For uniformly distributed active outputs, any maximum cardinality $m\ge2$ satisfying $2(m-1)^2/(md)\le\kappa$ is ruled out for a violation, uniformly in the copy count and number of settings. This forces a maximum balanced output count growing at least linearly with $d$, with asymptotic lower slope $\kappa/2$.

Output-dependent upper bounds on the *size* of a general Bell violation predate this calculation. For example, Junge et al. give such bounds independently of input count and local dimension, and Junge and Palazuelos prove a linear upper bound in the number of outputs in Theorem 6.8. Qin and Yao bound the number of noisy copies required to approximate the optimum of a specified finite game. Our criterion supplies exact locality for fixed POVM families and their marginals at arbitrary finite copy count. The finite-power nonlocality and the underlying tensorization and sign rounding are established inputs. [Junge et al., §3](https://arxiv.org/pdf/0910.4228) · [Junge and Palazuelos, Theorem 6.8](https://arxiv.org/pdf/1007.3043) · [Qin and Yao](https://arxiv.org/abs/2108.09140)

## Replaying the checks

The operator theorem and its all-copy local model are proved analytically above. Run `python3 -B check.py` with a standard Python 3 interpreter for exact rational comparisons and an independent two-copy test. The latter assembles the density matrix in the parties' register order, obtains sign correlations separately by applying the tensor product of two depolarizing maps, sums the singleton and unordered-pair event laws, and compares every joint outcome to the Born rule. The two parties each use noncommuting settings with nonuniform probabilities, including multivalued and collective measurements.


`Pairs.lean` checks three supporting statements: normalization of the conditional response under antisymmetric signs, the general finite double-centering identity, and the two rational visibility costs below $561/1000$. It imports Mathlib and can be replayed with `lake env lean -j 1 Pairs.lean` under Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The exact lower bound on the transcendental rounding constant is checked in Python by alternating arctangent and positive arctanh series.
