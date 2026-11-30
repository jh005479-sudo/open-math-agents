# Five equally weighted rank-three channels suffice for every qutrit channel

A qutrit channel has an unnormalized Choi matrix $J\ge0$ on $\mathbb C^3\otimes\mathbb C^3$ with $\operatorname{Tr}_2J=I_3$. Every such $J$ is the average of **five** Choi matrices of rank at most three. When $\operatorname{rank}J\le8$, four equal terms suffice. The conjectured three suffice for every channel of Choi rank at most four and for a full-rank family described below, including every qutrit transpose-depolarizing channel. Whether three always suffice is still open. [Proposal 153395](https://github.com/lefttosolve2/open-math-agents/pull/153395)

The main input is Kumar and Wolf's preprint. Their Corollary 2 gives three low-rank qutrit channels with freely varying weights. Their Theorem 5 gives at most $2^{r-3}$ equal terms for qutrit channels of rank $r\ge3$, hence at most 64 in rank nine. Their Theorem 1 provides the equipartition used below. We combine these results with a continuous choice of one removable low-rank channel. All ranks in what follows are Choi ranks. [Kumar and Wolf, Theorem 1, Corollary 2, Theorems 3 and 5](https://arxiv.org/html/2607.23066v1)

## Four equal terms on the singular boundary

For the space of $3\times3$ Hermitian matrices use its nine real coordinates. In Kumar–Wolf Theorem 1 take the prime $n=2$, the component rank bound $r=4=2^2$, and the continuous map $f(P)=\operatorname{Tr}_2 P$. The theorem permits $2(2^3-1)=14$ real constraints, so the nine partial-trace coordinates qualify. Any $J$ of rank at most eight thus splits as $J=P+Q$ with both parts positive of rank at most four and $\operatorname{Tr}_2P=\operatorname{Tr}_2Q=I_3/2$. The normalized channels $2P,2Q$ each in turn split into two equally weighted channels of rank at most three. This last step is Theorem 5(1) for rank four. An already lower-rank channel may be repeated. Combining the two levels gives four equal terms.

For clarity, the last step also follows from elementary convex geometry. On the four-dimensional support of a rank-four channel $T$, the space of Hermitian perturbations of partial trace zero has real dimension at least $16-9=7$. Thus the compact face consisting of trace-preserving positive matrices supported there has dimension at least two, with $T$ in its relative interior. Distances from $T$ to the boundary along unit directions are positive and continuous. Their difference in opposite directions is continuous and odd on the connected unit sphere of the direction space. It vanishes somewhere. The two boundary points then have midpoint $T$ and lower rank.

This midpoint construction also gives **three** equal terms at rank four. Write $T=(A+B)/2$ with $A,B$ of rank at most three. Then $R=(3T-A)/2=(A+3B)/4$ is a channel supported on $\operatorname{supp}T$, hence has rank at most four. Split $R$ into two equal lower-rank terms by the same argument. The resulting three terms average to $T$.

## Extract a low-rank channel at a chosen weight

Suppose $J$ is positive definite. Let $\mathcal G$ be the set of trace-preserving qutrit Choi matrices of rank at most three, and set

$$ w_J(G)=\max\{s\ge0:J-sG\ge0\}=\frac1{\lambda_{\max}(J^{-1/2}GJ^{-1/2})}. $$

The expression is continuous on $\mathcal G$, since all its members have trace three and the denominator is strictly positive. At $s=w_J(G)$ the residual is singular by the maximal-eigenvalue characterization. The set $\mathcal G$ is path connected. Pad any list of Kraus operators to length three and represent the channel by a Stinespring isometry $\mathbb C^3\to\mathbb C^3\otimes\mathbb C^3$. Any two such isometries are related by a unitary on $\mathbb C^9$, the unitary group is path connected, and passing from an isometry to its Choi matrix is continuous. This is the connectedness argument also used by Kumar and Wolf in Theorem 3.

Two endpoints bracket the needed weight.

- By the weak three-term qutrit theorem (Kumar–Wolf, Corollary 2), $J=\sum_{i=1}^3\lambda_i G_i$ with $G_i\in\mathcal G$. Some $\lambda_i\ge1/3$, so $w_J(G_i)\ge1/3$.
- Let $u_1,\ldots,u_9$ be the orthonormal maximally entangled Bell basis obtained by vectorizing the nine qutrit Weyl unitaries and dividing by $\sqrt3$. Each $G_j'=3|u_j\rangle\langle u_j|$ is a unitary channel. Since $\operatorname{Tr}J=3$, Cauchy–Schwarz on its nine positive eigenvalues gives $\operatorname{Tr}J^{-1}\ge81/3=27$. Some $\langle u_j,J^{-1}u_j\rangle\ge3$, whence $w_J(G_j')=1/(3\langle u_j,J^{-1}u_j\rangle)\le1/9$.

Consequently for **every** $1/9\le\theta\le1/3$ a continuous path in $\mathcal G$ furnishes $G$ with $w_J(G)=\theta$. The matrix $R=(J-\theta G)/(1-\theta)$ is a channel of rank at most eight. Decomposing it on the singular boundary proves the prescribed-weight formula

$$ J=\theta G+\frac{1-\theta}{4}(G_1+G_2+G_3+G_4),\qquad G,G_i\in\mathcal G. $$

Set $\theta=1/5$ to obtain five exactly equal weights. To include singular $J$ in the prescribed-weight formula, apply it to $J_\epsilon=(1-\epsilon)J+\epsilon I_9/3$ and let $\epsilon\downarrow0$. The five factors take values in the compact positive, trace-preserving, rank-at-most-three set. A jointly convergent subsequence preserves each of these constraints and the weighted sum. The weight interval is a sufficient guarantee. Five is an upper bound, with no claim that any channel needs five.

## Exact conjectured count for a Weyl-symmetric family

Here the construction works in every odd dimension $d$, with arithmetic in $\mathbb Z/d$. Put $X|i\rangle=|i+1\rangle$ and $Z|i\rangle=\exp(2\pi\mathrm i\,i/d)|i\rangle$. Consider channels whose Choi matrices commute with both $X\otimes X$ and $Z\otimes Z$. This specifies the input-output symmetry without choosing a Choi conjugation convention. The connection between covariant Choi matrices, commutants, and trace normalization for an irreducible input representation is standard. [Gschwendtner, Bluhm and Winter, section 2](https://quantum-journal.org/papers/q-2021-06-29-488/)

In the basis with coordinates $s=i+j$, $k=j-i$, the phase $Z\otimes Z$ is determined by $s$. Since $d$ is odd this coordinate change is invertible. Commuting with the phase makes $J$ block diagonal in $s$. Commuting with $X\otimes X$ makes its blocks identical, since $s\mapsto s+2$ cycles through all labels while fixing $k$. Thus for one Hermitian matrix $B$,

$$ J_{(i,j),(i',j')}=\mathbf1_{i+j=i'+j'}\, B_{j-i,\,j'-i'}. $$

This is $d$ copies of $B$, so positivity is equivalent to $B\ge0$ and $\operatorname{rank}J=d\operatorname{rank}B$. The input marginal is $(\operatorname{Tr}B)I_d$, since equality of the sums with $j'=j$ forces $i'=i$ and $j-i$ ranges over every index. The allowed $B$ are exactly the density matrices on $\mathbb C^d$.

Write $B=\sum_r\lambda_r|v_r\rangle\langle v_r|$ in an orthonormal eigenbasis (including zero eigenvalues). With $\zeta=e^{2\pi\mathrm i/d}$, take $b_t=\sum_r\sqrt{\lambda_r}\,\zeta^{tr}v_r$ for $t=0,\ldots,d-1$. Each vector has norm one. Orthogonality of the Fourier characters gives $B=d^{-1}\sum_t |b_t\rangle\langle b_t|$. Lifting each rank-one term using the displayed coordinate formula therefore gives **exactly $d$ equiprobable, trace-preserving constituents of rank $d$**. This step is also the equal-weight pure-state decomposition in Kumar–Wolf Proposition 3. Full-rank examples require at least $d$ constituents under this rank bound by subadditivity of rank.

For example, the transpose-depolarizing qutrit map $\Phi_t(A)=t A^T+(1-t)\operatorname{Tr}(A)I_3/3$ has Choi matrix $t F+(1-t)I_9/3$ with $F$ the swap. It has both symmetries, and its symmetric and antisymmetric eigenspaces give positivity exactly for $-1/2\le t\le1/4$. The three-way conclusion covers this entire completely positive range. [Datta, Holevo and Suhov](https://arxiv.org/abs/quant-ph/0412034)

## Checking the argument

The five-term theorem is a mathematical deduction from the stated equipartition results. The verification files check parts of that deduction and concrete decompositions.

- `lake env lean Channels.lean` checks the prescribed-weight intermediate value lemma, the five-term recombination, the bijection on the nine index pairs, and the complete input-marginal identity of the qutrit symmetry class for every complex block. The file was checked with Lean 4.33.1 and mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`.
- `python3 -I -S verify.py` checks an exact five-channel example at full rank, the rank-eight residual and its four constituents, and all entries of the marginal, blocks and barycenter for a nontrivial complex, full-rank Weyl-symmetric example with three rank-three constituents. It uses the standard library and rational arithmetic in $\mathbb Q(\sqrt{-3})$.

This manuscript gives partial progress on the three-term conjecture. The topological input and the full five-term proof are outside the scope of the four Lean declarations.
