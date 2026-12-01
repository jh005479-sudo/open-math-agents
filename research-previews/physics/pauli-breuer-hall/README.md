# A sharp Breuer–Hall witness bound for two stages of binary Pauli noise

Let two independent stages on the same register of $n\ge 2$ qubits apply Pauli errors with arbitrary probability laws $p,q$. Assume that each channel has positive partial transpose (PPT). Their errors may be correlated across the qubits and the two laws may differ. The normalized Choi state of their composition passes **every Breuer–Hall positive-map test**, for every complex antisymmetric unitary in dimension $d=2^n$. The result also covers a family of positive maps with several antisymmetric Kraus operators. A sharp scalar inequality controls all the tests simultaneously. The equality condition below characterizes its extremizers through a probability distribution.

This is an analytic partial result about the binary Pauli subclass of the PPT-squared problem. The full two-stage entanglement-breaking conclusion for arbitrary binary registers remains open here. Müller-Hermes proved that stronger conclusion for $n=2$. The unrestricted conjecture already has the counterexamples reported by OpenAI. [Müller-Hermes, Theorem 6.3](https://arxiv.org/abs/2006.14543) · [OpenAI, Theorems 1.2–1.3](https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Entanglement-with-zero-distillable-secret-key-in-local-dimension-ten-September-27-2026/paper.pdf)

## Bell coordinates and the sharp inequality

Write $V=\mathbf F_2^n\oplus\mathbf F_2^n$, $Q(x,z)=x\cdot z$, and $[a,b]=Q(a+b)+Q(a)+Q(b)$. Put $P_{x,z}=X^x Z^z$ (real orthogonal matrices; a different Pauli phase gives the same channel and projector). The normalized Bell vectors are $(I\otimes P_a)\sum_k|kk\rangle/\sqrt d$. The diagonal entries of the Choi state of a Pauli channel and of its partial transpose in this basis are $p$ and
$$
  (Tp)(j)=d^{-1}\sum_x (-1)^{Q(x+j)}p(x).
$$
Indeed the partial transpose of the zero-label Bell projector is the swap divided by $d$, whose Bell signs are $(-1)^{Q(j)}$. Translating the input Bell projector translates the output spectrum. PPT means that $p$ and $Tp$ are both probabilities. With $\lambda_a(p)=\sum_x(-1)^{[a,x]}p(x)$, Fourier transformation takes $T$ to multiplication by $(-1)^{Q(a)}$. This follows by shifting the sum $\sum_x(-1)^{Q(x)+[a,x]}=d(-1)^{Q(a)}$. Independent stages compose by convolution $r=p*q$ on $V$.

**Pair theorem.** For every $i,j$ with $Q(i+j)=1$,
$$
                          r(i)+(Tr)(j)\le 1/d.                 \tag{1}
$$
For each fixed such pair the constant is attained. Although each summand is separately at most $1/d$ even at a single PPT stage, their *sum* need not be. The two-qubit rank-six crosses of Müller-Hermes give single-stage sums of $1/3>1/4$. The verifier reproduces this directly for one of his crosses. Taking its tensor product with complete dephasing on $n-2$ qubits gives a single-stage sum $4/(3d)>1/d$ in every register considered here. This example distinguishes the two-stage estimate from the ordinary PPT overlap bound. Benatti and Karbalaii studied positive-map entanglement tests on Pauli Bell-diagonal states, including single-stage lattice examples. [Müller-Hermes, §6](https://arxiv.org/abs/2006.14543) · [Benatti and Karbalaii](https://arxiv.org/abs/1301.3442)

Fix $u$ with $Q(u)=1$. Set $\kappa(a)=Q(a)+[u,a]$, $K=\{a\ne0:\kappa(a)=0\}$ and
$$
                h_{p,u}(x)=\tfrac12\big(p(x)+(Tp)(x+u)\big).
$$
This is a probability, and its Fourier coefficients agree with $\lambda_a(p)$ when $\kappa(a)=0$ and vanish otherwise. We prove the sharp bound
$$
                      1+\sum_{a\in K}\lambda_a(p)^2\le d/2.      \tag{2}
$$

Form the graph on $K$ joining $a,b$ when $[a,b]=1$. Write $A$ for its adjacency matrix and $J$ for the all-ones matrix. Its number of vertices, degree, and numbers of common neighbors of adjacent and nonadjacent distinct vertices, respectively, are
$$
 v=(d-2)(d+1)/2,\qquad k=d^2/4,\qquad \ell=d^2/8+d/4,\qquad m=d^2/8.
$$
To verify these counts, put $G(z)=\sum_x(-1)^{\kappa(x)+[x,z]}=-d(-1)^{\kappa(z)}$ by translating $Q$ by $u+z$. The zero set has $(d^2-d)/2$ points including zero. Intersecting with $[a,x]=1$ gives a hyperplane of size $d^2/2$ on which the sign sum $(G(0)-G(a))/2$ vanishes. For distinct $a,b\in K$, the two affine equations $[a,x]=[b,x]=1$ have $d^2/4$ solutions. Their sign sum is $(G(0)-G(a)-G(b)+G(a+b))/4$, equal to $d/2$ for adjacent $a,b$ and zero otherwise. The common neighbors are the zeros of $\kappa$ in that intersection. In particular,
$$
          A^2=(d^2/8)I+(d/4)A+(d^2/8)J.
$$
On the orthogonal complement of the constants, the only possible eigenvalues are $d/2$ and $\tau=-d/4$. On the constants the eigenvalue is $k$. Consequently $A\succeq\tau I+(k-\tau)J/v$. This derivation also covers the complete graph in dimension $d=4$.

Let $\chi_a(x)=(-1)^{[a,x]}$ be unit vectors in real $L^2(h_{p,u})$ and put $f_a=\lambda_a(p)$ on $K$. Their expectations are $f_a$. Adjacent vectors are orthogonal because $\kappa(a+b)=1$ then. Write $S=\sum_{a\in K} f_a^2$. If $S>0$, the weighted Gram matrix $X_{ab}=f_a f_b\langle\chi_a,\chi_b\rangle/S$ is positive semidefinite, has trace one and vanishes on edges. Testing the matrix bound against $X$ gives
$$
 0=\operatorname{Tr}(AX)\ge \tau+(k-\tau)\operatorname{Tr}(JX)/v.
$$
Projection onto the unit constant function gives $\operatorname{Tr}(JX)=\|\sum f_a\chi_a\|^2/S\ge S$. Hence $S\le -v\tau/(k-\tau)=d/2-1$. The case $S=0$ is immediate. The use of orthogonal representations and a spectral bound here follows the Lovász theta method. De Gois, Hansenne and Gühne used this approach for uncertainty bounds on anticommuting observables. Here orthogonality arises in a classical probability space from PPT Fourier projection. [Lovász](https://doi.org/10.1109/TIT.1979.1055985) · [de Gois, Hansenne and Gühne](https://doi.org/10.1103/PhysRevA.107.062211)

Fourier inversion and Cauchy–Schwarz now give
$$
 r(i)+(Tr)(i+u)=\frac{2}{d^2}\sum_{\kappa(a)=0}(-1)^{[a,i]}\lambda_a(p)\lambda_a(q)
 \le \frac{2}{d^2}\frac d2=\frac1d.
$$
Equality in (2) holds exactly when $h_{p,u}$ is uniform on a set of $2d$ points. Indeed in the equality case the Gram-vector projection must be equality, so $\sum f_a\chi_a$ is constant $h_{p,u}$-almost everywhere. Fourier inversion identifies this function with $d^2h_{p,u}-1$. Parseval gives $d^2\sum_x h_{p,u}(x)^2=1+S=d/2$, which fixes the support size and proves the converse. Equality in (1) further requires and suffices that $h_{q,u}(x)=h_{p,u}(x+i)$ and the common translated law is uniform on $2d$ points. Indeed the coefficient at zero is one for both laws, so the positive proportionality factor in Cauchy–Schwarz must be one. For sharpness choose $p$ uniform on the pure-$Z$ labels and $q$ its translate by $i$. Pure-$Z$ dephasing is fixed by $T$, and $u$ lies outside this subspace for every $Q(u)=1$.

The same proof controls near equality. Let $U_0=d/2$, $A_p=d^2\sum h_{p,u}^2$ and $A_q=d^2\sum h_{q,u}^2$. Expanding the squared distance of the two Fourier vectors and using Parseval gives the exact identity
$$
 d^2\{1/d-r(i)-(Tr)(i+u)\}
 =(U_0-A_p)+(U_0-A_q)+d^2\sum_x\big(h_{q,u}(x)-h_{p,u}(x+i)\big)^2 .
$$
All three terms are nonnegative. For each single law the weighted variance bound
$$
 \sum_x h_{p,u}(x)\big(d^2h_{p,u}(x)-A_p\big)^2
 \le (A_p-1)(U_0-A_p)
$$
follows from $\|\sum f_a\chi_a\|^2\le S(U_0-1)$ and subtracting its squared mean $S^2$; it also holds when $S=0$. These estimates quantify how nearly the projected laws must agree and how little their positive weights can fluctuate when the pair bound is nearly attained.

## All antisymmetric unitaries and subunital families

The Breuer–Hall map is $B_U(X)=\operatorname{Tr}(X)I-X-UX^T U^\dagger$ for $U^T=-U$ unitary. It is a positive, indecomposable map in every even dimension $d\ge4$. The original maps and the associated entanglement tests are due to Breuer and Hall. [Breuer](https://arxiv.org/abs/quant-ph/0605036) · [Hall, Theorems 4–5](https://arxiv.org/abs/quant-ph/0607035)

More generally take any finite family of complex $d\times d$ matrices with $V_b^T=-V_b$ and $\sum_b V_bV_b^\dagger\preceq I$. Then
$$
 R(X)=\operatorname{Tr}(X)I-X-\sum_b V_bX^TV_b^\dagger
$$
is positive. For a unit vector $\psi$, each $V_b\overline\psi$ is orthogonal to $\psi$ by antisymmetry. The sum of their outer products is dominated by $\sum_b V_bV_b^\dagger\preceq I$ and hence by the projection onto $\psi^\perp$. Apply the spectral decomposition to extend from rank-one projections. The subunital hypothesis supplies the normalization in this variant.

**The positive-map conclusion.** For the composite Choi state $J_r$, one has $(\mathrm{id}\otimes R)(J_r)\succeq0$. Work in the Bell basis. The two diagonal matrices $D=\operatorname{diag}(Tr)$ and $C=I/d-\operatorname{diag}(r)$ are positive. Here $Tr$ denotes the transformed distribution, whereas $\operatorname{Tr}$ denotes ordinary trace. The former is positive because $Tr=(Tp)*q$. Each Bell weight $r(i)\le1/d$, either by (1) or by the PPT Bell-overlap bound. Write $W_b=I\otimes V_b$ in this basis.

The entry $(W_b)_{ij}$ is $d^{-1}\operatorname{Tr}(P_i^\dagger V_bP_j)$. Cyclicity and the Pauli multiplication law give a signed Pauli expansion coefficient of $V_b$ at $i+j$. A skew matrix has no symmetric Pauli components, since transposition is an orthogonal involution for the Hilbert–Schmidt inner product and $P_a^T=(-1)^{Q(a)}P_a$. Thus a nonzero entry forces $Q(i+j)=1$ and, by (1), $D_{jj}\le C_{ii}$.

For every $t\ge0$ let $P_t=1_{D>t}$ and $E_t=1_{C>t}$. The preceding support condition yields $W_bP_t=E_tW_bP_t$. The positive matrix $\sum_bW_bP_tW_b^\dagger$ is supported on $E_t$ and dominated by $\sum_bW_bW_b^\dagger\preceq I$. It is therefore bounded by $E_t$. Integrate over $t$ to obtain $\sum_bW_bDW_b^\dagger\preceq C$. Since the first marginal of $J_r$ is $I/d$, their difference is exactly $(\mathrm{id}\otimes R)(J_r)$. This argument includes arbitrary complex unitary congruences of the skew unitary, and imposes no commutation assumption between $W_bDW_b^\dagger$ and $C$.

For a general PPT Pauli Bell state with law $w$, these pair inequalities also give an exact test for the entire Breuer–Hall family. Sufficiency is the same spectral-projector argument. Conversely, take the skew unitary $U=P_{i+j}$ for any $Q(i+j)=1$. Its Bell action maps label $j$ to $i$ up to sign, and the diagonal test at $i$ gives $w(i)+(Tw)(j)\le 1/d$. In terms of the original probabilities alone, the equivalent condition is
$$
 d\,\max_{i\in N(j)} w(i)\ \le\ 2\sum_{x\in N(j)}w(x)\quad\text{for every }j,
 \qquad N(j)=\{x:Q(x+j)=1\}.
$$
Thus a uniform PPT law on $S$ passes all these tests exactly when each $|S\cap N(j)|$ is either zero or at least $d/2$. In dimension four this says that some test detects the state precisely when one of the translated six-site neighborhoods contains a single occupied site. Benatti, Floreanini and Liguori examined this two-qubit lattice problem in detail and already proved the single-site detection implication (Proposition 3) as well as a necessary condition (Proposition 2). The argument above gives the weighted, all-register form and proves that the two-stage convolution always meets it. [Benatti, Floreanini and Liguori, §3](https://arxiv.org/abs/0803.1778)

The theorem tests the composite Choi state in its original Pauli frame. General local filtering on the tested subsystem and other positive maps leave further tests for the open binary problem. The two-qubit entanglement-breaking theorem already implies the present witness conclusion for that register size.

## Reproduction

Run `python3 -I check.py` with Python 3.10 or newer. The standalone script checks the graph intersection parameters, the projected Fourier inequality and its equality conditions on explicit controls, the single-stage violation, and a non-diagonal unitary using exact arithmetic. It also tests the exact deficit identity and its variance bound. On Python 3.12.14 the replay uses under 20 MB resident memory and takes less than a second. In the pinned Mathlib environment, run `lake env lean Breuer.lean`. The three supporting Lean lemmas check the adjacency polynomial roots, the scalar spectral-ratio deduction, and the finite signed Cauchy–Schwarz pairing. The arbitrary-register and arbitrary-witness conclusions follow from the displayed analytic proofs.
