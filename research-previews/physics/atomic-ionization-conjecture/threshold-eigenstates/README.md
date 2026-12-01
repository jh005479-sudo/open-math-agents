# A weighted ionization bound for threshold eigenstates

Consider a fixed nucleus of charge $Z>0$ and $N\ge2$ identical fermions in $\wedge^N L^2(\mathbb R^3;\mathbb C^u)$ with $u=1$ or $2$. Use atomic units, kinetic energy $T=\sum_i(-\Delta_i)/2$ and Coulomb potential $V_C=-Z\sum_i|x_i|^{-1}+\sum_{i<j}|x_i-x_j|^{-1}$. Suppose the ground energy $E_N=\inf\sigma(T+V_C)$ is an eigenvalue. Then for all $s\ge2$,
\[
 (N-1)\alpha_{N,s}\le Z\,[1+A_u(s)N^{-2/3}],\qquad
 A_u(s)=(u/2)^{2/3}\frac{s^2-1}{8}\,C_{s-1}^{-1/(s-1)}\kappa .
 \tag{1}
\]
Here $\alpha_{N,s}$ is the classical distinct-configuration infimum in Hundertmark–Pattakos–Schulz (HPS) equation (3.9), $C_p$ their moment constant in (6.10), and $\kappa=\sqrt5\,[2(1.456)/(9\pi^2)]^{1/3}$. Their weighted argument gives the strict inequality under strict binding. The following compactly supported attraction extends the weak inequality to any *attained* ground energy, including $E_N=E_{N-1}$. The original eigenstate needs only normalization and finite form energy. [HPS, equations (3.9)–(3.10) and (6.10)–(6.14)](https://arxiv.org/html/2504.18487v1)

In particular, for every $Z\ge4$ and the same eigenvalue convention,
\[
 N<1.082855728759\, Z+
 \begin{cases}3.48\,Z^{1/3}&u=1,\\4.13\,Z^{1/3}&u=2.\end{cases}
 \tag{2}
\]
The exact leading factor available is $B=\beta_{31/10}^{-1}=1.082855728758930\ldots$. These bounds follow from (1) and the previous classical variational and smoothing computations. The counting convention includes threshold ground states in the spinless proposal. The conjectured uniform additive excess remains open under this argument. Nam previously established a quadratic-weight estimate for attained ground energies; our earlier evaluation of that constant gave $N<1.149219Z+3Z^{1/3}$. OpenAI’s separate 2026 manuscript states a uniform excess bound for strict binding in its two-spin molecule model; its statement explicitly excludes threshold states. [Earlier annular variational and smoothing estimates](https://github.com/jh005479-sudo/open-math-agents/tree/057a8f7b6d85dfeda87908f99ebef1687b007a7e/research-previews/physics/atomic-ionization-conjecture/annular-minimizers) · [Nam, Theorem 1](https://arxiv.org/pdf/1009.2367) · [OpenAI, Theorem 1.1](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Uniform-excess-charge-for-Coulomb-molecules-and-the-outer-radius-of-neutral-atoms-September-24-2026/build/sections/01-introduction.tex#L32-L50)

## Opening a gap with a weak one-particle well

Fix $Z,N,u$ and a normalized unperturbed ground eigenvector $\Psi$. Choose a radial $w_R\in C_c^\infty(\mathbb R^3)$ taking values in $[0,1]$, equal to one for $r\le R$ and zero for $r\ge2R$. By dominated convergence choose a single finite $R$ with
\[
 X_R=\left\langle\Psi,\sum_{i=1}^N w_R(x_i)\Psi\right\rangle>N-1.
\]
For $\epsilon>0$ write $H_j^\epsilon=H_j-\epsilon\sum_{i=1}^j w_R(x_i)$ and let $E_j^\epsilon$ be its ground energy in the corresponding $j$-fermion sector. The variational principle and $0\le w_R\le1$ give
\[
 E_N^\epsilon\le E_N-\epsilon X_R
       < E_{N-1}-\epsilon(N-1)\le E_{N-1}^\epsilon .
 \tag{3}
\]
Here $E_N\le E_{N-1}$ follows by adding a distant, disjoint, dilute free electron and antisymmetrizing. The same reasoning gives $E_j^\epsilon\le E_{j-1}^\epsilon$.

For clarity, the lower essential-spectrum estimate in (3) takes place **within the same antisymmetric sector**. Write $X=(x_1,\ldots,x_N)$ and $|X|^2=\sum_i r_i^2$. Outside $|X|\le L$, choose a smooth homogeneous partition $\sum_i\chi_i^2=1$ with $\chi_i$ supported where $r_i\ge c_N|X|$ and with $|\nabla\chi_i|\le C_N/|X|$. One construction uses $\phi(r_i^2/|X|^2)/(\sum_j\phi(r_j^2/|X|^2)^2)^{1/2}$, with $\phi=0$ on $[0,1/(2N)]$ and positive on $[1/N,1]$. Each $\chi_i$ is invariant under all permutations of the other $N-1$ electron coordinates, including their joint action on spin. For a sector function $f$, the slices of $\chi_i f$ in those other electrons are therefore antisymmetric. Their Hamiltonian is bounded below by $E_{N-1}^\epsilon$. For $c_N L>2R$ the last well contributes zero, its kinetic energy and interelectron repulsions are nonnegative, and its nuclear attraction is at least $-Z/(c_N L)$. The IMS identity now gives the exterior form bound
\[
 \langle f,H_N^\epsilon f\rangle\ge
 [E_{N-1}^\epsilon-Z/(c_NL)-C'_N/L^2]\,\|f\|^2
 \quad(\operatorname{supp} f\subset\{|X|\ge L\}).
 \tag{4}
\]
A radial localization at increasing $L$, local Rellich compactness, and (4) give $\inf\sigma_{\rm ess}(H_N^\epsilon)\ge E_{N-1}^\epsilon$. Explicitly, a normalized weakly null Weyl sequence of bounded energy is bounded in $H^1$ by Coulomb form bounds, has vanishing mass in every fixed ball by Rellich, and a smooth interior/exterior partition produces only $O_N(L^{-2})$ IMS error. The localized interior energy is at least $E_N^\epsilon$ times its vanishing mass. This proves the claimed essential-spectrum lower estimate after $L\to\infty$. A separated escaping electron gives the usual opposite HVZ bound as well; only (4) and its lower implication are needed here. Equation (3) therefore supplies a normalized ground eigenvector $\Psi_\epsilon$.

## Polynomial weights and the perturbed virial identity

For fixed $\epsilon>0$ choose $L$ large enough for (4) to exceed $E_N^\epsilon$ by some $\delta>0$. For a bounded real permutation-symmetric Lipschitz multiplier $g$, the weak equation gives
\[
 \langle g\Psi_\epsilon,(H_N^\epsilon-E_N^\epsilon)g\Psi_\epsilon\rangle
   =\tfrac12\int |\nabla g|^2 |\Psi_\epsilon|^2 .
\]
Use a smooth radial exterior cutoff, zero for $|X|\le L$ and one for $|X|\ge2L$, multiplied by $\min\{(1+|X|)^m,K\}$ with an integer $m\ge1$. The left side dominates $\delta\|g\Psi_\epsilon\|^2$. On the fixed transition annulus the right side is bounded independently of $K$, and further out it is bounded by a constant times the moment of $(1+|X|)^{2m-2}$. Induction and monotone convergence yield every polynomial moment of $\Psi_\epsilon$. The same identity and the infinitesimal kinetic-form boundedness of $-Z\sum_i1/r_i$ give a uniform bound in $K$ on $\|\nabla(g\Psi_\epsilon)\|_2$ for each $m$. The product rule and the derivative bound give all corresponding weighted gradients of $\Psi_\epsilon$. Thus the weighted tests below follow by cutoff and limit at *fixed* $\epsilon$.

Write $T_\epsilon=\langle T\rangle$, $W_\epsilon=\langle\sum_i w_R(x_i)\rangle$, $D_\epsilon=\langle\sum_i r_i w'_R(r_i)\rangle$ in the perturbed state. The trial dilation $\lambda^{3N/2}\Psi_\epsilon(\lambda X)$ stays in its sector, and stationarity at $\lambda=1$ gives
\[
 2T_\epsilon+\langle V_C\rangle+\epsilon D_\epsilon=0,\qquad
 T_\epsilon=-E_N^\epsilon-\epsilon(W_\epsilon+D_\epsilon).
\]
The sign follows by differentiating $-\epsilon w_R(r/\lambda)$. With $K_u=3^{1/3}u^{2/3}/2$, HPS Lemma A.7 gives $E_N^\epsilon\ge E_N-\epsilon N\ge-K_u Z^2N^{1/3}-\epsilon N$. Consequently
\[
 T_\epsilon\le K_u Z^2N^{1/3}+
    \epsilon N(1+\|w_R+r w'_R\|_\infty). \tag{5}
\]
This is uniform in $\epsilon$ at fixed $N,Z,R$. It does not invoke a Coulomb-only virial identity for the perturbed Hamiltonian.

## Weighted test and the scalar limit

Put $r=|x_1|$, $p=s-1$ and $M_\epsilon=\langle r^p\rangle$. As in HPS (3.3)–(3.10), multiply the perturbed weak equation by $r_i^s$ and sum over $i$. A multiplier involving only electron $i$ preserves the exchange symmetry of the other $N-1$. Equivalently the summed multiplier is fully permutation-symmetric; after expanding its weak test each coordinate term has the same integral. For each $i$, the remaining Hamiltonian satisfies $H_{N-1}^\epsilon-E_N^\epsilon\ge0$ and commutes in form sense with $r_i^s$. The symmetrized repulsion is bounded below pointwise by the definition of $\alpha_{N,s}$. The weighted kinetic estimate
\[
 \operatorname{Re}\langle r^s\Psi_\epsilon,(-\Delta_1)\Psi_\epsilon\rangle
 \ge -\tfrac{s^2-1}{4}\langle r^{s-2}\rangle
\]
follows by the product identity with $r^{s/2}$ and the three-dimensional Hardy inequality with constant $1/4$. The well in the selected coordinate contributes at most $\epsilon\langle r^sw_R\rangle\le2R\epsilon M_\epsilon$. Since $\langle r^{s-2}\rangle\le M_\epsilon^{(s-2)/(s-1)}$, these estimates imply
\[
 (N-1)\alpha_{N,s}\le Z+2R\epsilon+\frac{s^2-1}{8}M_\epsilon^{-1/p}.
 \tag{6}
\]
The total one-particle density $\rho_\epsilon$ integrates to $N$ and $M_\epsilon=N^{-1}\int r^p\rho_\epsilon$. The moment inequality (6.10) and the general-spin Lieb–Thirring inequality (6.12) yield
\[
 M_\epsilon^{-1/p}\le C_p^{-1/p} N^{-5/6}
       \left(2u^{2/3}T_\epsilon/K_3\right)^{1/2},
\]
where $K_3=(3/5)(1.456/(6\pi^2))^{-2/3}$. Insert (5) into this upper bound, then send $\epsilon\downarrow0$ in (6), keeping $R$ fixed. Simplifying the limiting coefficient gives $(u/2)^{2/3}\kappa ZN^{-2/3}C_p^{-1/p}$ as in (1). Each side after substitution is a scalar. No limit of perturbed eigenvectors or of their polynomial moments is required. [HPS, kinetic and Bohr inequalities](https://arxiv.org/html/2504.18487v1#S6)

For (2), Lemma 5.9 is classical and applies at $s=31/10$. Use (1) in the previously established finite-charge endpoint calculation. That calculation bounds the two endpoint coefficients *strictly* below $3.48$ and $4.13$, respectively, so the non-strict sign in (1) yields the stated strict numerical bounds. The same substitution at $s=3$ gives the earlier cubic bounds $N<1.086326Z+3.470Z^{1/3}$ for $u=1$ and $N<1.086326Z+3.897Z^{1/3}$ for $u=2$, now with threshold ground energies included. Lieb's bound $N<2Z+1$ used there already applies to attained ground energies. [Annular finite-charge arithmetic](https://github.com/jh005479-sudo/open-math-agents/blob/057a8f7b6d85dfeda87908f99ebef1687b007a7e/research-previews/physics/atomic-ionization-conjecture/annular-minimizers/strict-binding.md) · [Cubic comparison](https://github.com/jh005479-sudo/open-math-agents/blob/d65f93b884c4bca5b5b2a1e0525f6b72e1f5c7a4/research-previews/physics/atomic-ionization-conjecture/README.md) · [Lieb](https://doi.org/10.1103/PhysRevA.29.3018)
