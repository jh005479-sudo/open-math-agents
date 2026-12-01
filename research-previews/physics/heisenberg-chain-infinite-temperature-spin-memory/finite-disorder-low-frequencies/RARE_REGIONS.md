# A rare-interval corollary at strong finite disorder

For the same infinite-temperature site-spin measure, at every sufficiently large **fixed** $W$ there are $C(W)>0$ and $a(W)>0$, with $a(W)\to0$ as $W\to\infty$, such that
$$
\mu_W([-\varepsilon,\varepsilon])\ge C(W)\,\varepsilon^{a(W)}
\qquad(0<\varepsilon\le1).                                                   \tag{A}
$$
In particular, for sufficiently large $W$ the ratio of the left side to $\varepsilon$ tends to infinity. This applies to the disorder average with the infinite-volume limit taken first. The measure may have an atom at zero or sufficiently concentrated continuous weight. The inequality does not select between these possibilities.

The essential localization and probability estimate is Theorem 1 of De Roeck, Giacomin, Huveneers and Prośniak, in version 2 of their preprint. Their paper derives a heat-transport bound from rare localized intervals. Gopalakrishnan, Agarwal, Demler, Huse and Knap previously identified the mechanism by which the competition between rare-region probabilities and exponentially long relaxation produces power laws in disorder-averaged local correlation functions. Below we transfer the finite-interval theorem to the unmodified longitudinal spin and its spectral projection for the proposed Heisenberg chain. [De Roeck et al., §2, Theorem 1 and Eq. (2.2)](https://arxiv.org/html/2408.04338v2#S2) · [Gopalakrishnan et al., Phys. Rev. B 93, 134206](https://doi.org/10.1103/PhysRevB.93.134206) · [Original physics proposal](https://github.com/lefttosolve2/open-math-agents/pull/157700)

## Matching the finite-chain theorem

Let $I=[-m,m]$ and $H_I$ be the Hamiltonian with open boundary conditions on $I$. Write $Z_j=2S_j^z$, $X_{j,j+1}=S_j^+S_{j+1}^-+S_j^-S_{j+1}^+$ and $M_I=\sum_{j\in I}Z_j$. For $W>0$ form
$$
H'_I=W^{-1}H_I+\tfrac12 M_I
=\sum_{j\in I}\theta_j Z_j
 +\frac1{4W}\sum_{j,j+1\in I} Z_jZ_{j+1}
 +\frac1{2W}\sum_{j,j+1\in I} X_{j,j+1},
\qquad \theta_j=\frac{h_j}{2W}+\frac12 .
$$
The $\theta_j$ are independent uniform on $[0,1]$. Equation (2.2) of the cited theorem has $\kappa_j=1/(4W)$ and two-site perturbation coefficient $(\gamma/2)^2$ with $\gamma=\sqrt{2/W}$; here $\|X_{j,j+1}\|=1$, and all other perturbation intervals are zero. For $W\ge1$ one fixed bound on all $\kappa_j$ therefore suffices.

Let $c,c',\gamma_0$ be the constants of their Theorem 1. For $\gamma<\gamma_0$, with probability at least $\exp(-\gamma^{c'}(2m+1))$ there is a unitary diagonalizing $H'_I$ whose conjugation of the center-site $Z_0$ yields an integral of motion $Q=UZ_0U^*$. It can be written
$$
Q=\sum_{n\ge0} Q_n,\qquad \operatorname{supp}Q_n\subset I\cap[-n,n],\qquad
\|Q_n\|\le s^n,\quad s=\gamma^c .
$$
In particular, $[Q,H'_I]=0$ and $Q$ is Hermitian, traceless, and unitary. The theorem only localizes the one-site term $Q_0$; its axis is not prescribed.

Almost surely, $H'_I$ has simple spectrum. The discriminant of its characteristic polynomial is a polynomial in the independent absolutely continuous $\theta_j$. It is not identically zero: choosing real field values proportional to distinct powers of two with a sufficiently large common multiplier gives distinct unperturbed product energies separated by more than twice the norm of all bond terms. This single test point may be chosen outside the sampling cube because it is used only to establish the nonzero polynomial. The set of degenerate samples is null. Since $[M_I,H'_I]=0$, simplicity ensures every operator commuting with $H'_I$ also commutes with $M_I$. This gives $[Q,H_I]=0$, including the reversal of the uniform-field shift.

Let $E_0$ be normalized trace over all sites in $I$ except zero. Since $Q$ commutes with $M_I$, $E_0Q$ commutes with $Z_0$ by invariance of partial trace under on-site rotations on the discarded sites. Hermiticity and zero trace therefore give $E_0Q=bZ_0$ for real $b$. As $E_0$ is the orthogonal projection onto the one-site matrices in the normalized Hilbert–Schmidt norm $\|\cdot\|_2$, the squared norm identity and the localized expansion yield
$$
|\langle Z_0,Q\rangle|^2=b^2=1-\|Q-E_0Q\|_2^2
\ge 1-\left(\frac{s}{1-s}\right)^2 .
$$
This does not require choosing a sign for the dressed spin.

## Attaching the infinite chain

Extend $Q$ to the full chain by identities. All terms in $H$ outside $I$ commute with it except the two connecting exchange bonds, each of norm $3/4$. Every $Q_n$ with $n<m$ misses both endpoints of $I$. Since $[H_I,Q]=0$, we obtain
$$
\|\mathcal LQ\|_2\le\|[H,Q]\|\le\frac{3s^m}{1-s}.
$$
This uses only finite-support operators in the infinite-volume dynamics. Write $P=\mathbf1_{[-\varepsilon,\varepsilon]}(\mathcal L)$. By the spectral theorem and two applications of Cauchy–Schwarz,
$$
\|P Z_0\|_2\ge |\langle Z_0,Q\rangle|-\|(I-P)Q\|_2
\ge \sqrt{1-(s/(1-s))^2}-\frac{3s^m}{(1-s)\varepsilon}.
$$
Take $W$ sufficiently large that $s\le1/4$ and choose
$$
m=\left\lceil\frac{\log[12/((1-s)\varepsilon)]}{|\log s|}\right\rceil .
$$
On the localized event the last term is at most $1/4$, hence $\|PZ_0\|_2^2\ge1/4$. The event depends only on the fields within $I$ and the bound holds for every exterior realization. Multiplication by its probability gives (A) with
$$
a(W)=\frac{2\gamma^{c'}}{c|\log\gamma|},\qquad
C(W)=\tfrac14 e^{-3\gamma^{c'}}\left(\frac{1-s}{12}\right)^{a(W)} .
$$
The constants and the disorder threshold inherit the unspecified positive constants in the cited theorem. For a direct time-domain consequence put $A_T=\int_0^T Z_0(t)dt$. On $|\omega|\le\pi/T$, $\operatorname{sinc}^2(T\omega/2)\ge4/\pi^2$, giving
$$
\mathbb E\|A_T\|_2^2\ge 4 C(W)\pi^{a(W)-2} T^{2-a(W)}
\quad(T\ge\pi).
$$
Likewise the Abel average $\gamma_1\int_0^\infty e^{-\gamma_1t}C_W(t)dt$ is at least $C(W)\gamma_1^{a(W)}/2$ for $0<\gamma_1\le1$, by restricting to $|\omega|\le\gamma_1$. These conclusions control smoothed or integrated observables; there is no assertion of a pointwise lower law for $C_W(t)$.
