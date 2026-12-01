# A bounded Kohn–Sham potential correction for two-electron molecular ground states

**Molecular corollary.** Consider two electrons with both spin values available, scalar external potential, and the usual repulsive Coulomb interaction in three dimensions. For any finite system of Coulomb nuclei, with an additional bounded external field allowed, every attained absolute ground-state density has a pure noninteracting ground-state representation. One can choose the common scalar potential to be the original external potential plus a bounded nonnegative function. The bound is uniform in the nuclear positions at fixed total charge. An eigenfunction at a threshold is sufficient. The conclusion also holds with any finite signed nuclear charge distribution.

For this physical molecular class, one electron always has its original noninteracting representation, and the result below covers two. OpenAI's September 2026 preprint constructs a three-electron molecular ground-state density with no ensemble representation in a scalar Lieb-class potential. Together these results identify three as the smallest number of electrons at which the inclusion fails in this class when both physical spin states are available. A model restricted to antisymmetric spatial wave functions has a different ground-state problem. [OpenAI, spin convention and three-electron counterexample](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-Coulomb-Ground-State-Density-without-Kohn-Sham-Ensemble-Representation-September-25-2026/build/main.tex#L118-L149)

## Hamiltonian and result

Write $v(x)=-\int |x-a|^{-1}\,d\mu(a)+U(x)$ where $\mu$ is a finite real signed Radon measure, $U$ is real and bounded, and the pair potential is $\lambda/|x-y|$ with $\lambda\ge0$. This includes positive point nuclei of any strengths and positions and signed extended charge distributions. The convolution with $1_{|x|\le1}/|x|$ belongs to $L^{3/2}$ by the convolution bound for a finite measure, and the far part is bounded. Thus $v$ belongs to the required real class $\mathcal V=L^{3/2}(\mathbb R^3)+L^\infty(\mathbb R^3)$.

Let $E_N$ be the infimum of the scalar $N$-body form with kinetic operator $-\frac12\sum_i\Delta_i$ and the given $v,\lambda$, and set $E_0=0$. For $N=2$ consider the physical Hilbert space $\bigwedge^2 L^2(\mathbb R^3;\mathbb C^2)$. If its ground energy is attained, let $n$ be the spin-summed density of any pure or mixed ground state. There is a measurable $B\ge0$ with $\|B\|_\infty<\infty$ such that $g=\sqrt{n/2}$ is a normalized positive ground eigenfunction of $-\Delta/2+v+B$ at energy $E_2-E_1$. Occupying $g$ once in each spin state gives a noninteracting ground state with density $n$.

The proof works for $N\ge1$ with $q\ge N$ internal states, independent spin-blind dynamics, and Fermi statistics. In that statement take $g=\sqrt{n/N}$, orbital energy $E_N-E_{N-1}$ and fill $g$ in $N$ distinct internal states. Constants below can depend on $N$. In particular for $N\ge3$ and the ordinary two-spin model the argument gives a result for the positive spatial ground state of *distinguishable* particles. The occupation restriction $q\ge N$ determines when this spatial state occurs as a fermionic ground state.

## Uniform estimates for a positive spatial wave function

The full scalar energy infimum equals the symmetric spatial infimum. For an arbitrary trial function take the square root of the permutation average of its squared modulus. The norm and the permutation-invariant potential terms are preserved, and the norm-of-a-vector inequality for gradients bounds its kinetic energy by the initial one. Tensoring symmetric trials with a fixed totally antisymmetric internal tensor shows that the fermionic bottom is $E_N$ if $q\ge N$. Conversely the scalar form bound $H_N\ge E_N$ holds componentwise in all spin channels. If a fermionic state attains this bottom, every nonzero component is a scalar ground eigenfunction. The bottom, when attained for the scalar problem, is simple with a strictly positive real eigenfunction $\Psi$, which is symmetric under permutations. For clarity, a normalized absolute value minimizes the scalar form and thus solves its weak equation. Positivity follows also from the Harnack argument below. The usual positive-ground-state identity applied to a real ground eigenfunction $h$ with spatial cutoffs gives $\int \Psi^2|\nabla(h/\Psi)|^2=0$: the error is bounded by $C R^{-2}\|h\|_2^2$. Local positivity legitimizes the quotient. Complex eigenfunctions split into real and imaginary parts. Thus every fermionic ground vector factors into $\Psi$ times an antisymmetric spin tensor, and all pure or mixed ground states have the same spatial density.

A global bound $|\nabla\Psi|\le L\Psi$ is the ingredient that controls the conditional quantities far from any fixed nuclei. Here $\nabla$ includes all $3N$ spatial coordinates. Define
$$
 f(x)=-\int (|x-a|-|a|)\,d\mu(a),\qquad
 F(X)=\sum_i f(x_i)+\frac{\lambda}{2}\sum_{i<j}|x_i-x_j|.
$$
The subtraction makes the integral well defined without a first-moment assumption. In distributions, $\Delta |x|=2/|x|$ on $\mathbb R^3$, with no point mass; both particle Laplacians act on each pair term. Thus $\frac12\Delta_X F$ equals the singular part of the many-body potential. $F$ is globally Lipschitz with $\|\nabla F\|_\infty\le \sqrt N(\|\mu\|_{\rm TV}+\lambda(N-1)/2)$. This use of the first Coulomb cusp factor is classical. Higher regularity factorizations for general molecular eigenfunctions are due to Fournais, M. and T. Hoffmann-Ostenhof and Sørensen. [Coulomb wave-function regularity](https://arxiv.org/abs/math-ph/0312060)

The local weak equation for $u=e^{-F}\Psi$ is
$$
 \Delta u+2\nabla F\cdot\nabla u+
 \bigl(2E_N-2\textstyle\sum_iU(x_i)+|\nabla F|^2\bigr)u=0. \tag{1}
$$
The product rules can be verified by testing the original quadratic form with $e^{-F}$ times a compactly supported test function. The distributional cancellation of $\Delta F$ is justified by integration by parts with the Lipschitz multiplier, or by mollifying $F$ locally. Each Coulomb potential term is locally square integrable in its three relative variables and infinitesimally form bounded. Convolution with a finite measure preserves the local $L^2$ bound uniformly on bounded balls. The local Sobolev products with a form-domain function also follow by this form bound and smooth approximation.

To track the constants let $K=\|\mu\|_{\rm TV}+\lambda+\sqrt{\|U\|_\infty}$. The free case $K=0$ has no normalized ground state. The one-body form bound $-\Delta/2-\int |x-a|^{-1}d|\mu|(a)\ge-\|\mu\|_{\rm TV}^2/2$ follows by averaging the translated hydrogen bound with the normalized measure $|\mu|/\|\mu\|_{\rm TV}$. Dropping the repulsive pairs gives $E_N\ge-N(\|\mu\|_{\rm TV}^2/2+\|U\|_\infty)$. The upper bound $E_N\le N\|U\|_\infty$ follows by spreading a smooth trial in all coordinates. On dilates of that trial, the expectation of each Coulomb term is $O(1/R)$ uniformly in its nuclear center, by scaling the bounded convolution of the smooth compactly supported marginal with $1/|x|$. Thus upon scaling each coordinate by $K$, the two lower-order coefficients of (1) are bounded by constants depending only on $N$.

On scaled balls of fixed radius the interior Harnack inequality and the interior gradient estimate give $|\nabla u(X)|\le C_N K u(X)$. One can eliminate the zeroth-order coefficient before using Harnack: write the scaled equation as $\Delta u+b\cdot\nabla u+c u=0$ and lift to $w(X,t)=e^t u(X)$. It solves $\Delta_{X,t}w+b\cdot\nabla_Xw+(c-1)\partial_t w=0$ with bounded drift. Harnack on a larger ball controls its supremum on an inner ball by the value at the center, and ensures strict positivity for any nonzero nonnegative solution. For the gradient estimate in (1), local energy estimates first control the gradient in $L^2$ by the local supremum. Interior $W^{2,p}$ estimates for the Laplacian, applied successively to $-b\cdot\nabla u-cu$ on nested balls, increase the integrability of $\nabla u$ until $p>3N$. Sobolev embedding then yields the asserted interior gradient bound. Scaling back and adding $|\nabla F|$ gives
$$
                    |\nabla\Psi|\le L\Psi,\qquad L=C'_N K. \tag{2}
$$
Here and below gradients of the original Lipschitz wave function are taken almost everywhere. These constants are independent of positions and of the number of sources into which a fixed total variation is split. [Trudinger, *Linear elliptic operators with measurable coefficients*](https://www.numdam.org/article/ASNSP_1973_3_27_2_265_0.pdf)

## The conditional density and its exact one-orbital equation

Set $x=x_1$, $Y=(x_2,\ldots,x_N)$, $g(x)=\|\Psi(x,\cdot)\|_2$, and $\Phi_x(Y)=\Psi(x,Y)/g(x)$. The normalized ground state gives $\|g\|_2=1$ and $n=Ng^2$. The norm chain rule puts $g\in H^1$. Equation (2) implies the two-point ratio bound $e^{-L|X-X'|}\le\Psi(X)/\Psi(X')\le e^{L|X-X'|}$ by local Lipschitz continuity of $\log\Psi$. Choose one $x$ with finite slice norm and vary it to see $0<g(x)<\infty$ everywhere and $\log g$ is globally Lipschitz. In particular $1/g$ is locally bounded. For almost every $x$, writing conditional expectations against $|\Phi_x|^2$ as $\mathbb E_x$, one has the exact identity
$$
 \int |\nabla_Y\Phi_x|^2+\int|\nabla_x\Phi_x|^2
 =g^{-2}\int\bigl(|\nabla_Y\Psi|^2+|\nabla_x\Psi|^2\bigr)\,dY
       -|\nabla\log g|^2\le L^2. \tag{3}
$$
The identity follows from $\int\Phi_x\nabla_x\Phi_x=0$ and $\nabla_x\Psi=\Phi_x\nabla g+g\nabla_x\Phi_x$.

The conditional expectation of $1/|x_j-a|$ is at most $L$ for every center $a$ and each $j\ge2$. Indeed in three dimensions $\operatorname{div}((y-a)/|y-a|)=2/|y-a|$. The integration-by-parts identity and Cauchy–Schwarz give
$$
 \int\!\frac{|\Phi_x|^2}{|x_j-a|}\,dY
 \le \|\Phi_x\|_2\|\nabla_{x_j}\Phi_x\|_2 \le L. \tag{4}
$$
It suffices first to use smooth compact slices and pass by $H^1$ approximation, or to regularize the vector field and increase the cutoff. The same estimate with $a=x_i$ for an unintegrated coordinate follows by integrating the slice inequality over that coordinate and using Cauchy–Schwarz. Consequently (4) controls all conditional particle-particle interactions including those that involve the distinguished $x$. It also controls the positive part of any signed nuclear source through its total negative charge.

Let $H_{N-1}$ denote the scalar operator in the other coordinates and use its closed form in the expression
$$
 B(x)=\langle\Phi_x,(H_{N-1}-E_{N-1})\Phi_x\rangle
       +\lambda\sum_{j=2}^N\mathbb E_x |x-x_j|^{-1}
       +\tfrac12\int|\nabla_x\Phi_x|^2. \tag{5}
$$
This is the Levy–Perdew–Sahni conditional effective potential and its nonnegativity follows from the variational principle and repulsion. A uniform upper bound on (5) follows by applying the logarithmic-gradient estimate. For a fixed ordinary point-nuclear molecule this estimate also follows by combining Theorem 1.2 and Remark 1.7 of Hoffmann-Ostenhof, Hoffmann-Ostenhof and Sørensen with Harnack and the conditional identity. The calculation here gives quantitative dependence on total variation for signed source measures. [Prior molecular gradient theorem](https://arxiv.org/abs/math/0005018) Combine (3), (4), and the nuclear sign decomposition $\mu=\mu_+-\mu_-$ to get
$$
 0\le B(x)\le\tfrac12L^2
 +(N-1)\bigl(\|U\|_\infty+L\|\mu_-\|\bigr)
 +\lambda {N\choose2} L-E_{N-1}\le C''_N K^2. \tag{6}
$$
For $N=1$ one can simply take $B=0$. Equation (6) controls the inverse potential in every spatial direction without an asymptotic expansion of its orbitals. [Levy, Perdew and Sahni, exact density equation and nonnegative potential](https://doi.org/10.1103/PhysRevA.30.2745) · [Gori-Giorgi and Baerends on asymptotic nodal planes](https://arxiv.org/abs/1804.00475)

Test the many-body equation with $\eta(x)\Phi_x(Y)$ for real smooth compactly supported $\eta$. This is an admissible form test by (3), local lower bounds on $g$, and the normalization of $\Phi_x$. Cutoffs in $Y$ justify it equally by approximation. The horizontal kinetic inner product is $\nabla\eta\cdot\nabla g+\eta g\int |\nabla_x\Phi_x|^2$, since both mixed normalized-slice terms vanish. The remaining conditional terms give precisely
$$
  (-\Delta/2+v+B)g=(E_N-E_{N-1})g \tag{7}
$$
weakly. Since $v+B\in\mathcal V$, its self-adjoint operator is defined on the usual form domain $H^1$. For a compact test $h$, the positive-orbital identity gives $q_{v+B}[h]-(E_N-E_{N-1})\|h\|_2^2=\tfrac12\int g^2|\nabla(h/g)|^2\ge0$. Extending by form density proves global spectral ordering. The normalizable $g$ attains equality. Filling it in $N$ distinct internal states proves the result, including possible degeneracy of the original spin multiplet.

## Exact examples and the conditional-energy normalization

For noninteracting electrons in a single nucleus of charge $a$, the normalized spatial ground state is proportional to $\exp(-a\sum_i|x_i|)$. The conditional state is independent of $x$ and attains $E_{N-1}$. Consequently $B=0$, $E_N-E_{N-1}=-a^2/2$, and (7) recovers the original nuclear Hamiltonian.

One can also test (3)–(7) on an exactly solvable interacting example by adding a bounded nonnegative pair term $W(x,y)$ to the two-electron Hamiltonian. All preceding arguments permit this addition: the bounded term goes into the zeroth-order coefficient of (1), (5) gains $\mathbb E_x W$, and (6) gains at most $\|W\|_\infty$ for two particles. When tracking the scaled constants include $\sqrt{\|W\|_\infty}$ in $K$ and allow the corresponding upper bound on $E_N$. The physical theorem above takes $W=0$.

Choose $a>c>0$, $F=-a(|x|+|y|)+c|x-y|$, $\lambda=2c$ and $W=|\nabla F|^2/2$. This is a bounded symmetric nonnegative pair term. The positive, square-integrable $\Psi\propto e^F$ solves the scalar ground-state equation with energy zero, since the full potential is $(\Delta F+|\nabla F|^2)/2$. With $r=|x|$ the squared marginal is proportional to $e^{-2ar}C(x)$, $C(x)=\int e^{-2a|y|+2c|x-y|}\,dy$. At $x=0$, rotational symmetry gives $\nabla C=0$. The conditional density there is proportional to $e^{-2(a-c)|y|}$ and its expectation of $1/|y|$ is $a-c$. Direct differentiation gives $\Delta C(0)/C(0)=4c^2+4c(a-c)=4ac$. It follows that $\Delta g/(2g)+a/r\to a^2/2+ac$ at the nucleus. The energy choice $E_2-E_1=a^2/2$ then gives $B(0)=a^2+ac$ in the limiting sense.

Independently, use (5) and let $x\to0$ along any unit direction. The ionic energy minus $E_1$ contributes $c^2/2$. Pair repulsion contributes $2c(a-c)$, the mean of $W$ tends to $a^2+c^2-ac$, and the conditional derivative contributes $c^2/2$. These sum to the same $a^2+ac$. The radial exponentials dominate the differentiated integrals locally, with the integrable Coulomb term placed inside a shrinking ball when passing to the limit. The separate standard-library script checks the radial moments and both energy balances exactly on rational parameters. It tests these examples; the uniform estimate and arbitrary-molecule theorem follow from the analytic argument.

This argument controls the scalar-potential class in the exact doubly occupied inversion for a ground state with no spatial nodes. The single-orbital inversion and positivity of the conditional correction predate this manuscript. The conclusion concerns Coulomb nuclear potentials with the bounded perturbations specified above, and a normalized interacting state attaining the absolute bottom. Excited spin-triplet states belong to a separate symmetry problem. [Two-electron inversion and the role of the lowest orbital](https://doi.org/10.1103/PhysRevA.85.032518)
