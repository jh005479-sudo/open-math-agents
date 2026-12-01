# Two physical electrons preserve Kato-class potentials under ground-state density inversion

This written research result addresses the two-electron case of a three-dimensional Coulomb question. Every attained ground-state density with both electron spins available and a uniformly Kato external potential in the Lieb class has a pure noninteracting representative in that same potential class. The proof uses the exact square-root-density equation of Levy, Perdew and Sahni. The additional conclusion here is the control of the inverse potential over all space at the critical integrability exponent. Section “A critical external potential” gives an explicit interacting example outside every stronger Lebesgue class. The final section compares the result with earlier work and gives a second derivation of its kernel bound. The complete critical Lieb class at two electrons remains open in this argument. [Levy, Perdew and Sahni](https://doi.org/10.1103/PhysRevA.30.2745) · [Registered proposal](https://github.com/lefttosolve2/open-math-agents/pull/150987)

The [molecular companion](molecules.md) proves the conditional equation and a bounded correction for ordinary nuclear Coulomb fields, extended to signed source measures. Its finite-dimensional example checks can be replayed with `python3 check.py`. The two proofs of the kernel bound, the Kato-class result and the variational existence proof for the critical example are analytic. The script tests the moment identities, orbital energy shifts and exact numerical threshold comparison.

**Theorem.** Let $v$ be an arbitrary real member of $L^{3/2}(\mathbb R^3)+L^\infty(\mathbb R^3)$ that satisfies
$$
 \lim_{s\downarrow0}\sup_{x\in\mathbb R^3}
   \int_{|z-x|<s}\frac{|v(z)|}{|z-x|}\,dz=0 . \tag{A1}
$$
For two physical electrons with two spin states and repulsive Coulomb interaction $\lambda/|x_1-x_2|$, every density of an attained absolute ground state is the density of a pure noninteracting ground state in a scalar potential in the same Lieb class. One may choose this potential $v+B$ with $B\ge0$ and with $B$ itself uniformly Kato. For the molecular subclass the molecular companion bounds $B$ uniformly over space. For general uniformly Kato inputs the upper bound is a constant plus a nonnegative $L^{3/2}$ function. In particular (A1) holds for every $v\in L^p+L^\infty$ with $p>3/2$, by Hölder on small balls. Splitting at $|v|=1$ for the $L^p$ summand also puts this class in $L^{3/2}+L^\infty$. At the endpoint (A1) is an additional assumption. The same proof works with $N\le q$ fermions and $q$ internal states.

## A relative derivative bound without bounded cusp gradients

Let $d=3N$ and take $N\ge2$. The scalar ground state $\Psi$ may be chosen positive and symmetric, and the physical density equals $N\|\Psi(x,\cdot)\|_2^2$, by the spin and variational argument of the molecular companion. We justify the required positivity and estimates here for (A1).

Write $P(X)=2\sum_i v(x_i)+2\lambda\sum_{i<j}|x_i-x_j|^{-1}-2E_N$ so that $\Delta\Psi=P\Psi$. It satisfies the uniform Kato small-ball condition in dimension $d$, with kernel $|X-Z|^{2-d}$. Indeed, for each lifted three-dimensional coordinate, integrating this kernel over all $d-3$ perpendicular coordinates gives $c_d|x-z|^{-1}$. Keeping the original radius cut on the three-dimensional projection bounds the local integral by its counterpart in (A1). For a pair, take $(x_i-x_j)/\sqrt2$ as one orthonormal coordinate, and note that $1/|r|$ is uniformly Kato in three dimensions. The constant term also satisfies the condition. Theorems 1.1, 1.5 and 4.18 of Aizenman and Simon give the strong Harnack inequality and continuity for nonnegative distributional solutions. The products of the lifted potential and the ground state are locally integrable by the form bound and Cauchy–Schwarz with a compact cutoff. The strong Harnack inequality for nonnegative solutions of the Schrödinger equation with a Kato potential yields a continuous, strictly positive representative and constants $r>0,H<\infty$ such that
$$
        \sup_{B_r(X)}\Psi\le H\inf_{B_r(X)}\Psi
                    \qquad\text{for all }X. \tag{A2}
$$
Its constants on translated balls can be chosen uniformly because the supremum over their centers occurs in the defining Kato smallness condition. A finite Harnack chain gives an equivalent comparison on larger fixed radii. Local boundedness and continuity of an $H^1$ eigenfunction follow from the subsolution bounds and regularity in the same source. [Aizenman and Simon, *Brownian motion and Harnack inequality for Schrödinger operators*](https://doi.org/10.1002/cpa.3160350206)

Choose a decomposition $v=a+b$ with $a\in L^{3/2}$ and $b\in L^\infty$. For a fixed radius $R$ sufficiently large compared with $r$, define the nonnegative functions
$$
 A= (|\cdot|^{-2}\mathbf1_{|\cdot|<R})*|a|,\qquad
 D= (|\cdot|^{-2}\mathbf1_{|\cdot|<R})*(|\cdot|^{-1}\mathbf1_{|\cdot|<R}).
$$
Both belong to $L^3(\mathbb R^3)$ by the order-one Riesz potential inequality $I_1:L^{3/2}\to L^3$. The Coulomb term outside the cutoff in its argument is bounded.

At almost every configuration,
$$
 \frac{|\nabla\Psi(X)|}{\Psi(X)}\le C
 \left(1+\sum_i A(x_i)+\sum_{i<j}D(x_i-x_j)\right). \tag{A3}
$$
To see this, use a smooth cutoff on a ball of radius $r$ equal to one on the concentric ball of radius $r/2$. Apply the Laplacian fundamental solution to the equation for the product of this cutoff with $\Psi$. Differentiating leaves the convolution of $\chi P\Psi$ with the gradient of the Newton kernel and terms supported in the cutoff annulus. In the latter terms integrate the derivative on $\Psi$ onto the kernel and cutoff. The kernels and their first two derivatives there are bounded when evaluated at the center. Equation (A2) bounds all annular terms by $C\Psi(X)$ and the interior convolution by
$$
 C\Psi(X)\int_{B_r(X)} \frac{|P(Z)|}{|X-Z|^{d-1}}\,dZ .
$$
For an almost-everywhere derivation one may first take fixed center balls, use the differentiated distributional identity on their smaller balls, and cover space countably. The separation of annular supports persists on each smaller ball. Integrating the last kernel in $d-3$ perpendicular coordinates gives $c'_d|x-z|^{-2}$. Orthonormal projection and its constant scaling deal with the relative pair coordinates. The cutoffs can be enlarged to the single $R$ in $A,D$, and bounded summands give a finite constant. This proves (A3).

## Conditional averaging and the admissible orbital equation

For $g(x)=\|\Psi(x,\cdot)\|_2$ set $\Phi_x(Y)=\Psi(x,Y)/g(x)$. Harnack in $x$ holding the other coordinates fixed shows $g$ is bounded above and below on any compact subset, by comparison with a finite nonzero slice. Dominated convergence with the same comparison proves continuity of $g$. The ordinary Hilbert-space norm rule gives $g\in H^1$ and
$$
 \int |\nabla_Y\Phi_x|^2+\int |\nabla_x\Phi_x|^2
   \le g(x)^{-2}\int |\nabla\Psi(x,Y)|^2\,dY
$$
almost everywhere. There is a uniform upper bound $M$ for the probability density of any one integrated coordinate conditioned on all other coordinates, including the distinguished $x$, wherever that conditional law is defined. Indeed, for a coordinate $s$ with the others fixed, (A2) gives
$$
 \Psi(s,\ldots)^2 \le H^2 |B_r^{(3)}|^{-1}
      \int_{B_r(s)}\Psi(w,\ldots)^2\,dw.
$$
Divide by the integral over all $w$. The bound is independent of the values of the fixed coordinates. This also proves the same bound after averaging over any of the other coordinates. A normalized density $p$ bounded by $M$ has $\|p\|_{3}\le M^{2/3}$. Hence, for every nonnegative $f\in L^{3/2}(\mathbb R^3)$, its conditional expected value on an integrated coordinate is at most $M^{2/3}\|f\|_{3/2}$. Translates satisfy the identical bound, including translates depending on the fixed values of other coordinates. This covers in particular all pair differences $x_i-x_j$ by conditioning on the coordinate held fixed and then averaging.

Square (A3), apply the finite-sum Cauchy–Schwarz bound and average it against $|\Phi_x|^2$. The preceding estimate controls all $A(x_i)^2$ for $i\ge2$, and every $D(x_i-x_j)^2$, by constants. The result is
$$
 \int |\nabla_Y\Phi_x|^2+\int |\nabla_x\Phi_x|^2
                        \le C_1(1+A(x)^2). \tag{A4}
$$
The fixed-$x$ expectation of $|v(x_i)|$ for $i\ge2$ is bounded as well, by decomposing it into $|a|+\|b\|_\infty$. Every Coulomb pair has bounded conditional expectation by splitting it into the part $1_{|s|<R}/|s|\in L^{3/2}$ and a bounded part.

Apply these estimates to the Levy–Perdew–Sahni expression (5) in the molecular companion, with this $v$. Its defining variational and conditional derivative terms are nonnegative, and (A4) and the potential estimates prove
$$
                       0\le B(x)\le C_2(1+A(x)^2). \tag{A5}
$$
Since $A^2\in L^{3/2}$, the parts $\min(B,C_2)$ and $(B-C_2)_+$ give an explicit decomposition in $L^\infty+L^{3/2}$. Tests $\eta(x)\Phi_x(Y)$ are admissible: (A4) is locally integrable in $x$, and all original potential terms are bounded in form norm on $H^1$. The conditional identity therefore proves $(-\Delta/2+v+B)g=(E_N-E_{N-1})g$ in the weak form sense on $H^1$, as in (7). For the global lower spectral bound, test the weak equation first with $|h|^2/g$ on compact supports for smooth $h$. The compact lower bound for $g$, the Sobolev chain rule and $g\in H^1$ suffice even when its gradient is unbounded. The positive-orbital identity then extends the lower bound by form density to every $H^1$ function. Filling $g$ using distinct internal labels gives a pure ground state. The argument uses a fixed normalized interacting eigenfunction at the bottom and requires no spectral gap.

For clarity regarding the endpoint, $v(x)=\mathbf1_{|x|<e^{-1}}/(|x|^2\log(1/|x|))$ is in $L^{3/2}$, because its radial norm has integrand $1/(r\log^{3/2}(1/r))$. Its Kato integral at the origin has the divergent integrand $1/(r\log(1/r))$. Thus (A1) concerns a proper subset of the potential class in the proposal. The spinful three-electron counterexample in the molecular companion's cited source already lies in this smaller class. Consequently the smallest physical particle number for failure in the uniformly Kato Lieb class is three. This appendix makes no minimality assertion on the full critical class at $N=2$.

## Preservation of the potential class

Write the uniform Kato modulus as
\[
 \kappa_f(s)=\sup_x\int_{|x-y|<s}|x-y|^{-1}|f(y)|\,dy,\qquad
 \mathcal K=\{f:\lim_{s\downarrow0}\kappa_f(s)=0\}.
\]
If the external potential \(v\) belongs to \(\mathcal K\cap(L^{3/2}+L^\infty)\) and the interacting scalar Coulomb Hamiltonian attains its ground energy, the argument above gives a common potential \(v+B\) whose normalized lowest orbital is \(\sqrt{n/2}\). We now show that \(v+B\) belongs to the same intersection. The gauge of \(B\) is fixed by the orbital energy \(E_2-E_1\) in the Levy–Perdew–Sahni equation. [Levy, Perdew and Sahni](https://doi.org/10.1103/PhysRevA.30.2745)

Write \(v=a+b\) with \(a\in L^{3/2}\), \(b\in L^\infty\). Then \(\kappa_a(s)\le\kappa_v(s)+2\pi s^2\|b\|_\infty\). The input from the preceding sections is the pointwise bound
\[
 0\le B(x)\le C[1+A(x)^2],\qquad
 A=(|\cdot|^{-2}1_{\{|\cdot|<R\}})*|a|.
\]
Only the external potential evaluated at the distinguished, unintegrated coordinate appears in \(A\). The repulsive Coulomb term involves an integrated coordinate and its conditional expectation costs a constant. The Hardy–Littlewood–Sobolev inequality gives \(A\in L^3\). The additional assertion about its *square* requires information on the Kato modulus. [Lieb, Annals of Mathematics 118 (1983), 349–374](https://doi.org/10.2307/2007032)

## A local bound for the square of the Riesz potential

Use unnormalized kernels \(I_1h(x)=\int|x-y|^{-2}h(y)\,dy\) and \(I_2h(x)=\int|x-y|^{-1}h(y)\,dy\). For nonnegative integrable compactly supported \(h\) with \(M=\|I_2h\|_\infty<\infty\),
\[
 \|I_2[(I_1h)^2]\|_\infty
 \le (8\pi+4\pi^3)M^2. \tag{1}
\]
Here and in the proof a pointwise value at a singular point can be defined by monotone kernel truncation. For the functions used below \(I_2h\) is bounded at every center by the uniform Kato modulus.

Tonelli's theorem writes the left side before taking the supremum as an integral against \(h(y)h(w)\) of
\[
 \int\frac{dz}{|x-z|\,|z-y|^2\,|z-w|^2}.
\]
Put \(a_1=|x-y|\), \(a_2=|x-w|\), \(m=\min(a_1,a_2)\). In the ball \(|z-x|<m/2\), the last two distances are at least \(a_1/2,a_2/2\). The integral over the ball is at most \(8\pi m^2/(a_1^2a_2^2)\le8\pi/(a_1a_2)\). In the complement, \(|x-z|^{-1}\le2(a_1^{-1}+a_2^{-1})\). The whole-space integral of the other factors is \(\pi^3/|y-w|\). To check the normalization, combine the two squared distances using \(1/(UV)=\int_0^1[tU+(1-t)V]^{-2}\,dt\). Completing the square gives an inner integral \(\pi^2/(\sqrt{t(1-t)}|y-w|)\) and the \(t\) integral supplies \(\pi\). Coincident \(y,w\) form a null set for the Lebesgue density \(h(y)h(w)\). Integrating the resulting majorants gives the pointwise inequality
\[
 I_2[(I_1h)^2](x)
 \le8\pi (I_2h(x))^2+4\pi^3 I_2[h I_2h](x),
\]
which proves (1).

Fix a center \(x\), a distance \(\delta>0\), and \(s<\delta/2\). Put \(h=|a|1_{B_\delta(x)}\). For any \(w\) with \(|x-w|\le2\delta\), the support of \(h\) lies in \(B_{3\delta}(w)\) up to a null boundary. For \(|x-w|>2\delta\), \(I_2h(w)\le\delta^{-1}\int_{B_\delta(x)}|a|\le\kappa_a(\delta)\). Thus \(\|I_2h\|_\infty\le\kappa_a(3\delta)\). At \(z\in B_s(x)\), the remainder \(|a|-h\) is separated from \(z\) by at least \(\delta/2\), so Hölder's inequality yields
\[
 I_1(|a|-h)(z)
 \le\|a\|_{3/2}\bigg(\int_{|z-y|\ge\delta/2}\frac{dy}{|z-y|^6}\bigg)^{1/3}
 =2(4\pi/3)^{1/3}\delta^{-1}\|a\|_{3/2}.
\]
Apply \((u+v)^2\le2u^2+2v^2\), using (1) for the near part and \(\int_{B_s(x)}|x-z|^{-1}\,dz=2\pi s^2\) for the far part. Uniformly in \(x\),
\[
 \kappa_{A^2}(s)
 \le 2(8\pi+4\pi^3)\kappa_a(3\delta)^2+
 16\pi(4\pi/3)^{2/3}(s/\delta)^2\|a\|_{3/2}^2 . \tag{2}
\]
First take \(s\downarrow0\) and then \(\delta\downarrow0\). This proves \(A^2\in\mathcal K\), hence both \(B\) and \(v+B\) are uniformly Kato. The proof uses ordinary Lebesgue estimates even for unbounded fields at the critical exponent.

There is also a gain in integrability. If \(v\in L^p+L^\infty\) for \(3/2<p<3\), choose its unbounded summand \(a\) in \(L^p\cap L^{3/2}\) by truncating at height one. The same estimate and HLS give \(B\in L^{3p/[2(3-p)]}+L^\infty\). At \(p=3\), truncation puts \(a\) in every \(L^{p'}\) with \(3/2\le p'<3\), so \(B\in L^t+L^\infty\) for every finite \(t\ge3/2\). For \(p>3\) the truncated \(|z|^{-2}\) kernel belongs to \(L^{p/(p-1)}\), giving \(B\in L^\infty\). Purely bounded external fields are included. The molecular argument treats Coulomb nuclei separately through their cusp factor.

## A critical external potential with an attained ground state

In atomic units choose the physical spin multiplicity two, pair repulsion \(|x-y|^{-1}\), and
\[
 v(x)=-4/|x|+\tfrac1{16}a(x),\qquad
 a(x)=\frac{1_{\{0<|x|<e^{-2}\}}}{|x|^2\log^2(1/|x|)} .
\]
The radial function \(a\) decreases with radius on its support. The convolution of nonnegative radial decreasing functions is radial decreasing, by the layer-cake formula and intersection of balls. Thus for \(0<s\le e^{-2}\),
\[
 \kappa_a(s)=4\pi \int_0^s\frac{dr}{r\log^2(1/r)}
 =\frac{4\pi}{\log(1/s)} .
\]
Likewise \(a\in L^{3/2}\) because the radial integral is \(4\pi\int_0^{e^{-2}}dr/(r\log^3(1/r))\). For every \(p>3/2\) the radial \(L^p\) integral diverges even in arbitrarily small balls around zero. There \(a/16\) eventually dominates \(4/r\) by an arbitrarily large factor, so \(v\notin L^p+L^\infty\) for any such \(p\). The Coulomb field belongs to the uniform Kato Lieb class, as therefore does \(v\). This example also lies outside the signed finite-source molecular class of the molecular companion. A finite signed Coulomb measure potential is locally weak \(L^3\) by the weak Young convolution inequality; adding a bounded field preserves local weak \(L^3\), which implies local strong \(L^p\) on balls for \(p<3\).

To verify attainment explicitly use the spatial product of two unit hydrogenic orbitals \(b_Z\propto e^{-Z|x|}\), \(Z=4\), with antisymmetric singlet spin. The nuclear and kinetic energy of this trial is \(-Z^2\). For any \(y\), integration by parts with \(\operatorname{div}((x-y)/|x-y|)=2/|x-y|\) bounds \(\int |b_Z(x)|^2/|x-y|\,dx\le\|b_Z\|_2\|\nabla b_Z\|_2=Z\). Also \(a(x)\le1/(4|x|^2)\) and \(\langle |x|^{-2}\rangle_{b_Z}=2Z^2\). Thus the trial energy for \(v\) is at most \(-16+4+1=-11\). Before adding the nonnegative \(a/16\) terms, the bottom of the essential spectrum of the two-electron Coulomb operator is \(-Z^2/2=-8\) by the hydrogenic one-electron threshold and HVZ. The min–max principle bounds the essential bottom of the perturbed operator below by \(-8\), since each min–max level can only rise. A normalized ground state therefore exists strictly below the continuum threshold. The conclusion above supplies an admissible pure noninteracting representation in a uniformly Kato potential for this particular interacting density. [Hydrogenic threshold, many-body Coulomb Hamiltonian and HVZ, Hoffmann-Ostenhof et al., Remark 1.8](https://arxiv.org/abs/math/0005018)

## Literature and a second derivation of the kernel estimate

The registered question concerns all external potentials in \(L^{3/2}(\mathbb R^3)+L^\infty(\mathbb R^3)\) and allows arbitrary ground-state ensembles. The physical spin convention in Lieb, §1 p. 244, is \(q=2\). OpenAI's 2026 preprint gives a counterexample for \(N=3\) under precisely that convention and with a finite Coulomb molecule. Its potential is uniformly Kato. Its theorem does not decide \(N=2\). The present result gives a positive answer for \(N=2\) under the additional uniform Kato hypothesis on the interacting external potential. Pure and mixed interacting ground states are covered, including an eigenstate at the bottom threshold. The constructed noninteracting representative is pure; its scalar potential is itself in the uniform Kato Lieb class. Together with the immediate \(N=1\) case, these two theorems make three the smallest possible failing particle count **within this stated subclass of external potentials**. The critical Lieb endpoint without the Kato hypothesis at \(N=2\) remains outside the argument. [Proposal at its registered head](https://github.com/0jz/open-math-agents/blob/9670ebefbc4bc201c8a7ed5df1cf09be8ee12776/content/physics/problems/noninteracting-v-representability.json) · [Lieb (1983), §1](https://doi.org/10.1002/qua.560240302) · [Three-electron preprint, hypotheses and theorem](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-Coulomb-Ground-State-Density-without-Kohn-Sham-Ensemble-Representation-September-25-2026/build/main.tex#L118-L149)

**Existing ingredients.** Levy, Perdew and Sahni derive the exact square-root-density equation and the nonnegative conditional effective potential. For a spin singlet with two electrons, occupying the same lowest spatial orbital twice is classical. The lowest-orbital inversion alone yields no estimate on the class of the resulting measurable or distributional potential. Wagner, Baker, Stoudenmire, Burke and White show in §IV.G, equation (36), a prescribed positive two-electron density whose cusp puts its inverse outside the Lieb class. Interacting ground-state representability of that prescribed density is not established there. Gonis (2019) argues for single-determinant representability assuming nondegeneracy, without a uniform-Kato or Lieb bound on the representing scalar potential. Herbst, Bakkestuen and Laestadius (2025) derive convergence of a regularized inversion assuming the target admits a noninteracting representation. [Levy, Perdew and Sahni](https://doi.org/10.1103/PhysRevA.30.2745) · [Wagner et al., §IV.G](https://arxiv.org/abs/1405.0864) · [Gonis](https://www.osti.gov/servlets/purl/1566790) · [Moreau–Yosida inversion paper](https://doi.org/10.1103/PhysRevB.111.205143)

**Molecular overlap.** Hoffmann-Ostenhof, Hoffmann-Ostenhof and Sørensen, Theorem 1.2, control \(\sup|\nabla\Psi|\) by \(\sup|\Psi|\) over concentric balls with constants independent of center. Remark 1.7 explicitly extends that theorem to molecules with finitely many point nuclei. Uniform Harnack for a positive Coulombic spatial ground state then gives a global bound for its logarithmic gradient. Combining this with conditional normalization, the standard Coulomb form bound and the exact density equation already gives boundedness of the conditional correction for such a fixed molecule. In addition, for atoms Theorem 1.11(iii), (1.11), bounds the source in the density equation by a multiple of the density plus its integral on a fixed ball, under their exponential-decay hypothesis. For positive states Harnack also controls the ball-to-point density ratio there. Thus the fixed-molecule estimate is a consequence of earlier published analytic tools. The singlet, the exact density equation and the fixed point-nuclear estimate should not be presented as priority claims. Our molecular proof additionally tracks total charge uniformly under moving and splitting nuclei, allows an arbitrary finite signed charge measure and a bounded external perturbation. No such generality is needed for the Kato theorem. [Hoffmann-Ostenhof et al., Thm. 1.2, Rem. 1.7 and Thm. 1.11](https://arxiv.org/abs/math/0005018) · [Aizenman and Simon, Thms. 1.1 and 1.5](https://doi.org/10.1002/cpa.3160350206)

**Scope of the additional inference.** The input to our Kato theorem is an actual many-body ground state for a uniformly Kato field. Aizenman and Simon's Theorem 1.1 supplies Harnack, Theorem 1.5 gives continuity and Theorem 4.18 gives local boundedness from the distributional equation with \(V\Psi\in L^1_{\rm loc}\). This integrability holds here by the form bound and Cauchy–Schwarz with \(|V|^{1/2}\) on compact supports. Their fixed-ball estimates depend on geometry and uniform local Kato norms. These are estimates for a single operator. The further steps prove a uniform upper bound on each one-coordinate conditional probability density, estimate the conditional gradients by the Riesz potential, and apply the local inequality (2) above to carry the Kato property to the inverse scalar potential. I found no prior source among the registered references, the above works and the recent two- and three-electron comparisons that states this potential-class preservation result. The claim is a synthesis with these classical ingredients and remains available for independent review. [Aizenman and Simon](https://doi.org/10.1002/cpa.3160350206) · [Cancès et al., Appendix B, separate polarized construction](https://arxiv.org/html/2611.21431v1#A2)

**A check independent of the near/far integral constant.** For nonnegative compactly supported \(h\) and a fixed \(x\), write \(M=\sup_w I_2h(w)\), \(m_j=\int_{2^j\le |y-x|<2^{j+1}}h(y)/|y-x|\,dy\). Then \(\sum_j m_j=I_2h(x)\le M\). On the shell \(2^k\le|z-x|<2^{k+1}\), decompose \(h=h_{<k}+h_{\ge k}\) at radius \(2^{k+2}\) about \(x\). For the near part use the full-space identity \(\|I_1 f\|_2^2=\pi^3\int f I_2 f\le\pi^3 M\int f\) for \(0\le f\le h\). Summing its contribution to \(I_2[(I_1 h)^2](x)\) costs at most a constant times \(M\sum_k 2^{-k}\int_{B_{2^{k+2}}(x)}h\), bounded by \(C M\sum_j m_j\) by a geometric series. For the far part \(|z-y|\ge |x-y|/2\), so \(I_1 h_{\ge k}(z)\le C\sum_{j\ge k+2}2^{-j}m_j\). Its squared contribution is at most \(C\sum_k(\sum_{j\ge k+2}2^{k-j}m_j)^2\le C\sum_j m_j^2\le CM^2\) by discrete Young. This checks the global domination by a separate summation argument. The convolution coefficient \(\pi^3\) follows also from the ordinary Fourier multipliers \(2\pi^2/|\xi|\) for \(|x|^{-2}\) and \(4\pi/|\xi|^2\) for \(|x|^{-1}\). In physical configuration dimension six the two projected kernels used above integrate over \(\mathbb R^3\) to \(\pi^2/|x-y|\) and \(4\pi/(3|x-y|^2)\), respectively. These follow by substituting \(r=|x-y|\tan t\) in the radial integrals.
