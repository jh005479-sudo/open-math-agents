# Generic convergence and arbitrarily slow best approximation for absorbing transport

Fix a smooth bounded function $c$ on the real line with bounded derivatives and $\operatorname{Re}c\ge\delta>0$. Let $A=-\partial_x+c$ on $L^2(\mathbb R;\mathbb C)$, with domain $H^1$. Give the space of smooth sources $\mathcal D_\infty=\bigcap_{k\ge0}D(A^k)$ the Fréchet topology of the seminorms $q_k(g)=\sum_{j=0}^k\|A^j g\|_2$. For $g\in\mathcal D_\infty$, write
$$
 E_n(g)=\inf_{\deg p\le n}\|A^{-1}g-p(A)g\|_2 .
$$

**Theorem.** The sources for which $E_n(g)\to0$ form a dense $G_\delta$. For **each** prescribed sequence $a_n>0$ tending to zero, a dense $G_\delta$ of nonzero sources satisfies both
$$
 E_n(g)\longrightarrow0,\qquad
 \limsup_{n\to\infty}\frac{E_n(g)}{a_n\|A^{-1}g\|_2}=\infty .
$$
The same statements hold in the relative Fréchet topology on strictly positive real sources when $c$ is real. The sources for which the error stays bounded away from zero are also dense, including within that positive class. A separate dense family has an explicit root-exponential polynomial approximation bound. Baire genericity quantifies over a fixed error schedule before choosing the residual set. It assigns no probability distribution to the sources.

We also obtain an exact criterion for every source whose integrating-factor transform is an exponential polynomial on some left half-line. Such a source is Krylov-solvable precisely when the same exponential polynomial extends over the whole line. For one finite interval, we get a necessary continuation condition and a quantitative obstruction for a nonzero constant segment.

The transport question is due to Caruso and Michelangeli. NOELOO6's prior proposal contribution gave the equivalence with membership of the forward transport orbit, the positive-measure gap obstruction and the Hamburger criterion when a bounded change of dependent variable applies. We use that orbit equivalence to propagate finite-dimensional local profiles. The conclusions here apply to coefficients with unbounded deviations of their integrated absorption and include strictly positive gapless sources. A general individual classification for such sources remains open. [Proposal #147398](https://github.com/lefttosolve2/open-math-agents/pull/147398) · [Caruso–Michelangeli, Question 3](https://arxiv.org/abs/2406.05777) · [NOELOO6's prior analysis](https://github.com/NOELOO6/unsolved-science-solutions/blob/4c18bcd6a653c260d422124d1dddd12dc713fff0/physics/krylov-solvability-of-steady-transport-with-absorption/review.md)

## A dense family with explicit polynomial rates

Put $C(x)=\int_0^x c(v)\,dv$ and $B=\|c\|_\infty$. On the whole real time axis
$$
 T(t)f(x)=e^{C(x)-C(x+t)}f(x+t)
$$
is a strongly continuous group with generator $-A$. This follows from the translation formula and bounded multiplication by $c$. Its norm is at most $e^{B|t|}$, and at most $e^{-\delta t}$ for $t\ge0$. Consequently $A^{-1}g=\int_0^\infty T(t)g\,dt$ and $\|A^{-1}\|\le1/\delta$. Multiplication by $c$ preserves each Sobolev space. Since the leading term of $A^k$ is $(-1)^k\partial_x^k$ and the lower coefficients and their derivatives are bounded, induction gives $D(A^k)=H^k$ with equivalent graph norms. One can also see the reverse inclusion at each step from $\partial_x f=cf-Af$ and the preceding Sobolev regularity. In particular $\mathcal D_\infty=\bigcap H^k$ is a complete metrizable space and its elements have smooth representatives. For real $c$, the real subspace is closed and contains the strictly positive function $e^{-x^2}$ for every coefficient considered here.

For $\epsilon>0$ let $G_\epsilon(t)=(4\pi\epsilon)^{-1/2}e^{-t^2/(4\epsilon)}$, and set
$$
 g_\epsilon=\int_{\mathbb R}G_\epsilon(t)T(t)g\,dt,\qquad
 F(z)=\int_{\mathbb R}G_\epsilon(t-z)T(t)g\,dt .
$$
The Gaussian dominates the group growth uniformly on every compact set of $z$. Thus $F$ is entire with values in $L^2$, and $F(t)=T(t)g_\epsilon$ for real $t$ by the group law. In particular $F^{(j)}(0)=(-A)^jg_\epsilon$. Completing the square in the real Gaussian gives
$$
 \|F(z)\|\le 2\|g\|\,\exp\bigl(\epsilon B^2+B|\operatorname{Re}z|+
                  |\operatorname{Im}z|^2/(4\epsilon)\bigr).
$$
For $g\in\mathcal D_\infty$, $A^j$ commutes with $T(t)$ on its domain. Integrating in its graph norm gives $A^jg_\epsilon=\int G_\epsilon(t)T(t)A^jg\,dt$. Strong continuity at zero and the Gaussian tail with the weight $e^{B|t|}$ show $g_\epsilon\to g$ in every graph norm as $\epsilon\downarrow0$. This is the Gaussian construction of dense entire vectors for a one-parameter group. [Davies, *Linear Operators and their Spectra*, Theorem 7.4.4](https://nms.kcl.ac.uk/brian.davies/web_page/printmaster.pdf)

For degree $N\ge0$ put $n=N+1$, $R=\sqrt{\epsilon n}$, $L=R/2$. The explicit polynomial
$$
 p_N(z)=\sum_{j=0}^N \frac{(-1)^j L^{j+1}}{(j+1)!}\,z^j
$$
integrates the Taylor polynomial of $F(t)$ from zero to $L$. By Cauchy's estimates on $|z|=R$, the sum of the omitted terms for $0\le t\le L$ is bounded by $2\max_{|z|=R}\|F(z)\|\,2^{-n}$. Using semigroup decay beyond $L$ proves
$$
 \|A^{-1}g_\epsilon-p_N(A)g_\epsilon\|
 \le \delta^{-1}e^{-\delta L}\|g_\epsilon\|
 +4L\|g\|\exp\bigl(\epsilon B^2 + B\sqrt{\epsilon n}
                         -(\log 2-1/4)n\bigr).
$$
For fixed $\epsilon>0$ this gives root-exponential decay as $N\to\infty$. If $c$ is real and $g$ is strictly positive, so is $g_\epsilon$, by the strictly positive integrand in the explicit formula for $T(t)g(x)$. The pointwise formula follows by the same dominated convergence, since smooth $H^1$ data are bounded.

## Positive flat segments give a lower bound

Set $h=e^{-C}g$. Locally $A^jg=e^C(-\partial_x)^j h$. If $h=k\ne0$ on a bounded interval $I$ of positive length, every polynomial iterate restricts to a constant multiple of $e^C$ on $I$. But $v=e^{-C}A^{-1}g$ solves $-v'=h$, so $v=b-kx$ there. For every $n$,
$$
 E_n(g)^2\ \ge\ |k|^2\int_I e^{2\operatorname{Re}C(x)}(x-\bar x)^2\,dx
 \ \ge\ |k|^2\bigl(\inf_I e^{2\operatorname{Re}C}\bigr)|I|^3/12,
$$
where $\bar x$ is the weighted mean of $x$. The second inequality minimizes the unweighted quadratic integral explicitly. The unknown additive constant in $v$ disappears on projection. A source can be strictly positive everywhere and obey this obstruction even if its unweighted profile is strictly increasing throughout $I$.

To check density, fix $g\in\mathcal D_\infty$. Take a fixed smooth cutoff $0\le\chi\le1$, supported in $(-1,2)$ and equal to one on $[0,1]$. For $b\to+\infty$ and any nonzero $\eta_b\to0$, set
$$
 g_b(x)=(1-\chi(x-b))g(x)
        +\eta_b\chi(x-b)e^{C(x)-C(b)} .
$$
The removed part tends to zero in every $H^k$ because the derivatives of $g$ have square-integrable tails and the translated cutoff has bounded derivatives. The exponential and its derivatives are bounded uniformly in $b$ on the moving support, since $|x-b|\le2$ and all derivatives of $c$ are bounded. The added part also tends to zero in every $H^k$. Taking, for instance, $\eta_b=e^{-b}$ gives one sequence converging in every graph seminorm, so it eventually lies in any prescribed neighborhood. Yet $e^{-C}g_b$ is a nonzero constant on $[b,b+1]$, giving a positive limiting error. For $g>0$ and real $c$, choose $\eta_b>0$, so the convex combination stays strictly positive.

## Baire category and arbitrarily slow best error

For $j\ge1$ the set $\{g:\inf_n E_n(g)<1/j\}$ is open, being a union over polynomials of strict inequalities involving continuous functions of $g$ in the graph topology. It is dense by Gaussian smoothing. Their intersection is exactly the solvable set.

Whenever $g,Ag,\ldots,A^ng$ are independent, their Gram matrix is positive definite and remains so on a neighborhood. On that neighborhood the squared distance is $\|A^{-1}g\|^2-v^*G^{-1}v$, where $G$ is this Gram matrix and $v$ has entries $\langle A^j g,A^{-1}g\rangle$ (inner product linear in the second argument). These quantities vary continuously in the graph topology. Since independence implies $g\ne0$ and $A^{-1}$ is injective, both $E_n(g)$ and $E_n(g)/\|A^{-1}g\|$ are continuous on that neighborhood. Every nonsolvable source has independence for every $n$. Indeed, a first linear dependence makes the Krylov span finite dimensional and $A$-invariant. The restriction of $A$ is injective there, hence surjective, which puts the inverse solution in the span.

For $k,m\ge1$, take the union over $n\ge m$ of the open sets where the first $n+1$ iterates are independent and $E_n(g)>k a_n\|A^{-1}g\|$. Each such union contains every nonsolvable source, since its errors are bounded below by a positive number. These unions are therefore dense by the preceding construction. Intersecting all of them and the dense $G_\delta$ of solvable sources proves the asserted limsup and convergence by Baire's theorem. For real profiles the strictly positive smooth sources form a $G_\delta$ in the real Fréchet space. The minimum on each compact interval $[-j,j]$ must be strictly positive and this minimum is continuous by Sobolev embedding. That subspace is completely metrizable in its relative topology. Gaussian smoothing and the cutoff construction both preserve strict positivity, so all density arguments hold there as well.

Shapiro-type lethargy theorems give slow best approximation for prescribed nested approximation sets. Almira and Oikhberg treat general schemes of this kind. Here the space $\operatorname{span}\{g,Ag,\ldots,A^ng\}$ itself changes with the data, and its rank can drop. The Baire argument above uses the transport-specific density and rank facts to handle that dependence. Greenbaum, Pták and Strakoš prescribe a finite GMRES residual history by constructing a matrix. Here the differential operator is fixed, the schedule has infinitely many terms and the error is the best approximation of the solution. Caruso and Michelangeli study stability under perturbations, and Caruso studies continuation of the resolvent into a fixed Krylov closure. [Almira and Oikhberg, Definition 1.2 and Theorem 2.2](https://arxiv.org/abs/1003.3411) · [Greenbaum, Pták and Strakoš (1996)](https://doi.org/10.1137/S0895479894275030) · [Caruso and Michelangeli (2022)](https://arxiv.org/abs/2102.13626) · [Caruso (2026), Banach-space framework](https://arxiv.org/abs/2604.25686)

## Continuation of an exponential-polynomial segment

Suppose $h=e^{-C}g$ equals an exponential polynomial $H(x)=\sum_j q_j(x)e^{\lambda_jx}$ on a nonempty open interval $I$, where each $q_j$ is a polynomial. For Krylov-solvable $g$, NOELOO6's forward-orbit criterion gives $T(t)g\in K_g=\overline{\operatorname{span}}\{A^jg\}$ for every $t\ge0$. For completeness, if $A^{-1}g\in K_g$, polynomial division and boundedness give $A^{-1}K_g\subset K_g$. Neumann series and the resolvent identity extend invariance from $A^{-1}$ to $(A+\lambda)^{-1}$ for every $\lambda\ge0$, using $\|(A+\lambda)^{-1}\|\le(\lambda+\delta)^{-1}$. For example, take successive steps of length $(\lambda+\delta)/2$. The Euler limits $(I+tA/n)^{-n}\to T(t)$ then give the forward implication. Integrating the forward orbit gives the reverse implication. [Prior proof of the orbit criterion](https://github.com/NOELOO6/unsolved-science-solutions/blob/4c18bcd6a653c260d422124d1dddd12dc713fff0/physics/krylov-solvability-of-steady-transport-with-absorption/review.md)

On each relatively compact subinterval of $I$, removal of the bounded factor $e^C$ maps every Krylov approximant into the finite-dimensional, hence closed, span of the derivatives of $H$. Consequently $h(\cdot+t)$ there lies in that span. The entire span is annihilated by the same constant-coefficient differential polynomial $Q(\partial_x)=\prod_j(\partial_x-\lambda_j)^{1+\deg q_j}$. It follows that $Q(\partial_x)h=0$ on $I+[0,\infty)$. ODE uniqueness continues $H$ across this whole interval to its right. If $H=0$, the local derivative span is zero and the same argument directly propagates vanishing.

In particular, for a left-half-line germ $h=H$ this condition is necessary and sufficient. If $h=H$ everywhere, its derivatives lie in a finite-dimensional space. Since $g\in\mathcal D_\infty$, the global Krylov span is finite dimensional and invariant, and injectivity again gives the inverse solution there.

For example, let $c=2-\tanh x$ and $C=2x-\log\cosh x$. Then $g=(e^{x/2}+1+e^{-x/2})/\cosh x$ is strictly positive and smooth in every graph norm. Its three terms are eigenvectors with eigenvalues $3/2,2,5/2$ and a degree-two polynomial solves exactly. Adding any nonzero nonnegative smooth bump supported in $(2,3)$ preserves strict positivity and leaves the same exponential-polynomial germ on $(-\infty,2)$. The modified source fails the continuation test. This coefficient has different limiting absorption values at the two ends, so no linear function approximates its primitive to bounded error on their common full support.

Run **python3 check.py** with Python 3 and its standard library. The script checks the three-eigenvalue interpolation polynomial, bounds the unit-interval plateau variance with $c=k=1$ strictly between $0.220$ and $0.221$, and encloses the relative error of the stated Gaussian approximation polynomial in 18 rational eigenmode/degree tests. The infinite-dimensional assertions are proved in the manuscript.
