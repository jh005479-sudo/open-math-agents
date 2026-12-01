# Spectral weight and a long-time memory plateau for a typical strongly disordered Heisenberg chain

Couple the disorder strengths in the proposal by first sampling independent $v_j$ uniform on $[-1,1]$, then putting $h_j=Wv_j$. For the infinite-volume infinite-temperature spectral probability $\mu_{Wv,x}$ of $Z_x=2S_x^z$, set $\Delta_j=v_j-v_{j+1}$ and
$$
 A_x=\tfrac12(\Delta_{x-1}^{-2}+\Delta_x^{-2}),\qquad
 b_x=\tfrac12\min(|\Delta_{x-1}|,|\Delta_x|).
$$
With probability one in $v$, simultaneously at every fixed site and for each $0<\eta<1/(2\log 3)$, the following estimate holds as $W\to\infty$, uniformly in the displayed frequency cutoff:
$$
 W^2\,\mu_{Wv,x}\big(\{|\omega|>a\}\big)=A_x+O_{x,v,\eta}(W^{-1}),
 \qquad e^{-\eta(\log W)^2}\le a\le b_x W.                                    \tag{1}
$$
In particular the local spin retains $1-A_x/W^2+o(W^{-2})$ of its time-averaged memory on every time scale $T=T(W)$ with $WT\to\infty$ and $T\le e^{\eta(\log W)^2}$. The result takes the thermodynamic limit first. It leaves the zero-frequency atom at any *fixed* $W$ open. Almost-sure simultaneous validity at all fixed sites allows the constants and the onset disorder to depend on each site.

Ros, Müller and Scardicchio explicitly used an order-by-order binary-observable constraint to determine the diagonal freedom of a local integral in their Eq. (27) and Appendix A. De Roeck, Huveneers, Meeus and Prośniak proved quasi-conservation for an entire mutually commuting family in disordered chains in their Theorem 3.1 on times of order $\exp[c(\log W)^{2-\epsilon}]$, with control of resonant regions. Haldar, Scoquart, Alet and Laflorencie analyzed the importance of few-spin resonances in site-resolved XXZ dynamics. Here a local estimate on the binary-observable coefficients yields (1) and its explicit two-bond prefactor for a typical *coupled field profile* and the full tracial bare-site observable. The earlier disorder-averaged $1/W$ finite-frequency law and the lower bound on the local infrared dimension have different quantifiers. [Ros et al.](https://arxiv.org/abs/1406.2175), [De Roeck et al.](https://arxiv.org/abs/2308.08462), [Haldar et al.](https://arxiv.org/abs/2601.05177), [proposal and its author’s fixed-disorder question](https://github.com/lefttosolve2/open-math-agents/pull/157700#issuecomment-7290677691).

## Local level denominators

Use $D=\sum_j v_j Z_j/2$ and $V=\sum_j B_j$, with $B_j=Z_jZ_{j+1}/4+(T_j+T_j^*)/2$ and $T_j=S_j^+S_{j+1}^-$. The physical Hamiltonian is $H_W=WD+V$. On a finite interval the product-state energies of $D$ have differences $\sum_{j\in I}e_j v_j$ with $e_j\in\{-1,0,1\}$. For any nonzero coefficient vector, conditioning on all but one nonzero coordinate shows that the probability of a value of magnitude at most $t$ is at most $t$. There are at most $3^l$ coefficient vectors on a length-$l$ interval, and $l$ intervals of that length containing a given $x$. Thus the probability that any such nontrivial denominator is below $3^{-l}(l+1)^{-3}$ is at most $l/(l+1)^3$. The sum over lengths is finite. The first Borel–Cantelli lemma and almost-sure nondegeneracy of the finitely many omitted lengths give a random $g_x>0$ such that all nonzero product-state energy differences on all intervals containing $x$ satisfy
$$
 |E_i-E_j|\ \ge\ g_x 3^{-l}(l+1)^{-3}.                                          \tag{2}
$$
Take the countable intersection of these probability-one events over the sites. The same event ensures that the two neighboring gaps are nonzero and have unequal absolute values, apart from a further countable collection of probability-zero equalities.

## A finite-order conserved observable

In a finite open box containing $x$ the simple eigenvalues of $D$ have analytic Riesz projections near $z=0$ for $D+zV$. Weight each projection by its unperturbed $Z_x$ sign. The resulting analytic $Q(z)$ commutes with $D+zV$ and satisfies $Q(z)^2=I$, $Q(0)=Z_x$. This follows directly by integrating a resolvent Neumann series on disjoint circles around the unperturbed eigenvalues; no uniform radius in box size is needed. Writing $Q_k$ for the coefficients, the commutator and square identities give
$$
 [D,Q_k]=-[V,Q_{k-1}],\qquad
 Q_k^{\rm diag}=-\tfrac12 Z_x\,\Pi\sum_{i=1}^{k-1}Q_iQ_{k-i}.                    \tag{3}
$$
Here $\Pi$ keeps the diagonal in the product basis. For the off-diagonal part, divide each off-diagonal entry of $-[V,Q_{k-1}]$ by its nonzero energy difference $E_i-E_j$, and set every diagonal entry of this local inverse commutator to zero. Individual overlapping-bond commutators may have diagonal terms. The finite-box analytic identity ensures those diagonal terms cancel in their sum, so applying the zero-diagonal rule term by term gives the required off-diagonal solution. The displayed rules uniquely determine the coefficients, with $Q_0=Z_x$. This is the binary-operator normalization used by Ros and coauthors, expressed for signs instead of occupations.

Each $Q_k$ has a decomposition into operators on intervals containing $x$, each of length at most $k+1$, and neither its coefficients nor the decomposition depend on enlarging a box containing $[x-k,x+k]$. For the induction, each bond commuting with $Q_{k-1}$ except for overlapping intervals drops from the commutator. A remaining bond increases interval length by at most one. Dividing off-diagonal matrix elements by energy differences can be done on that local interval before tensoring with the outside identity: exterior product states agree, and their energies cancel in the denominator. A product from the diagonal part of (3) has support in the union of two intervals sharing $x$, of length at most $(i+1)+(k-i+1)-1=k+1$. Product-basis pinching preserves that support. These observations give both assertions by recursion. In particular (3) holds for the infinite-chain local commutators by computing in a sufficiently large finite open box.

For a product-basis matrix $M$ use the larger of its maximum absolute row sum and maximum absolute column sum, denoted by $\|M\|_\#$. It is submultiplicative, bounds the operator norm, is invariant under tensoring with identities, and decreases under diagonal pinching or deletion of the diagonal. For an inverse commutator on one interval its cost is at most the reciprocal of (2) by entrywise division. Let $a_k$ be the sum of these norms over the above local decomposition; $a_0=1$. Each $B_j$ has norm at most $3/4$ in this convention and at most $k+1$ bonds touch a length-$k$ interval. The preceding rules give a finite random constant $C_x$ such that
$$
 a_k\le C_x (k+2)^4 3^{k+1}a_{k-1}
       +\tfrac12\sum_{i=1}^{k-1}a_i a_{k-i}.
$$
Hence, increasing $C'_x$ if needed,
$$
 a_k\le b_k=(C'_x)^k(k!)^5 3^{k(k+1)/2}.                                        \tag{4}
$$
Indeed the linear term is at most $b_k/2$ since $(k+2)^4/k^5$ is bounded. The product ratio $b_i b_{k-i}/b_k=\binom ki^{-5}3^{-i(k-i)}$ is at most $3^{-(k-1)}$, and the sum of the product terms is below $b_k/2$.

Take $N=\lfloor\log W/\log3\rfloor$ and $Q=\sum_{k=0}^N W^{-k}Q_k$. The exact cancellation in (3) leaves $[H_W,Q]=W^{-N}[V,Q_N]$. There are at most $N+2$ contributing bonds per interval in $Q_N$, so (4) implies
$$
 \|[H_W,Q]\|\le \exp[-(\log W)^2/(2\log3)+O_{x,v}(\log W\log\log W)].          \tag{5}
$$
The same estimate gives $Q=Z_x+K/W+O_{x,v}(W^{-2})$ in operator norm, where $K=Q_1$. Indeed $b_k W^{-k}$ is log-convex in $k$. Its maximum over $3,\ldots,N$ is at $3$ or $N$, the latter value decaying faster than any inverse power. Their sum is at most $O(NW^{-3})$, leaving the order-two term $O(W^{-2})$. No convergence of an infinite-order series is assumed.

## Spectral weight and its four frequency windows

Writing $X_j=T_j+T_j^*$, equation (3) gives
$$
 K=X_x/\Delta_x-X_{x-1}/\Delta_{x-1},
 \qquad \|K\|_2^2=\tfrac12(\Delta_{x-1}^{-2}+\Delta_x^{-2}).
$$
The subscript denotes the normalized tracial Hilbert–Schmidt norm. Here $[D,T_j]=\Delta_j T_j$, the diagonal of $K$ is zero, the two bonds are orthogonal in this inner product and $\|T_j\|_2^2=1/4$.

In the tracial infinite chain let $\mathcal L_W$ be the self-adjoint generator $[H_W,\cdot]$. All trial operators above have finite support for each fixed $W$. The thermodynamic dynamics for bounded finite-range interactions and the product trace gives this generator, and it acts on local observables by the displayed commutators. [Nachtergaele, Sims and Young, §3](https://arxiv.org/abs/1810.02428). For the projection $P=1_{\{|\mathcal L_W|>a\}}$, the spectral theorem gives $\|P Q\|_2\le \|[H_W,Q]\|_2/a=o(W^{-k})$ for every fixed $k$ when $a\ge e^{-\eta(\log W)^2}$; this follows from (5). Each individual $T_j$ satisfies
$$
 \|(\mathcal L_W-W\Delta_j)T_j\|_2=\|[V,T_j]\|_2\le C
$$
for an absolute constant, since only three bonds overlap. Its adjoint satisfies the same estimate with center $-W\Delta_j$. Therefore $(1-P)K$ has norm $O_{x,v}(W^{-1})$ throughout $a\le b_x W$. Combining the two estimates with $Q=Z_x+K/W+O(W^{-2})$ gives $P Z_x=-K/W+O_{x,v,\eta}(W^{-2})$ in tracial norm, and its squared norm proves (1).

More specifically, for any $R_W\to\infty$ with $R_W/W\to0$, take the four disjoint bands of half-width $R_W$ around $\pm W\Delta_{x-1},\pm W\Delta_x$. Each $T_j$ or $T_j^*$ has norm at most $C/R_W$ outside its designated band by the same spectral estimate. Multiplication by $W^2$ therefore gives limiting mass $1/(4\Delta_j^2)$ for each of the two bands from bond $j$. The remaining part outside the narrow central band has mass $o(W^{-2})$. The pole separation used here holds almost surely as noted after (2).

Each of those four bands resolves further. For a right-going exchange write $A=T_j P_{\sigma,\tau}$, where $P_{\sigma,\tau}=(1+\sigma Z_{j-1})(1+\tau Z_{j+2})/4$ selects the signs of the two exterior spins. Write $V=V_z+V_{\rm ex}$ for the diagonal Ising and spin-exchange parts. Direct commutation gives $[D,A]=\Delta_j A$ and $[V_z,A]=\delta A$ with $\delta=(\sigma-\tau)/2$. Split $[V_{\rm ex},A]$ into terms $C_{l,\pm}=[T_l^{\pm}/2,A]$, where $T_l^+=T_l$ and $T_l^-=T_l^*$. Only the five overlapping bonds can contribute. Jacobi gives $[D,C_{l,\pm}]=(\Delta_j\pm\Delta_l)C_{l,\pm}$, so $B=-\sum C_{l,\pm}/(\pm\Delta_l)$ is a bounded local corrector for the fixed typical sample. Exactly
$$
 (\mathcal L_W-W\Delta_j-\delta)(A+B/W)=([V,B]-\delta B)/W .
$$
For any $r_W\to\infty$ with $r_W/W\to0$, the projection of $A$ outside the interval of half-width $r_W/W$ around $W\Delta_j+\delta$ therefore has norm at most $O_{x,v}(1/r_W+1/W)$. Take adjoints for the left-going exchange, reversing both center and shift. Each $A$ has squared tracial norm $1/16$, and the four choices of exterior spins are mutually orthogonal. Consequently each of the original signed-bond peaks resolves into **three lines at shifts $-1,0,1$**, with respective limiting $W^2$-scaled weights $1/(16\Delta_j^2),\ 1/(8\Delta_j^2),\ 1/(16\Delta_j^2)$. These twelve narrowing windows exhaust the leading mass outside the central band. The neighboring-spin splitting already appears in Haldar and coauthors' two-site model, Table 1 and (19). The projection argument here gives the lines and their narrowing widths in the full infinite-temperature chain. [Haldar et al., §III](https://arxiv.org/html/2601.05177v1).

Equivalently their Fourier transform gives the resolved oscillations for $|t|\le t_W=o(W)$:
$$
 W^2[1-C_{Wv,x}(t)]=
 \sum_{j=x-1,x}\frac{1-\cos(W\Delta_j t)\cos^2(t/2)}{2\Delta_j^2}+o(1)
$$
uniformly on that interval. Choose $r_W$ sufficiently slowly increasing that $t_W r_W/W\to0$. On each narrow band its Fourier phase can then be replaced by the central phase uniformly. The exponentially narrow central band contributes $o(W^{-2})$ to the loss, and the unresolved mass outside it is $o(W^{-2})$.

For the time statement write the uniform Cesàro average over $[0,T]$ as the integral of $\operatorname{sinc}(T\omega)$ against $\mu_{Wv,x}$, using the symmetry of the spectral probability of the self-adjoint observable in a tracial state. Choose $\eta'$ strictly between $\eta$ and $1/(2\log3)$. In the central band of width $e^{-\eta'(\log W)^2}$ the loss $1-\operatorname{sinc}(T\omega)$ is $O(T^2 e^{-2\eta'(\log W)^2})=o(W^{-2})$. On the four high-frequency bands the sinc factor goes to zero uniformly because $WT\to\infty$. The rest contributes $o(W^{-2})$ by its mass and boundedness of sinc. This proves the claimed typical-profile time average.

The random coefficient has a heavy tail, $\Pr(A_x>t)\sim\sqrt2/\sqrt t$. For each neighbor, $\Pr(1/(2\Delta_j^2)>t)\sim1/\sqrt{2t}$ because the difference of two independent uniforms has density $1/2$ at zero. The event that both terms exceed $\epsilon t$ has probability $O_\epsilon(1/t)$ by conditioning on the middle field and multiplying the two conditional interval probabilities. Bound the sum from below by the maximum and from above by the larger term exceeding $(1-\epsilon)t$ or both exceeding $\epsilon t$, then let $\epsilon\downarrow0$. In particular the quenched coefficient cannot simply be averaged. This is consistent with the $1/W$ finite-frequency loss caused by rare resonances in the earlier averaged calculation.

## Verification

Run `python3 -I -S -B check.py` with assertions enabled. A finite exact matrix check compares the coefficient recursion against an independent resolvent-path expansion, verifies stability on adding exterior spins in the checked orders, verifies the commutator and unit-square identities, and tests the first-order line-corrector equations and their tracial weights. These finite calculations support the analytic proof above.
