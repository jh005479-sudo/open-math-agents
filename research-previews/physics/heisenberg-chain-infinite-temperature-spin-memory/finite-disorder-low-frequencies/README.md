# Low-frequency spin weight at every finite disorder

Consider the infinite-temperature random-field Heisenberg chain from proposal #157700, with $S_j^a=\sigma_j^a/2$, exchange $J=1$, and independent fields uniform on $[-W,W]$. Put $Z_j=\sigma_j^z$. Let $\mu_W$ be the disorder-averaged infinite-volume tracial spectral probability measure of $Z_0$, and $C_W(t)=\int\cos(t\omega)\,d\mu_W(\omega)$ its spin autocorrelation. For every fixed finite $W\ge0$, define
$$
R_W=1+\frac{4W^2}{3}(1-1/\sqrt3).
$$
Then
$$
\boxed{\displaystyle
\liminf_{\varepsilon\downarrow0}
\frac{\mu_W([-\varepsilon,\varepsilon])}{\varepsilon}
\ \ge\ \frac{2\sqrt{2R_W}}{3\pi},\qquad
\liminf_{\gamma\downarrow0}
\int_0^\infty e^{-\gamma t}C_W(t)\,dt
\ \ge\ \frac{\sqrt{2R_W}}2.}                                             \tag{1}
$$
The bounds apply at arbitrarily low frequencies after the thermodynamic limit, while the disorder strength is held fixed. The lower coefficients grow linearly with $W$ at strong disorder. If $\mu_W$ has a continuous density near zero and no atom there, the Abel estimate implies $\rho_W(0)\ge\sqrt{2R_W}/(2\pi)$. An atom at zero also satisfies (1). Strict positivity of that atom at all sufficiently large finite disorder, the original question, remains open. [Proposal](https://github.com/lefttosolve2/open-math-agents/pull/157700) · [Alireza Karimi’s scope clarification](https://github.com/lefttosolve2/open-math-agents/pull/157700#issuecomment-7290677691)

The earlier contribution derived an asymptotic law for the off-zero spin spectrum by sending $W$ to infinity at fixed test function. Haldar, Scoquart, Alet and Laflorencie modeled the leading rare two-spin resonance. De Roeck, Huveneers, Meeus and Prośniak proved long but finite-time quasi-conservation for a disordered quantum chain. Ilievski and Prosen used almost-conserved operators for a thermodynamic Mazur bound on Drude weights. Here the probe is the site spin in the full tracial state. We use exact bond commutator forms, spatial trial functions depending on the disorder, and a projection of the site-spin subspace to get a bound on its local spectral measure. [Earlier contribution](https://github.com/lefttosolve2/open-math-agents/pull/157700#issuecomment-7289595289) · [Haldar et al.](https://arxiv.org/abs/2601.05177) · [De Roeck et al.](https://arxiv.org/abs/2308.08462) · [Ilievski and Prosen](https://arxiv.org/abs/1111.3830)

Khait, Gazit, Yao and Auerbach obtained numerical evidence for subdiffusive spin transport and a singular low-frequency spectrum, and Richter, Schubert and Steinigeweg studied full-trace same-site correlations and their Fourier spectra numerically. Elgart and Klein's rigorous localization theorem applies to fixed energy intervals at the bottom of the spectrum of the random XXZ chain. Equation (1) addresses the full infinite-temperature site spectral probability. [Khait et al.](https://arxiv.org/abs/1603.06588) · [Richter et al.](https://arxiv.org/abs/1911.09917) · [Elgart and Klein](https://arxiv.org/abs/2602.01441)

The companion [rare-interval argument](RARE_REGIONS.md) derives the stronger bound $\mu_W([-\varepsilon,\varepsilon])\ge C(W)\varepsilon^{a(W)}$ for sufficiently large finite disorder from the rare-interval theorem of De Roeck, Giacomin, Huveneers and Prośniak. It gives $a(W)\to0$ at strong disorder and credits the prior Griffiths-region mechanism.

## The commutator form

For each field sample $h$ let $\mathcal L=[H,\cdot]$ be the self-adjoint generator on the completion of local operators for $\langle A,B\rangle=\tau(A^*B)$ in the normalized product trace. The finite-range thermodynamic dynamics exists at each fixed $W$. The averaging in $h$ makes every site have the same averaged spectral measure. All trial operators below have finite spin support for each fixed sample. Their coefficients may depend on the whole sample. [Thermodynamic dynamics, Nachtergaele, Sims and Young, §3](https://arxiv.org/abs/1810.02428)

Write $T_j=S_j^+S_{j+1}^-$, $X_j=T_j+T_j^*$, $P_j=T_j-T_j^*$, $\Delta_j=h_j-h_{j+1}$, and $V=\sum_j(S_j^zS_{j+1}^z+X_j/2)$. For finite real coefficient families $f,c$ put
$$
U=\sum_j f_j Z_j,\qquad Q=U+\sum_j c_jX_j,\qquad d_j=f_{j+1}-f_j.
$$
With the shift $S$ on scalar bond sequences and $K=I-(S+S^*)/4$, the exact quadratic forms are
$$
\|U\|_2^2=\sum f_j^2,\quad \langle U,Q\rangle=\|U\|_2^2,\quad
\|Q-U\|_2^2=\tfrac12\sum c_j^2,\quad
2\|\mathcal L Q\|_2^2=\sum_j(d_j+\Delta_j c_j)^2+\langle c,Kc\rangle.        \tag{2}
$$
Indeed $[H,Q]=\sum_j (d_j+\Delta_jc_j)P_j+\sum_j c_j[V,X_j]$. Define $B_j=[X_j,X_{j+1}]/2=-S_{j+1}^z(S_j^+S_{j+2}^--S_j^-S_{j+2}^+)$. The three-site terms are
$$
[V,X_j]=S_{j-1}^z P_j-P_jS_{j+2}^z+B_{j-1}-B_j .
$$
They are orthogonal to every $P_i$. The four displayed summands have squared normalized Hilbert–Schmidt norm $1/8$, with different spin-flip sites or supports. The only surviving off-diagonal inner product between two such commutators comes from the shared $B_j$ in consecutive terms, with coefficient $-1/8$. Also $\langle P_j,P_k\rangle=\langle X_j,X_k\rangle=\delta_{jk}/2$. This proves (2).

## A disorder-dependent coordinate

The convolution kernel of $K^{-1}$ is absolutely summable. Its Neumann series converges in both $\ell^2$ and $\ell^\infty$ operator norms because $\|(S+S^*)/4\|\le1/2$. On the bounded two-sided field differences define
$$
b=K^{-1}\Delta,\qquad r_j=1+\Delta_j b_j,\qquad s_0=0,\quad s_j=\sum_{k=0}^{j-1}r_k\quad(j\ge1).
$$
These coefficient processes are bounded stationary ergodic functions of the i.i.d. fields. If $g_j$ is the convolution kernel of $K^{-1}$, its Fourier multiplier $(1-\cos(k)/2)^{-1}$ gives $g_0=2/\sqrt3$ (equivalently, integrate using $\tan(k/2)$). Since $g_0-g_1/2=1$, and the covariance of $\Delta$ equals $2\sigma^2,-\sigma^2,0$ at absolute distances $0,1,\ge2$ for $\sigma^2=W^2/3$,
$$
\mathbb E r_0=1+2\sigma^2(g_0-g_1)=R_W.
$$
The ergodic theorem yields $s_n/n\to R_W>0$ and $\max_{0\le j\le n}|s_j-R_W j|/n\to0$ almost surely. The second statement follows from the first by separating finitely many initial indices. Individual increments $r_j$ may have either sign; these cumulative limits suffice.

For a fixed positive integer $m$ take $\phi(x)=\sin(m\pi x)$. On $0\le j\le n$ choose $f_j=\phi(s_j/s_n)$, with $f=0$ outside and $f_0=f_n=0$. For $0\le j<n$ choose $c_j=-b_j\phi'(s_j/s_n)/s_n$, zero elsewhere. Use the zero trial whenever $s_n\le R_W n/2$; the displayed choices eventually apply almost surely. Uniform boundedness of $r,b$ and the derivatives of $\phi$ gives
$$
d_j+\Delta_jc_j=\phi'(s_j/s_n)/s_n+O(n^{-2}).
$$
Acting with $K$ on $c$ gives $-(Kb)_j\phi'(s_j/s_n)/s_n+O(n^{-2})$ in the interior, because neighboring arguments differ by $O(1/n)$. At the two ends the error is $O(1/n)$; after multiplication by $c_j$ the total endpoint cost is $O(n^{-2})$. Equation (2) becomes
$$
2\|\mathcal L Q\|_2^2=s_n^{-2}\sum_{j=0}^{n-1} r_j\,\phi'(s_j/s_n)^2+O(n^{-2}).
$$
If $F'=\phi'^2$, telescoping $F(s_{j+1}/s_n)-F(s_j/s_n)$ shows that the sum is $s_n\int_0^1\phi'(x)^2dx+O(1)$, even with signed increments. Also $\sum c_j^2=O(1/n)$.

Normalize $u_{m,n}=\sqrt{2/n}\,U$ and $q_{m,n}=\sqrt{2/n}\,Q$. Almost surely,
$$
\langle u_{m,n},u_{l,n}\rangle\longrightarrow\delta_{ml},\quad
\|q_{m,n}-u_{m,n}\|_2=O(n^{-1}),\quad
n^2\|\mathcal Lq_{m,n}\|_2^2\longrightarrow\frac{m^2\pi^2}{2R_W}.        \tag{3}
$$
The first limit is the ordinary sine integral, since the random positions $s_j/s_n$ approach $j/n$ uniformly. These are local trials on the infinite chain, with no boundary dynamics imposed.

## Projection to the local spin spectrum

For a fixed number $M$ of trial modes, their Gram matrix $G_n$ tends to $I_M$. Write $D_n=\max(1,\|G_n\|_{\rm op})$. For every positive contraction $P$ on the sample's trace Hilbert space,
$$
\sum_{j=1}^{n-1}\langle Z_j,P Z_j\rangle
\ \ge\ D_n^{-1}\sum_{m=1}^M\langle u_{m,n},P u_{m,n}\rangle.              \tag{4}
$$
Indeed the site spins are orthonormal and $\sum_m|u_{m,n}\rangle\langle u_{m,n}|$ on their span has norm $\|G_n\|_{\rm op}$. This comparison holds for each sample before averaging, so disorder-dependent trial coefficients cause no independence requirement.

Take $P=\mathbf1_{[-\varepsilon,\varepsilon]}(\mathcal L)$ and $n=\lfloor x/\varepsilon\rfloor$ for positive $x$. The spectral theorem gives
$$
\|(I-P)u_{m,n}\|\le\|u_{m,n}-q_{m,n}\|+\varepsilon^{-1}\|\mathcal Lq_{m,n}\|.
$$
By (3), (4), stationarity and Fatou's lemma, with $a=\sqrt{2R_W}$,
$$
\liminf_{\varepsilon\downarrow0}\frac{\mu_W([-\varepsilon,\varepsilon])}{\varepsilon}
\ge \frac1x\sum_{m=1}^M\left(1-\frac{m^2\pi^2}{a^2x^2}\right)_+.
$$
Take $x=M\pi/a$ and then let $M\to\infty$. The Riemann sum integrates $1-t^2$ on $[0,1]$ and gives the first bound in (1).

For the Abel bound take $P=\gamma^2(\gamma^2+\mathcal L^2)^{-1}$ and $n=\lfloor x/\gamma\rfloor$. Cauchy–Schwarz in the resolvent form gives
$$
\langle u,Pu\rangle\ge\frac{|\langle u,q\rangle|^2}{\|q\|^2+\gamma^{-2}\|\mathcal Lq\|^2}.
$$
Use $u=u_{m,n},q=q_{m,n}$ in (4), with $\langle u,q\rangle=\|u\|^2$. Stationarity identifies the averaged one-site matrix element with $\gamma\int_0^\infty e^{-\gamma t}C_W(t)dt$. Fatou's lemma gives the lower bound $x^{-1}\sum_{m=1}^M[1+(m\pi/(ax))^2]^{-1}$ for the liminf of the Abel integral. Let $M\to\infty$ at fixed $x$, then $x\to\infty$. The resulting integral equals $a/2$. If the measure has a continuous density near the origin, its Abel integral tends to $\pi\rho_W(0)$ by the Poisson approximate identity; the measure outside that neighborhood contributes $O(\gamma)$.

## An implication for time-integrated spin

For $A_T=\int_0^T Z_0(t)\,dt$, the sample-averaged variance in the full trace is $\mathbb E\|A_T\|_2^2=T^2\int \operatorname{sinc}^2(\omega T/2)d\mu_W(\omega)$, with $\operatorname{sinc}(x)=\sin(x)/x$. On $|\omega|\le\pi/T$ the kernel factor is at least $4/\pi^2$. The first inequality in (1) therefore gives
$$
\liminf_{T\to\infty}\frac{\mathbb E\|A_T\|_2^2}{T}\ge\frac{8\sqrt{2R_W}}{3\pi^2}.
$$
If the zero atom vanishes, $\int_{0<|\omega|<1} |\omega|^{-1}d\mu_W=\infty$ by the layer-cake formula and the linear lower bound for progressively smaller intervals. Both statements allow permanent memory; (1) does not distinguish a positive zero atom from increasingly slow continuous spectral weight.

## Verification scope

The two inequalities and their limiting arguments are proved in this manuscript. Run `python3 -I -S verify.py` for an exact independent finite-chain control. It builds the full 128-dimensional Hilbert space of a seven-site periodic spin chain and checks the bond Gram matrices and the full commutator norm for nonconstant rational disorder and coefficients. No third-party package is required.
