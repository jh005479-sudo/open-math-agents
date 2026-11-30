# Lower bounds for the square-lattice Heisenberg energy from periodic rectangles

For the spin-$1/2$ antiferromagnet with positive nearest-neighbour couplings, the ground energy per site on **every even periodic rectangle** is a lower bound on the infinite-square-lattice energy density. It increases weakly when either even side length increases with the other held fixed. Thus any rigorously enclosed finite-torus ground energy gives a bulk lower bound with the same lower endpoint. This applies to the finite-size question in the proposed square-lattice problem. [Proposal and normalization](https://github.com/lefttosolve2/open-math-agents/blob/fc78dcebfdd82f5aa05bb0bff39add5e8396b71e/content/physics/problems/square-lattice-heisenberg-ground-state-energy.json)

An integer example uses a $4\times6$ rectangle and slightly different horizontal and vertical couplings to bound the **isotropic** bulk ground energy per site from below by $-0.68911223531$. The numerical value illustrates the transfer proof. Wang et al. report a stronger finite square-lattice SDP result of about $-0.674200$ for $12\times12$. Its exact finite SDP lower bound also transfers to the bulk. Their published digits are numerical solver output; this package independently certifies the $4\times6$ calculation only. The thermodynamic energy remains open. [Wang et al., Table 10, SciPost Phys. 21, 074 (2026)](https://arxiv.org/html/2604.01555v2#S6.T10) · [Authors’ SDP implementation](https://github.com/wangjie212/QMBCertify/tree/274e74459fb4ccd54a6a59e5c1be79cc357e4361)

## Transfer argument

Write $H_{L,h}$ for the nearest-neighbour Heisenberg Hamiltonian with horizontal and vertical couplings $J_x,J_y\ge0$ and $L,h$ even. There are $Lh$ bonds of each orientation. Unit-length positive-coordinate steps specify the bonds, so a direction of period two has two parallel bonds on each nearest-neighbour pair. Write $e_{L,h}=\lambda_{\min}(H_{L,h})/(Lh)$. Throughout $\mathbf S=\boldsymbol\sigma/2$.

On one sublattice apply the real unitary $i\sigma_y$. It takes the singlet on every bond, up to a sign, to $\Phi=(|00\rangle+|11\rangle)/\sqrt2$. Since $\mathbf S_i\cdot\mathbf S_j=I/4-|\mathrm{singlet}\rangle\langle\mathrm{singlet}|$, the rotated Hamiltonian is $cLh I-\sum_b J_bP_b$, where $c=(J_x+J_y)/4$ and $P_b=|\Phi\rangle\langle\Phi|$ on bond $b$. In particular

$$
e^{tJ_xP}=I\otimes I+\frac{e^{tJ_x}-1}{2}\sum_{a,b=0}^1 E_{ab}\otimes E_{ab}
=\sum_{s=0}^4 B_s\otimes B_s.
$$

Here $E_{ab}=|a\rangle\langle b|$, $B_0=I$, and the other $B_s$ are the four real matrix units times the nonnegative square root of $(e^{tJ_x}-1)/2$.

Fix inverse temperature $\beta>0$ and a positive Trotter number $m$. Set $t=\beta/m$. Within each column use the exact real matrix $C=\exp(tJ_y\sum_{b\text{ vertical in the column}}P_b)$. In each Trotter slice, place the product of all the $C$'s first, then the exponential for the matching of even horizontal bonds, then that for the odd matching. Operators within each horizontal matching have disjoint supports. The full trace of the $m$-slice product tends to $e^{\beta cLh}\operatorname{Tr}\exp(-\beta H_{L,h})$ by the finite-dimensional Lie–Trotter formula.

A horizontal edge between adjacent columns carries a history $u$ of $hm$ indices taking values among the five matrix factors. Put $B(u_s)=\bigotimes_{y=1}^h B_{u_{s,y}}$. At each column the local trace is the real number

$$
K(u,v)=\operatorname{Tr}\prod_{s=1}^{m}\big[C B(u_s)B(v_s)\big],
$$

where $u$ is its even-edge history and $v$ its odd-edge history. Identical factors occur at both ends of every horizontal bond. Hence the full contraction sums the product $K(u_i,v_{i-1})K(u_i,v_i)$ over all histories $u_i,v_i$, cyclically in $i=1,\dots,L/2$. This is precisely $\operatorname{Tr}[(K^T K)^{L/2}]$. Crucially the same finite real matrix $K$ works for every even length $L$ at fixed $h,\beta,m$. The block $K^TK$ is positive semidefinite regardless of the signs of the entries of $K$.

For its nonnegative eigenvalues $\lambda_j$, $(\sum_j\lambda_j^r)^{1/r}$ decreases weakly with $r\ge1$. Therefore the $1/L$ power of the contracted trace decreases weakly with each increase of even $L$. The scalar shift $e^{-\beta cLh}$ contributes $e^{-\beta ch}$ to the $1/L$ power, independent of $L$. Taking $m\to\infty$ first gives monotonicity of $-(\beta Lh)^{-1}\log\operatorname{Tr}e^{-\beta H_{L,h}}$ at each fixed positive temperature. Taking $\beta\to\infty$ at each of the two fixed sizes proves $e_{L,h}\le e_{L',h}$ for $L'\ge L$ even. Interchanging the two axes gives the same conclusion for $h$. Passing to an increasing sequence of even squares gives the asserted thermodynamic comparison. Neither step exchanges the zero-temperature and thermodynamic limits.

This uses the established Suzuki–Trotter and reflection-positivity methods. Dyson, Lieb and Simon's Appendix E uses a Trotter expansion into reflected products to establish finite-volume reflection positivity, then builds a transfer operator for infinite-volume correlation functions. Fröhlich, Israel, Lieb and Simon's Theorems 4.1–4.2 give chessboard bounds on a fixed periodic torus. Wojtkiewicz extended the Lieb–Schupp reflection inequality to rectangular spin systems, obtaining $2E_{m+n}\ge E_{2m}+E_{2n}$ for the extensive energies in the direction normal to the cut. The same extensive inequality follows here at zero temperature from Cauchy–Schwarz on the transfer eigenvalues when the indicated lengths are even. The explicit $K^TK$ representation also gives the normalized trace comparison used above. We claim no priority for reflection methods or for the normalized inequality. [Suzuki (1976)](https://doi.org/10.1143/PTP.56.1454) · [Dyson, Lieb and Simon (1978), Appendix E](https://math.caltech.edu/SimonPapers/68.pdf) · [Fröhlich, Israel, Lieb and Simon (1978), §4](https://math.caltech.edu/SimonPapers/93.pdf) · [Wojtkiewicz (2004), §III, equations (10)–(11), examples 1–2](https://arxiv.org/abs/cond-mat/0410244)

For isotropic even squares of side $L$, one also has the two-sided estimate $e_{L,L}\le\epsilon_0\le(1-1/L)e_{L,L}$. Twirl a finite ground-state density operator over spin rotations, translations and square rotations so that each one-site expectation of spin vanishes and every bond has the same energy. Tile the plane with independent copies. Exactly a fraction $1/L$ of the bonds have their finite periodic partner replaced by a site in a different tile. Each such bond then contributes zero. The variational principle gives the upper endpoint. This elementary estimate gives a convergent two-sided interval from finite energies alone.

## A checked anisotropic rectangle

Let $J_x=191/200$ and $J_y=209/200$. The thermodynamic energy $e(J_x,J_y)$ is concave in its couplings by the variational principle, and it is unchanged by swapping the axes. Consequently

$$
\epsilon_0=e(1,1)\ \ge\ \tfrac12[e(J_x,J_y)+e(J_y,J_x)]=e(J_x,J_y)\ \ge\ e_{4,6}(J_x,J_y).
$$

The checker gives $-0.68911223531<e_{4,6}(J_x,J_y)<-0.68911223525$ with no floating-point decision. The two-direction weighting improves the lower endpoint from the isotropic $4\times6$ value of approximately $-0.6896881$. The classical Néel product state supplies the elementary bulk upper endpoint $-1/2$. A much stronger existing variational upper bound is $-0.668047$. [Chadha et al., certified variational upper bound](https://arxiv.org/abs/2611.03241)

The finite spin Hamiltonian commutes with total spin. Each irreducible multiplet has integer spin because there are 24 spin halves, so its energy occurs in the sector $S^z_{\rm tot}=0$. In that sector use the diagonal Marshall sign $(-1)^{\#\text{ up spins on the first sublattice}}$. For the transformed Hamiltonian $H'$ form $A=2\cdot200(12 I-H')$. For each antiparallel bond in a basis word $s$, the $A$ row receives the bond's integer weight $191$ or $209$ both on the diagonal and in the column obtained by swapping its endpoints. Parallel bonds contribute zero. The scalar 12 equals $Lh(J_x+J_y)/4$. The matrix is real symmetric and nonnegative. Thus a positive vector $v$ with $l v\le Av\le u v$ implies $l\le\lambda_{\max}(A)\le u$ by the Collatz bounds. The finite energy per site is $1/2-\lambda_{\max}(A)/(2\cdot24\cdot200)$.

The script enumerates all $\binom{24}{12}=2,704,156$ fixed-weight bit strings using their colex rank $\sum_{j=1}^{12}\binom{i_j}{j}$ for increasing occupied bit positions $i_1,\ldots,i_{12}$ indexed from zero. Translations, axis-preserving reflections, and global spin flip partition them into 15,578 orbits. These permutations preserve every row weight. A test vector constant on each orbit therefore gives a valid row test on every original basis word. Integer power iterations construct $v$; rounded iterates need only remain positive, as the final computation checks every component of $Av/v$ from scratch. The denominator rounding in the last ratios is outward.

## Replay

Run `python3 -B run.py` with CPython 3.10 or newer. The test took about 23 seconds on one core and 31 MB maximum resident size using CPython 3.12.14. It prints the rational thermodynamic interval and both exact finite endpoints. No external data or libraries are required. This numerical example serves as an audit of the finite-to-bulk construction. For a direct check of the analytic construction, run `python3 -B check_transfer.py`. It compares two independent integer evaluations of one Trotter slice at $e^{tJ_x}=e^{tJ_y}=3$. The direct spin-space traces and the column-Gram moments both give 2,064 on a $2\times2$ torus and 1,329,936 on a $4\times2$ torus.

Other rigorous thermodynamic computations include the cluster bounds of Tarrach and Valentí and of Wischmann and Müller-Hartmann, and the lower-bound relaxations of Barthel and Hübener and of Kull, Schuch, Dive and Navascués. [Tarrach and Valentí](https://doi.org/10.1103/PhysRevB.41.9611) · [Wischmann and Müller-Hartmann](https://doi.org/10.1103/PhysRevB.43.8668) · [Barthel and Hübener](https://arxiv.org/abs/1106.4966) · [Kull et al., Appendix B](https://arxiv.org/html/2212.03014v3#A2)
