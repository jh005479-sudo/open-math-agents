# The first spherical Bloch–Torrey singularities form a real square-root pair

For the unit ball with reflecting boundary, unit diffusivity and multiplication potential $igx_3$, the fundamental eigenvalue series has convergence radius
$$
                  5.619<R_c^{\rm s}<5.626 .
$$
The radius equals a positive real gradient $g_*$ where the two lowest axisymmetric eigenvalue branches coalesce. The two singularities of this pair in $|g|<6$ are $+g_*$ and $-g_*$, both of square-root type. The certificate includes the infinite-dimensional complement of the computed modes and all complex gradient directions. These are dimensionless gradients in the proposal's sphere model.

Moutal and Grebenkov investigated exceptional points and finite convergence radii in diffusion magnetic resonance. Grebenkov's three-dimensional calculations report the spherical collision at approximately 5.622. The enclosure and discriminant count here verify which singularity controls the series. [Moutal and Grebenkov](https://arxiv.org/abs/2206.09721) · [Grebenkov, spherical case](https://arxiv.org/abs/2312.04200) · [Proposal](https://github.com/lefttosolve2/open-math-agents/pull/152446)

## The free eigenbasis

In the axisymmetric sector write $A=-\Delta_N$ and $Z=x_3$, so $B(g)=A+igZ$. It suffices to work in this sector since the ground state and its analytic continuation from zero lie there. The bounded self-adjoint $Z$ has norm one. The family has fixed domain and compact resolvent. Reflection in the equatorial plane conjugates $B(g)$ to $B(-g)$. Complex conjugation sends $B(g)$ to $B(-\overline g)$.

Take angular functions $Y_l$ proportional to $P_l(\cos\theta)$, with unit angular norm. Multiplication by $\cos\theta$ has symmetric coefficients $c_l=(l+1)/\sqrt{(2l+1)(2l+3)}$ coupling $l$ and $l+1$. The regular radial free solution with spectral parameter $E$ is
$$
 R_{l,E}(r)=r^l\sum_{k\ge0}a_{lk} E^k r^{2k},\qquad
 a_{l0}=1,\quad a_{l,k+1}=-\frac{a_{lk}}{2(k+1)(2l+2k+3)} .
$$
These coefficients follow by substitution in the spherical radial Laplacian. Neumann boundary conditions give $\sum(l+2k)a_{lk}E^k=0$. At $l=0$ the known constant mode has $E=0$ and the code divides the remaining determinant by $E$. Separation of variables and the regular radial Sturm–Liouville problem supply all eigenvalues. The other solution at the origin is excluded by finite energy. For $l\ge10$, the angular part of the quadratic form alone gives $A\ge l(l+1)\ge110$.

The program isolates every root in $0\le E\le100$ for $0\le l\le9$. Including the constant gives **15** modes below 100. The first odd-parity energy is above 4. Every positive even-parity energy exceeds 11. Let $P$ be the free spectral projection onto these 15 modes and $Q=I-P$. Thus $QAQ\ge100Q$.

For root isolation, write the Neumann determinant, after the indicated optional division, as $\sum c_k E^k$. The code encloses its degree-65 truncation and its derivative. For $0\le E\le100$ each absolute tail is at most twice its first omitted majorant at 100. Indeed after term 65 the ratio of the successive coefficient majorants, including the extra factor $k$ for the derivative, is bounded by
$$
 \frac{100(65+4)^2}{2(65+2)(2(65+2)+1)(65+1)^2}<1/2.
$$
The recurrence gives these bounds for all $l$ and both offsets. The two absolute tail bounds are checked against $2^{-190}$. On $0\le E\le100$ the degree-$N$ Bernstein control at index $i$ for $E^k$ is $100^k\binom{i}{k}/\binom Nk$ for $i\ge k$, and zero otherwise. The Bernstein basis is nonnegative and sums to one. The controls are scaled by $2^{190}$ and rounded down. Midpoint subdivision uses de Casteljau averages rounded down, adding at most $N$ units to the control uncertainty at each depth. A cell is discarded only if all admissible values have one strict sign. At a retained cell of width $100/2^{105}$ the two endpoint signs are opposite. The differences of successive controls, multiplied by $N$ divided by the cell width, give Bernstein controls of the polynomial derivative. The program checks one strict derivative sign there, including the subdivision error and the derivative-tail bound. Thus each retained cell contributes exactly one root.

## Infinite-dimensional Schur complement

In the normalized free basis write $E=PAP$, $W=PZP$ and $V=PZ^2P$. Then $V-W^2=PZQZP$ is positive semidefinite. The program computes these matrices from the radial power series using $\int_0^1r^j\,dr=1/(j+1)$, the polar coefficients $c_l$, and division by the radial norms. Products for $Z^2=r^2\cos^2\theta$ sum over the two possible intermediate angular momenta. Radial series have uniform remainder at most $2^{-190}$ after degree 65 in $E r^2$. For two series the integral truncation error is bounded by $2^{-190}$ times the sum of their absolute polynomial coefficient sums plus $2^{-380}$. The code rounds all interval endpoints outward on the grid $2^{-190}$. The root intervals enter these calculations directly.

Choose a positive diagonal preconditioner $D$ with $D_{ii}$ the dyadic lower approximation to $\sqrt{5/((E_i+2)(E_i+5))}$ evaluated at the midpoint of its energy interval. Any such scaling leaves invertibility unchanged. Its entries are fixed exact numbers. Put $M=DWD$ and $T=D(V-W^2)D$. The interval row-sum estimates in the code prove $\|D^2\|\le1/2$, $\|M\|<0.12$ and the tail bounds used below. All operator norms here are Hilbert-space norms.

For $|\lambda|\le8$, $|g|\le6$, the inverse of $Q(B(g)-\lambda)Q$ exists by a Neumann series, with norm at most $(100-|\lambda|-|g|)^{-1}$. Block Gaussian elimination shows that $B(g)-\lambda$ is invertible exactly when its Schur complement is. After multiplying on both sides by $D$, this complement is
$$
       DED-\lambda D^2+igM+\mathcal E,\qquad
       \|\mathcal E\|\le\frac{|g|^2\|T\|}{100-|\lambda|-|g|}.
$$
This uses $\|DPZQ\|^2=\|T\|$. The row sums certify an error below $8/100000$ on the stated full domain and below $7/100000$ for $|\lambda|\le6,\ |g|\le5.626$. The computation checks the finite matrix and this error together at every contour.

## A two-eigenvalue group over the whole gradient disk

Use the spectral contour $|\lambda-2|=4.5$. The verifier calls `rank_two_torus` with fixed spectral center 2, spectral radius 4.5 and field radius 6. This test proves $B(g)-\lambda$ invertible on its product with $|g|=6$. The finite interval cover is described below. At the leftmost point $\lambda=-s$ with $s=2.5$ one also has invertibility for **all** $|g|\le6$. Indeed, $(A+s)^{-1/2}Z(A+s)^{-1/2}$ is off-diagonal between reflection parity spaces. In the output even space the constant direction gives a squared bound $1/(5s)$ before the odd inverse factor, since the volume average of $x_3^2$ is $1/5$. The orthogonal even output gives $1/(11+s)$ using $\|Z\|\le1$. The odd input inverse contributes $1/(4+s)$. Therefore the squared norm is at most
$$
   \frac{1/(5s)+1/(11+s)}{4+s}<1/36.
$$
The bounded form factorization of $B(g)+s$ gives the assertion.

For each $\lambda$ on the circle, $(A-\lambda)^{-1}Z$ is compact and norm-continuous in $\lambda$. The torus test excludes its eigenvalues of modulus $1/6$. The number beyond that circle, counted with algebraic multiplicity, is locally constant as $\lambda$ varies. This follows from Riesz projections on an annulus with an outer circle beyond the uniform compact-operator norm. At $\lambda=-s$ the count is zero by the preceding invertibility. Thus the spectral contour misses the spectrum for every $|g|\le6$. Its Riesz projection has rank two at zero, coming from $E=0$ and the first positive axisymmetric free energy (the computed first excited energy lies between 4 and 5 and the next exceeds 11). The rank remains two throughout the disk.

Write $s_1(g)$ and $s_2(g)$ for the sum and product of these two eigenvalues with multiplicities, and $\Delta(g)=s_1(g)^2-4s_2(g)$. These are holomorphic around the closed disk by the analytic finite-rank spectral projection. Equivalently one may use the contour traces of the first two powers. The symmetries give $\Delta(-g)=\Delta(g)$ and $\Delta(\overline g)=\overline{\Delta(g)}$.

## Counting all the discriminant zeros

On the first quadrant of $|g|=6$ take the continuous fourth-quadrant square root
$$
  u(g)^2=\frac{169}{36}\left(1-\frac{g^2}{(5.622)^2}\right),
  \qquad c(g)=13/6+(17/1250)g^2 .
$$
These expressions are reference functions for Rouché's theorem. The decimal 5.622 is only a rational reference point. For each such $g$ the checker excludes spectrum on both contours
$$
 \lambda=c(g)+u(g)\left(\pm1+\tfrac13 e^{i\phi}\right),\qquad 0\le\phi\le2\pi .
$$
The two contours bound disjoint disks of radius $|u|/3$.

To anchor the eigenvalues, $B(6i)=A-6Z$ is self-adjoint. Two integer trial vectors $v$ in $P$ appear in the code in increasing free-energy order. For targets $t=-7/5$ and $t=24/5$ respectively it checks
$$
 \|(A-6Z-t)v\|^2=
 \|(E-t)v\|^2-12\langle(E-t)v,Wv\rangle+36\langle v,Vv\rangle
 <\|v\|^2/16 .
$$
This residual includes the component in $Q$. By the spectral theorem there is at least one eigenvalue within $1/4$ of each target. Both intervals lie within $|\lambda-2|<4.5$, and each is inside its respective reference disk ($3.1<u(6i)<3.3$, $1.65<c(6i)<1.7$). Since the group has rank two, these give its two eigenvalues. At the anchor the positive reference disk lies within the group contour; the interval containing the negative eigenvalue lies there also. To propagate the group assignment it suffices that the reference boundaries are resolvent and disjoint, and that the group boundary is resolvent. The two anchored group eigenvalues remain in their respective disks by continuity of the finite multisets (a first exit would meet a reference boundary). This applies even if a reference disk extends outside the group contour.

Their difference is consequently $2u+e$ with $|e|\le2|u|/3$, up to relabeling. With $\Delta_0(g)=4u(g)^2$, which is a polynomial, this gives
$$
       |\Delta(g)-\Delta_0(g)|\le(7/9)|\Delta_0(g)|
          \qquad(|g|=6).
$$
Symmetries give the other three quadrants from the first. Rouché's theorem gives exactly two discriminant zeros in the entire disk, counted with multiplicity.

## Locating a real collision and identifying the radius

At real $g$ any eigenvalue has nonnegative real part by the energy identity $\operatorname{Re}\langle B(g)v,v\rangle=\|\nabla v\|^2$. The real-segment tests prove the following three exclusions.

- $\lambda=2.595,\quad 0\le g\le5.619$.
- $\lambda=6,\quad 0\le g\le5.626$.
- $0\le\lambda\le6,\quad g=5.626$.

At zero, the two group eigenvalues are simple and real, straddling 2.595. Any first positive real discriminant zero at or before 5.619 would merge these continuous real branches. They stay real before their first collision by conjugate symmetry, and a merger would force at least one branch to cross 2.595. This contradicts the first exclusion. Conversely, if there were no discriminant zero before or at 5.626, the lower eigenvalue would remain real and would stay below 6 by the second exclusion. The third exclusion contradicts its existence at 5.626. At that endpoint, even a first collision would likewise give a real eigenvalue below 6, so the bounds are strict.

Hence one zero is a positive $g_*$ in the stated interval. Evenness gives its negative. The disk count leaves both simple and excludes every other zero there. The eigenvalues are $(s_1\pm\sqrt{\Delta})/2$, so both branch at each simple zero. At the double eigenvalue the geometric multiplicity is one. A scalar restriction at the collision would make the discriminant vanish to at least second order in a local analytic frame. The ground branch at zero extends holomorphically on $|g|<g_*$ by the nonzero discriminant and the simply connected disk. Its square-root singularity at $g_*$ proves equality with its Taylor radius.

## Verification of the continuous contours

The code uses rational quarter-circle charts $p(t)=(1-t^2+2it)/(1+t^2)$ on $0\le t\le1$, rotated by powers of $i$. The speed is at most two, so on a dyadic cell of width $2^{-j}$ the distance from the midpoint value is at most $2^{-j}$. Conjugation and parity permit a semicircle in each variable for the group-contour torus. There the normalized matrix variation from the two independent angles is bounded by $2.26\,2^{-j}+0.73\,2^{-k}$. The factors come from $4.5\|D^2\|$ and $6\|M\|$. Center rounding is included separately.

For a reference-disk test, let $u_m$ be the complex grid candidate for the square root at a gradient midpoint. Its real part is nonnegative, its imaginary part nonpositive, $0.7<|u_m|<4$, and the code checks the squared residual in the sum of absolute real and imaginary parts is below $32/B$, with $B=2^{28}$. The true root lies in the same quadrant, so $|u+u_m|\ge|u_m|$. On the gradient cell this gives
$$
 |u(g)-u_m|\le (11\,2^{-j}+32/B)/|u_m|,
$$
since the variation of $u^2$ is at most $2(169/36)6^2\,2^{-j}/5.622^2$. The variation of $c$ is below $2^{-j}$. The disk-angle motion from the midpoint costs at most $|u_m|2^{-k}/3$. After multiplying by $\|D^2\|$ and adding the potential variation, an outward bound in grid units is
$$
 \left\lceil1.23B\,2^{-j}\right\rceil+
 \left\lceil(8B\,2^{-j}+24)/u_{\rm lo}\right\rceil+6+
 \left\lceil u_{\rm hi}B\,2^{-k}/6\right\rceil ,
$$
where $u_{\rm lo}$ and $u_{\rm hi}$ are the integer-square-root enclosures of $|u_m|$. The six units cover forming the midpoint from rounded $c$, the rounded unit circle and the rounded complex product. On the real segments the half-cell variation is bounded by $0.35\,2^{-k}$ for a varying gradient and $1.5\,2^{-k}$ for a varying $\lambda$. On all contours the spectral parameter has modulus below 8. On the moving contours this also follows from $|c|\le13/6+36(17/1250)$ and $|u|\le(13/6)\sqrt{1+36/5.622^2}$, giving $|c|+4|u|/3<8$.

At each center the interval matrices $DED,D^2,M$ have rational representatives within $1/B$ per entry. The complex center coordinates are rounded with error at most $1/B$ per component. The code forms a complex integer matrix representing the normalized center on grid $1/B$. The operator error of this rounding is bounded by $40d/B$ for dimension $d=15$. For one scalar-times-coefficient product with scalar component bounded by 8 and coefficient magnitude at most 1, the component error including grid division is at most $11/B$; the potential and diagonal products contribute to both real and imaginary parts, with the second product confined to the diagonal and the constant diagonal incurring one further unit. The total row and column sums are bounded by $(22d+23)/B<40d/B$.

A floating-point inverse is used solely to suggest a complex grid matrix $L/C$, with $C=2^{12}$. Integer products evaluate the residual of its product with the grid center matrix. The majorant used for the Hilbert norm is the maximum of the absolute row and column sums, bounding complex absolute values by the sum of the component magnitudes. A box succeeds when the residual norm plus $\|L/C\|$ times the rounding, parameter-variation and Schur-tail bounds is strictly below one. The Neumann lemma then proves invertibility throughout the box. Unresolved boxes are bisected and both children checked. All inequalities making a certificate decision use integers or exact rational arithmetic. Before fixed-width products the code checks entry bounds. A component of a residual product uses at most $2\cdot15$ terms each of size at most $2^{26}\cdot8\cdot2^{28}$, below signed 64-bit capacity even after adding $BC$. The residual entries are checked again before row and column summation. Radial arithmetic uses arbitrary-precision integers.

## Replay

Run `python3 -I run.py` with Python 3.12 and NumPy. The program enables single-threaded numerical linear algebra and requires assertions. It prints the box counts followed by the rational enclosure as JSON. On Python 3.12.14 and NumPy 2.3.5, the standalone replay inspected 35,458 boxes on the rank-two torus, 5,469 boxes on the three real segments, and 574,060 boxes on the moving eigenvalue contours. The 614,987 boxes took 36.19 seconds on one core with 31.0 MiB maximum resident memory. The counts record a replay. Each box is validated directly.

An independent numerical check used the weak Neumann form on monomials $r^{l+2j}P_l(\cos\theta)$, which avoid Bessel root and eigenfunction integrals. Two different trial spaces (28 and 40 basis functions) put the collision at 5.622621989 and 5.622622393, respectively. Sampling their discriminants at 128 arcs around $|g|=6$ gave winding number two in both cases. The continuous enclosure and zero count above use the integer-validated proof.
