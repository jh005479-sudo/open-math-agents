# Exact extremizing degrees and minimax error for 120-degree X-ray CT

The continuous disk Radon transform at half-aperture $\Phi=\pi/3$, noise level $\delta=10^{-3}$, and unit Zernike–Beltrami Sobolev bound has minimax error
$$
0.094834575345946646944625635\ \le\ \omega(\pi/3,10^{-3})\
\le\ 0.094834575345946646944625636 .
$$
The worst-case attenuation perturbation uses only Zernike degrees **9 and 10**. An exact formula in terms of the least eigenvalues of two explicit rational matrices appears below. Across the full noise interval $0.000681\le\delta\le0.001319$, the squared minimax error is affine in $\delta^2$, with the same two extremizing degrees. At the specified noise level, the error is between 17.49960 and 17.49961 times the corresponding 180-degree error. These statements use the continuous geometry, data norm and attenuation prior defined in the proposal.

## Polynomial blocks and the scan normalization

Work first over the complex numbers. Let $\mathcal V_n$ be the polynomials of degree at most $n$ on the disk, orthogonal in area measure to all polynomials of degree less than $n$. These subspaces give an orthogonal decomposition of $L^2$ by polynomial density. With $d=n+1$, an orthonormal basis for $\mathcal V_n$ is
$$
 p_{n,k}(r,\varphi)=\sqrt{d/\pi}\,e^{ik\varphi}r^{|k|}
 P_{(n-|k|)/2}^{(0,|k|)}(2r^2-1),\qquad k=-n,-n+2,\ldots,n .
$$
Indeed, angular orthogonality and the Jacobi norm in the variable $r^2$ give radial squared norm $1/(2d)$ before multiplying by $\sqrt{d/\pi}$. The Jacobi polynomials are normalized by $P_j^{(0,|k|)}(1)=1$.

The Zernike disk operator is $-\Delta+(x\cdot\nabla)^2+2x\cdot\nabla$. It is symmetric on polynomials since $(I-xx^{\mathsf T})x=0$ at the boundary. Acting on the top-degree term gives $n(n+2)$ times that term, and the operator preserves the polynomial degree filtration. Thus symmetry and orthogonality give $\mathcal L_Z p=n(n+2)p$ on $\mathcal V_n$. The squared Sobolev norm on this block is $d^2\|p\|_2^2$. For arbitrary $f$ of finite Sobolev energy, with projections $f_n$, at least
$$
 \sum_{n\ge0}(n+1)^2\|f_n\|_2^2\le\|f\|_{H_Z^1}^2.
$$
For example, the normalized polynomials $p_{n,k}/d$ are orthonormal in the energy inner product. Its pairing of $f$ against $p_{n,k}$ equals $d^2\langle f,p_{n,k}\rangle_2$ by weak integration by parts. A radial cutoff in a boundary annulus of width $\epsilon$ justifies this identity. Its gradient is $O(1/\epsilon)$ and the normal component of $(I-xx^{\mathsf T})\nabla p$ is $O(\epsilon)$ there. The extra integral is bounded by a constant times the $L^1$ mass of $f$ on the shrinking annulus. The other terms converge by weighted Cauchy–Schwarz. Bessel's inequality then gives the bound, with equality for every finite sum of blocks.

For fixed $\theta$, integrating a polynomial $p\in\mathcal V_n$ along $s\omega+t\omega^\perp$ shows that $\mathcal R p/\sqrt{1-s^2}$ is a polynomial in $s$ of degree at most $n$. Odd powers of $t$ integrate to zero and each even power $t^{2j}$ gives a factor proportional to $(1-s^2)^j$. Moreover $\int_{-1}^1s^j\mathcal R p\,ds=\int_{B_2} (x\cdot\omega)^j p(x)\,dx=0$ for $j<n$. Hence this polynomial is a multiple of the Chebyshev polynomial $U_n$, orthogonal for weight $\sqrt{1-s^2}$. As $s\uparrow1$ the chord average tends to $p(\omega)$, and $U_n(1)=d$. This gives the exact transform
$$
 (\mathcal R p)(\theta,s)=\frac{2}{d}\sqrt{1-s^2}\,U_n(s)p(\omega(\theta)).
$$
Since $\int_{-1}^1 U_n(s)^2\sqrt{1-s^2}\,ds=\pi/2$, distinct degrees are orthogonal even after angular restriction. In the stated basis the within-degree data Gram matrix has entries $(2/d)\int_{-\Phi}^{\Phi}e^{2i(j-l)\theta}d\theta$ for $0\le j,l<d$. The identities extend to $L^2$ limits because chord Cauchy–Schwarz directly gives $\|\mathcal R_\Phi f\|^2\le4\Phi\|f\|_2^2$. These block formulas also follow from the classical limited-angle singular-value theory. [Davison](https://doi.org/10.1137/0143028) · [Louis](https://doi.org/10.1007/BF01389474)

For $\Phi=\pi/3$ put $A_d(j,j)=0$. For $j\ne l$ put $h=|j-l|$ and assign $A_d(j,l)=0$, $1/h$, or $-1/h$ as $h\bmod 3$ is $0$, $1$, or $2$. The data Gram matrix is exactly
$$
 G_d=\frac1d\big((4\pi/3)I+\sqrt3 A_d\big).
$$
Let $\mu_d=\lambda_{\min}(A_d)$ and define
$$
 b_d=\frac{4\pi/3+\sqrt3\,\mu_d}{d^3},\qquad a_d=\frac1{d^2}.
$$
Thus $b_d$ is the least squared data norm per unit squared Sobolev norm on degree $d-1$.

## An exact least-favorable perturbation and matching upper bound

If $v_d=d^2\|f_{d-1}\|_2^2$, then $\sum v_d\le1$, $\sum b_d v_d\le\delta^2$, and $\|f\|_2^2=\sum a_d v_d$. Every nonnegative finitely supported $v$ obeying these constraints is attainable by choosing a least Gram eigenvector in each occupied block and scaling its $L^2$ norm to $\sqrt{v_d}/d$. Real-valued choices always suffice. The operator commutes with complex conjugation, and the real and imaginary parts of a minimizing eigenfunction separately satisfy the same eigenvalue equation. At least one is nonzero.

Define
$$
 \beta=\frac{a_{10}-a_{11}}{b_{10}-b_{11}},\qquad
 \alpha=a_{10}-\beta b_{10}.
$$
The verifier proves the following exact comparisons using rational enclosures.
$$
 b_{11}<10^{-6}<b_{10},\qquad \beta>0,\qquad \alpha>1/144,\qquad
 \alpha+\beta b_d>a_d\quad(1\le d\le9).
$$
By construction $\alpha+\beta b_d=a_d$ for $d=10,11$. For every $d\ge12$, $a_d\le1/144<\alpha$ and $b_d\ge0$ since $G_d$ is a Gram matrix. This proves the upper bound for the entire infinite-dimensional problem,
$$
 \sum a_dv_d\le\alpha\sum v_d+\beta\sum b_dv_d\le\alpha+\beta\delta^2.
$$
Whenever $b_{11}\le\delta^2\le b_{10}$, choose
$$
 v_{10}=\frac{\delta^2-b_{11}}{b_{10}-b_{11}},\quad
 v_{11}=1-v_{10},\quad v_d=0\text{ otherwise}.
$$
Both constraints are equalities. A specified least eigenfunction in each block can be constructed by row-reducing $A_d-\mu_d I$ over its real algebraic number field, taking a nonzero null vector, and using a nonzero real or imaginary part of the resulting basis expansion. Normalize this real eigenfunction to unit $L^2$ norm before applying the weights above. It follows that
$$
 \boxed{\ \omega(\pi/3,\delta)^2=
  a_{11}+(a_{10}-a_{11})\frac{\delta^2-b_{11}}{b_{10}-b_{11}}
   =\alpha+\beta\delta^2.\ }
$$
Here $\mu_{10}$ and $\mu_{11}$ are specified exactly as the least roots of $\det(A_d-zI)$. Numerically, $0.0076358<\alpha<0.0076359$ and $1357.74<\beta<1357.75$. The verifier encloses $\sqrt{b_{11}}$ between 0.000680 and 0.000681 and $\sqrt{b_{10}}$ between 0.001319 and 0.001320.

The same value is the minimax error for arbitrary reconstructions. Opposite perturbations $\pm f$ at the optimum can both produce the zero measurement with admissible errors, giving the lower bound. For the upper bound choose the unique minimizer $\widehat f$ of $\alpha\|z\|_{H_Z^1}^2+\beta\|\mathcal R_\Phi z-y\|^2$ at measured data $y$. Existence and uniqueness follow from coercivity and strict convexity on the energy Hilbert space. If $y=\mathcal R_\Phi f+\eta$, the normal equation and the upper-bound quadratic form give
$$
 \|\widehat f-f\|_2^2\le\alpha\|\widehat f-f\|_{H_Z^1}^2+
 \beta\|\mathcal R_\Phi(\widehat f-f)\|^2
 \le\alpha\|f\|_{H_Z^1}^2+\beta\|\eta\|^2\le\alpha+\beta\delta^2 .
$$

## Full-angle comparison

At $\Phi=\pi/2$ the matrices $G_d$ are scalar and $b_d=2\pi/d^3$. Now $a_d=(b_d/(2\pi))^{2/3}$. This function of $b$ is increasing and strictly concave. The line through two consecutive points of its graph lies above every other discrete point, including the origin (by concavity outside the consecutive interval). Its positive slope and positive intercept give the same two-constraint bound. With $b_{185}<10^{-6}<b_{184}$, the exact full-angle formula is the displayed boxed expression with dimensions $184,185$ instead of $10,11$ and the full-angle $b_d$. This gives full-angle error approximately $0.00541924086124$. The verifier checks the ratio against the stated 17.49960 and 17.49961 bounds with exact rational inequalities.

## Arithmetic and replay

Run `python3 -I run.py` with assertions enabled. The program uses only the Python standard library.

For each $1\le d\le11$, multiply $A_d$ by the positive least common multiple of the entry denominators. To test a rational shift $z=p/q$, form the symmetric integer matrix proportional to $A_d-zI$. Strict positive definiteness is equivalent to all leading principal minors being positive. Fraction-free symmetric elimination computes each such minor as its successive pivot. Its update is $(p_k m_{ij}-m_{ki}m_{kj})/p_{k-1}$, with initial divisor one; this is the determinant identity for bordered minors. The code verifies exact division and stops at the first nonpositive pivot. Thus a positive result means $z<\mu_d$, and a nonpositive result means $z\ge\mu_d$. The two endpoint tests establish the initial bracket and 150 bisections refine it.

The alternating arctangent series, with adjacent partial sums bounding its value, and Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ enclose $\pi$. An integer square root on a dyadic grid encloses $\sqrt3$. All remaining interval products, sums and reciprocals use exact rational endpoints, including the divisions in the formula for the optimum. The final integer square roots give decimal endpoints rounded outward. The higher-degree proof uses only positivity and the verified intercept bound.
