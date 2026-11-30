# A stable Newtonian relative equilibrium with nine distinct masses and a saddle in shape space

John W. G. Seamons gave a nine-body counterexample to Moeckel’s conjecture in a public preprint dated 10 September 2026. He exhibited two interlaced squares and a central mass, with two negative shape directions and bounded reduced linearized motion. The preprint is awaiting independent expert review. We independently verify Seamons’s example and give a quantitative extension in which all nine masses are different and can vary independently. The calculations below use fresh implementations. [Seamons’s paper and original certificate](https://doi.org/10.5281/zenodo.22683550)

**Result.** Let the nine mass centers, in body order starting at zero, be

```
150, 0.999993, 1.000014, 0.999985, 1.000009,
0.365025, 0.364982, 0.365016, 0.364977.
```

For every real mass vector within **10⁻¹³ of each of these centers**, there is a collision-free planar Newtonian relative equilibrium. In the rotation gauge and coordinate box specified below it is unique. The shape Hessian has 12 positive and 2 negative eigenvalues. The essential linearized phase-space operator has 28 distinct, purely imaginary eigenvalues, so every essential linearized solution is bounded. The equilibrium has trivial mass-preserving spatial symmetry. At the central vector all masses are rational. This gives a negative answer to Problem 16 even with nine pairwise distinct masses. The conclusion concerns planar linear stability. [Original conjecture, Problems 15–16](https://arxiv.org/abs/1305.3191) · [Left to Solve proposal](https://github.com/lefttosolve2/open-math-agents/pull/147442)

Garrisi, Portaluri and Wu subsequently studied the same interlaced-square family as Seamons. They proved bifurcation of two types of reflection-symmetric equilibria with fixed satellite masses as the central mass varies. Their theorem concerns static bifurcation. Here the satellite masses vary separately, and the full planar essential spectrum is certified throughout a specified mass box. [Garrisi, Portaluri and Wu, Theorem B and its scope](https://arxiv.org/abs/2611.19490v2)

## Equations and the original exact example

Use gravitational constant one, the positive potential $U=\sum_{i<j}m_im_j/|q_i-q_j|$, and moment of inertia $I=\sum_i m_i|q_i|^2$. The mass matrix $M$ has each mass on two consecutive diagonal entries. A centered configuration rotating at angular speed $\sqrt\lambda$ solves $\nabla U(q)=-\lambda Mq$. Dilation by a positive factor $c$ replaces $\lambda$ by $\lambda/c^3$ and leaves the dimensionless linearization and Hessian signature unchanged. Consequently each configuration below may be normalized to $I=1$.

For the symmetric check we use Seamons’s exact parameters $a=177/250$, $\mu=150$. A body of mass $\mu$ sits at the origin. Four unit masses lie at the coordinate unit vectors and their negatives, and masses $b$ at each of $(\pm a,\pm a)$. Put

$$
R=\sqrt2 a,\quad d_\pm=\sqrt{1\pm 2a+2a^2},\quad S=(1+2\sqrt2)/4,
$$

$$
F=2(1-a)/d_-^3+2(1+a)/d_+^3,\qquad
G=(2-1/a)/d_-^3+(2+1/a)/d_+^3.
$$

The common radial acceleration coefficients required by the two rings are $\mu+S+bF$ and $\mu/R^3+bS/R^3+G$. These follow by projecting the inverse-square pair forces onto an axial vertex and a diagonal vertex, respectively. Tangential forces cancel by reflection, the forces at the origin cancel in opposite pairs, and the center of mass is zero. Thus we set

$$
b=\frac{G-S-\mu(1-R^{-3})}{F-S/R^3},\qquad
\lambda=\mu+S+bF .
$$

The verifier encloses the reciprocal, $b>0$ and $\lambda>0$, and uses the exact radical definition. The original archive lists the same coordinates and masses in `witness.json`, SHA-256 `88b258545e0cfd3d21a2fb66b010680ad1f0d6782880bc9748a875675cfd06b3`. The present scripts run without the archive or either original program. The rosette family predates the counterexample. [Seamons, §2](https://doi.org/10.5281/zenodo.22683550) · [Lei and Santoprete, §4](https://doi.org/10.1007/s10569-005-5534-2)

## Existence for distinct masses

Fix $\lambda=1$ to choose the scale and $q_{1,y}=0$, $q_{1,x}>0$ to choose the rotation. In `continue_masses.py`, the nine entries of `start` specify the exact terminating-decimal center $c$ of the position box, in the same order as the masses. Each of the 17 free scalar coordinates varies by at most $r=2\times10^{-8}$. The remaining coordinate is exactly zero.

Write the 18 physical force residuals per unit mass as

$$
F_i=q_i-\sum_{j\ne i}\frac{m_j(q_i-q_j)}{\lambda|q_i-q_j|^3}.
$$

Delete component $(1,y)$ of $F$ to obtain a square system $f_m$ in the 17 free coordinates. For $d=q_i-q_j$ and $s=d\cdot d$, the contribution to the $(i,i)$ derivative block is $m_j(3dd^T/s-I_2)/(\lambda s^{3/2})$ in addition to the identity. Its negative contributes to block $(i,j)$, and interchanging the bodies gives the other two blocks. All squared distances admit positive lower bounds in the computations.

The program constructs a fixed dyadic matrix $Y$ by inverting the rational midpoint Jacobian at the central input and rounding each entry downward. For every mass vector in the given box, every position $x$ in the position box and the vector and induced matrix infinity norms, directed rounding verifies

$$
\|Y f_m(c)\|_\infty<1.543\times10^{-8},\qquad
\|I_{17}-Y Df_m(x)\|_\infty<0.138.
$$

Since $1.543\times10^{-8}+0.138r<r$, the map $x\mapsto x-Yf_m(x)$ takes the closed position box into itself and is a contraction. The second inequality makes $YD f_m(x)$ invertible, so $Y$ is invertible. The unique fixed point in the box solves $f_m=0$. This holds separately for every mass vector in the closed nine-dimensional mass box.

The identity $\sum_i m_i q_i\times F_i=0$ follows by pairing the internal central forces. At the reduced zero it reads $m_1q_{1,x}F_{1,y}=0$, recovering the omitted component. Summing all the mass-weighted vector equations now gives $\sum_i m_i q_i=0$. The checker verifies that all mass intervals are positive and disjoint, and that $(q_1-q_0)\times(q_2-q_0)>0$. A mass-preserving isometry must therefore fix three noncollinear points, forcing it to be the identity.

## Shape and dynamical reductions

Let $J(x,y)=(-y,x)$ on each body. Remove translations, and take position vectors orthogonal to $q,Jq$ in the mass inner product. Thus

$$
V=\{u:\ \sum_i m_i u_i=0,\ \langle Mq,u\rangle=\langle MJq,u\rangle=0\}.
$$

This 14-dimensional space represents the tangent to the inertia sphere modulo rotation. Write $B$ for a basis matrix. On bodies 2 through 8 choose each of the fourteen free Cartesian unit components in turn. Set $u_0=-\sum_{i\ge1}m_i u_i/m_0$. The two remaining constraints determine $u_1$ using rows $m_1(h,k)$ and $m_1(-k,h)$, where $(h,k)=q_1-q_0$. This system is nonsingular throughout the boxes. Define

$$
M_s=B^TMB,\qquad C_s=B^TMJB,\qquad K_s=B^T(M+D^2U/\lambda)B.
$$

Here $M_s$ is positive definite, $C_s$ skew-symmetric, and $\lambda K_s$ is the Hessian of $U$ at fixed inertia on shape space. For the potential term and a pair $i,j$, put $d=q_i-q_j$, $s=d\cdot d$, $u_{ij}=u_i-u_j$, $v_{ij}=v_i-v_j$. The contribution to the bilinear form $D^2U/\lambda$ is

$$
\frac{m_i m_j}{\lambda s^{3/2}}
\left(\frac{3(d\cdot u_{ij})(d\cdot v_{ij})}{s}-u_{ij}\cdot v_{ij}\right).
$$

In time $\tau=\sqrt\lambda\,t$ the rotating equations linearize to $u''+2Ju'-Au=0$, $A=I+M^{-1}D^2U/\lambda$. The mass-self-adjoint $A$ acts by 1 on constant translations, by 3 on $q$ (homogeneity of the gradient), and by 0 on $Jq$ (rotation covariance). These four directions form a $J$-invariant space, so its mass-orthogonal complement $V$ is invariant under both $A$ and $J$. In canonical coordinates the linear map $(u,v)\mapsto(u,M(v+Ju))$ sends $V\times V$ to the symplectic complement of the corresponding translation and homographic position–momentum modes. This follows directly by pairing $u,v,Ju$ with the four removed mass-orthogonal directions. The usual remaining radial oscillation in the homographic subsystem is bounded after rotation and angular-momentum reduction. Indeed on $q,Jq$ with coordinates $(x,y)$, $x''-2y'-3x=0$ and $y''+2x'=0$. Fixing the linearized angular momentum gives $y'+2x=0$, hence $x''+x=0$ and the constant rotational phase is removed. This identifies the stability test used here with reduced planar linear stability. [Asselle, Portaluri and Wu, symmetry reduction](https://arxiv.org/abs/2105.15009)

Substitute a displacement of the form $Bu\exp(-i\omega\tau)$. The reduced Hermitian pencil for real $\omega$ is

$$
H(\omega)=K_s+\omega^2 M_s+2i\omega C_s .
$$

Its determinant is an even real polynomial of degree 28, since transposition changes $\omega$ to $-\omega$ and $M_s$ is positive definite. Both checkers certify the following negative eigenvalue counts, with zero excluded at every endpoint.

| $1000\omega$ | 0 | 8 | 150 | 420 | 530 | 570 | 605 | 690 | 775 | 805 | 840 | 900 | 960 | 990 | 1010 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Negative eigenvalues | 2 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 6 | 5 | 4 | 3 | 2 | 1 | 0 |

Successive determinants have opposite signs. The fourteen open intervals each contain a positive root, and evenness supplies fourteen negative roots. This exhausts the degree and gives simplicity of every root. The corresponding 28 first-order dynamical eigenvalues $-i\omega$ are distinct and purely imaginary. The count at zero also proves that the shape Hessian is a nondegenerate saddle.

## Exact computation and replay

Both scripts enclose scalars on a dyadic grid with denominator $D=2^{112}$. Endpoints are integers, division uses outward reciprocals, and positive square roots use integer square root and outward rounding. Decimal bounds and input coordinates are parsed as rational numbers. The printed floating-point norms are for readability. All pass conditions use integer comparisons.

For a Hermitian matrix $H=A+iL$ the realification has blocks $[A,-L;L,A]$ and doubles all eigenvalue multiplicities. For each scaled real symmetric interval matrix let $P$ be its integer midpoint matrix, and $E$ the maximum absolute-error row sum. The operator-norm bound on the symmetric error gives $P-EI\preceq DH_{\mathrm{real}}\preceq P+EI$. Both integer endpoint matrices are factored by fraction-free elimination. Nonzero successive leading principal minors and the signs of their ratios give their exact inertias. Equal negative counts at both endpoints, together with their nonsingularity, imply the same inertia throughout the enclosure by eigenvalue monotonicity. The shape matrix itself is tested without realification. Each interval calculation for the asymmetric result is uniform over both boxes.

Run with a standard Python 3.12 interpreter, assertions enabled, in this directory.

```sh
python3.12 -B verify.py
python3.12 -B continue_masses.py
```

A single-core replay took 0.71 s and 0.87 s, respectively, with maximum resident sizes of 19.4 MB and 20.4 MB. Both commands use only the Python standard library and need no network connection. This is a computer-assisted mathematical argument submitted for expert review.
