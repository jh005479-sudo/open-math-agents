# Fixed-signal basis pursuit with genuinely complex Gaussian measurements

With 64 independent complex Gaussian measurements, a fixed signal with 22 nonzero complex coordinates out of 256 is uniquely recovered by complex basis pursuit with probability **between 0.577045255 and 0.577045256**. Counting each complex equation as two real equations, 128 independently sampled real Gaussian equations on the same 512 real coordinates give probability between 0.549615827 and 0.549615828. This finite difference is between 2.7429427 and 2.7429429 percentage points. [Earlier real-Haar calculation](https://github.com/jh005479-sudo/open-math-agents/tree/f92ccda9e50cdce8d94fa3f1c9db36858b5b4b57/research-previews/physics/complex-block-recovery-probabilities)

The formula below gives the finite probability for arbitrary sample counts under the complex Gaussian model. Both columns in the table use the complex ℓ₁ penalty on the same fixed support, magnitudes and phases. A complex row couples its two real equations by complex linearity. An independent pair of real rows has a different kernel distribution.

| Complex coordinates | Nonzero coordinates | Complex equations | Complex-Gaussian probability | Twice as many independent real equations |
|---:|---:|---:|---:|---:|
| 32 | 3 | 8 | [0.540994998, 0.540994999] | [0.463551436, 0.463551437] |
| 64 | 6 | 16 | [0.447121493, 0.447121494] | [0.393082412, 0.393082413] |
| 128 | 11 | 32 | [0.593436499, 0.593436500] | [0.554894204, 0.554894205] |
| 256 | 22 | 64 | [0.577045255, 0.577045256] | [0.549615827, 0.549615828] |

At 32 coordinates and quarter sampling, the **largest support with at least 50% unique recovery is three under genuinely complex Gaussian rows and two under independent real Gaussian rows**. The complex probability at four nonzeros lies in [0.149553128, 0.149553129]. The real probability at two nonzeros lies in [0.892718054, 0.892718055]. For monotonicity choose the equal-amplitude nested signals $x_s$ with ones in the first $s$ positions. For any feasible displacement $h$, adding a unit coordinate to $x_s$ replaces the term $|h_{s+1}|$ in the norm change by $|1+h_{s+1}|-1$, which can only decrease it by the triangle inequality. Every witness to failure at $s$ remains a witness at $s+1$ for the same matrix. The invariant Gaussian laws and the phase-only certificate condition extend these support-count statements to each fixed signal with the given sparsity.

The proposal asks for a certified *limiting threshold*. Its author supplied a certificate, and Alireza Karimi independently sharpened the asymptotic enclosure to 41 decimal places. The table instead gives probabilities at a prescribed finite size. Yang, Zhang and Xie proved that the realification of a complex Gaussian kernel is not a real Haar plane and compared empirical transitions for these models in Proposition 1 and Figure 3. Maleki, Anitori, Yang and Baraniuk treated the asymptotic complex Gaussian model by approximate message passing. Stojnic derived finite block-recovery results with a real Gaussian matrix. Monajemi and Donoho studied the distinct finite-size effects under anisotropic sampling for MRI. The calculations here assume independent Gaussian rows and a noiseless fixed signal. They do not model a clinical Fourier measurement or imply a comparison in every finite dimension. [Proposal and Karimi’s calculation](https://github.com/lefttosolve2/open-math-agents/pull/152509#issuecomment-7286856794), [Yang–Zhang–Xie](https://arxiv.org/abs/1109.2275), [Maleki et al.](https://arxiv.org/abs/1108.0477), [Stojnic](https://arxiv.org/abs/1612.06516), [Monajemi–Donoho](https://academic.oup.com/imaiai/article/8/3/531/5183349).

## Finite probability formula

Fix a signal with $s$ nonzero complex coordinates out of $n$ and minimize the sum of coordinate moduli subject to $m$ complex equations. Matrix entries are independent with density $\pi^{-1}\exp(-|z|^2)$ on the plane. Assume $1\le s\le m<n$, and put $q=n-s$, $c=n-m$. The zero signal is recovered surely, as is any signal when $m\ge n$. For $0\le m<s$, the probability is zero since the fixed active phase vector almost surely lies outside the $m$-dimensional row space on its support.

For a continuous parameter $\tau>0$ define $P(\tau)$ below. For each integer $k$ from $\max(0,2c-1-q)$ through $c-1$ set $d=c-k$, $\ell=q-k$, $j=2d-1$ and $T=\tau+\ell$. Let $r_1,\ldots,r_\ell$ be independent with density $2r e^{-r^2}$ on the positive axis and set $S=\sum r_i$. Write

$$
U_{\ell,j}(\tau)=\mathbb E\left[
 \frac{S e^{-S^2/\tau}}{\prod_{i=1}^j r_i}
 \left(\left(1-\frac jT\right)\sum_{i=1}^j r_i^2+
             \frac{(\sum_{i=1}^j r_i)^2}{T}\right)\right],
\qquad
D_{k,d+1}(T)=\sum_{i=0}^{k}\frac{(-1)^i\binom ki}{(T+i)^{d+1}}.
$$

Then the probability of unique recovery equals

$$
 P(s)=\int_s^\infty \sum_k
 \binom qk\binom\ell j \frac{(j-1)!}{(d-1)!2^{j-1}}
 \frac{T^2}{\tau^2}D_{k,d+1}(T) U_{\ell,j}(\tau)\,d\tau. \tag{2}
$$

Every summand is positive. Indeed $d! D_{k,d+1}(T)$ is the integral of $t^d e^{-Tt}(1-e^{-t})^k$ for $t>0$. The verifier evaluates an equivalent positive recurrence. The largest moment dimension is $\min(q,2(m-s)+1)$.

## Dual certificate and Gaussian boundary integral

Let $A_S$ denote the active columns and $d_i=x_i/|x_i|$ the active phases. A certificate $A_S^*v=d$ with $|a_j^*v|<1$ off support gives uniqueness because the directional derivative is strictly positive along every nonzero feasible displacement because $A_S$ has full column rank almost surely. Conversely optimality requires a certificate with weak inequalities by the subgradient condition for convex minimization on an affine subspace. The norm is continuous everywhere.

Apply a unitary change of basis to the *dual equations* on the support so the target is $\sqrt s e_1$. Given the last $s-1$ transformed columns, the remaining active column and all $q$ inactive columns project to independent standard complex Gaussian vectors in their common $(m-s+1)$-dimensional orthogonal complement. Their adjoint applied to $v$ has as its range a Haar complex $(m-s+1)$-plane in $\mathbb C^{q+1}$. This plane is equivalently the kernel of an independent $c$ by $(q+1)$ circular Gaussian matrix $[g_0,G]$. A weak certificate exists exactly when $-\sqrt s g_0$ belongs to $Z=G(\mathbb D^q)$, a sum of $q$ complex disks in $\mathbb C^c$. Strict feasibility means membership in the interior. Every interior point can be scaled outwards a little while remaining in the convex body, then its preimage scaled back into the open polydisk. $G$ is surjective almost surely, and its image of the open polydisk is open. The independent $g_0$ has a density, so it hits the boundary with probability zero. Thus the desired probability is $P(s)$ with

$$
 P(\tau)=\mathbb E\int_Z (\pi\tau)^{-c}e^{-\|y\|^2/\tau}\,dy.
$$

It tends to zero at infinity by dominated convergence. Differentiating the Gaussian density and applying divergence on the convex body gives

$$
 -P'(\tau)=\frac1{2\tau}\,\mathbb E\int_{\partial Z}
      \operatorname{Re}\langle y,u\rangle(\pi\tau)^{-c}e^{-\|y\|^2/\tau}\,dA(y). \tag{1}
$$

Here $u$ is the outward unit normal, defined at surface-almost-every boundary point. The Gaussian derivative is dominated in $L^1$ on compact positive $\tau$ intervals. Minkowski sums of complex disks are known as complex zonotopes. The calculation of their averaged Gaussian boundary integral follows. [Complex zonotopes and their disk generators](https://doi.org/10.1007/s00493-025-00195-7).

## Boundary parametrization


Use the Hermitian product $\langle u,v\rangle=u^*v$, conjugate-linear in its first argument, and the real Euclidean product $\operatorname{Re}(u^*v)$. Almost surely every set of at most $c$ generator columns is complex-linearly independent. Fix the index set $B=\{i:u^*g_i=0\}$ of size $k<c$. Put $L=\operatorname{span}_{\mathbb C}\{g_i:i\in B\}$ and $E=L^\perp$. Run through all unit $u\in E$ having nonzero pairings with every column outside $B$, and all $\xi\in\mathbb D^k$. The exposed face points are

    y(u,ξ)=G_B ξ + Σ_{i outside B} b_i,     b_i=g_i conj(u^*g_i)/|u^*g_i| .

All boundary points have a supporting normal and arise this way. Relative boundaries |ξ_b|=1 have zero surface measure, by a countable smooth parametrization of dimension ≤2c−2 away from the excluded pairings. The maps on the remaining pieces are smooth. Their joint dimension is (2d−1)+2k=2c−1. A convex body has a unique outward supporting normal at surface-almost-every boundary point. This follows as well by locally writing its boundary as a Lipschitz graph and differentiating almost everywhere. At each such point the unique normal determines the exact perpendicular set $B$, and independence of its columns makes $\xi$ unique. The area formula therefore counts the regular image with multiplicity one. The images of rank-deficient patches have zero surface area by the same formula. A countable exhaustion bounded away from excluded zero pairings makes each chart locally Lipschitz and covers its whole domain. Given $u$, $\operatorname{Re}(u^*y)=S$. [Schneider, §2.2](https://doi.org/10.1017/CBO9781139003858), [Federer, area formula 3.2.3](https://doi.org/10.1007/978-3-642-62010-2).

The differential in ξ fills L with real volume multiplier det(G_B^*G_B). Project the differential in u to its complement E to remove the mixed blocks. On the real tangent to the sphere in E, with basis i u plus the realification of E∩u^perp_C, the derivative is the restricted real Hessian of Σ|u^*g_i|. Each summand contributes v_i v_i^T/r_i, v_i=projection of i b_i onto this tangent space and r_i=|u^*g_i|. This follows by differentiating the complex modulus, whose real Hessian is the rank-one projector onto its angular direction divided by its modulus. Its first column coordinate is r_i. The resulting tangent area Jacobian is det(G_B^*G_B) det(Σ v_iv_i^T/r_i), with nonnegative determinant. In particular j≤l is necessary for positive area.

## Gaussian averages and normalization

Condition on G_B,u and on the l pairings (or just on their moduli after neutralizing the phases). The components of the b_i perpendicular to the complex u are independent standard circular Gaussians, independent of r. Components along L are independent of components along E∩u^perp_C. The directional Gaussian weight supplies exp(−S²/τ). Along L, averaging exp(−||G_B ξ+Σ b_i,L||²/τ) gives (τ/T)^k exp(−||G_B ξ||²/T). Along E∩u^perp_C the analogous weight contributes (τ/T)^(d−1), leaving d−1 independent complex rows of covariance I−11^T/T across the l columns. Multiplication of these rows by i does not change their circular joint law. In real coordinates this gives j−1 independent rows of covariance (I−11^T/T)/2; the top row is r.

For the L part, multiplying the original c independent standard complex Gaussian rows of G_B by exp(−||G_B ξ||²/T) changes their covariance to (I+ξξ^*/T)^(-1). The normalization is (1+||ξ||²/T)^(-c). The expected complex Gram determinant is c!/(c−k)! times det of this new row covariance, as follows from complex Cauchy–Binet and the Gaussian determinant second moment k!. Consequently the entire ξ integral and G_B expectation give

   π^k c!/(c−k)! int_[0,1]^k (1+(Σ y_i)/T)^(-c−1) dy
       = π^k T^(c+1) D(k,d+1,T).

The squared disc radii y_i have flat area density π dy_i; repeated one-variable integration yields the last equality. The unit sphere in E contributes area 2π^d/(d−1)!. These factors include the k=0 convention with D(0,c+1,T)=T^(-c−1).

Expand the tangent determinant by real Cauchy–Binet over subsets of exactly j indices. For each selected subset the relevant j by j matrix has first row r_J and j−1 Gaussian rows of covariance Σ_J=(I−11^T/T)/2. Its expected squared determinant is

    (j−1)! det(Σ_J) r_J^T Σ_J^(-1) r_J
       = (j−1)!/2^(j−1) [(1−j/T) Σ r_i² + (Σ r_i)²/T].

Indeed whitening the Gaussian rows reduces the squared determinant to (j−1)! times the squared norm of the remaining fixed row, by rotating that row onto a coordinate axis. Divide by ∏ r_i and use symmetry of all subsets. Multiplying by the sphere area, (πτ)^(-c), (τ/T)^(c−1), 1/(2τ) from (1), the ξ factor, and the binomial numbers for B and J proves (2). All sums and integrations in this derivation have nonnegative integrands including the k term because T>l≥j. Singular 1/r_i terms are locally integrable against Rayleigh density.

For c=1 only k=0, j=1 occurs and equation (2) is E[S² exp(−S²/τ)]/τ², the derivative of the independent exact answer P(τ)=1−E exp(−S²/τ).

## Replay

Use Python 3.9 or later with assertions enabled. Run `python3 -I -S -B verify.py` for small cases, and `python3 -I -S -B verify.py 256 22 64` for the largest table entry. The arguments are signal size, support size and number of complex equations. Run `python3 -I -S -B controls.py` for the independent closed-form and radial checks. All numerical enclosures use standard-library integer and rational arithmetic. The largest benchmark used five panels of 72 Gauss–Legendre nodes, 148 seconds and under 17 MB sampled resident memory in an author-side replay. The full formula is a written analytic argument; the programs verify the finite numerical evaluations. [Interval proof](interval-method.md), [two-dimensional controls](two-dimensional-checks.md).

An optional independent floating-point experiment solves individual sampled feasibility problems. Build with `c++ -std=c++17 -O2 monte.cpp -o monte` and run `./monte 32 3 8 12000` or `./monte 256 22 64 6000`. It projects Gaussian columns into the dual affine chart, then seeks a feasible point for an upper bound or a separating dual vector for a lower bound. A maximum-residual margin of $10^{-7}$ is required to classify a draw. At 32 coordinates the author's macOS replay classified 6,436 successes and 5,564 failures with zero undecided. At 256 coordinates it classified 3,376 successes and 2,498 failures, with 126 draws left undecided by the iteration limit. Retaining those draws gives a sample success fraction between 0.56267 (rounded) and 0.58367 (rounded). These sample fractions have ordinary sampling error. The analytic enclosures above use the separate integer verifier. Standard-library Gaussian samplers may differ across platforms.
