# Certificate for the three-layer Maxwell cylinder

The enclosure is **2.59666 < Upsilon < 2.59731**. Running `python3 -I run.py` with Python 3.12 and NumPy replays the calculation. The relative width is below 0.026%. At equal integer cutoffs 40, 64 and 96, the collective squared-norm tails from (2)–(3) are respectively below 0.00024, 1.7 × 10⁻¹² and 8 × 10⁻²⁴. These are error bounds for the squared observable. The local one-core Python 3.12 replay enclosed Upsilon between 2.596669 and 2.597301 by outward rounding to millionths. The slightly wider claimed endpoints allow for variation in interval overestimation on another binary64 platform.

The quantity here is the dimensionless Upsilon in [Left to Solve physics proposal 154031](https://github.com/lefttosolve2/open-math-agents/pull/154031). Coordinates are divided by the outer radius and b = omega R3 B. The squared Hilbert norm of a field is the integral of w |E|² throughout the cylinder, with w = sigma/sigma3. The signal is (b_x − i b_y)/2 at radius 8/15, azimuth zero and axial position zero. The reciprocal receive-field formulation for a cylindrical phantom was developed by [Ocali and Atalar](https://doi.org/10.1002/mrm.1910390317) and [Lattanzi and Sodickson](https://pmc.ncbi.nlm.nih.gov/articles/PMC3374920/). The radii and materials here are those of the proposal. The proposal author links a separate evidence package. Its interval and method could not be compared when this calculation was prepared because the linked repository returned HTTP 404.

## A collective bound on the two infinite tails

Write K_j = alpha_j + i beta_j for the complex **squared** wavenumber, so curl E = i b and curl b = −i K E. Denote the last layer's value by K_o. The identities div b = 0 and curl(K⁻¹ curl b) = b hold distributionally across the two interfaces. The first follows from curl E = i b. The second follows from continuity of tangential E and b. In particular, no smooth-coefficient continuation across a material jump is needed.

All norms in this section are unweighted Cartesian volume norms unless subscripted. A real radial Lipschitz cutoff chi, supported in the cylinder of radius R < 1 and constant on r ≤ a = 17/30, has its gradient in the outer medium. Test the magnetic equation with chi² b and multiply by K_o. With v = chi b and g = grad chi × b, the integrand on the left is (K_o/K_j)(curl v − g)·(curl v + g)*. On the support of g the coefficient is exactly one. Taking real parts gives

    ∫ Re(K_o/K_j) |curl v|² = alpha_o ||v||² + ||g||².

For these materials Re(K_o/K_j) ≥ 1 and alpha_o < 2. As div v = grad chi · b, Plancherel's curl–div identity for the zero extension to space gives

    ||grad v||² ≤ 2 ||v||² + || |grad chi| b ||².                 (1)

The identity yields v in H¹ directly from its curl and divergence. The integrations on the infinite cylinder follow by truncating in the axial coordinate and passing to the limit. Local square integrability of b on every strictly smaller cylinder follows first from the electric estimate below, starting with compact axial cutoffs.

On fields supported spectrally in the union |m| > P or |q| > P, the reverse estimate ||grad v||² ≥ P² ||v||² holds. Multiplication by a radial cutoff preserves this subspace. Axial Fourier derivatives give |q|. For the angular derivatives the Cartesian circular components v_x ± i v_y have orbital indices m ± 1, and v_z has index m. Since P is integral and r ≤ 1, each of the angularly omitted modes satisfies the bound in all three components. Taking the circular basis before summation ensures orthogonality even when adjacent cylindrical indices occur in a Cartesian component.

Choose chi = exp(s(R−max(r,a)))−1 for r ≤ R, and zero otherwise. Its derivative has magnitude at most s(chi+1) in a < r < R. For eta > 0 take s = sqrt(P²−2)/(1+eta). Applying (1) and the triangle inequality gives

    ||b||_{r≤a} ≤ ||b||_{r<R} / [eta (exp(s(R−a))−1)].          (2)

To bound the right side, take an electric cutoff xi equal to one on r ≤ R and decreasing linearly to zero at r = 1. Testing curl curl E = K E against xi² E gives

    ||curl(xi E)||² = ∫ alpha_j xi² |E|² + ||grad xi × E||².

Here alpha_j/w_j < 4 everywhere. The gradient lies in the outer medium where w = 1, whence

    ||b||_{r<R} ≤ (sqrt(4+(1−R)⁻²) + (1−R)⁻¹) ||E||_w.        (3)

One can first take the cutoff to zero a little before r = 1, then let the endpoint increase to 1. This avoids any assumption of a boundary trace on the outer cylinder.

Finally, on the open ball of radius d = 1/30 centered at the target, each Cartesian magnetic component solves the scalar Helmholtz equation with squared wavenumber K_2. Its spherical average at radius t is its center value multiplied by sinc(sqrt(K_2)t), as follows from the radial mean ODE. The volume mean multiplier has modulus at least h = 1−u/[6(1−u/20)], u=|K_2|d². Indeed consecutive absolute terms in the sinc series, after the first nonconstant term, have ratio at most u/20. The endpoint of the ball touching each adjoining material has zero measure. Cauchy–Schwarz and the norm 1/sqrt(2) of the circular signal give a squared evaluation bound 1/(2 h² vol(B_d)) times ||b||² on the ball. Combine with (2) and (3) for the squared norm of the entire omitted evaluation functional. Modal orthogonality makes this the additive remainder in Upsilon², with no counting of modes and no additional Fourier normalization.

## Finite modes and their radial fields

Use azimuthal factors exp(i m phi), axial factors exp(i q z), and the proposal's radial dissipation convention. If J(m,q) is the squared norm of the radial evaluation functional in one sector, then Upsilon² = (1/(2 pi²)) sum_m int_0^infty J(m,q) dq. The coefficient includes both signs of axial frequency. The code pairs the angular indices +m and −m only for m > 0.

Write u = E_z, h = b_z, w = r u', v = r h' in a constant layer, and D_j = K_j−q². Both axial functions obey the Bessel equation

    (r u')' = (m²/r − D_j r) u.

The transverse traces with w,v in this convention satisfy

    r E_r   = ( i q w − m h)/D_j,
    r E_phi = (−q m u − i v)/D_j,
    r b_r   = ( K_j m u + i q v)/D_j,
    r b_phi = (−q m h + i K_j w)/D_j.

These signs follow directly from the two curl equations. The two regular axial seeds on r ≤ 1/2 have either u or h equal to the regular Bessel solution, with the other set to zero. At r = 1/2, omitting the common, nonzero constant (1/2)^|m|, the seed and its scaled derivative are sums of terms T_n and (|m|+2n)T_n, starting at T_0 = 1 and using T_n/T_(n−1) = −D_0/[16 n(n+|m|)]. The two columns span the regular sector. For real q every D_j has positive imaginary part.

For conditioning, multiply **both physical seeds** by D_0 D_1 D_2. In layer j store axial fields divided by the remaining product D_j ... D_2, using indices 0,1,2 from the center out. Continuity of axial fields and both tangential traces gives, on changing from old layer o to new layer n,

    u_new = D_o u_old,       h_new = D_o h_old,
    w_new = (D_n K_o w_old + i q m (K_n−K_o) h_old)/K_n,
    v_new = D_n v_old − i q m (K_n−K_o) u_old.

Substitute into the transverse expressions to recover actual physical fields. Thus the propagation contains no division by q²−K_j near the material wavenumbers. Reflection of the azimuth interchanges the two circular measurements. More explicitly, the change m to −m and h,v to −h,−v maps b_r to −b_r and b_phi to b_phi, with the same dissipation and a sign change in the second seed. Summing evaluation norms for (b_r ± i b_phi)/2 at positive m therefore accounts for both signs. At m=0 only the requested measurement is used.

For any two physical columns let G be their positive definite radial resistance matrix. The divergence of E_l × conjugate(b_i) and the conjugate of the reversed expression, summed and integrated over one radial cross section, gives the exact surface formula at r=1

    G_il = −[F_il + conjugate(F_li)]/(2 beta_o),
    F_il = E_phi,l conjugate(b_z,i) − E_z,l conjugate(b_phi,i).

The axial and azimuthal derivative terms cancel in a single common Fourier sector. The inward mean flux equals the positive electric dissipation, since beta_j = beta_o w_j. All internal boundary terms cancel by tangential continuity, and the regular core has zero limiting radial flux at the origin.

An independent lower matrix for G is obtained by Jensen's inequality. On every radial panel [r,r+dr] in cartilage and muscle take the mean row of each component of rE. Add their conjugate outer products with the weight w dr/(r+dr). This is a matrix lower bound for the exact integral for every complex linear combination of columns. Omitting the core keeps it a lower bound. Its use can sharpen an upper bound on J and does not enter lower bounds on J.

For the signal row (A,B) and any of these Gram matrices [[a,b],[b*,d]], the quotient is

    J = [d |A|² + a |B|² − 2 Re(A b B*)] / (ad−|b|²).

With the exact surface matrix this is equality. With the Jensen lower matrix it gives an upper bound wherever the computed matrix is certified positive definite.

## A radial trace for the intermediate frequency panels

For a single sector and any lower bound p on sqrt(q² + max(|m|−1,0)²), apply (1) with chi as in (2). The same calculation gives ||chi b|| ≤ ||b||_(r<R)/eta and ||grad(chi b)|| ≤ p ||b||_(r<R)/eta. Indeed the right-hand side of (1) is at most [2+s²(1+eta)²] ||b||_(r<R)²/eta² = p² ||b||_(r<R)²/eta². Use the radial measure r dr throughout this argument after separation. For v supported inside r<R, the one-sided trace inequality

    |v(r0)|² ≤ (2/r0) ||v||_(r dr) ||partial_r v||_(r dr)

follows by integrating the derivative of |v|² from r0 to R. The circular observation contributes another factor 1/2. If B(p) is the right side of (2) combined with (3), divided by ||E||_w, then J(m,q) ≤ p B(p)²/r0 for every point in this panel. On each unit panel j ≤ q ≤ j+1 outside the cutoff 40 box, take p = floor(sqrt(j² + max(|m|−1,0)²)). Summing rational upper rectangles through the cutoff 64 and adding the collective remainder outside 64 gives an upper bound of 0.000028 for the total squared contribution outside cutoff 40. Cartesian angular components can be treated as circular components here as in (1).

## Enclosing radial propagation and axial integration

The program checks that its rectangular angular and axial groups cover the finite box exactly once. It sets 32 to 1024 uniform dyadic axial subdivisions per unit interval according to frequency. The finite integration uses all |m| ≤ 40 and 0 ≤ q ≤ 40. Each axial panel is represented by q = q_center + y halfwidth, with −1 ≤ y ≤ 1 and dyadic endpoints. An intermediate scalar is stored as a complex affine polynomial c + d y with a uniform disk error e. Addition propagates all three quantities. In a product, the discarded quadratic coefficient contributes |d_1 d_2| to the error, and the two prior errors contribute (|c_1|+|d_1|+e_1)e_2 + (|c_2|+|d_2|)e_1. For inversion on a disk separated from zero, put a=|c| and h=|d|+e. The new center and slope are 1/c and −d/c². The error is at most [e+h²/(a−h)]/a², by the geometric remainder. Complex conjugation preserves the real parameter y.

The core recurrence is summed through n=56. At q≤40 every subsequent successive absolute term ratio is below 1/30, so the function tail costs at most |T_56|/20 and the derivative tail at most (|m|+116)|T_56|/20.

Each outer radial panel starts at radius r and ends at r+dr. Set s=dr/r, t=(radius−r)/dr and L=max(1,ceil(sqrt(m²+q_center²))). For the axial function and its derivative, propagate U(t) and V(t)=(radius) U'(radius)/L. In the coordinate t they satisfy

    (1+s t) U_t = s L V,
    (1+s t) V_t = s [m² + (q²−K_j) r² (1+s t)²] U/L.

Equating coefficients produces the recurrence in the verifier. It computes the value at t=1 and panel means using the exact integrals of each t^k and t^(k+1). On the complex t-circle of radius 4, Gronwall along each radius bounds the infinity norm of (U,V) by exp(F) times its starting norm, where

    F = 4s/(1−4s) max(L, [m²+(q_max²+4)r²(1+4s)²]/L).

Here |K_j|<4. The panel sizes ensure 4s<1, and the verifier checks F<20. Taylor's coefficient bounds on this disk give a uniform real-panel tail at most exp(F)/(3·4^26) times the starting norm after order 26. This also bounds each of the integrated remainders. A power of two majorizes exp(F) using log(2)>2/3. The inner annulus is split at radii k/120 for k=60,62,64,66,68, including the observation at k=64. The outer annulus uses k=68,72,...,120.

The real numerator and determinant of the sector quotient retain their common y through all products. A positive determinant lower bound permits division. If n(y) = n0+n1 y plus an error and d(y) = d0+d1 y plus an error, choose g0=n0/d0 and g1=(n1−d1 g0)/d0. Enclose the residual n(y)−d(y)(g0+g1 y), including its constant and linear floating-point residuals, the quadratic term d1 g1 y², and both input remainders. Dividing its bound by the positive minimum of d(y) bounds the distance from the linear polynomial g0+g1 y. Its average over the symmetric panel is exactly g0. This provides a quadrature enclosure with no unestimated sampling error. Each panel also gets the direct quotient bounds. Either valid upper bound may be used independently, and either valid lower bound from the surface formula may be used independently.

The floating-point operations implement outward-padded disk arithmetic with binary64 unit roundoff 2⁻⁵³. The verifier checks the format and traps overflow, invalid operations and division by zero. For each fixed elementary expression it expands its error majorant by 2⁻⁴⁵ relative and 2⁻⁴⁶⁰ absolute. This relative factor is 256 unit roundoffs. A complex product costs two products and an addition in each coordinate, so its absolute error is below six unit roundoffs times the product of the Euclidean moduli. The reciprocal center uses the explicit conjugate divided by the squared modulus, with divisors larger than 10⁻⁶⁰ in modulus. The modulus uses the two real squares, sum and square root with an outward pad for bounding; the absolute pad exceeds the possible square-root error from underflow of a squared coordinate. Longer expressions use individually padded affine operations. The final axial rectangle sums round each bound out to a dyadic integer before addition, and the Fourier factor and total are handled with exact fractions. Machin's identity and alternating arctangent series bracket pi. Positive exponential Taylor sums and outward integer square roots suffice for all tail calculations.

## Independent numerical cross-check

As a separate check on signs, transmission and normalization, a second implementation integrated the four continuous physical traces (E_z, b_z, r E_phi, r b_phi) directly by fourth-order Runge–Kutta, accumulating the electric volume dissipation along the way. Both signs of m were computed separately for |m| ≤ 24, without the azimuthal reflection shortcut. The estimates for 0 ≤ q < 24 were 2.5969838869 and 2.5969837737 at axial mesh widths 1/8 and 1/16 respectively, with the radial resolution doubled. The maximum discrepancy between the independent volume integrals and the surface flux, scaled by max(1, the absolute volume entry), fell from 2.14 × 10⁻⁵ to 1.43 × 10⁻⁶. These are numerical cross-checks. The enclosure relies on the outward spectral quadrature and infinite-tail proof above.
