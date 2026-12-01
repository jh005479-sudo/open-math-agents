# Deterministic evaluation and error bounds

Let x=1/τ and denote the same probability by p(x)=P(1/x), extended by p(0)=0. Write q=n−s, c=n−m and L=min(q,2(q−c)+1). Every term in (2) has ell=q−k≤L. The integrand for p′(x) is the right side of (2) divided by x².

For 0≤a≤l let A(l,a) be the integral of the product of a distinct coordinates u_i over the positive l-orthant with weight exp[−(Σu_i²+x(Σu_i)²)/2]. A(0,0)=1. Write S_u=Σu_i. Integrating first derivatives of this weight against monomials gives
    
    2(1+lx) A'(l,0) = −l A(l,0) − l(l−1) A(l−2,0)/(1+(l−1)x),
    (1+lx) A(l,a+1) = (1+ax) A(l−1,a) − a x A(l,a−1).                         (5)

Here the derivative is with respect to x. The initial values are A(l,0)(0)=(π/2)^(l/2). For the first formula differentiate under the integral to insert −S_u²/2. Summing l coordinate integrations by parts yields (1+lx)∫S_u²=l A(l,0)+l∫_{l−1} S_u, and the second integral equals (l−1) A(l−2,0)/(1+(l−1)x). For the second formula use the derivative w.r.t. an unmarked coordinate of the monomial times the weight, then sum over all coordinates to eliminate S_u. Boundary terms occur precisely where a coordinate has exponent zero.

For convenience write M(l,a) for the moment with one coordinate squared, a other coordinates to power one, the rest power zero. For a≥0 and a+1≤l, integration by parts in the squared coordinate gives

    M(l,a)=[(1+(l−a−1)x) A(l,a)−(l−a−1)x A(l−1,a+1)]/(1+lx).                    (6)

For the derivation, start with a monomial having a+1 distinct coordinates to power one and differentiate in the chosen coordinate. The resulting identity subtracts x times the S_u moment of the initial monomial; this moment equals [(a+1)A(l,a)+(l−a−1)A(l−1,a+1)]/(1+lx) by the summed integration by parts. Let a=l−j, B=1+lx and beta=(j−1)x/B. Set

    O=2 A(l,a+1) + a M(l,a−1) + (j−1) M(l−1,a),
    C=(a+2) A(l,a+1)+(j−2) A(l−1,a+2)  (used only at j≥3).

Every term multiplied by zero is omitted, including dimension-zero edge cases. Substitution u_i=√2 r_i in U and expansion of the squared sum give

    U=2^((j−3)/2) × (j/B) [(1−beta) O + beta C].                                (7)

Indeed the diagonal part has one squared marked coordinate times the old unmarked product, while the off-diagonal part marks two former zero exponents. Inserting S_u in each expression and summing coordinate integrations by parts yields O/B and C/B respectively.

For nested suffixes define V_l=1/(1+lx), W_l=(q−l)! x^(q−l)∏_{i=l}^q V_i, and H(l,d)=h_d(V_l,…,V_q). Here h_d is the complete homogeneous symmetric polynomial. Both W and H propagate with nonnegative operations,

    W_q=V_q,     W_l=(q−l)x V_l W_(l+1),
    H(l,d)=H(l+1,d)+V_l H(l,d−1).

Together the rational scale factor in (2), divided by x², is B² W_l H(l,d) x^(d−1). This implementation avoids alternating sums in D. Differentiating k!/[T(T+1)…(T+k)] d times proves the homogeneous-polynomial identity for D by the product rule.

## Why the quadrature encloses the exact probability

The entire certificate uses integer endpoints on a fixed binary lattice and rounds every dependent operation outward. The ordinary square roots use integer square roots. The constant π comes from Machin's identity with alternating arctangent remainder bounds.

For propagating (5) between successive nodes a,b, set h=b−a and work in y=(x−a)/h. The series coefficients for A(l,0) satisfy

    b_(l,t+1)=−lh [(2t+1)b_(l,t)+(l−1) f_t]/[2(t+1)(1+la)],

where f_t are coefficients of A(l−2,0)/(1+(l−1)x). These are obtained by linear division without numerical differentiation. On |x−a|≤R=a+1/(2L), one has Re x≥−1/(2L). Since S_u²≤l Σu_i², the integral defining A(l,0) is analytic on a larger region around this disk and has modulus at most (√π)^l≤2^L there. Dominated differentiation justifies analyticity. The Taylor tail beyond degree t at b is therefore at most 2^L r^(t+1)/(1−r), r=h/R. The certificate rounds r upwards, divides a long interval before taking a Taylor step, and selects the degree until this error meets its local precision goal. The incoming intervals, numerical operations and added Taylor tails are all propagated.

The probability satisfies a separate complex bound without cancellations of the summands in (2). At Re z>0, p(z)=E int_Z (z/π)^c exp(−z||y||²)dy and |p(z)|≤(|z|/Re z)^c, by enlarging to all of C^c. On a disk centered at positive b of radius R<b this gives |p|≤(1−(R/b)²)^(−c/2), by the tangent from the origin to that disk. This is an analytic continuation of the real probability by Gaussian domination. A disk near zero is also permitted. Write T_F=||G||_F², distributed as Gamma(cq,1), so Z is contained in a radius √(q T_F) Euclidean ball in real dimension 2c. For q|z|<1 the volume and gamma moment give

    |p(z)| ≤ (q|z|)^c binom(cq+c−1,c) (1−q|z|)^(−cq−c).

This bound also gives analytic continuation, by compact subdisk domination. If |z|≤(7/2)δ with δ=1/[16q(q+1)], then (q+1)q|z|≤7/32<1/4, binom(cq+c−1,c)≤[3(q+1)]^c and (1−q|z|)^(q+1)≥1−q(q+1)|z|≥3/4. Thus |p(z)|≤1 on this first disk.

Initially split [0,1/s] at δ,2δ,4δ,…, clipping the last endpoint. One can omit any prefix [0,a] for which K a^c is below the stated budget: K=E Vol(Z)/π^c, so 0≤p(a)≤K a^c. To compute K, use the coefficient of x^(c−1) in the positive flux (2), divided by c. In its evaluation at zero the points V_i equal 1, W_l/x^(q−l)=(q−l)!, and H(l,d)=binom(c,d). Equivalently p(x)/x^c→K by dominated convergence; the Gaussian body's volume has finite expectation because of the Frobenius bound.

For a remaining panel [a,b] of length A and midpoint t take R=3δ when a=0 and R=3t/4 otherwise. The preceding bounds yield M=2^c on the first disk, and M=(16/7)^ceil(c/2) on all others. With r=A/(2R) < 1, Cauchy's estimate on p bounds the tail of the Taylor polynomial of p′ of degree 2N−1 uniformly by

    (M/R) r^(2N) [(2N+1)/(1−r)+r/(1−r)²].

N-point Gauss–Legendre quadrature is exact on this polynomial and has positive weights totaling the panel length. The resulting panel error is at most twice the displayed bound times A. The verifier selects N by summing these explicit panel bounds. It proves there is a Legendre root in each of N disjoint rational brackets by exact-directed opposite signs. These account for every root of its degree-N polynomial. Floating-point cosine values are only initial guesses for the brackets and never enter the certified enclosure. At a root z, the quadrature weight on [−1,1] equals 2(1−z²)/[N² P_(N−1)(z)²]. Outward interval evaluations give weight intervals. The verifier evaluates p′ at each rational bracket midpoint. For any real point x in [0,1/s], use a complex disk of radius δ centered at x to get |p″(x)|≤2·2^c/δ². For x≥2δ use the right half-plane estimate; for x<2δ use the Frobenius bound. Thus a Legendre bracket of radius ε shifts the final integral by at most (2·2^c/δ²) ε/s², including the affine rescaling and total weight. This error, the omitted prefix and the polynomial remainder are added to the arithmetic enclosure.
