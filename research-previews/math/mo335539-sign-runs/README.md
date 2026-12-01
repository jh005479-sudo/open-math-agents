# Sign runs in two MacMahon products

Richard Stanley asks how long consecutive signs last among the coefficients of \(\prod_{m\ge1}(1-q^m)^{f(m)}\), counting zero as positive. For his example \(f(m)=m\), write \(b_k\) for the length of the \(k\)-th run. We obtain
\[
 b_k\sim \frac32\left(\frac{\pi}{\kappa}\right)^{3/2}\sqrt{k},
 \qquad \kappa=\frac{3\sqrt3}{4}(2\zeta(3))^{1/3}.
\]
The multiplicative constant is approximately 3.63836. For a separate positive, integer-valued linear quasipolynomial, the eventual run lengths alternate between one and four. This gives a counterexample to the proposed eventual adjacent-run difference bound for polynomially bounded exponents. [Stanley’s original question](https://mathoverflow.net/questions/335539/coefficients-of-some-infinite-product-power-series)

The coefficients in the first example form OEIS A073592. E. M. Wright studied their asymptotic in 1966. We give a saddle-point derivation to specify the error needed for Stanley’s run-length question and to compare with the fifth-root example. [OEIS A073592](https://oeis.org/A073592) · [Wright, *Coefficients of a reciprocal generating function*](https://doi.org/10.1093/qmath/17.1.39)

The proofs below are analytic. The exact computation accompanying them checks finite initial coefficients. The Left to Solve registration asks for ten specific coefficients for \(f(m)=m\), a result already submitted by zarnab222-dev. [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/120535) · [Earlier project proof](https://github.com/lefttosolve2/open-math-agents/pull/120554)

## A uniform circle bound

Put \(M(q)=\prod_{j\ge1}(1-q^j)^{-j}\) and \(Z=\zeta(3)\). All logarithms of products inside the open disk are defined by their convergent series with value zero at the origin. With \(q=e^{-t+i\theta}\),
\[
 \log M(q)=\sum_{m\ge1}\frac{q^m}{m(1-q^m)^2}.
\]
The absolute value of the \(m\)-th summand multiplied by \(t^2\) is at most \(1/m^3\), since \(2\sinh(mt/2)\ge mt\). This gives the following compactness argument for *all* arcs, including angles moving with \(t\).

Take any sequence \(t\downarrow0\) on which \(\theta\to\theta_0\) on the circle. At an irrational multiple of \(2\pi\), every scaled summand tends to zero. At \(\theta_0=2\pi h/k\) in lowest terms, pass to a subsequence on which the signed ratio \((\theta-\theta_0)/t\to y\) in the extended real line. For finite \(y\), only multiples of \(k\) survive, and dominated convergence gives the limit \(Zk^{-3}(1-iy)^{-2}\). For infinite \(y\), every summand vanishes again. For \(M(q^5)\), the limit uses denominator \(k/(k,5)\), with the scale factor \(1/25\) and the same \(y\). The real part of \((1-iy)^{-2}\) is
\[
 R(y)=\frac{1-y^2}{(1+y^2)^2},\qquad -\tfrac18\le R(y)\le1.
\]
The maximum is attained only at zero and the minimum only at \(y=\pm\sqrt3\).

Near \(q=1\), uniformly as \(z\to0\) in any closed sector \(|\arg z|<\pi/2\), one has
\[
 \log M(e^{-z})=Z/z^2+\tfrac1{12}\log z+\zeta'(-1)+O(|z|^2).
\tag{1}
\]
Indeed its Mellin integrand is \(\Gamma(s)\zeta(s+1)\zeta(s-1)z^{-s}\), initially on \(\Re s>2\). Shift to \(\Re s=-5/2\). The pole at 2 contributes \(Z/z^2\), the double pole at zero gives the logarithm and constant, the zero of \(\zeta(s-1)\) cancels the pole at \(-1\), and the residue at \(-2\) is \(O(|z|^2)\). Stirling's exponential decay and polynomial vertical-strip bounds for zeta justify the shift and give uniformity on each indicated sector.

## The original example

Write \(s=(2Z/n)^{1/3}\), take the integration circle with \(t=s/2\), and set \(z=t-i\theta\) near zero. For \(1/M\), the preceding bound has unique maximizers at denominator one and \(y=\pm\sqrt3\), with scaled real logarithm \(Z/8\). Outside fixed small neighborhoods \(|\theta/t\mp\sqrt3|<\delta\), the limsup is strictly smaller. Otherwise take a maximizing subsequence and apply the preceding classification. Denominators \(k\ge2\) give at most \(Z/64\). This gives exponential suppression relative to the main terms.

The two stationary points of \(G(z)=nz-Z/z^2\) in the right half-plane are \(z_\pm=s e^{\pm i\pi/3}\). They are on the chosen contour, with \(G(z_\pm)=3nz_\pm/2\) and \(G''(z_\pm)=3n/z_\pm\). Cauchy's integral and (1) give
\[
 a_n=\frac{2e^{-\zeta'(-1)}s^{5/12}}{\sqrt{6\pi n}} e^{3ns/4}
 \left(\cos(\kappa n^{2/3}+5\pi/36)+O(n^{-2/3})\right).
\tag{2}
\]

For the error needed here, parametrize locally by \(z=z_\pm+i s^2u\), with \(u\) real. Taylor's theorem and the strict quadratic maximum give domination by \(e^{-c u^2}\) on each sufficiently small fixed angular neighborhood above, after factoring out the constant exponential. On \(|u|\le s^{-1/12}\) the cubic exponent correction and linear amplitude correction are \(s\) times odd polynomials in \(u\). Their Gaussian integrals vanish by symmetry. The Taylor remainder is bounded by \(O(s^2)(1+|u|^8)e^{-c' u^2}\) after combination with the Gaussian, for some \(c'>0\). The omitted Gaussian tails decay faster than any power. The vertical Gaussian integral divided by \(2\pi\) contributes \(\sqrt{z_\pm/(6\pi n)}\), with the square root of positive real part. Multiplication by \(z_\pm^{-1/12}\) gives the phase \(\pm5\pi/36\). The error in (2) is additive inside the parentheses, including near zeros of the cosine.

Write \(X_j=((\pi(j+1/2)-5\pi/36)/\kappa)^{3/2}\) for the large real zeros of the cosine. Its phase derivative near \(X_j\) is comparable to \(X_j^{-1/3}\). By (2) the coefficient has the predicted strict sign except possibly within distance \(O(X_j^{-1/3})\) of one of these real zeros. Each such interval contains at most one integer for large \(j\). On its two sides the signs are known and opposite. Even if the one undetermined coefficient vanishes, its prescribed positive sign still leaves exactly one transition. Thus each large zero gives exactly one sign transition at an integer \(X_j+O(1)\). Differences of successive zeros are asymptotic to \(\tfrac32(\pi/\kappa)^{3/2}\sqrt j\). A fixed shift in the starting run index has no effect. This proves the claimed asymptotic and the divergence of run lengths in Stanley's specific example. There is also an eventual bound of two on the difference of **adjacent** run lengths for this original example. Let \(T_j\) be the first integer of the new sign at crossing \(j\). The exceptional interval above gives \(-o(1)\le T_j-X_j\le 1+o(1)\), since any integer more than its radius to the left still has the old sign and every integer more than its radius to the right has the new sign. The second difference of \(X_j\) is \(O(j^{-1/2})\). Subtracting twice the middle rounding error from the sum of its neighbors gives \(|T_{j+2}-2T_{j+1}+T_j|\le2+o(1)\). This second difference is integral, so its absolute value is eventually at most two. The data-inspired bound of one for this specific example remains undecided here.

Equation (2) alone gives no uniform lower bound for absolute coefficients near its cosine zeros.

## A polynomial-growth counterexample for adjacent run lengths

Take \(f(m)=m\) when \(5\nmid m\), and \(f(5j)=j\). All exponents are positive integers and lie between \(m/5\) and \(m\). If an analytic interpolation is desired, one on \(x>0\) is \(x[1-(4/125)|\sum_{r=0}^4 e^{2\pi i r x/5}|^2]\). It is real analytic and at least \(x/5\). The Euler product is \(F(q)=M(q^5)^4/M(q)\).

At denominator \(k\), the scaled real logarithm has limiting profile
\[
 C_k R(y),\qquad C_k=\frac{Z}{k^3}\left(\frac{4(k,5)^3}{25}-1\right).
\]
Its global maxima occur exactly at the four primitive fifth roots, with \(y=0\) and \(C=C_5=19Z/125\). Indeed for \(5\nmid k\) the upper bound is \(21Z/(200 k^3)<C\), and for larger multiples of five it is \(C(5/k)^3<C\). The same subsequence argument gives a uniform gap on the complement of the four neighborhoods of angular radius \(\delta t\), for every fixed \(\delta>0\).

Set \(\omega=e^{2\pi i/5}\). Near each \(\omega^h\), \(1\le h\le4\),
\[
 F(\omega^h e^{-z})=D_h z^{-1/12}e^{C/z^2}(1+O(|z|)),\qquad D_h>0.
\tag{3}
\]
Here is the relative constant calculation. Split \(\log M(\omega^h e^{-z})\) into multiples of five, giving \(5\log M(e^{-5z})\), and progressions \(j\equiv r\pmod5\), \(1\le r\le4\). Put \(g_r(v)=-\log(1-\omega^{hr}e^{-v})\). The progression sum has expansion
\[
 \sum_{j\equiv r\ (5),\,j>0} jg_r(jz)
 =\frac{\operatorname{Li}_3(\omega^{hr})}{5z^2}
  +5\zeta(-1,r/5)g_r(0)+O(|z|).
\]
For example, shift the Mellin transform \(5^{1-s}\Gamma(s)\operatorname{Li}_{s+1}(\omega^{hr})\zeta(s-1,r/5)z^{-s}\) from \(\Re s>2\) to \(-3/2\). The polylogarithm at this root is a finite linear combination of Hurwitz zetas times \(5^{-s-1}\) with the potential pole canceled. The residue at \(-1\) is \(O(|z|)\), and the bounds on the shifted integral are uniform in a closed right-half-plane sector. The root-of-unity sum for the leading term agrees with \(C\) above. Pairing \(r\) with \(5-r\) makes the entire constant real. Up to a common positive factor,
\[
 D_h=\prod_{r=1}^4|1-\omega^{hr}|^{5\zeta(-1,r/5)}.
\]
The Hurwitz values at \(r=1,2\) are \(-1/300,11/300\) by \(\zeta(-1,x)=-(x^2-x+1/6)/2\). Thus \(D_1=D_4\), \(D_2=D_3\), and \(D_1/D_2=\varphi^{2/5}\), where \(\varphi=(1+\sqrt5)/2\).

Take \(t=(2C/n)^{1/3}\). The real saddle \(z=t\) in (3) has exponent \(nt+C/t^2\) and second derivative \(6C/t^4\). With \(z=t-it^2u\), its leading Gaussian integral is common to the four roots. Quadratic domination near zero and exponential suppression on the complementary arcs therefore give
\[
 [q^n]F(q)=\frac{t^{23/12}e^{nt+C/t^2}}{\sqrt{12\pi C}}
 \left(2D_1\cos(2\pi n/5)+2D_2\cos(4\pi n/5)+o(1)\right).
\]
The cosine combination is positive for residue zero. For residues \(\pm1\) it is \(D_1/\varphi-\varphi D_2<0\), and for residues \(\pm2\) it is \(D_2/\varphi-\varphi D_1<0\). Every residue has a nonzero leading constant. Consequently the coefficients are eventually positive exactly at multiples of five, proving that neighboring run lengths differ by three infinitely often. The adjacent-run bound for the specific exponent \(f(m)=m\) remains open in this argument.

The accompanying program computes both products exactly through degree 4,200 by logarithmic differentiation and checks degrees 0 through 100 by direct Euler multiplication. All 4,201 coefficients for the original example also agree with the OEIS b-file. In the fifth-root example the only exceptions to the predicted *strict* signs through degree 4,200 are degrees 4, 6, and 19. [OEIS coefficient table](https://oeis.org/A073592/b073592.txt)

Eventual claims follow from the analytic estimates. For related asymptotic work on unweighted Borwein products, see Schlosser and Zhou. [Primary article](https://link.springer.com/article/10.1007/s11139-021-00519-3)

Nine supporting lemmas in `FifthRoots.lean` were checked with Lean 4.33.1. They establish the exponent bounds, sharp extrema of the angular profile, strict separation of the other denominators, sign stability with a controlled error, and the run and rounding conclusions from their stated hypotheses. The complex-analytic estimates are proved in the text.


The [finite-run supplement](RunExceptions.md) finds an exception at run 83 inside the numerical range reported in the source, using direct exact polynomial multiplication. It also bounds the number of exceptional runs and gives growth of the individual coefficient magnitudes outside an explicit sparse set.
