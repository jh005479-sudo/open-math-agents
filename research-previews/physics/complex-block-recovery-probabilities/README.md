# Finite real-Gaussian recovery probabilities and the width of the complex block-sparsity transition

Consider a fixed vector with exactly \(s\) nonzero complex coordinates out of \(n\). Recover it by minimizing the sum of the block lengths \(\sum_i |x_i|\) subject to \(r\) independent real Gaussian linear measurements in \(\mathbb R^{2n}\), equivalently with a real Haar-distributed nullspace of codimension \(r\). The complex coordinates specify the penalty. The random sensing matrix in this calculation has independent **real** rows on the real and imaginary coordinates. Complex-linear or structured Fourier sampling has a different nullspace distribution.

At quarter sampling \(r=2n/4\), these are certified **success probabilities for unique recovery of the fixed signal**.

| Complex coordinates \(n\) | Nonzeros \(s\) | Real equations \(r\) | Success probability |
|---:|---:|---:|---|
| 4 | 1 | 2 | [0.110730464, 0.110730465] |
| 12 | 1 | 6 | [0.655226011, 0.655226012] |
| 12 | 2 | 6 | [0.084416331, 0.084416332] |
| 32 | 2 | 16 | [0.892718054, 0.892718055] |
| 32 | 3 | 16 | [0.463551436, 0.463551437] |
| 64 | 5 | 32 | [0.734492573, 0.734492574] |
| 64 | 6 | 32 | [0.393082412, 0.393082413] |
| 128 | 11 | 64 | [0.554894204, 0.554894205] |
| **256** | **22** | **128** | **[0.549615827, 0.549615828]** |

At $n=256$, support 22 was the last support whose *mean statistical dimension* was at or below the measurement count in our earlier calculation. Its actual fixed-signal success probability is approximately 54.96%.

The limiting recovery curve on the support-count scale is
\[
 s_n=n\rho_*+t\sqrt n+o(\sqrt n)
 \quad\Longrightarrow\quad
 \Pr(\mathrm{recovery})\longrightarrow\Phi(-t/w),
 \qquad 0.13935746677796<w<0.13935746677797.
\tag{1}
\]
Here \(r_n=n/2+o(\sqrt n)\), \(\Phi\) is the standard normal distribution function and \(\rho_*=0.08640823359468\ldots\) is the reference threshold. The finite table uses exact conic calculations. Formula (1) concerns a limit and makes no finite-dimensional error-rate claim.

The proposal and its authors give the asymptotic threshold problem. Alireza Karimi independently supplied a 41-decimal threshold bracket. The previous finite-size companion calculated a mean statistical-dimension correction. The probabilities and fluctuation coefficient here answer a different question about the same idealized benchmark. The finite probabilities hold for deterministic active phases and magnitudes with exactly the indicated support size. Stojnic derived finite comparison bounds for Gaussian block recovery and used the exact Crofton identity followed by an intrinsic-volume regression in his §4, (54) and (71). Amelunxen, Lotz, McCoy and Tropp established the conic transition framework. McCoy and Tropp proved the master Steiner identity, and Goldstein, Nourdin and Peccati gave the general intrinsic-volume central limit theorem. The following calculation supplies explicit block-size-two coefficients for those tools. [Proposal and Karimi’s check](https://github.com/lefttosolve2/open-math-agents/pull/152509#issuecomment-7286856794), [Stojnic](https://arxiv.org/abs/1612.06516), [Amelunxen–Lotz–McCoy–Tropp](https://arxiv.org/abs/1303.6672), [McCoy–Tropp](https://doi.org/10.1007/s00454-014-9595-4), [Goldstein–Nourdin–Peccati](https://doi.org/10.1214/16-AAP1195).

## Positive finite coefficients

Write \(q=n-s\), \(1\le s<n\), and rotate active complex coordinates so that their phases vanish. The closure of the descent cone splits orthogonally as \(C=\mathbb R^{2s-1}\oplus K\), where
\[
 K=\{(z,w_1,\ldots,w_q):\sum_{i=1}^q|w_i|\le\sqrt{s}\,z\},\qquad d=1+2q .
\]
Indeed, the first directional derivative of the norm is \(\sum_{\rm active}\operatorname{Re}h_i+\sum_{\rm inactive}|h_i|\). Only the axial coordinate along the negative active phases enters. A strictly negative derivative gives a true descent direction and true descents have nonpositive derivative. For completeness, the closure leaves Haar recovery probabilities unchanged. Replace the derivative condition \(f'(h)\le0\) by \(f'(h)+\epsilon\|h\|\le0\). These closed inner cones are included in true descent away from zero and converge in spherical Hausdorff distance to \(C\) as \(\epsilon\downarrow0\): the interior is dense, and the sets increase on the compact sphere. Crofton probabilities are continuous in the closed cone since they are finite sums of continuous intrinsic volumes. Squeezing between the inner cones and \(C\) identifies the recovery probability.

Let \(v_j(K)\) be conic intrinsic volumes, zero outside \(0\le j\le d\). The linear factor shifts the indices of \(C\) by \(h=2s-1\). The Crofton formula and conic Gauss–Bonnet give, for integer \(0\le r\le2n\),
\[
 \Pr(\mathrm{recovery})=2\!\sum_{j=r-1-h,\ r-3-h,\ldots}\!v_j(K),
\tag{2}
\]
where only nonnegative indices contribute. The interior coefficient \(v_d\) is determined by normalization. For other indices set
\[
\begin{split}
 A_{k,l}&=\int_{\mathbb R_+^k}\prod_{i=1}^l t_i
    \exp[-(\sum t_i^2+(\sum t_i)^2/s)/2],dt,\\
 B_{k,l}&=\int_0^\infty a^{k-l}e^{-(s+k)a^2/2}(1-e^{-a^2/2})^{q-k}\,da .
\end{split}
\]
The empty integral \(A_{0,0}=1\). Then
\[
 v_j(K)=\sum_{\substack{0\le l\le k\le q\\k+l=j}}
 {q\choose k}{k\choose l}\frac{s+k}{\sqrt{2\pi s}}A_{k,l}B_{k,l},
 \qquad 0\le j\le2q .
\tag{3}
\]

To derive this, let a standard real Gaussian on \(\mathbb R^{1+2q}\) have axial coordinate \(z\) and planar block radii \(R_i\). Their joint density after angular integration is \((2\pi)^{-1/2}e^{-(z^2+\sum R_i^2)/2}\prod R_i\). The polar cone has axial coordinate at most \(-\sqrt s\max_i|w_i|\). In the interior of either cone the appropriate projection is the identity. Else split the orthogonal projection into primal and polar pieces at the common radial level \(a>0\). There are \(k\) active radii \(R_i=a+t_i\) with \(t_i>0\), and \(q-k\) remaining radii \(r_i\le a\). The axial variable is \(z=\sum t_i/\sqrt{s}-\sqrt{s}\,a\). These coordinates exhibit mutually orthogonal primal and polar points whose sum is the sample, which proves the projection rule by Moreau decomposition. The squared norms are
\[
 U=\sum t_i^2+(\sum t_i)^2/s,\qquad
 W=(s+k)a^2+\sum r_i^2.
\]
The absolute Jacobian of \((a,t_i)\mapsto(z,R_i)\) is \((s+k)/\sqrt s\). Direction angles are unchanged. The case \(k=0\) describes the polar interior and gives the same formula for \(v_0\). The primal interior gives \(v_d\) separately. All boundary ties have Gaussian probability zero.

Evaluate the two-parameter Gaussian transform with density damped by \(\exp[-(\alpha U+\beta W)/2]\) instead of \(\exp[-(U+W)/2]\). Expand \(\prod_{i=1}^k(a+t_i)\). If \(l\) factors contribute \(t_i\), scale the \(t\)'s by \(\alpha^{-1/2}\) and the \(a,r\)'s by \(\beta^{-1/2}\). The associated factor is \(\alpha^{-(k+l)/2}\beta^{-(d-k-l)/2}\), and integrating each unscaled remaining radius gives \(1-e^{-a^2/2}\). The master Steiner formula identifies these power coefficients with the intrinsic volumes from (3).

## Evaluating the integrals

For \(0\le l<k\) integration by parts gives
\[
 (s+k)A_{k,l+1}=(s+l)A_{k-1,l}-l A_{k,l-1},
\tag{4}
\]
where the last term is zero at \(l=0\). To see this, write \(S=\sum t_i\), and integrate the derivative of \((\prod_{i=1}^l t_i)e^{-(\sum t_i^2+S^2/s)/2}\) along each coordinate. The integral of \((t_i+S/s)\prod_{j\le l} t_j\) times the Gaussian weight is \(A_{k-1,l}\) for an unmarked coordinate and \(A_{k,l-1}\) for a marked coordinate. Sum the identities and eliminate the common \(S\) term from an unmarked coordinate to obtain (4).

The precision matrix for the base integral is \(I+\mathbf1\mathbf1^T/s\). Thus
\[
 A_{k,0}=(2\pi)^{k/2}\sqrt{s/(s+k)}\ P_k(s),
\]
where \(P_k(u)\) is the positive-orthant probability for a standardized Gaussian with common correlation \(-1/(u+k-1)\). For \(k=0,1\), use \(P_0=1,P_1=1/2\). Plackett's identity gives
\[
 P'_k(u)=\frac{\binom{k}{2}P_{k-2}(u)}
 {2\pi(u+k-1)\sqrt{(u+k-2)(u+k)}} ,\qquad P_k(\infty)=2^{-k}.
\tag{5}
\]
In fact the two-coordinate density at zero is \([2\pi\sqrt{1-r^2}]^{-1}\), and for two or more remaining coordinates their standardized conditional correlation is \(r/(1+2r)\), giving (5) by the chain rule. This is also the regular-simplex orthant recurrence of Kabluchko and Zaporozhets in our parameters. Expanding \((1-e^{-a^2/2})^{q-k}\) in \(B\) gives an alternating finite sum of standard positive-axis Gaussian moments. [Plackett](https://doi.org/10.1093/biomet/41.3-4.351), [Kabluchko and Zaporozhets](https://arxiv.org/abs/1704.04968).

To certify the orthants, let \(K_0\) be the largest needed \(k\), set \(B=K_0/2\), \(x=(s+B)^{-1}\), and expand in \(w=(s+B)/(u+B)\). For \(K_0\ge2\) the coefficient multiplying \(P_{k-2}\) in the differential equation is
\[
 -\frac{\binom{k}{2}x}{2\pi(1+(k-1-B)xw)
   \sqrt{(1+(k-2-B)xw)(1+(k-B)xw)}} .
\]
The initial values are taken at \(w=0\), and the evaluation at \(w=1\). On \(|w|\le R=(1+(Bx)^{-1})/2>1\), each linear factor has magnitude at least \(1-BxR>0\). Take \(M_0=1,M_1=1/2\) and
\[
 M_k=2^{-k}+ R\binom{k}{2}xM_{k-2}/[6(1-BxR)^2].
\]
Integration on straight segments bounds each analytic \(P_k\) by \(M_k\). Cauchy's coefficient estimate bounds the tail after degree \(N\) at one by \(M_k R^{-N}/(R-1)\). The script evaluates the polynomial and its tail with outward integer arithmetic. For larger tables divide the interval in \(x=(u+B)^{-1}\) into equal panels with left endpoint \(t\) and step \(d\). In the local variable \(y=(x-t)/d\), each original factor \(1+zx\) becomes \((1+zt)(1+zdy/(1+zt))\). Now \(\eta=Bd/(1-Bt)\) bounds every local slope in modulus. Use \(R=(1+1/\eta)/2\) and the same Cauchy argument with \(M_k=\overline P_k(t)+R\binom{k}{2}d M_{k-2}/[6(1-Bt)^2(1-\eta R)^2]\). Here the certified upper value bounds the absolute initial probability since the probability is nonnegative. This propagates outward enclosures into the next panel and keeps only the last even and odd coefficient lists. It obtains \(\pi\) from Machin's arctangent identity. Packing the polynomial coefficients into separate binary digits implements convolution using exact integer multiplication, with a digit base greater than every possible coefficient. It also performs outward rounding in (4) and in the alternating moments of \(B\).

## The intrinsic variance and the critical window

Let \(Z\) be a standard complex Gaussian with independent real and imaginary parts of variance \(1/2\). Let \(p=s/n\), let \(a=a(p)>0\) minimize
\[
 \psi(p)=\inf_{b\ge0}\big[p(1+b^2)+(1-p)\mathbb E(|Z|-b)_+^2\big].
\]
The polar distance to the cone is determined by a single common scale. Consequently, for a standard real Gaussian \(g\) on \(\mathbb R^{2n}\),
\[
 X=\|\Pi_Cg\|^2 = 2\min_{b\ge0} L(b),\quad
 L(b)=\sum_{i\le s}|Z_i-b|^2+\sum_{i>s}(|Z_i|-b)_+^2 .
\]
The \(Z_i\) are independent. Consider any sequence \(p\to p_0\in(0,1)\). The minimizer of the population objective varies continuously. Indeed its score is strictly increasing and has opposite signs at zero and at sufficiently large scale, uniformly on a compact neighborhood of \(p_0\). Strong convexity from the active blocks gives
\[
 0\le L(a)-\min L\le L'(a)^2/(4s).
\]
The derivative is a sum of centered independent terms after subtracting each term’s own expectation, since their expectations sum to zero. Its fourth moment is \(O(n^2)\) by bounded fourth moments and independence. Thus \(L(a)-\min L\) has bounded second moment. The mean of \(X\) is \(2n\psi(p)+O(1)\). Its variance divided by \(n\) tends to \(4v\), where
\[
 v=p_0(1+2a_0^2)+(1-p_0)(M_4-M_2^2),\quad a_0=a(p_0),\quad
 M_j=\mathbb E(|Z|-a_0)_+^j .
\]
The variance bound follows by Cauchy–Schwarz against the centered \(O(\sqrt n)\) loss. Here \(\operatorname{Var}|Z-a_0|^2=1+2a_0^2\). For \(e=e^{-a_0^2}\), \(h=\sqrt\pi\,\operatorname{erfc}(a_0)\), integration of the Rayleigh tail gives \(M_2=e-a_0 h\) and \(M_4=2(1+a_0^2)e-a_0(3+2a_0^2)h\).

For the intrinsic-volume index \(V_C\), the Steiner mixture says \(X\mid V_C\sim\chi^2_{V_C}\) on a common realization. Hence \(\mathbb E V_C=\mathbb E X\) and \(\operatorname{Var} V_C=\operatorname{Var}X-2\mathbb E X\). We obtain the explicit limit \(\operatorname{Var}(V_C)/n\to\sigma^2=4(v-\psi(p_0))\). At quarter sampling its enclosure is \(0.36193273581265<\sigma^2<0.36193273581266\). In particular the ratio of intrinsic variance to statistical dimension is bounded away from zero here. Goldstein–Nourdin–Peccati Theorem 1.1 therefore gives convergence of the standardized index to the normal law. Their interlacing inequality (23) sandwiches success between the index distribution functions at \(r-1\) and \(r\). The difference between the two thresholds disappears on this scale.

Finally \(\psi'(p_0)=1+a_0^2-M_2\) by stationarity and the envelope rule. With \(s=n\rho_*+t\sqrt n+o(\sqrt n)\) and \(r=n/2+o(\sqrt n)\), standardizing its displacement from \(2n\psi(s/n)+O(1)\) now gives (1), with \(w=\sigma/[2\psi'(\rho_*)]\). The script checks the threshold signs at both endpoints of Karimi’s interval for the optimizing scale, then encloses the Rayleigh moments and both new constants using outward rational arithmetic.

## Reproduction

Run `python3 -I -S -B check.py` for all cases through 64 blocks and the critical-window check, then `python3 -I -S -B check.py --large` for the 128- and 256-block cases. Use Python 3.9 or later with assertions enabled. The finite checks include the nontrivial elementary control \(1-1/\sqrt2\) for \((n,s,r)=(2,1,2)\). They also give a ten-point exact-interval benchmark for the block-size, signal-length and support in Stojnic's Figure 4 (\(n=18,s=6\)), including success between 0.478293525 and 0.478293526 at 22 real equations. The analytic derivation and finite enclosures apply to a real Gaussian measurement matrix or Haar nullspace and a fixed signal. They make no assertions about a clinical acquisition, noise, or particular Fourier trajectories.
