# A finite comparison with genuinely complex Gaussian sensing

At the minimum number of complex equations \(m=s\), for a fixed signal with exactly \(1\le s<n\) active complex coordinates, the success probability of complex basis pursuit under an iid circular complex Gaussian sensing matrix is
\[
 P_{\mathbb C}(n,s,m=s)=\binom ns^{-1}.
\tag{A1}
\]
At the same real dimension count \(r=2s\), the real-Haar experiment in the main manuscript has strictly smaller success probability. For instance, with four complex coordinates and one nonzero, the quarter-sampling experiment succeeds with probability exactly \(1/4\) for one genuinely complex Gaussian equation and between 0.110730464 and 0.110730465 for two independent real Gaussian equations. This is a boundary-in-sample-count calculation. The larger real-Haar probabilities and the width in the main manuscript belong only to their stated sensing ensemble.

Let \(A=[A_S,A_T]\in\mathbb C^{s\times n}\) have independent entries with density \(\pi^{-1}e^{-|z|^2}\) with respect to planar area. Thus each real and imaginary part has variance \(1/2\), and the squared modulus is exponential of mean one. \(A_S\) is square and invertible almost surely because its determinant is a nonzero polynomial and the joint law has a density. Fix the active phase vector \(d_i=x_i/|x_i|\), which satisfies \(\|d\|_2^2=s\). The unique vector \(u\) obeying \(A_S^*u=d\) is the usual on-support dual certificate.

To check both directions of the success event, let \(z\) denote a displacement of the inactive coordinates. The uniquely determined displacement on the support is \(-A_S^{-1}A_Tz\). The one-sided real directional derivative of the objective is
\[
 \sum_{j\in T}|z_j|-\operatorname{Re}(d^*A_S^{-1}A_Tz)
 =\sum_{j\in T}\left(|z_j|-\operatorname{Re}(\overline{a_j^*u}z_j)\right).
\]
If every \(|a_j^*u|<1\), this is positive for every nonzero feasible direction. Convexity then gives unique optimality at the original signal. If an inactive pairing has modulus greater than one, choose a displacement on that coordinate with its phase. The derivative is strictly negative and a small feasible step decreases the objective. Conditional on \(A_S\), each inactive pairing has a continuous complex Gaussian density (\(u\ne0\)). Thus equality for any one of the finitely many inactive pairings has probability zero.

To find the scale of the certificate, fix a unitary \(U\) on the support with \(U^*d=\sqrt{s}\,e_1\). The columns \(b_i\) of \(A_SU\) remain independent standard complex Gaussian vectors by invariance of each Gaussian row. Given columns \(b_2,\dots,b_s\), their common complex-orthogonal complement is a one-dimensional line almost surely; choose a unit vector \(e\) on it. The equations require \(u=ce\) and \(c\,b_1^*e=\sqrt{s}\). In particular
\[
 Y=s/\|u\|^2=|b_1^*e|^2\sim\operatorname{Exp}(1).
\]
The inactive columns are independent of the entire active matrix. Given \(u\), their \(n-s\) pairings have squared modulus distributed independently as \(\|u\|^2\operatorname{Exp}(1)\). With \(q=n-s\) we obtain
\[
 P_{\mathbb C}=\int_0^\infty e^{-y}(1-e^{-y/s})^q\,dy
    =s\int_0^1 t^{s-1}(1-t)^q\,dt
    =s!q!/(s+q)!,
\]
which proves (A1).

For the real-Haar experiment, (2) of the main manuscript at \(r=2s\) uses only \(2v_0(K)\). Equation (3) at \(k=l=0\) gives
\[
 P_{\mathbb R}=2\sqrt{s/(2\pi)}
 \int_0^\infty e^{-sa^2/2}(1-e^{-a^2/2})^q\,da
 =\mathbb E[(1-e^{-X/s})^q],\quad X\sim\operatorname{Gamma}(1/2,1),
\]
where the second gamma parameter is the rate and \(X=sa^2/2\) in the integral. Two independent \(\operatorname{Gamma}(1/2,1)\) variables sum to \(\operatorname{Exp}(1)\). Adding the second increases \((1-e^{-x/s})^q\) strictly almost surely whenever \(q>0\). This proves the strict finite comparison for all the sizes asserted above. For \(n=4,s=1\), ordinary Gaussian integration also gives the exact real-Haar expression \(1-3/\sqrt2+3/\sqrt3-1/2\).

The use of support-interpolating dual certificates is classical. Yang, Zhang and Xie studied complex-domain phase transitions empirically and compared them with size-two block sparsity. Maleki, Anitori, Yang and Baraniuk developed the corresponding asymptotic complex message-passing analysis. The finite calculation above specifies the ensemble explicitly and makes no priority claim. [Rauhut, dual-certificate criterion and original references](https://www3.math.tu-berlin.de/numerik/WiCoS/Slides/HolgerRauhut.pdf#page=15), [Yang–Zhang–Xie](https://arxiv.org/abs/1109.2275), [Maleki et al.](https://arxiv.org/abs/1108.0477).

## One complex dimension of nullspace

There is a second exact comparison at the opposite end of the sampling range. Let \(m=n-1\) in the complex experiment and \(r=2n-2\) in the real-Haar one. For every \(1\le s<n\), with \(q=n-s\), their failure probabilities satisfy
\[
 P_{\mathrm{fail},\mathbb C}=A_{q,q}(s)
  =\sqrt{s/n}\,P_{\mathrm{fail},\mathbb R}.
\tag{A2}
\]
Here \(A_{q,q}(s)\) is the orthant moment in (3) of the main note, with the dependence on \(s\) shown. In particular the two finite Gaussian ensembles again differ strictly. The quarter-sampling 256-coordinate benchmark has \(m=64,s=22\) in dimension counting and falls in neither endpoint regime.

By right-unitary invariance of the iid matrix its complex kernel is a Haar-distributed complex line. It can be represented by the span of a vector with independent standard circular complex Gaussian coordinates \(H_i\). Rotation of a nonzero direction by a global complex phase is allowed within this line. Thus some feasible direction has negative derivative exactly when
\[
 \bigg|\sum_{i\in S}\overline d_i H_i\bigg|>\sum_{j\notin S}|H_j|.
\]
If the inequality is reversed strictly, the derivative is positive along every nonzero direction and recovery is unique. Ties have probability zero since the active sum is a complex Gaussian of variance \(s\), independent of all inactive coordinates. Write \(R_j=|H_j|\), each with density \(2r e^{-r^2}\). The conditional probability of failure is \(\exp[-(\sum R_j)^2/s]\). Substituting \(t_j=\sqrt2R_j\) in the integral gives exactly \(A_{q,q}(s)\).

For the real experiment use the complementary Crofton sum \(P_{\mathrm{fail}}=2\sum_{i=r+1,r+3,\ldots}v_i(C)\). Here only \(i=2n-1\) contributes, corresponding after the linear shift to \(j=2q\) of \(K\). The sole pair in (3) has \(k=l=q\), and \(B_{q,q}=\sqrt{\pi/[2(s+q)]}\). Hence \(2v_{2q}(K)=\sqrt{(s+q)/s}\,A_{q,q}(s)\), proving (A2). Where the two endpoint comparisons meet, \(s=m=n-1\), (A1) gives complex failure \((n-1)/n\) and (A2) gives real failure \(\sqrt{(n-1)/n}\).

For direct checks of (A2) without evaluating Gaussian orthant probabilities, choose the largest of the \(q\) radial coordinates, write the others as ratios in \([0,1]\), and integrate the common radius. Ties have zero mass and this gives the positive integral
\[
 A_{q,q}(s)=q!\,2^{q-1}\int_{[0,1]^{q-1}}\!
 \frac{\prod y_i}{[1+\sum y_i^2+(1+\sum y_i)^2/s]^q}\,dy .
\]
When \(q=1\), this is \(s/(s+1)\). The separate script `python3 -I -S -B endpoints.py` checks (A1) for all \(n\le30\) and compares the main real-Haar result in (A2) with direct integer enclosures of the last integral for six cases with two and three inactive coordinates. These calculations do not use a complex-Haar Crofton theorem.
