# Large radial weights in the Coulomb ionization estimate

For the unrestricted, three-dimensional weighted Coulomb constant of Hundertmark, Pattakos and Schulz (HPS), we obtain the sharp asymptotic
\[
 \boxed{\displaystyle \beta_s=\frac12+
       \left(\frac34+o(1)\right)\frac{\log s}{s}}\qquad(s\to\infty).
\]
The infimum restricted to radial probability measures tends to one. HPS Proposition 4.5 proves a lower bound for $2\le s\le3$. Extending that inequality to the unrestricted measures at $s\ge11/2$ gives a false statement at every such exponent. This answers the general-extension question in their Remark 4.6. Our explicit example leaves $3<s<11/2$ undecided. HPS Remark 2.3 separately concerns the number of bound electrons. The uniform bound on the excess charge of an atom remains open. [HPS, §§2–4](https://arxiv.org/html/2504.18487v1) · [Ionization proposal](https://github.com/lefttosolve2/open-math-agents/pull/147088)

## The weighted pair law

For $s>1$ the admissible measures in HPS (4.1) are probabilities $\mu$ on $\mathbb R^3$ in $H^{-1}(\mathbb R^3)$ with finite moment $M=\int |x|^{s-1}d\mu(x)$. Their numerator integrates $(|x|^s+|y|^s)/(2|x-y|)$ against $\mu\otimes\mu$. Write $Q_s(\mu)$ for this numerator divided by $M$. Finite $H^{-1}$ energy excludes atoms: for finite measures the Coulomb energy has Fourier weight $|\xi|^{-2}$, bounded by twice the inhomogeneous $H^{-1}$ weight for $|\xi|\ge1$, and locally integrable at zero against bounded $|\hat\mu|^2$. Thus $M>0$. Measures of infinite weighted numerator do not lower the infimum.

Let $d\nu(x)=|x|^{s-1}d\mu(x)/M$. Write $r=|x|$, $t=|y|$. Symmetry in the two variables gives
\[
 Q_s(\mu)=\mathbb E_{\nu\otimes\mu} w_s(x,y),\qquad
 w_s=\frac{r^s+t^s}{(r^{s-1}+t^{s-1})|x-y|}.                         \tag{1}
\]
With $\Delta=|\log(r/t)|$, the triangle inequality gives
\[
 w_s-\tfrac12\ \ge\ \tfrac12\tanh((s-1)\Delta/2)\tanh(\Delta/2)\ge0. \tag{2}
\]
Indeed this is the exact excess when $|x-y|=r+t$. In particular $\beta_s\ge1/2$.

For $s\ge2$ a second useful pointwise bound is
\[
 w_s-\tfrac12\ \ge\ \frac{|x+y|^2}{4(r+t)^2}.                        \tag{3}
\]
To see this, the weighted average $(r^s+t^s)/(r^{s-1}+t^{s-1})$ of $r,t$ increases with $s$, by cross multiplication, and at $s=2$ equals $(r^2+t^2)/(r+t)$. Set $h=(r-t)/(r+t)$ and $D=|x-y|/(r+t)\le1$. Then $w_s\ge(1+h^2)/(2D)$ and $|x+y|^2/(r+t)^2=1+h^2-D^2$. Now $2(1+h^2-D)-(1+h^2-D^2)=(1-D)^2+h^2\ge0$. This proves (3).

## Upper bound from two opposite caps

Use shells at radii $1$ and $0<r<1$. Put on the outer shell uniform probability on the directions with vertical coordinate at least $c=1-2\alpha>0$, and on the inner shell uniform probability on the opposite cap of the same area fraction $\alpha$. The outer mass is $u/(1+u)$, the inner mass is $1/(1+u)$, where $u=r^{(s-1)/2}$. The $(s-1)$-moment is exactly $u$.

At any unit vector, the integral of inverse chord distance against normalized full-sphere area restricted to a set of area fraction $\alpha$ is at most $\sqrt\alpha$. Integrating the superlevel sets of inverse distance proves this, since their intersection with such a set is largest for a cap centered at the evaluation point. Under normalized full-sphere area the distance to that point has density $z/2$ on $[0,2]$. Thus the centered cap integral is $\int_0^{2\sqrt\alpha} (1/z)(z/2)dz=\sqrt\alpha$. Each cap probability has self-energy at most $1/\sqrt\alpha$ on the unit shell, or $1/(r\sqrt\alpha)$ on the inner shell. Between the two shells, the difference of the vertical coordinates gives distance at least $(1+r)c$. Substituting the two masses and both cross terms yields
\[
 Q_s\le \frac{2u/\sqrt\alpha+(1+r^s)/[(1+r)(1-2\alpha)]}{(1+u)^2}.      \tag{4}
\]
Take $\alpha=1/s$ and $r=\exp[-3\log(s)/(s-1)]$ for $s>2$. Then $u=s^{-3/2}$ exactly and $r^s\le s^{-3}$. The self term is $2/s$, and $(1+r)^{-1}=1/2+(3/4+o(1))\log(s)/s$. The other factors affect the bound by $O(1/s)$. This proves the upper asymptotic constant $3/4$.

These shell laws have finite Coulomb energy by the preceding estimate, hence belong to $H^{-1}$, and have all positive moments. Smooth compactly supported three-dimensional densities also attain the same trial bounds in the limit: convolve a fixed trial law with a radial, nonnegative smooth probability kernel of support shrinking to zero. The difference of the two independent displacements is radial, so Newton's theorem bounds the displacement average of $|x-y|^{-1}$ by $|x-y|^{-1}$. The weights converge uniformly on the common compact support. For $x\ne y$ the averaged kernel converges pointwise, and its weighted average is bounded by a constant multiple of $|x-y|^{-1}$. Dominated convergence for the original finite-energy law gives convergence of the numerator and denominator. This argument applies separately for each fixed $s$.

## Lower bound from concentration of the two probabilities

Write $L_s=\log(s)/s$. For an arbitrary sequence $s\to\infty$, choose admissible $\mu_s$ with $Q_s\le\beta_s+o(L_s)$, for instance within $L_s^2$ of the infimum. By (4) their excess $e_s=Q_s-1/2$ satisfies $0\le e_s\le C L_s$ with a fixed $C$. Work with the independent product $\nu_s\otimes\mu_s$. Put $\eta=(\log s)\sqrt{L_s}$. Inequality (3) and Markov's inequality give
\[
 \Pr\big\{|x+y|>\eta(|x|+|y|)\big\}\le 4e_s/\eta^2=O((\log s)^{-2})=:o(1). \tag{5}
\]

Here are the details of localization, allowing a varying dilation and direction. Choose a nonzero $x_0$ for which the conditional bad probability in (5) is $o(1)$; this is possible by averaging, for example with at most twice the bound in (5). Write $R=|x_0|$. On the good event with this $x_0$, $|y|\le (1+\eta)R/(1-\eta)$ and $|x_0+y|\le3\eta R$ for large $s$. Thus $\mu_s$ puts $1-o(1)$ in the ball of radius $3\eta R$ about $-x_0$. For any $y$ in that ball and any good pair $(x,y)$, one has $|x|\le (1+\eta)|y|/(1-\eta)$, $|x+y|\le 3\eta|y|$, and $|y|\le(1+3\eta)R$. It follows that $|x-x_0|\le8\eta R$ for large $s$. The product probability of these two good conditions is $1-o(1)$.

Let $A,B$ be the balls of radius $8\eta R$ about $x_0,-x_0$, respectively. Thus $\nu_s(A),\mu_s(B)=1-o(1)$. If both entries of a pair belong to one of these balls, their norms are at least $(1-8\eta)R$ and their distance is at most $16\eta R$. The weighted average in the numerator of $w_s$ is at least the smaller norm, so $w_s-1/2\ge1/(32\eta)$ for large $s$. Positivity (2) on the rest of the product space gives
\[
  \mu_s(A),\;\nu_s(B)\ \le\ O(\eta e_s)
      =O\big((\log s)^{5/2}s^{-3/2}\big).                           \tag{6}
\]
Independence is used here for $\Pr(A\times A)=\nu_s(A)\mu_s(A)$ and likewise for $B$.

Fix $0<\kappa<3/2$. The likelihood ratio $f(x)=|x|^{s-1}/M$ is positive almost surely. We have
\[
 \nu_s(A\cap\{f<s^\kappa\})\le s^\kappa\mu_s(A)=o(1),\qquad
 \mu_s(B\cap\{f>s^{-\kappa}\})\le s^\kappa\nu_s(B)=o(1).
\]
Consequently with probability $1-o(1)$ the radii obey $\log(r/t)\ge 2\kappa\log(s)/(s-1)$. On these pairs (2) gives
\[
 w_s-\tfrac12\ge \tfrac12\tanh(\kappa\log s)\,
                 \tanh(\kappa\log(s)/(s-1))
       = (\kappa/2+o(1))L_s.
\]
Integrating, using (2) elsewhere, and letting $\kappa\uparrow3/2$ proves $\liminf(\beta_s-1/2)/L_s\ge3/4$. No existence or regularity of minimizers is used. Together with (4) this proves the claimed asymptotic.

## An explicit finite-exponent counterexample

For comparison HPS (4.5) uses
\[
 F_s=\min_{0\le z\le1}\frac{1+z^s}{1+z^{s-1}}.
\]
Every radial probability has quotient at least $F_s$ by Newton's theorem, for any $s>1$, and a uniform shell has quotient one. Since $1-F_s\le\max_{[0,1]}(1-z)z^{s-1}\le1/s$, the radial infimum tends to one. This also follows from the earlier radial formula. [HPS, Proposition 4.5 and Remark 4.6](https://arxiv.org/html/2504.18487v1#S4) · [Earlier radial calculation](https://github.com/lefttosolve2/open-math-agents/pull/147088#issuecomment-7291551106)

For a finite example use the preceding radii and masses but take the respective angular probability densities to be $7((1+z)/2)^6$ and $7((1-z)/2)^6$ relative to normalized area, with $z$ the axial coordinate. For the first density its Legendre moments are $m_0=1$ and $m_j=m_{j-1}(7-j)/(7+j)$ for $1\le j\le6$, and $m_j=0$ for $j>6$. Indeed Rodrigues' formula and $j$ integrations by parts in $v=(1+z)/2$ give $m_j=7(6!)^2/[(6-j)!(7+j)!]$. At the opposite pole these moments acquire the factor $(-1)^j$.

Averaging the Legendre addition formula about the axis gives $\mathbb E[P_j(\omega\cdot\omega')]=m_j^2$ on either same-side shell and $(-1)^j m_j^2$ across opposite shells. The generating function for the Coulomb expansion then gives the angular self integral $S=\sum_{j=0}^6m_j^2$ on the unit sphere and cross integral $C=\sum_{j=0}^6(-r)^j m_j^2$. For the equal-radius calculation take the radial ratio up to one. For ratios $v\ge1/2$ the kernel is bounded by $\sqrt2/|\omega-\omega'|$ as $|\omega-v\omega'|^2=(1-v)^2+v|\omega-\omega'|^2$, so dominated convergence applies. Both densities are bounded.

Set $r=(2/3)^4$. For $u=r^{(s-1)/2}$, the exact trial quotient is
\[
 T(u)=\frac{2u S+(1+r u^2)C}{(1+u)^2}.
\]
The derivative has the sign of $S-C+(rC-S)u$. This is positive throughout $0\le u\le(2/3)^9$, as checked at both endpoints by exact rationals. Therefore for every real $s\ge11/2$ the trial obeys $Q_s\le T((2/3)^9)<939/1000$. The radial pointwise bound $F_s$ increases with $s$ because $(1-z)z^{s-1}/(1+z^{s-1})$ decreases. In fact $F_{11/2}>47/50$. Setting $z=v^2$, compare $3+50v^{11}-47v^9$ to zero. Its interior minimum occurs at $v^2=423/550$ and the value there is $3-(94/11)(423/550)^{9/2}>0$, as the checker verifies by squaring positive quantities. This proves $\beta_s<F_s$ for every real $s\ge11/2$.

There is a separate sharp endpoint for the operation of rotational averaging in HPS Lemma 4.3. Keep the same two-shell mass prescription. On the outer shell choose density $1+z$ and on the inner shell $1-z$. They are nonnegative and normalized. Their moments are $m_0=1$, $m_1=\pm1/3$, and all higher moments vanish. Relative to the rotational average, the self integrals acquire $1/9$ on the unit sphere and the cross integral acquires $-r/9$. The quotient difference is exactly
\[
  Q_s(\mu)-Q_s(\overline\mu)
      =\frac{2u-r(1+r^s)}{9(1+u)^2}.
\]
For every $s>3$ take $r=4^{-2/(s-3)}$. Then $u=r/4$ and the difference is strictly negative. If smooth densities are wanted, the radial mollification above commutes with rotational averaging and preserves the strict sign in the limit. Thus the monotonicity of rotational averaging for every input fails immediately above three. This individual trial does not locate the unrestricted infimum relative to $F_s$ for $3<s<11/2$. [HPS, Lemma 4.3](https://arxiv.org/html/2504.18487v1#S4)

HPS Lemma 3.3 gives $\alpha_{N,s}\le\beta_s$ for their finite-configuration constant, $N\ge2$. Applying the radial triangle estimate (2) separately to each pair in HPS (3.9) gives $\alpha_{N,s}\ge1/2$ as well. Hence these constants tend to $1/2$ uniformly in $N\ge2$; the matching logarithmic coefficient above pertains to $\beta_s$. The trial laws concern the unrestricted classical energy comparison. An atomic quantum ground-state density satisfies additional conditions. [HPS, §3](https://arxiv.org/html/2504.18487v1#S3)

## Verification and source scope

Run `python3 -B check.py` (Python 3.8 or newer). This standard-library calculation integrates the degree-six trial's Legendre moments by an independent monomial expansion through degree 14, checks both derivative signs, and certifies the strict comparison with the radial lower bound. It independently checks the dipole quotient difference at four exponents and the pair inequalities on 2,592 exact radius, angle, and exponent combinations. The large-exponent theorem, including the concentration step and limiting coefficient, is the analytic argument above.

`Pair.lean` checks three supporting calculations: the exact radial factorization, the normalized antipodal distance estimate, and the same-side estimate on a concentrated ball. The environment is Lean 4.33.1 with mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.

The comparison with HPS uses arXiv:2504.18487v1, the version recorded by arXiv. The componentwise two-cluster calculation concerns the unrestricted measures at high weight. Earlier analyses of the large-weight coefficient in the proposed electron bound concern the radial expression $1/F_s$. The September 2026 computational bound on $\beta_3$ addresses the proven cubic-weight regime. [HPS version history](https://arxiv.org/abs/2504.18487) · [August analysis of the proposed large-weight coefficient](https://github.com/jkdkr2439/math-fieldmap-ai-audit-public/blob/main/evidence/RUN_LOG.md#2026-08-12---weighted-power-family-obstruction-and-criterion-scope) · [Earlier cubic-weight certificate](https://maths.wustep.me/files/problems/simon-ionization-excess/compute/q14/CLAIM.md)
