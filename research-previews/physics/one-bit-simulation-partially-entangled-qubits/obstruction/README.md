# Limits of two-candidate sampling for entangled qubits

Consider exact simulation of all local projective measurements on $\sqrt p\,|00\rangle+\sqrt{1-p}\,|11\rangle$. One class of one-bit protocols gives Alice and Bob two setting-independent random directions. Alice sends the index of one direction and produces her local outcome. Bob returns the sign of the scalar product of that direction with his measurement axis.

**For $1/2<p\le 3/5$, no protocol of this form with independent candidate directions can reproduce all joint probabilities.** The two marginal laws can differ, vary with $p$, and initially may even be singular. Alice may use arbitrary additional randomization in choosing her outcome and message. The companion positive result constructs independent candidates for $p\ge29/40$. At $p=1/2$ two independent uniform directions also suffice. General one-bit protocols permit correlated directions and more general response functions at Bob, and the proposal remains open. [Positive construction](https://github.com/jh005479-sudo/open-math-agents/tree/b1f5476a33d2eaa191f9066ba68bc6771da6cd0e/research-previews/physics/one-bit-simulation-partially-entangled-qubits) · [Degorre, Laplante and Roland, choice method](https://arxiv.org/abs/quant-ph/0507120) · [Renner and Quintino](https://arxiv.org/abs/2207.12457)

A second result concerns the even residual distribution used after removing the local branch from the steering density. **For every $1/2<p<1$, at least three fixed candidates are needed to sample this residual exactly, even allowing arbitrary correlations between candidates.** Tang, Wang and Bai use a larger finite list in a protocol with parallel PR boxes. Their fixed-list criterion gives the geometric starting point of this argument. [Tang, Wang and Bai, Supplemental Material S2](https://arxiv.org/html/2610.32319v1#A2.SS3)

## Why Bob's hemisphere response fixes the law

Let $\sigma=d\Omega/(4\pi)$ be uniform probability on the unit sphere. For a pure qubit with Bloch vector $v$, the probability measure $\nu_v=4(v\cdot\lambda)_+\,d\sigma$ gives Bob the Born expectation $v\cdot y$ at every axis $y$ under the response $\operatorname{sign}(y\cdot\lambda)$. The odd part of its density is $2v\cdot\lambda$, and $\int\lambda\,\operatorname{sign}(y\cdot\lambda)\,d\sigma=y/2$.

This measure is unique for that response. If another probability measure gives the same expectations, their difference integrates the sign kernel to zero for every $y$, hence for almost every $y$. The transform determines every odd spherical harmonic coefficient. Indeed the Funk–Hecke coefficient of degree $\ell=2k+1$ is proportional to $\int_0^1P_\ell(t)\,dt=(P_{2k}(0)-P_{2k+2}(0))/(4k+3)$, which is nonzero since $P_{2k}(0)=(-1)^k\binom{2k}{k}/4^k$. Fubini applies to finite measures, and ties $y\cdot\lambda=0$ have zero area in $y$ for each $\lambda$. Density of spherical polynomials in continuous functions now makes the difference an even signed measure. At $y=v$ the pure-state expectation is one, so the candidate has zero mass on the open hemisphere $v\cdot\lambda<0$. Since both measures vanish there, their even difference also vanishes on the opposite open hemisphere. The latter already carries all the mass of $\nu_v$, leaving zero mass on the equator. [Rubin on the hemispherical transform of finite measures](https://repository.lsu.edu/mathematics_pubs/1665/)

Write $C=2p-1$, $s=\sqrt{1-C^2}$, $D=\operatorname{diag}(s,s,1)$, and absorb the conventional reflection of Alice's second coordinate into $x$. Conditioned on Alice's outcome, Bob has a pure state with weighted Bloch vector $p_\pm v_\pm=(C e_z\pm Dx)/2$. Uniqueness shows that the selected direction at setting $x$ must have the unconditional steering law $4\sum_\pm p_\pm(\lambda\cdot v_\pm)_+\,d\sigma$. Use uniform probability $\eta$ on a single hemisphere, identifying a southern point with its antipode in the north. Put $z=\lambda_z\in[0,1]$ in northern coordinates and
$$
 q_x(\lambda)=(|x\cdot D\lambda|-Cz)_+,\qquad
 m(z)=\sqrt{s^2+C^2z^2}-Cz .
$$
The southern and northern masses have respective densities $q_x$ and $q_x+2Cz$ against $\eta$. Their sum has total mass one. The envelope of $q_x$ over measurements is $m$ by Cauchy–Schwarz, attained with $x$ parallel to $D\lambda$. [Renner and Quintino, Protocol 0 and Appendix C](https://arxiv.org/abs/2207.12457)

## The northern candidate

Suppose independent candidates have laws $\mu_1,\mu_2$. If each law charges the open southern hemisphere, take a southern support point from each. Choose $x$ perpendicular to both transformed points $D\lambda_1,D\lambda_2$. Because $C>0$ and the points are strictly southern, the target has density zero on open neighborhoods of both. Both candidates fall in those neighborhoods simultaneously with positive probability, so selecting either one contradicts the target law. Relabel to make $\mu_2$ supported in the closed north.

For each Borel set in the open south the first candidate therefore dominates the target mass there for every $x$. Its restriction to the south dominates $m\,d\eta$. To see this for possibly singular laws, take the absolutely continuous part relative to $\eta$, intersect the full-measure inequalities for a countable dense set of $x$, and use continuity of $q_x$ in $x$.

For a horizontal $x$, let $A_x$ be the southern wedge on which $s|x\cdot\lambda|<Cz$, in antipodal coordinates. Write $F=\int_{A_x}m\,d\eta>0$, independent of horizontal azimuth. For any northern Borel set $B$, the event that the first candidate is in $A_x$ and the second in $B$ has probability at least $F\mu_2(B)$. The target vanishes in $A_x$ and hence this is at most the northern target mass of $B$. In particular $\mu_2$ is absolutely continuous, including zero mass on the equator. Intersect this domination for a countable dense set of horizontal $x$. At each $\lambda$ take a horizontal direction orthogonal to its horizontal projection. The northern candidate's density is then at most $2Cz/F$ almost everywhere.

Rotate so $x=e_1$. Around the $e_2$ axis set $\lambda_1=\sqrt{1-y^2}\sin\phi$, $z=\sqrt{1-y^2}\cos\phi$. Under $\eta$, $y$ is uniform on $[-1,1]$ and $\phi$ uniform on $[-\pi/2,\pi/2]$, independently. The wedge is $|\phi|<\theta$ with $\theta=\arcsin C$. It has mass $2\theta/\pi$, and its $z$ integral is $C/2$. From $m\ge s-Cz$ and $\arcsin C\ge C$ we obtain
$$
 F/C\ \ge\ 2s/\pi-C/2 .
$$

## Horizontal caps distinguish the target from the candidates

Fix $r=15/16$, $u=1-r$, and for each horizontal direction $x$ consider the two caps $Q_x=\{|x\cdot\lambda|>r\}$ on the sphere. Their required target mass is $s(1-r^2)$. In fact $w=|x\cdot\lambda|$ is uniform on $[0,1]$ under $\eta$, and on $Q_x$ we have $s w>Cz$ since $w>r>C$. Thus the sum of northern and southern densities there is $2s w$.

Conditioned on $w$, the first two moments of $z$ are $(2/\pi)\sqrt{1-w^2}$ and $(1-w^2)/2$. It follows that
$$
 H=\int_{Q_x}z\,d\eta=\frac{\arccos r-r\sqrt{1-r^2}}{\pi},
 \qquad J=\int_{Q_x}z^2\,d\eta=\frac{u^2}{2}-\frac{u^3}{6}.
$$
The second candidate's cap mass is bounded, uniformly in $x$, by $B=2H/(2s/\pi-C/2)$.

Write the first candidate's law as $m\,d\eta$ on the southern hemisphere plus a nonnegative remainder on the sphere. A fixed point has probability at most $\alpha=2\arccos(r)/\pi$ of belonging to $Q_x$ under uniform horizontal azimuth $x$. This maximum occurs at the equator. The remainder's total mass is at most $C/2+2(1-s)/3$, by integrating the chord lower bound $m\ge s+(1-s)z^2-Cz$. The tangent bound $m\le 1-Cz-C^2(1-z^2)/2$ gives the following upper bound on the **average** first-candidate cap mass:
$$
 A=u+C\frac{r\sqrt{1-r^2}}{\pi}
       -\frac{C^2}{2}(u-J)+\frac{2\alpha}{3}(1-s).
$$
Here the linear coefficient is $\alpha/2-H$. The square root bounds follow respectively by concavity in $z^2$ and by $\sqrt{1-t}\le1-t/2$.

The probability of hitting $Q_x$ with either independent candidate is $a_x+b_x-a_x b_x$ for $a_x=\mu_1(Q_x),b_x=\mu_2(Q_x)$. The output is one of these candidates. Using $b_x\le B<1$ and then averaging gives the necessary inequality $s(1-r^2)\le A+B-AB$.

For $0<C\le 1/5$, $A$ increases with $C$, since $r\sqrt{1-r^2}/\pi>(u-J)/5$. Also $B$ increases and the target decreases. At the endpoint the exact rational checker gives $A<0.0852$, $B<0.0356$, and $s(1-r^2)>0.1186$. The first two bounds imply $A+B-AB<0.1186$. The sharper rational comparison in the checker leaves a gap greater than $1/1000$ throughout the interval. It uses $3.14<\pi<22/7$, rational bounds on $\sqrt{31}$ and $\sqrt{24/25}$, and $\arccos(15/16)=2\arctan(1/\sqrt{31})$ with the degree-five alternating-series upper bound. [Exact rational checker](verify.py)

## Two correlated candidates on the residual branch

Removing the common northern term gives the even residual law, with density $q_x/(1-C)$ on each hemisphere against $\eta$. Suppose a setting-independent pair, with any joint distribution, could realize these laws by selection. If a point in its joint support has two off-equator components, take $x$ perpendicular to both of their transformed directions. The strict inequality $|x\cdot D\lambda|<C|\lambda_z|$ then holds throughout neighborhoods of both components. The pair visits their product with positive probability, whereas the required residual assigns zero mass to their union. This rules out such a support point. Almost surely the pair therefore contains at least one equatorial direction. Two equatorial directions have probability zero, since every residual law has zero equatorial mass. At each fixed setting selection must almost surely return the unique off-equator direction. Its law is independent of $x$, although the residual gives positive mass near the north pole for $x=e_z$ and zero there for $x=e_1$. This proves the three-candidate lower bound. Allowing correlation for the full steering law is a separate open possibility.

## Replay

Run the standard-library rational checks with Python 3.12. The three Lean declarations check the endpoint monotonicity calculation, the two-candidate hit bound, and the final numerical contradiction. The hemispherical inversion, support, and integration arguments are given in the manuscript. The Lean file uses Lean 4.33.1 and Mathlib commit `0df444a360ea60ab8c11dca51a86af692955474`. [Scalar Lean lemmas](Obstruction.lean)
