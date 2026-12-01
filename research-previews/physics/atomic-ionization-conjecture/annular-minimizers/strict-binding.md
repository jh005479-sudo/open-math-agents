# A finite-charge consequence under strict binding

Suppose a single immobile nucleus of charge $Z\ge4$ strictly binds $N$ antisymmetric fermions, $E_{N,Z}<E_{N-1,Z}$, in the nonrelativistic three-dimensional Coulomb Hamiltonian. Let $u=1$ for the spinless model and $u=2$ for the usual two-spin Hilbert space. With $B=\beta_{31/10}^{-1}=1.082855728758\ldots$, the weighted estimate of Hundertmark, Pattakos and Schulz (HPS) gives
\[
 N<BZ+3.48Z^{1/3}\quad(u=1),\qquad N<BZ+4.13Z^{1/3}\quad(u=2).
\]
The new input is the unrestricted Coulomb constant at exponent $31/10$ from the accompanying [variational proof](README.md). The cubic estimates in our earlier note give smaller coefficients on the $Z^{1/3}$ term. The two bounds can be used together by taking their minimum. The proposed $Z+C$ bound for the spinless model counts ground-energy eigenstates even at threshold. The bounds here assume strict binding. The separate 2026 OpenAI manuscript states $Z+CM$ for $M$ nuclei and two spin states under strict binding, explicitly excluding threshold eigenvectors from its count. [HPS, arXiv v1](https://arxiv.org/html/2504.18487v1) · [Earlier cubic and threshold-inclusive quadratic estimates](https://github.com/jh005479-sudo/open-math-agents/blob/d65f93b884c4bca5b5b2a1e0525f6b72e1f5c7a4/research-previews/physics/atomic-ionization-conjecture/README.md) · [OpenAI, Theorem 1.1](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Uniform-excess-charge-for-Coulomb-molecules-and-the-outer-radius-of-neutral-atoms-September-24-2026/build/sections/01-introduction.tex#L32-L50)

## Finite-charge comparison

All equation numbers refer to HPS arXiv v1. Put $s=31/10$. With strict binding, equations (3.6)–(3.10) and Lemma 6.4 give
\[
 (N-1)\alpha_{N,s}< Z(1+A_uN^{-2/3}),\qquad
 A_2=\frac{s^2-1}{8}\,C_{s-1}^{-1/(s-1)}\kappa.
\]
Here (6.14) applies for all $s\ge2$. Since $s-1\ge2$, the moment comparison after (6.14) gives $C_{s-1}^{-1/(s-1)}\le C_2^{-1/2}$. In (7.34), $C_2^{-1/2}\kappa=(4/\sqrt3)(2\cdot1.456/9)^{1/3}<1.5855$. The spin factor is explicit in the kinetic inequality (6.12), with factor $u^{-2/3}$, and in the Bohr energy bound of Lemma A.7, with factor $u^{2/3}$. Their product as upper bounds on $\int\rho^{5/3}$ therefore scales as $u^{4/3}$. The square root in (6.10)–(6.13) gives $A_u=(u/2)^{2/3}A_2$. Thus we can use $A_2<1.707$ and $A_1<1.076$. These steps use the virial relation in the actual fermionic sector. [HPS, kinetic estimates](https://arxiv.org/html/2504.18487v1#S6) · [HPS, Appendix A](https://arxiv.org/html/2504.18487v1#A1)

For a smoothing radius $0<\tau\le1/2$, (5.50)–(5.51) in Lemma 5.9 apply throughout $2\le s\le4$. The multiplier
\[
 f(\tau,s)=\tfrac s2(\tfrac s2-1)\left[\tfrac4{15}
 +(2-\tfrac s2)\tfrac8{105}\tau+(2-\tfrac s2)\tfrac{448}{625}\tau^2\right]
\]
is at most $f=0.314$ here. By convexity $[(1+\tau)^{s+2}-(1-\tau)^{s+2}]/[2\tau(s+2)]\ge1$. Dividing (5.50) by this positive factor and using Lemma A.8 as in (7.3) yields
\[
 (1-s\tau^2/3)N/B-1/\tau\le (1+f\tau^2)(N-1)\alpha_{N,s}.
\]
This uses the independent smoothing and kinetic lemmas in their stated ranges, together with the present classical variational result. [HPS, smoothing](https://arxiv.org/html/2504.18487v1#S5) · [HPS, equations (7.1)–(7.5)](https://arxiv.org/html/2504.18487v1#S7.SS1)

If $N<BZ$ the result is immediate. Otherwise $x=N/Z\ge B$ and Lieb's estimate $N<2Z+1$ gives $x\le9/4$. Choose $\tau=cN^{-1/3}$ with $c=3/4$ for $u=1$ and $c=7/10$ for $u=2$. Since $N\ge BZ\ge4$, in each case $\tau<1/2$. Substitution into the previous inequalities and division by $Z^{1/3}$ give
\[
 \frac{N-BZ}{Z^{1/3}}<
 B(A_u+fc^2)x^{-2/3}
 +Bfc^2 A_u 4^{-2/3}x^{-4/3}
 +(B/c+sc^2/3)x^{1/3}.
\]
The right side is convex in $\log x$, as a positive sum of exponentials. Its maximum is attained at one of $B,9/4$. At those two endpoints, respectively, rational upper bounds from the verifier are $3.43813,3.47056$ for $u=1$ and $4.12022,3.90197$ for $u=2$. This proves the two stated finite-charge bounds. [Lieb's bound](https://doi.org/10.1103/PhysRevA.29.3018)

The proof does not pass (3.10) or the weighted kinetic estimates through a threshold limit. The earlier threshold-inclusive quadratic estimate uses Nam's separate ground-eigenvalue theorem.
