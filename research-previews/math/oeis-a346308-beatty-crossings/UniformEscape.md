# Bounded discrepancy bands have zero upper Banach density in OEIS A346308

Let \(A_n\) be the increasing common positive terms of the Beatty sequences for \(\sqrt2\) and \(\sqrt3\), indexed from \(n=1\). Write \(d_n=A_n-\lfloor n\sqrt6\rfloor\). For every fixed real \(H\ge0\),
\[
 \lim_{L\to\infty}\ \sup_{u\ge0,\ k\in\mathbb R}
 \frac1L\#\{u<n\le u+L:\ |d_n-k|\le H\}=0. \tag{1}
\]
Here \(u,L\) are integers. This applies to the unshifted sequence in the OEIS question. In particular, even if there are infinitely many exact matches, the fraction of matches in **every sufficiently long block** is arbitrarily small. The result also holds for a band whose center is chosen separately in each block. It implies that the ranges of the discrepancies on length-\(L\) blocks tend uniformly to infinity. No rate of decay is asserted. The source asks whether the discrepancies take arbitrarily large positive and negative values and attain zero infinitely often. [OEIS A346308](https://oeis.org/A346308)

## A uniform occupation lemma for torus rotations

On the torus \(X=\mathbb R^s/\mathbb Z^s\), let \(T(x)=x+v\), where 1 and the coordinates of \(v\) are rationally independent. Let \(D\) be Borel with boundary of Haar measure zero, put \(\gamma=|D|\), and assume \(\gamma\notin\mathbb Z+v\cdot\mathbb Z^s\). Define \(f=1_D-\gamma\) and \(S_j(x)=\sum_{i=0}^{j-1}f(T^ix)\), including \(S_0=0\). For any \(h\ge0\),
\[
 \lim_{N\to\infty}\sup_{x\in X,\ c\in\mathbb R}
 \frac1N\#\{0\le j<N:\ |S_j(x)-c|\le h\}=0. \tag{2}
\]

Suppose instead that there are lengths \(N_l\to\infty\), base points \(x_l\) and centers \(c_l\) for which the proportion is at least \(\varepsilon>0\). Compactify the height line by two endpoints and write \(K=X\times[-\infty,\infty]\). Translation in the height coordinate fixes both endpoints. On \(K\) use the Borel map
\[
 F(x,t)=(Tx,t+f(x)).
\]
Average unit masses on \(F^j(x_l,-c_l)\) for \(0\le j<N_l\). Compactness gives a subsequential weak probability limit \(\mu\). Its projection on \(X\) is Haar measure: the projection is invariant under the continuous translation by telescoping, and an irrational torus translation is uniquely ergodic. Thus \(\partial D\times[-\infty,\infty]\) is \(\mu\)-null. For every continuous test function \(g\) on \(K\), \(g\circ F\) is bounded and continuous outside this null set. Its integrals therefore converge under weak convergence. Telescoping the integrals of \(g\circ F-g\) gives \(F_*\mu=\mu\). The portmanteau inequality for the closed strip \(X\times[-h,h]\) gives it mass at least \(\varepsilon\).

The finite-height region has positive mass and its inverse image under \(F\) equals itself. Restrict to it and normalize, obtaining an invariant probability \(\nu\) on \(X\times\mathbb R\). Its projection is again Haar measure. Disintegrate \(\nu\) into conditional height probabilities \(\nu_x\). All spaces are standard Borel. Invariance, invertibility of the base rotation and uniqueness of disintegration give \(\nu_{Tx}=(t\mapsto t+f(x))_*\nu_x\) almost everywhere. The lower median
\[
 m(x)=\inf\{r\in\mathbb Q:\nu_x((-\infty,r])\ge 1/2\}
\]
is finite, measurable, and translation equivariant, including when there are atoms or nonunique medians. Consequently \(m(Tx)=m(x)+1_D(x)-\gamma\) almost everywhere. Then \(h(x)=e^{2\pi i m(x)}\) is an \(L^2\) eigenfunction with eigenvalue \(e^{-2\pi i\gamma}\). At any nonzero Fourier coefficient of \(h\), translation multiplies that coefficient by \(e^{2\pi i \ell\cdot v}\). This forces \(\gamma\in\mathbb Z+v\cdot\mathbb Z^s\), a contradiction. This proves (2). The transfer-function eigenvalue obstruction is classical in bounded-remainder theory. The occupation argument uses a finite-height component of a weak limit to obtain the transferable probability law. [Grepstad and Lev, §2.2](https://arxiv.org/abs/1404.0165)

## From positions to sequence indices

Take \(v=(\alpha,\beta)=(1/\sqrt2,1/\sqrt3)\) and \(D=[1-\alpha,1)\times[1-\beta,1)\). Its area is \(\gamma=1/\sqrt6\). The four numbers \(1,\alpha,\beta,\gamma\) are rationally independent: after clearing the rational denominators they are multiples of the standard basis \(1,\sqrt2,\sqrt3,\sqrt6\) of the biquadratic field. Thus (2) applies. Let \(C(t)=\sum_{0\le m<t}1_D(T^m0)\). At \(m\ge1\), the jump \(\lfloor(m+1)\alpha\rfloor-\lfloor m\alpha\rfloor\) indicates membership of \(m\) in the first Beatty sequence; the analogous jump handles the second sequence. At \(m=0\) neither jump occurs. Hence \(C(A_n+1)=n\). At the corresponding integer time \(t=A_n+1\) we have exactly
\[
 S_t(0)=n-\gamma(A_n+1)
       =-\gamma d_n+\gamma(\{n/\gamma\}-1).
\]
As a result, every index in the band of (1) maps injectively into the physical-time band of radius \(\gamma(H+1)\) centered at \(-\gamma k\).

Every six consecutive nonnegative integer positions contain at least one common hit. Indeed the two floor differences telescope to hit counts at least \(\lfloor6\alpha\rfloor=4\) and \(\lfloor6\beta\rfloor=3\) on such a block. Two subsets of six sites with those cardinalities intersect. Thus \(A_{n+1}-A_n\le6\). The times corresponding to \(u<n\le u+L\) fit into a half-open interval of length \(6L\) starting at \(A_{u+1}+1\). Apply (2) to that interval by starting the rotation at its first time and subtracting its initial height from the band center. After division by \(L\), the bound is six times the supremum in (2) at \(N=6L\), which tends to zero. This proves (1).

As a consequence, if \(d_n\) is bounded below, its averages over length-\(L\) blocks tend uniformly to \(+\infty\). For any fixed cutoff \(B\), (1) makes the proportion of terms between the lower bound and \(B\) tend uniformly to zero. The complementary terms exceed \(B\), and \(B\) can be taken arbitrarily large. Negating the sequence gives the corresponding statement under an upper bound. In particular, a bounded subsequence of ordinary prefix averages would force unboundedness in both directions. The separate [Lean proof of the crossing implication](https://github.com/jh005479-sudo/open-math-agents/blob/febd441067c3300f8a1eb794a7345ed92640cdc6/research-previews/math/oeis-a346308-beatty-crossings/Recurrence.lean) would then give infinitely many zeros. The existence of such a bounded subsequence is open in this argument.
