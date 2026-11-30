# A universal projective simulation above 56.46% visibility for qutrits

Every finite qutrit POVM can be simulated by randomized projective measurements on the original three-dimensional system after depolarization at visibility

$$
v=\frac{34117122340179380853}{60419720374902653135}
\quad\text{with}\quad
0.56466<v<0.56467.
$$

This includes noncovariant measurements with any number of outcomes. The conjectured universal visibility $(1+4\cos(\pi/9))/6\approx0.79313$ remains open. Wang's November 2026 manuscript proves the conjectured threshold for the Weyl–Heisenberg covariant family and reports a universal lower bound $(3+\sqrt6)/12\approx0.45412$. The construction below uses the known qubit simulation theorem and improves that universal lower bound. [Original problem and numerical evidence, Cobucci et al.](https://arxiv.org/abs/2508.03652) · [Wang, pinned manuscript, Section 3](https://github.com/vexpaer/oqp-n22/blob/ec300aba62df73e38473a322d4fecf29f37042b9/paper/oqp_n22_paper.tex) · [Left to Solve proposal](https://github.com/lefttosolve2/open-math-agents/pull/154912)

## Two planes and one measurement outcome

It suffices to handle a rank-one refinement $E_i=a_iP_i$, with $P_i=|p_i\rangle\langle p_i|$ and $\sum_i a_iP_i=I$. Discard zero effects. Refining then merging measurement outcomes commutes with the depolarizing map $X\mapsto vX+(1-v)\operatorname{Tr}(X)I/3$.

Sample a label $j$ with probability $a_j/3$. Write $p=p_j$, $P=P_j$ and $Q=I-P$. Sample a unit vector $u$ in the complex plane $p^\perp$ with the Haar moments specified below. Choose real nonnegative numbers $h,k,g,l$ with $h^2+k^2=g^2+l^2=1$. Form two directions and their unit perpendiculars in $\operatorname{span}(p,u)$,

$$
y=hp+ku,\qquad z=gp+lu,\qquad
y'=-kp+hu,\qquad z'=-lp+gu.
$$

The first physical projector is $|y\rangle\langle y|$. Assign this outcome to the sampled label $j$. On its orthogonal plane use the isometry $V:y^\perp\to z^\perp$ sending $y'$ to $z'$ and acting as the identity on the common orthogonal line. Extend $V$ by zero on $y$. With $U=|u\rangle\langle u|$, its three-dimensional matrix is $V=|z'\rangle\langle y'|+Q-U$.

The operators $V^\dagger E_iV$ sum to the identity on $y^\perp$. On that plane simulate this qubit POVM at visibility $\eta=40/49<\sqrt{2/3}$. Thus the complementary-plane effect for a target $X=E_i$ is

$$
\eta V^\dagger X V+
  \frac{1-\eta}{2}\operatorname{Tr}\big((I-|z\rangle\langle z|)X\big)
                (I-|y\rangle\langle y|).
$$

Every qubit POVM admits this simulation by the qubit theorem of Hirsch, Quintino, Vértesi, Navascués and Brunner. The strict inequality for $\eta$ also suffices for their formulation with an arbitrarily small loss. Finite-dimensional compactness and Carathéodory's theorem give a finite mixture of qubit projective measurements for a finite outcome set. Classical relabeling can be sampled in advance. Adjoin $|y\rangle\langle y|$ to each resulting choice of plane projectors and merge repeated output labels. The result is a projective measurement on the qutrit. The virtual plane $z^\perp$ only specifies which qubit measurement to simulate. [Hirsch et al., Lemma 1 and Appendix D](https://arxiv.org/abs/1609.06114)

## Averaging the tilted projections

The tangent moments are $\mathbb E U=Q/2$ and $\mathbb E[UXU]=(QXQ+\operatorname{Tr}(QX)Q)/6$. Multiplication of $u$ by a uniform fourth root of unity cancels terms with nonzero phase exponent $\pm1,\pm2$. These are all the moments the protocol uses. They have a finite exact realization. In an orthonormal basis of the plane take $u=\omega(\sqrt t,\omega'\sqrt{1-t})$ with independent uniform fourth roots $\omega,\omega'$. With total probability $239/864$ take $t=0$ or $1$ equally, otherwise take $t=9/25$ or $16/25$ equally. Then $\mathbb E t=1/2$ and $\mathbb E t^2=1/3$. Expanding the entries gives both stated operator moments.

For fixed $P$, write an averaged map on $X$ in the six coordinates of this table. Put $s=kl$ and $d=hg-1$. Row $F$ is the average of $V^\dagger XV$. Row $G$ is the average of the trace times the physical plane projector in the preceding formula.

| | $QXQ$ | $PXQ+QXP$ | $\operatorname{Tr}(PX)P$ | $\operatorname{Tr}(QX)Q$ | $\operatorname{Tr}(QX)P$ | $\operatorname{Tr}(PX)Q$ |
|---|---:|---:|---:|---:|---:|---:|
| $F$ | $1+d+d^2/6$ | $s(1+d/2)$ | $s^2$ | $d^2/6$ | $g^2k^2/2$ | $h^2l^2/2$ |
| $G$ | $s^2/6$ | $hgs/2$ | $s^2$ | $1-(k^2+l^2)/2+s^2/6$ | $k^2(1-l^2/2)$ | $l^2(1-k^2/2)$ |

For the first row, the phase-independent part of $V$ is $Q+sP+dU$. The other two terms are $-gk|u\rangle\langle p|$ and $-hl|p\rangle\langle u|$. Squaring into $V^\dagger XV$, only the phase-independent block and the two separate squares survive. Apply the two tangent moments and $PXP=\operatorname{Tr}(PX)P$. For the second row the phase-independent projectors are $I-h^2P-k^2U$ and $I-g^2P-l^2U$. Their off-diagonal terms contribute $hgkl(PXQ+QXP)/2$ after multiplication and averaging.

The dependence on the input frame is captured by a single map $T(X)=\sum_j a_j\operatorname{Tr}(P_jX)P_j$. Average each of the six columns over $j$ using $\sum_j a_jP_j=I$. For a row $(b_1,\ldots,b_6)$, the result in coordinates $(X,\operatorname{Tr}(X)I,T(X))$ is $A(b)/3$, where

$$
A(b)=\big(b_1+2b_2,\ b_4+b_5+b_6,\ b_1-2b_2+b_3+b_4-b_5-b_6\big).
$$

For example, $\sum_j a_jQ_jXQ_j=X+T(X)$, $\sum_j a_j(P_jXQ_j+Q_jXP_j)=2X-2T(X)$, and $\sum_j a_j\operatorname{Tr}(Q_jX)Q_j=\operatorname{Tr}(X)I+T(X)$. The two remaining crossed trace terms each give $\operatorname{Tr}(X)I-T(X)$.

Put $c=(3h^2-1)/2$. For outcome $i$, its first-projector contribution is $(a_i/3)\,[h^2P_i+k^2(I-P_i)/2]$. Thus the complete effect for $X=E_i$ has coefficient triple

$$
C=\left(\frac c3,\frac{1-c}{9},0\right)
       +\frac\eta3 A(F)+\frac{1-\eta}{6}A(G).
$$

## Canceling the frame term

Use $(h,k)=(425,168)/457$ for both protocols. In the first one set $(g,l)=(133,156)/205$ and in the second set $(g,l)=(88,105)/137$. Each pair has unit length. Denote the resulting triples by $C_1,C_2$. The first has positive frame coefficient and the second negative. Select the first protocol with probability

$$
w=\frac{8083278881655}{8265673883989};
\qquad
w C_1+(1-w)C_2=\left(v,\frac{1-v}{3},0\right).
$$

The rational identity follows by substitution in the table. It holds for every possible frame map $T$. The resulting qutrit projector mixtures therefore give exactly $vE_i+(1-v)\operatorname{Tr}(E_i)I/3$ for every outcome, proving the claim.

## Replay

Run `python3 check.py` with the standard library. It checks the rational mixture in two ways and rederives both table rows from the finite complex tangent sample for every matrix unit. The 324 exact complex entries cover both plane maps and both tilt choices. The independent superoperator checks use $\operatorname{Tr}_{\rm super}(X\mapsto V^\dagger XV)=|\operatorname{Tr}V|^2$ and the diagonal response of an orthonormal seed frame.

Run `lake env lean Visibility.lean` with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1. Three declarations check the parameter bounds, the three rational coefficients, and cancellation for operators in any rational vector space. The projection construction and its reduction to those coefficients are the written matrix proof above.
