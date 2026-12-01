# Exact projective-simulation thresholds for the real IC3 measurement and for simplexes

For the six-ray real IC3 qutrit measurement of Brinster, Tirler and coauthors, the exact critical visibility is $144/169=0.852071\ldots$. The authors already determined the threshold numerically as 0.8521 and extracted a projective decomposition. We give rational matrices for both directions, including an explicit simulation on the original qutrit. We also give a common simulation above 65.055% visibility for every qutrit measurement real in one basis, and the exact threshold for a regular simplex in every dimension. The conjecture about the least visibility over **all** qutrit POVMs remains open. [Brinster et al., PRX Quantum 7, 033005, Table I, Eq. (34), Sec. V and Appendix D](https://doi.org/10.1103/nsjr-vnmg) · [Full text](https://arxiv.org/html/2511.04446v2) · [Cobucci et al., PRL 136, 060201](https://doi.org/10.1103/slt1-gfv6) · [Proposal](https://github.com/lefttosolve2/open-math-agents/pull/154912)

Use trace-preserving depolarization $\Phi_v(X)=vX+(1-v)\operatorname{Tr}(X)I/d$. For a finite-outcome POVM $E$, its critical visibility is the largest $v\in[0,1]$ such that $\Phi_v(E)$ is a mixture of projective measurements on the same complex $d$-dimensional space, with classical relabeling. Each component admits a refinement into an orthonormal basis with a deterministic output for each basis vector. Independent random labels sampled in advance reproduce stochastic postprocessing. Mixing any simulation with the uniformly depolarized one reaches every smaller visibility.

## The six-ray qutrit measurement

In the standard real coordinate basis, take $p=(e_i\pm e_j)/\sqrt2$ for each $1\le i<j\le3$. The six effects are $E_p=P_p/2$ with $P_p=pp^T$. The two projectors in each plane sum to the plane projection, giving $\sum E_p=I$. These are the ideal target effects in the trapped-ion experiment. The results below concern depolarization of that ideal measurement. The experimental deviations from it have their own statistics. Brinster et al. report 0.8529 at hierarchy level two and 0.8521 at levels three and four. Their starred entry identifies a matching decomposition obtained from the numerical solution.

**Simulation at $144/169$.** Assign the orthonormal basis
$$
(12,13,-5)/\sqrt{338},\quad (12,-13,-5)/\sqrt{338},\quad (5,0,12)/13
$$
to the rays $(1,1,0),(1,-1,0),(1,0,1)$ respectively, where ray coordinates stand for their normalized directions. Choose a uniform signed permutation of the coordinate axes and apply it to the basis and the three labels. Transitivity gives each of the six resulting effects trace $1/2$. The stabilizer of a target ray under signed permutations diagonalizes its effect in the ordered basis formed by the target, its perpendicular sibling in its coordinate plane, and the coordinate normal. Indeed the swap of the first two axes fixes $(1,1,0)$ and negates its sibling, while the independent sign change of the third coordinate negates its normal.

Write $s=5/13,c=12/13$. Conditional on a target label, each of the three displayed basis roles has equal weight. The three diagonal entries of its effect normalized to trace one are
$$
\frac{(1+c)^2+(s+c)^2}{6},\quad
\frac{(1-c)^2+(s-c)^2}{6},\quad
\frac{s^2}{3}.
$$
The last two are equal since $s^2+c^2=1$ and $3c=2+2s$. This yields $\Phi_{1-s^2}(E_p)$ exactly.

**Witness for all complex bases.** Put $\delta=1/20$, let $R_p$ be the projector onto the coordinate normal for $p$, and score a POVM $M$ by $\sum_p\operatorname{Tr}(A_p M_p)$ with $A_p=P_p+\delta R_p$. The noisy target scores $1+2v+\delta(1-v)$. A relabeled basis with at most two different labels scores at most $2(1+\delta)$, because the projection assigned to any label is bounded by $I$ and $A_p\succeq0$. For three distinct labels, signed permutations give three orbits. In each row of the table the unit normalizations on ray labels are implicit. A single Hermitian matrix $Y$ dominates all three $A_p$ in that row, so the sum of the three scores is bounded by $\operatorname{Tr}Y$ for any complex orthonormal basis.

| Representative labels | Number of triples | $Y$ | $\operatorname{Tr}Y$ |
|---|---:|---|---:|
| $(1,1,0),(1,-1,0),(1,0,1)$ | 12 | $\frac1{676}\begin{pmatrix}770&0&158\\0&650&0\\158&0&413\end{pmatrix}$ | $141/52$ |
| $(1,1,0),(1,0,1),(0,1,1)$ | 4 | diagonal $161/180$, every off-diagonal $19/90$ | $161/60$ |
| $(1,1,0),(1,0,1),(0,1,-1)$ | 4 | $(1+\delta)I-uu^T/3$, $u=(1,-1,-1)^T$ | $43/20$ |

The first orbit contains two sibling rays. Every remaining triple uses one ray from each plane, and the sign of the product of its three pairwise overlaps distinguishes the last two orbits. The third set is perpendicular to $u$, which gives its matrix bound directly. For every representative the seven principal minors of each $Y-A_p$ are nonnegative. The accompanying verifier performs these exact determinant tests on all 20 triples after conjugation. It also averages the explicit 48 projective bases and compares all six output matrices entry by entry. Hence $1+2v+(1-v)/20\le141/52$, or $v\le144/169$. The displayed simulation saturates the bound.

## A simulation for all real qutrit measurements

Every finite-outcome qutrit POVM real in a common basis is projectively simulable at visibility
$$
v_{\mathrm r}=\frac{46830944833303027454356302}{71985696483471947771340625}
=0.650559\ldots .
$$
This applies in particular to all rank-one qutrit POVMs with at most four nonzero effects, even when supplied in a complex basis. For four effects form the $3\times4$ synthesis matrix $F$ with the weighted effect vectors as columns. Since $FF^\dagger=I_3$, its Gram matrix is $I_4-cc^\dagger$ for a unit kernel vector $c$. Column phases make $c$ real. The resulting real Gram matrix is realized by the projections of the four coordinate vectors onto the real three-plane $c^\perp$. Two spanning frames with the same Gram matrix differ by a unitary, by extending the inner-product-preserving map between their columns. Three nonzero rank-one effects already form a basis measurement.

The following construction specializes the tilted-plane method of the [earlier universal qutrit preview](https://github.com/jh005479-sudo/open-math-agents/tree/683b8800e5929626df5679452d18ccabb6a1c598/research-previews/physics/optimal-qutrit-projective-simulability). The tangent moments and the qubit bound both change. First refine every real effect spectrally, with the finite-outcome merging deferred to the end. Write the resulting measurement as $E_i=a_iP_i$, $P_i=p_ip_i^T$, $\sum_i a_iP_i=I$. Sample label $j$ with probability $a_j/3$. Set $p=p_j,P=P_j,Q=I-P$, and sample a real unit vector $u\perp p$ with the moments below. For unit coefficient pairs $(h,k),(g,l)$ put
$$
 y=hp+ku,\quad z=gp+lu,\quad y'=-kp+hu,\quad z'=-lp+gu,\quad
 V=z'(y')^T+Q-uu^T .
$$
Assign the physical projector $yy^T$ to $j$. The restriction of $V$ to $y^\perp$ is an isometry onto $z^\perp$, and $Vy=0$. Thus $V^TE_iV$ forms a real qubit POVM on $y^\perp$. Simulate it at $\eta=433/500<\sqrt3/2$, then adjoin $yy^T$ to each projective basis used for that simulation.

To justify the qubit step, refine real qubit effects spectrally. With their real rank-one rays $D_i$ fixed, the polytope of weights $b_i\ge0$, $\sum_i b_iD_i=I_2$, is bounded by taking traces. Its vertices have at most three nonzero weights, since the real symmetric $2\times2$ matrices have dimension three. Decompose into its vertices and invoke the three-outcome qubit simulation at any visibility strictly below $\sqrt3/2$. Fewer outcomes can be padded with zero effects. The conditional plane contribution for effect $X=E_i$ is therefore
$$
\eta V^TXV+\frac{1-\eta}{2}\operatorname{Tr}[(I-zz^T)X](I-yy^T).
$$
[Hirsch, Quintino, Vértesi, Navascués and Brunner, Appendix D, Lemma 6](https://arxiv.org/abs/1609.06114)

Put $U=uu^T$. The real circular moments are $\mathbb EU=Q/2$ and $\mathbb E[UXU]=(2QXQ+\operatorname{Tr}(QX)Q)/8$ for real symmetric $X$; odd moments vanish. A finite sample realizes these identities in any real orthonormal plane basis. Take the two coordinate magnitudes to be $(1,0)$ with probability $1-625/1152$ and $(3/5,4/5)$ otherwise, then independently permute them uniformly and choose independent random signs. Each squared coordinate averages to $1/2$, its fourth power to $3/8$ and their squared product to $1/8$.

With $a=kl$, $b=hg-1$, the following rows give the averaged $V^TXV$ and $\operatorname{Tr}[(I-zz^T)X](I-yy^T)$, respectively. They follow by expanding the displayed matrices and inserting those second and fourth moments. In particular the real average retains the contribution of both off-diagonal factors in the isometry.

| | $QXQ$ | $PXQ+QXP$ | $\operatorname{Tr}(PX)P$ | $\operatorname{Tr}(QX)Q$ | $\operatorname{Tr}(QX)P$ | $\operatorname{Tr}(PX)Q$ |
|---|---|---|---|---|---|---|
| $F$ | $1+b+b^2/4$ | $a(1+b/2+hg/2)$ | $a^2$ | $b^2/8$ | $g^2k^2/2$ | $h^2l^2/2$ |
| $G$ | $a^2/4$ | $hga$ | $a^2$ | $1-(k^2+l^2)/2+a^2/8$ | $k^2(1-l^2/2)$ | $l^2(1-k^2/2)$ |

Set $T(X)=\sum_j a_j\operatorname{Tr}(P_jX)P_j$. Averaging the six columns over the seed, a row $d$ has triple of coefficients on $(X,\operatorname{Tr}(X)I,T(X))$ equal to $A(d)/3$, where
$$
 A(d)=(d_1+2d_2,\ d_4+d_5+d_6,\ d_1-2d_2+d_3+d_4-d_5-d_6).
$$
For example $\sum a_j Q_jXQ_j=X+T(X)$, while each crossed trace column sums to $\operatorname{Tr}(X)I-T(X)$. The first-projector contribution is $(a_i/3)(h^2P_i+k^2Q_i/2)$. For $c=(3h^2-1)/2$ the complete coefficient triple is
$$
 C=(c/3,(1-c)/9,0)+(\eta/3)A(F)+((1-\eta)/6)A(G).
$$
Define $D(m,n)=((n^2-m^2)/(n^2+m^2),2mn/(n^2+m^2))$. Use the same physical tilt $(h,k)=D(8,41)$ with two virtual tilts $(g,l)=D(9,25)$ and $D(4,11)$. Denote their triples $C_1,C_2$. Direct rational substitution gives
$$
 w=\frac{144230512894338092}{189123429813474629},\qquad
 wC_1+(1-w)C_2=(v_{\mathrm r},(1-v_{\mathrm r})/3,0).
$$
The frame-dependent term cancels for every choice of seed POVM. Mixing the two finite protocols with these probabilities realizes the desired common visibility.

## Exact thresholds of regular simplex measurements

Let $d\ge2$. A rank-one tight POVM with $d+1$ equal-trace effects is a regular simplex measurement. Its threshold is
$$
 v_* = 1-\frac1{(1+\sqrt{d+1})^2}.
$$
Thus the qubit trine has threshold $\sqrt3/2$, and the four-ray qutrit simplex has threshold $8/9$. The simplex here has $d+1$ outcomes; the qutrit Hesse SIC has nine.

In $\mathbb R^{d+1}$ put $c=(1,\ldots,1)^T/\sqrt{d+1}$, use its perpendicular space and set $f_i=e_i-c/\sqrt{d+1}$. Then $\sum f_i=0$, $\sum_i f_if_i^T=I_{c^\perp}$ and the effects $E_i=f_if_i^T$ have trace $\alpha=d/(d+1)$. This model includes all the stated complex frames: their Gram projection has corank one, and its complementary rank-one projection has every diagonal $1/(d+1)$. Column phases make its spanning vector $c$.

Put $t=(1+\sqrt{d+1})^{-1}$, so $dt^2+2t=1$. Uniformly choose an omitted label $i$ and measure in the basis $w_j=f_j-tf_i$ for $j\ne i$. The relations $\langle f_i,f_j\rangle=-1/(d+1)$ for $i\ne j$ and $\|f_i\|^2=\alpha$ give an orthonormal basis through the identity for $t$. Summing over the omitted labels yields averaged effect
$$
\frac{(d+2t-t^2)E_j+t^2 I}{d+1}
=(1-t^2)E_j+t^2I/(d+1)=\Phi_{1-t^2}(E_j).
$$

For the reverse bound let $P_i=E_i/\alpha$ and score by $L(M)=\sum_i\operatorname{Tr}(P_iM_i)$. The noisy target scores $1+(d-1)v$. A repeated label in a deterministic basis yields at most $d-1$ since each distinct label contributes at most one. For $d$ distinct labels let $V$ have the corresponding unit frame vectors as columns. Its Gram matrix $G$ has diagonal one and all off-diagonals $-1/d$, hence eigenvalues $1/d$ once and $(d+1)/d$ with multiplicity $d-1$. The positive square root has constant diagonal
$$
 b=\frac{1+(d-1)\sqrt{d+1}}{d\sqrt d}.
$$
For $S=(VV^\dagger)^{1/2}$, one has $V^\dagger S^{-1}V=G^{1/2}$ by the polar decomposition. Thus for every selected unit ray $p_i$, $\langle p_i,S^{-1}p_i\rangle=b$, implying $P_i\preceq bS$ by Cauchy–Schwarz. Summing over assigned basis projectors gives score at most $b\operatorname{Tr}S=db^2=1+(d-1)(1-t^2)$. This exceeds $d-1$ since $(d-1)t^2<dt^2<1$. The simulation above attains the same score. This dual calculation uses the standard square-root measurement geometry of symmetric ensembles. [Eldar and Forney, IEEE Transactions on Information Theory 47 (2001)](https://arxiv.org/abs/quant-ph/0005132)

## Verification

Run both standard-library scripts with Python 3.12. The first verifies the six IC3 effects, 216 deterministic label assignments and 420 rational principal minors. The second reconstructs 216 real matrix entries for both tilted-plane maps on the symmetric matrix basis, checks the real-class visibility and mixture, and tests four simplex bases and their 12 nonzero assigned overlaps in dimension three.

    python3 six_ray.py
    python3 check.py

With Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474, run the following for three supporting lemmas covering the witness threshold implication, the simplex channel coefficient, and the exact real-channel mixture. The POVM constructions and upper bounds on arbitrary bases are the analytic proofs above.

    lake env lean Supporting.lean
