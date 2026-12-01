# A finite neighborhood around every known maximal cube witness

Let $A\in\Lambda_3$ be any trace-one Hermitian operator nonnegative on three-qubit stabilizer states. Let $E$ be any Clifford embedding of a one-qubit cube vertex with two pure stabilizer ancillas. Then $g=2-\operatorname{Tr}(EA)\ge0$ and
$$
 \|A-E\|_{\rm HS}^2\le 6g^2, \qquad \operatorname{Tr}(A^2)\le 2-2g+6g^2 . \tag{1}
$$
In particular $\operatorname{Tr}(EA)\ge5/3$ implies $\operatorname{Tr}(A^2)\le2$, including witnesses with no deterministic Pauli at all. Equality in the cap requires $A=E$, including the endpoint $5/3$. Thus a witness separating any state of purity at most $2/15$ from the three-qubit stabilizer polytope would have overlap strictly below $5/3$ with **every** such $E$. This is a restriction on the dual problem. The unrestricted conjecture stays open. The cube witnesses, their norm and their relationship to the inradius are prior results. [Liu et al., equation (3) and Conjecture 1](https://arxiv.org/html/2512.16777v2) · [Okay–Zurel–Raussendorf, Theorem 2](https://arxiv.org/abs/2104.05822) · [Zurel–Davis, §V.1](https://arxiv.org/html/2602.22336v1)

## Deficits in a fixed Pauli frame

Use Clifford coordinates so the syndrome block of two qubits is in $|00\rangle$ and the logical cube signs are positive. All cube corners are Clifford-equivalent: signed coordinate permutations of determinant one can send $(1,1,1)$ to any chosen cube sign vector. Let $\mathcal Z=\{II,ZI,IZ,ZZ\}$ on the syndrome. The coefficient $\operatorname{Tr}(EP)$ is one on the 16 tensor Paulis $P=J\otimes z$ for $J\in\{I,X,Y,Z\}$, $z\in\mathcal Z$, and is zero on the 48 other Paulis. Write $a_P=\operatorname{Tr}(AP)$, using $a_{-P}=-a_P$. Every measured Pauli has $|a_P|\le1$. Define the nonnegative deficits and their sums by
$$
 \delta_{J,z}=1-a_{J\otimes z}, \qquad
 s_J=\sum_z\delta_{J,z},\qquad d_J=\sum_z\delta_{J,z}^2.
$$
Set $s_0=s_I$, $d_0=d_I$, $L=s_X+s_Y+s_Z$ and $S=s_0+L=8g$. Orthogonality gives
$$
 8\|A-E\|_{\rm HS}^2=d_0+d_X+d_Y+d_Z+\sum_{R\text{ outside}}a_R^2. \tag{2}
$$

For commuting Hermitian Paulis $P,M$, the nonnegative joint distribution of their measurement gives $|a_P-a_{PM}|\le1-a_M$. This follows by subtracting the two contributions from the outcomes with $M=-1$. The same distribution gives $1-a_{PM}\le(1-a_P)+(1-a_M)$ by a union bound on the two negative outcomes. These facts use only stabilizer measurements.

## Two signed paths

Fix distinct nonidentity logical axes $J,K$. For an outside tensor Pauli $R$ its syndrome $X$-shift $\alpha\in\mathbb F_2^2$ is nonzero. Fix one $T\in\mathcal Z$ anticommuting with that shift. Write $T$ also for $I\otimes T$. Of the four syndrome choices each, exactly two make $H=J\otimes z$ commute with $R$ and exactly two make $N=K\otimes w$ commute with $R$. Pick any such choices. Then $H,N$ anticommute, both commute with $T$, and $R,T$ anticommute. Consequently $RH$ commutes with $NT$ and $RN$ commutes with $HT$. The endpoints of the two commuting-product paths are $R'=RHNT$ and $RNHT=-R'$. The signed Pauli $R'$ is Hermitian. Writing $\delta_H=1-a_H$ on these support labels gives
$$
 |a_R-a_{R'}|\le\delta_H+\delta_{NT},\qquad
 |a_R+a_{R'}|\le\delta_N+\delta_{HT}. \tag{3}
$$
Because all support syndrome products use only $Z$'s, the right-hand products carry the positive sign of the chosen frame.

For fixed $\alpha$, choose $R$ uniformly over the 16 positive tensor Paulis with that shift. Fix $T$ as above and choose the two legal $H,N$ independently and uniformly given $R$. The map $(R,H,N)\mapsto (R',HT,NT)$, taking the positive representative of the first **projective** label, is a bijection of this sampling space. The new first label commutes with $HT,NT$, its shift is still $\alpha$, and a second application restores the triple projectively. Therefore $a_R^2$ and $a_{R'}^2$ have equal means. The unconditional $z,w$ are independent uniform on $\mathcal Z$: the four uniform logical labels of $R$ supply a uniform pair of commutation signs with $J,K$, and the two independent choices within their prescribed syndrome parity classes supply the remaining bits. Multiplication of either index by the fixed $T$ preserves uniformity. Summing the squares in (3) and using the parallelogram identity yields
$$
 4\,\mathbb E a_R^2\le
  2\left[(d_J+d_K)/4+s_Js_K/8\right].
$$
Accounting for all three choices of $\alpha$ and 16 labels apiece gives
$$
   \sum_{R\text{ outside}}a_R^2\le6(d_J+d_K)+3s_Js_K . \tag{4}
$$

For each nonidentity $u\in\mathcal Z$ the commuting measurement also gives
$$
 |\delta_{J,z}-\delta_{J,zu}|\le\delta_{I,u},\qquad
 \delta_{I,u}\le\delta_{J,z}+\delta_{J,zu}.
$$
The six unordered pairs of syndrome indices are two pairs for each nonidentity difference $u$. The variance identity $4d_J-s_J^2=\sum_{z<w}(\delta_{J,z}-\delta_{J,w})^2$ therefore gives $d_J\le s_J^2/4+d_0/2$. The second inequality summed over the two disjoint pairs gives $\delta_{I,u}\le s_J/2$ for every logical axis $J$. Thus $d_0\le Ls_0/6$.

## Final scalar estimate

Sort the three logical sums as $s_1\ge s_2\ge s_3$. In (4) take the two smallest, then combine with (2) and the variance inequalities:
$$
 8\|A-E\|_{\rm HS}^2\le
  \tfrac{17}{2}d_0+\tfrac14(s_1^2+7s_2^2+7s_3^2)+3s_2s_3 .
$$
The quadratic in the $s_j$ on the right is convex. Its last two variable terms are $\tfrac32(s_2+s_3)^2+\tfrac14(s_2^2+s_3^2)$. On the ordered simplex $s_1+s_2+s_3=L$ the vertices are proportional to $(1,0,0),(1/2,1/2,0),(1/3,1/3,1/3)$, giving the respective values $L^2/4,L^2/2,3L^2/4$. Hence the right hand side is at most $3L^2/4+17Ls_0/12\le3(L+s_0)^2/4$. Substitution of $S=8g$ proves (1).

When $0<g<1/3$, (1) gives strict inequality. If $g=1/3$ and the norm were two, the scalar comparison in the last paragraph would have to be equality, forcing $s_0=0$. Both independent syndrome $Z$ checks would then be deterministic. The two-outcome equality classification would make $A$ an embedded cube. Any two embedded cubes have overlap an integer multiple of $1/8$ by their signed Pauli expansions, which excludes $5/3$. At $g=0$, (1) forces $A=E$. The estimate uses the three-qubit stabilizer inequalities associated to the displayed commuting paths and leaves the orientations away from all such caps unresolved.

## Checks

The path and operator estimates above are analytic. The companion standard-library script `neighborhood.py` exhausts the legal path signs, reverse pairings and syndrome frequencies, and checks (1) and (4) on rational examples with and without exact deterministic measurements.
