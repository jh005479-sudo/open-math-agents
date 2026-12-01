# The first two-qubit branch of the stabilizer-purity envelope

For a pure state on a finite register of qubits, let $p=\max_\phi|\langle\phi|\psi\rangle|^2$ be its closest-stabilizer fidelity, and let $F=2^{-n}\sum_P|\langle\psi|P|\psi\rangle|^4$ be its stabilizer purity. Write
\[
 a=\frac{1+1/\sqrt3}{2},\qquad G(h)=h^4+14h^2(1-h)^2+(1-h)^4 .
\]
For every $157/200\le p\le a$, the sharp upper envelope over all pure states in registers of at least two qubits is
\[
                           F_{\max}(p)=\frac23 G(p/a). \tag{1}
\]
The maximizers in the open interval are Clifford images of the tensor product of a tetrahedral qubit and the real qubit $\sqrt{p/a}\,|0\rangle+\sqrt{1-p/a}\,|1\rangle$, with any required fixed stabilizer ancillas. The tetrahedral qubit has three Bloch coordinates of magnitude $1/\sqrt3$. A single qubit cannot have closest fidelity below $a$.

Consequently the sharp envelope has a corner at $a$. Its derivative from below is $8/(3a)$ and its derivative from above is zero, by the sharp one-qubit formula in the preceding manuscript. Here $157/200$ is an explicit endpoint of our proof. We do not determine the maximal interval of the two-qubit branch. [Sharp envelope for $p\ge a$ and the cube phase estimate](https://github.com/jh005479-sudo/open-math-agents/blob/2172621579a05b320e0101fd8be433bc9c820a7b/research-previews/physics/bell-spectrum-purity-collision/Closest.md) · [Fourth-moment stabilizer-code cube estimate](https://github.com/jh005479-sudo/open-math-agents/blob/63307800bdea6f52f7405deaf3d39268a43fa20e/research-previews/physics/rank-seven-spectral-boundary/Fidelity.md)

The product has the stated fidelity. Any two-qubit pure stabilizer is locally Clifford equivalent to a product or a maximally entangled Bell state. Its squared overlap with our product is at most $p$, attained by the closest product stabilizer, or at most $1/2$ in the entangled case. Each fixed ancillary stabilizer can be projected out of a test stabilizer. The resulting vector is zero or a stabilizer times a scalar of modulus at most one. The real factor has largest squared stabilizer overlap $p/a$ throughout this interval. Purity is multiplicative because the Pauli basis factorizes. The known multiplicativity of stabilizer fidelity for products of stabilizer-aligned small states also gives this construction. [Bravyi et al., §6](https://arxiv.org/abs/1808.00128) · [Bipartite stabilizer normal form](https://arxiv.org/abs/quant-ph/0406168)

In the entropy notation $D_{\min}=-\log p$ and $M_2=-\log F$, (1) determines the smallest $M_2$ at each $D_{\min}$ in the indicated interval. Haug and Piroli gave the global opposite-sided bound $M_2\le4D_{\min}$ and asked about register-independent lower estimates for stabilizer entropy in this setting. Haug, Lee and Kim compared the two measures by finite-qubit optimization. Haug, Aolita and Kim studied the scaling and saturation of the entropy bounds in circuit and random-Hamiltonian models. The local sharp envelope proved here uses their physical quantities and describes the optimizing states across one specific change in the number of active qubits. [Haug and Piroli, §4](https://arxiv.org/html/2303.10152v2#S4) · [Haug, Lee and Kim](https://doi.org/10.1103/PhysRevLett.132.240602) · [Haug, Aolita and Kim, Appendix E](https://arxiv.org/html/2406.04190v3#A5)

## A polarized tetrahedral fourth moment

For normalized logical qubits $v,w$, write $v_P=\langle v|P|v\rangle$, $w_P=\langle w|P|w\rangle$, $b_P=\langle v|P|w\rangle$ for $P=I,X,Y,Z$. In the coherent two-syndrome state $\sqrt h\,|0\rangle v+\sqrt e\,|1\rangle w$, allowing the relative phase to be absorbed into $w$, the exact coefficient of $h^2e^2$ in $F$ is
\[
 A(v,w)=3\sum_P v_P^2w_P^2+
          3\sum_P|b_P|^4+\operatorname{Re}\sum_P b_P^4 .\tag{2}
\]
The other terms are $h^4F(v)+e^4F(w)$. Indeed $I,Z$ on the syndrome give the sum and difference of $hv_P,ew_P$. The $X,Y$ terms give $2\sqrt{he}\operatorname{Re} b_P,2\sqrt{he}\operatorname{Im} b_P$. Expanding the fourth powers and dividing by four gives (2).

Let $v_\star$ be tetrahedral. Its Pauli orbit consists of the four vertices of a regular tetrahedron on the Bloch sphere. Consequently $\sum_P|b_P|^4=4/3$ for every $w$. This also follows by summing $(1+t_P\cdot b)^2/4$ over the four tetrahedral unit vectors $t_P$, whose second moment is $(4/3)I$. This familiar qubit symmetric informationally complete measurement is used only for this elementary identity. [Renes, Blume-Kohout, Scott and Caves](https://arxiv.org/abs/quant-ph/0310075)

By Clifford invariance choose $v_\star$ with Bloch vector $(1,1,1)/\sqrt3$. Write $(x,y,z)$ for the Bloch vector of $w$, and $T=x^4+y^4+z^4$. The coherent term obeys the exact identity
\[
  \left|\sum_P\langle v_\star|P|w\rangle^4\right|^2
       =\tfrac23(1+T)+\tfrac{8\sqrt3}3 xyz .\tag{3}
\]
The left side is degree at most four in the Bloch coordinates, since it is an expectation of a fixed operator on $(|w\rangle\langle w|)^{\otimes4}$. It is invariant under a Pauli applied to $w$ because multiplication permutes the Paulis up to fourth roots of unity. It is also invariant under the order-three rotation cycling the Bloch axes, because that Clifford fixes $v_\star$ up to a global phase. Pair sign flips force all three parities of each monomial to agree. After cyclic averaging and using $x^2+y^2+z^2=1$, the possible terms therefore span $1,T,xyz$.

Three evaluations determine the coefficients. At $w=v_\star$ the left side is $(4/3)^2$. At the antipode it is zero: the two opposite eigenstates of the $120^\circ$ rotation have relative eigenphase $e^{\pm 2\pi i/3}$, whose fourth power is different from one. The sum of the fourth powers must be invariant under conjugating all four Paulis by that rotation. At the positive $z$ axis the value is $4/3$: a spinor for $v_\star$ has positive first entry $\sqrt a$ and second entry $\sqrt{1-a}\,e^{i\pi/4}$, and the unsquared sum is $2(a^2-(1-a)^2)=2/\sqrt3$. These evaluations give (3).

Put $A_1=x^2$, $A_2=y^2$, $A_3=z^2$. The inequality $(A_1A_2+A_2A_3+A_3A_1)^2\ge3A_1A_2A_3(A_1+A_2+A_3)$ gives $3\sqrt3\,xyz\le3(1-T)/2$. It follows from (3) that
\[
  16/9-\left|\sum_P b_P^4\right|^2\ge\tfrac23(T-1/3).
\]
Since $|\sum_Pb_P^4|\le\sum_P|b_P|^4=4/3$, division by at most $8/3$ bounds its unsquared deficit below by $(T-1/3)/4$. The first term of (2) is four and the second is also four. Since $F(w)=(1+T)/2$, we have
\[
       A(v_\star,w)\le\frac{28}{3}-\frac12\left(F(w)-\frac23\right).
       \tag{4}
\]
Equality $A=28/3$ requires $T=1/3$ and, in the above frame, $xyz>0$. Such a $w$ is a Pauli translate of $v_\star$ up to phase. In that case multiplying $P$ by $P_0$ permutes the four Hermitian Pauli representatives up to scalar fourth roots of unity, which disappear upon taking fourth powers, so the coherent sum is $e^{4i\theta}(4/3)$ if $w=e^{i\theta}P_0v_\star$. The coefficient is maximal precisely when $\theta\in(\pi/2)\mathbb Z$. The same characterization for any tetrahedral $v_\star$ follows by Clifford conjugation.

## One tetrahedral code outcome

Take a stabilizer basis of syndrome words, each with a single unfixed logical qubit. Write the internal unit vector at syndrome zero as $v$ with probability $h$, the other internal qubits as $w_j$ with probabilities $g_j$, and $e=1-h=\sum_jg_j$, $U=\sum_jg_j^2$; skip zero-probability syndromes. If $h\ge2/3$ and $v=v_\star$ then
\[
                      F(\psi)\le\tfrac23 G(h). \tag{5}
\]
More generally if $v$ is within Hilbert norm $L$ of some tetrahedral qubit, choosing a convenient overall phase for $v_\star$,
\[
 F(\psi)\le\tfrac23 G(h)+h^4[F(v)-2/3]+112 L h^2 e^2 .\tag{6}
\]
These claims bound arbitrary coherent superpositions on all the other syndromes. The tensors attaining (5) follow by taking one other occupied syndrome with the same internal state and a real superposition.

Here are the details. The earlier affine cube expansion with internal states gives exactly $h^4F(v)$ for the all-zero map, and $h^2\sum_jg_j^2 A(v,w_j)$ for the maps whose image is exactly $\{0,j\}$. This second identity follows by restricting to the corresponding two syndromes and using (2) to extract the mixed coefficient. The maps whose zero fiber has size two or one have total at most
\[
     D(h,e)(e^2-U),\qquad D(h,e)=\tfrac{28}3he+\tfrac8{\sqrt7}\sqrt h\, e^{3/2},
\]
by the triple and Fano-plane counts in the previous cube proof. The maps avoiding zero contribute exactly the purity of the possibly unnormalized tail vector. That purity is at most
\[
 \tfrac23e^4+e^2\sum_jg_j^2[F(w_j)-2/3]+8e^2(e^2-U) .\tag{7}
\]
All internal qubits here have $F(w_j)\ge2/3$ by $\sum x_i^4\ge1/3$. If their largest probability $m$ is at most $e/2$, then $U\le e^2/2$ and the general bound $F_{\rm tail}\le e^4$ suffices. Otherwise write $b=e-m<m$. The general cube bound applied around the largest internal syndrome gives $F_{\rm tail}\le m^4 F(w_{\max})+14m^2b^2+b^4$. We have $m^4\le e^2m^2$, $14m^2b^2+b^4\le15e^2b^2$, and $e^2-U\ge 2mb\ge2b^2$. These give (7).

For any $w$, replacing $v$ by $v_\star$ changes the upper bound obtained from (2) by replacing its real part with absolute value by at most $112 L$. Indeed $|v_P-v_{\star,P}|\le2L$ and $|b_P-b_{\star,P}|\le L$, and the modulus of every entry is at most one. The changes in the three sums, with coefficients included, are bounded by $48L,48L,16L$. At $v_\star$ the phase-independent version obeys (4). Combining these estimates leaves, beyond the displayed terms of (6),
\[
 [D(h,e)+8e^2-(28/3)h^2](e^2-U)
      +(e^2-h^2/2)\sum_jg_j^2[F(w_j)-2/3].
\]
Both brackets are strictly negative if $e/h\le1/2$: the first after dividing by $h^2$ is at most $14/3+(8/\sqrt7)2^{-3/2}+2-28/3<0$. This proves (5) and (6). At equality in (5) with $0<e\le1/3$, the other mass is concentrated on one syndrome and its internal qubit must attain $A=28/3$. The Pauli and phase in the characterization following (4) can be removed by a controlled Pauli and a syndrome phase Clifford. A binary linear Clifford sends the two syndromes to a single physical bit.

## A global maximizing state has a large one-qubit code component

Consider $157/200\le p\le a$, write $u=1-p/a$, so $0\le u\le1/200$. It suffices to study states with at least the purity of the product in (1). Move any closest stabilizer to the zero computational word by a Clifford. Let $p_x$ be the other computational probabilities, let $\sigma=1-p$, $T_0=\sum_{x\ne0}p_x^2$, and let $e$ denote the probability outside the code consisting of the two largest words (including zero). Write $h=1-e$. The code is a stabilizer code with one logical qubit. Its normalized internal qubit $v$ has closest fidelity $p/h$: every stabilizer in the code is a global stabilizer and the zero word attains that overlap. Consequently $p/h\ge a$, or $h\le1-u$.

We first show $e\le 12u$. Write $R=\sigma/p$ and $z=2p-1$. Extending the phase calculation of the preceding closest-fidelity proof slightly beyond the tetrahedral endpoint gives
\[
   F(\psi)\le f_{\rm ext}(p)-2p^2(\sigma^2-T_0),\qquad
   f_{\rm ext}(p)=\tfrac23+3(z^2-1/3)^2 .\tag{8}
\]
For clarity, the previous estimate before absorption is $G(p)-p^2 C(R)(\sigma^2-T_0)-p^4\sum_x H(p_x/p)$, with
$C(R)=14-(28/3)R-(8/\sqrt7)R^{3/2}$, $H(y)=0$ for $y\le3-2\sqrt2$ and $H(y)=-y^4+8y^3-14y^2+8y-1$ for larger $y$. Each $p_x/p\le2-\sqrt3$ by testing the four superpositions of the two words. In $H(R)$ we extend the same polynomial beyond $2-\sqrt3$ as a scalar expression; this makes no one-qubit feasibility assertion there. On the current interval $267/1000\le R\le 28/100$, $R<2(3-2\sqrt2)$ and $C(R)\ge14-11R$. Put $y=\max(3-2\sqrt2,\max_x p_x/p)$. Then $\sum H(p_x/p)=H(y)$, and $R^2-\sum_x(p_x/p)^2\ge2y(R-y)$ by filling a word up to its cap. Here $y\le R$. The divided difference of $H(R)-H(y)$ is bounded by $8-14(R+y)+8(R^2+Ry+y^2)$. Thus the stronger absorption with coefficient two holds if
\[
   38 y+14R-30Ry-8R^2-8y^2-8\ge0 .
\]
Its partial derivatives are positive on the enclosing rectangle $17/100\le y\le28/100$, $267/1000\le R\le28/100$. At the lower corner its value is $8697/250000$. This gives (8) using $G(p)-p^4H(R)=f_{\rm ext}(p)$, an algebraic identity. The endpoint $R=y$ follows directly.

Since $|z-1/\sqrt3|=2au\le2u$, $f_{\rm ext}(p)\le2/3+48u^2$. The product competitor gives $F\ge(2/3)(1-u)^4\ge2/3-8u/3$. Also $\sigma^2-T_0\ge\sigma e$ because $T_0\le\sigma\max_{x\ne0}p_x$. Using $p\ge157/200$, $\sigma\ge1/5$ in (8) gives $e\le12u\le3/50$.

An elementary bootstrap gives $e\le4u\le1/50$. Put $t=p/h-a\ge0$. We have $t\le ae/(1-e)\le(21/25)e$, and $1/\sqrt3+t<63/100$. A qubit with largest absolute Bloch coordinate $Z=1/\sqrt3+2t$ has $F(v)\le 2/3+3(Z^2-1/3)^2$, throughout this range by the one-qubit formula (or by concentrating the remaining squared coordinates up to $Z^2$). Since $3(Z^2-1/3)^2=48(1/\sqrt3+t)^2t^2\le14e^2$, the general code cube estimate gives
\[
 F\le h^4(2/3+14e^2)+14h^2e^2+e^4\le 2/3-8e/3+33e^2 .
\]
Comparing with the product gives $e(1-99e/8)\le u$. The factor is greater than $1/4$ for $e\le3/50$, proving the bootstrap.

## Optimizing the code weight and classifying equality

Now $t\le1/60$. Every Bloch component of $v$ has magnitude at most $Z=1/\sqrt3+2t$ and at least $\sqrt{1-2Z^2}\ge1/2$. The deficit of a component's squared magnitude from $1/3$ is at most $2(Z^2-1/3)=8t(1/\sqrt3+t)$. Its unsquared deficit is at most the same quantity because the sum of its magnitude and $1/\sqrt3$ exceeds one. Any component larger than $1/\sqrt3$ differs by at most $2t$. Thus, matching all three signs to a tetrahedral state $v_\star$ gives Bloch-vector distance at most $5\sqrt3 t<9t$. Choosing the spinor phase to make the inner product real nonnegative gives $L=\|v-v_\star\|\le9t$ by the Bloch overlap formula. Also $F(v)-2/3\le18t^2$.

Put $m=p/a=1-u$ and $\eta=m-h\ge0$. Then $t=a\eta/h\le\eta$. Applying (6) and $e\le1/50$ gives
\[
 F(\psi)\le \tfrac23 G(h)+18t^2+1008t e^2
            \le\tfrac23G(h)+(18/60+1008/2500)\eta .
\]
On $h\ge49/50$, $G'(h)=4h^3+28h(1-h)^2-28h^2(1-h)-4(1-h)^3>3$. The error coefficient above is less than one. Hence $F(\psi)\le(2/3)G(m)$, with strict inequality if $\eta>0$. At equality $h=m$ and $t=0$, so $v$ is a tetrahedral state and equality in (5) gives precisely the asserted product family up to Clifford transformations. The endpoint $u=0$ forces $e=0$ and agrees with the one-qubit equality result. The bounds are uniform in the number of unused syndrome qubits and contain no limit exchange.


## Verification and replay

Run `python3 -I check.py` with Python 3.10 or newer. The standard-library checker evaluates (3) exactly over $\mathbb Q(\sqrt3,i)$ for 363 rational Bloch points and all eight tetrahedral signs. It evaluates conditional tails on either side of half the mass, at equality, and one unnormalized probability unit above half. It also computes 48 exact saturations for all conditional Paulis and allowed relative phases and 12 strict off-phase controls, testing each against all 60 two-qubit stabilizers. Another 123 two- and three-qubit states within the stated interval are checked by exhaustive stabilizer fidelities and direct fourth Pauli moments. These are independent finite examples.

In Lean 4.33.1 with mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, run `lake env lean /path/to/Tetrahedron.lean`. The three supporting lemmas prove the real Bloch-sphere inequality deduced from (3), the majority-tail polynomial estimate including the half-mass boundary, and the scalar code-weight bootstrap. The operator identities, uniform extremum and equality characterization are analytic.
