# The sharp curve throughout the one-qubit range of closest-stabilizer fidelity

Let $F$ be stabilizer purity (the fourth Pauli moment) and $p$ the **largest squared stabilizer overlap** of a pure state on any positive number of qubits. Put $z=2p-1$, $s=1-p$, $p_*=\tfrac12(1+1/\sqrt3)$, and $p_H=(2+\sqrt2)/4$. Then the maximum of $F$ at fixed $p$ has the following two branches on the entire range of closest fidelities attainable by a single qubit:
\[
 F_{\max}(p)=
 \begin{cases}
 [1+2z^4+(1-2z^2)^2]/2, &p_*\le p\le p_H,\\
 [1+z^4+(1-z^2)^2]/2, &p_H\le p\le1 .
 \end{cases} \tag{C1}
\]
Both are attained by a pure one-qubit state tensored with fixed ancillary qubits; any Clifford image also attains the maximum. The second branch was proved in the original [fourth-moment and fidelity manuscript](https://github.com/jh005479-sudo/open-math-agents/blob/63307800bdea6f52f7405deaf3d39268a43fa20e/research-previews/physics/rank-seven-spectral-boundary/Fidelity.md). The first branch allows a nontrivial relative phase. For every closest stabilizer frame, if $p_x$ are its other computational probabilities and $T=\sum_{x\ne0}p_x^2$, the stronger estimate
\[
                    F_{\max}(p)-F(\psi)\ge\tfrac14p^2(s^2-T) \tag{C2}
\]
holds for $p\ge p_*$. In particular, for $p<1$ the probability outside the two words given by the closest candidate and the largest other word is at most $4[F_{\max}(p)-F(\psi)]/(p^2s)$. These two words span a one-logical-qubit stabilizer code. This conclusion addresses pure states with the given high closest fidelity. The corresponding sharp curve for general lower fidelities remains open here.

## Phase of a two-valued cube

Put the closest stabilizer at coordinate zero, with real amplitude $\sqrt p$. Write $a_x=\sqrt{p_x}e^{i\theta_x}$ for each other amplitude. In the preceding manuscript, the fourteen rank-one cube terms for a given tail label $x$ were bounded by $14p^2p_x^2$. In the exact complex scalar cube there are six balanced linear hyperplane directions, with two offsets each, for which the four $x$ vertices have two even and two odd parities. The seventh direction is the full-coordinate parity and its two offsets contribute a conjugate pair. After adding them the exact contribution is $p^2p_x^2[12+2\cos(4\theta_x)]$. Its loss from the earlier bound is $4p^2p_x^2\sin^2(2\theta_x)$. This identity also follows by restricting the state to the two words and using the Bloch fourth moment. Taking absolute values on the other cube terms, as in (F1), therefore gives
\[
 F(\psi)\le p^4+14p^2s^2+s^4
 -p^2 C(r)(s^2-T)-4p^2\sum_{x\ne0}p_x^2\sin^2(2\theta_x),
 \quad C(r)=14-\tfrac{28}3r-\tfrac8{\sqrt7}r^{3/2},\quad r=s/p .
\]
The four stabilizer states $(|0\rangle+i^j|x\rangle)/\sqrt 2$ yield
$2\sqrt{p}\max(|\operatorname{Re}a_x|,|\operatorname{Im}a_x|)\le p-p_x$. Set $u_x=p_x/p$, $u_0=3-2\sqrt2$. It follows that $u_x\le 2-\sqrt3$ and
\[
 4p^2p_x^2\sin^2(2\theta_x)\ge p^4 h(u_x),\qquad
 h(u)=\begin{cases}
 0,&0\le u\le u_0,\\
 (1-u)^2(6u-1-u^2),&u_0\le u\le2-\sqrt3 .
 \end{cases}
\]
Indeed the larger of $\cos^2\theta_x,\sin^2\theta_x$ lies in $[1/2,(1-u_x)^2/(4u_x)]$. The displayed minimum follows from monotonicity of $4v(1-v)$ on $[1/2,1]$ and the case when its upper endpoint exceeds one.

## Absorbing the phase cost in several directions

For $0\le r\le2-\sqrt3$ (equivalently $p\ge p_*$) we prove
\[
 h(r)-\sum_x h(u_x)
 \le [C(r)-1/4]\left(r^2-\sum_xu_x^2\right),\qquad \sum_xu_x=r.
 \tag{C3}
\]
The sums in this equation run over nonzero computational words. If $r\le u_0$ the left side vanishes and the bracket is positive. Otherwise put $y=\max(u_0,\max_xu_x)$. Since $r\le2-\sqrt3<2u_0$, at most one $u_x$ exceeds $u_0$, so $\sum_xh(u_x)=h(y)$. Also $r^2-\sum u_x^2\ge 2y(r-y)$. If the maximum equals $y$ this follows by concentrating the whole remainder into one word. If $y=u_0$ and the maximum is smaller, every weight is at most $y$; convexity gives $\sum u_x^2\le y^2+(r-y)^2$ by transferring mass between pairs to fill a word to its cap.

Now $17/100< u_0\le y\le r\le2-\sqrt3<27/100$, and $C(r)\ge14-11r$ (since $8\sqrt{r/7}\le5/3$). On this interval $h(u)=-u^4+8u^3-14u^2+8u-1$. For $r>y$, expanding its divided difference and discarding the negative cubic terms bounds $[h(r)-h(y)]/(r-y)$ by $8-14(r+y)+8(r^2+ry+y^2)$. The difference between $2(14-11r-1/4)y$ and that last polynomial is
\[
  (83/2)y+14r-30ry-8r^2-8y^2-8 .
\]
Its partial derivatives are positive on $[17/100,27/100]^2$; the smaller lower bound for either is $14-46(27/100)>0$. Its value at $r=y=17/100$ is $0.1056>0$. This proves (C3), including $r=y$ by direct substitution.

Consequently $F(\psi)\le p^4+14p^2s^2+s^4-p^4h(r)-p^2(s^2-T)/4$. For $r\le u_0$, a real one-qubit state with Bloch vector $(\sqrt{1-z^2},0,z)$ has largest coordinate modulus $z$, so closest fidelity $p$; this gives the second branch. For $u_0\le r\le2-\sqrt3$ take a qubit with Bloch vector $(z,\sqrt{1-2z^2},z)$; the middle component lies in $[0,z]$ because $1/\sqrt3\le z\le1/\sqrt2$. Its closest fidelity is $p$ and it attains the minimum possible phase loss $p^4h(r)$: the stabilizer in the $+X$ direction ties the one in the $+Z$ direction. The formula $F=(1+X^4+Y^4+Z^4)/2$ gives the first branch. Projecting out fixed stabilizer ancillas shows they preserve closest fidelity. At equality for $p<1$, (C2) forces exactly one occupied tail word, and the preceding one-qubit optimization gives the displayed Bloch magnitudes up to permutations and allowed signs. Finally $T\le s\max p_x$ proves the asserted two-word stability.

The proofs here are analytic. The exact finite controls in `check.py` check the divided-difference coefficients, cube phases and both curves against qubit examples. The checker also computes the true maximizing fidelity by enumerating all 60 two-qubit and 1,080 three-qubit stabilizer states in finite examples and tests (C2) with their full Pauli syndrome orbits. The original manuscript gives the prior-work comparison and its three supporting Lean lemmas.
