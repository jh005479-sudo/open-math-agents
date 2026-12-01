# Zero-frequency connection coefficients for axisymmetric gravitational perturbations inside Kerr

In the unit-leading Frobenius normalization used by Jan Sbierski for the spin $+2$ Teukolsky field, the right-event-horizon reflection coefficient has a simple pole at zero frequency for every axisymmetric angular mode. The left-event-horizon reflection coefficient has a simple zero. The following calculation gives both leading coefficients and the two transmission limits. Sbierski raised the pole question explicitly in footnote 18. His paper proves the requisite analytic extensions in Proposition 6.27 and proves that the right transmission limit is nonzero in Proposition 6.48. [Sbierski, *Annals of PDE* 9, 7 (2023)](https://doi.org/10.1007/s40818-023-00146-9)

## The four coefficients

Fix $M>0,\ 0<|a|<M,\ r_\pm=M\pm\sqrt{M^2-a^2}$. Write $d=r_+-r_-$, $C=(\ell-1)\ell(\ell+1)(\ell+2)$, and $p=(-1)^\ell$. The theorem holds for all $\ell\ge2$ at $m=0$. The inner-horizon variable is $x=(r-r_-)/d$, and the outer-horizon variable is $y=1-x$. Define $T_r,R_r,T_l,R_l$ by

$$
 A_r(1-x)=T_r B_l(x)+R_r B_r(x),\qquad
 A_l(1-x)=R_l B_l(x)+T_l B_r(x).
$$

Here $A_r,B_l$ are the exponent-zero Frobenius solutions and $A_l,B_r$ are the solutions with the other indicial exponent. All four have leading coefficient one at their defining horizon. The subscripts identify the horizon branches in Sbierski's §6.2.3. With his real frequency $\omega$, the four leading terms are

$$
 \boxed{\begin{aligned}
 T_r(0)&=-p\,M/r_+,&
 \lim_{\omega\to0}\omega R_r(\omega)&=i p\,C d^2/(16 M a^2),\\
 T_l(0)&=p\,M/r_-,&
 R_l'(0)&=4i p\,M/C .
 \end{aligned}}
$$

In particular, the magnitude of the pole residue for the quadrupole at $M=1,\ a=4/5$ is $27/8$, and $T_r(0)=-5/8$. A change of horizon basis can change these coefficients. This linear scattering calculation concerns a fixed Kerr background. The proposal asks about open dense *nonlinear* two-ended vacuum Cauchy data and inextendibility of their entire developments. That conclusion remains open. [Proposal #146141](https://github.com/lefttosolve2/open-math-agents/pull/146141)

## Local identities and Abel's determinant

Use the analytic parameter $u=i\omega$, and write $h_\pm=4Mr_\pm/d$, $q=r_-/r_+$. In the inner equation the coefficient of $v''$ is $g=x(1-x)$. The coefficient of $v'$ is $\alpha x^2+\beta x+\gamma$, with $\alpha=2du,\ \beta=2+4r_-u,\ \gamma=-1+h_-u$. At the outer endpoint $\tilde\gamma=-1-h_+u$. At $u=0$ the ODE is
$$
 L_0 v=g v''-g'v'+Ev=0,\qquad E=\ell(\ell+1)-2,\quad E(E+2)=C .
$$

In Sbierski's power-series recurrence (6.10) and its outer version the coefficient of the quadratic term in either exponent-zero solution satisfies $\lim(1+\gamma)c_2=-C/2$ using the appropriate endpoint $\gamma$. The first two coefficients are regular. The recurrence at subsequent orders identifies the residue with the unit-leading exponent-two solution. Equivalently, the analytic subtraction in the proof of Proposition 6.27 gives the same limit on compact interior intervals, including its spatial derivative. Set $c_B=-C/(2h_-)$, $c_A=C/(2h_+)$. Then
$$
 \lim_{u\to0}u B_l=c_B B_r(\cdot,0),\qquad
 \lim_{u\to0}u A_r=c_A A_l(\cdot,0).
$$

The regular zero mode in either endpoint variable is
$$
 P(x)=x^2\,{}_2F_1(\ell+1,-\ell;3;x)
     =g^2\,{}_2F_1(2-\ell,\ell+3;3;x).
$$
The second hypergeometric polynomial is a normalized Jacobi polynomial with equal parameters. Thus $P(1-x)=pP(x)$. Put $t=T_r(0)$, $t_l=T_l(0)$, $b=\lim_{u\to0}R_l/u$, and $e=\lim_{u\to0}uR_r$. Sbierski's regularity gives these limits, including regularity of $T_l$ from the proof of Proposition 6.27. Multiplying the first connection relation by $u$ gives the first identity below. Passing to the limit directly in the second gives the second identity.
$$
 e=p c_A-c_B t,\qquad p=t_l+c_B b . \tag{1}
$$
For $W(f,h)=fh'-f'h$, Abel's identity gives a common weight $e^{\alpha x}x^{-\gamma}(1-x)^{-\tilde\gamma}$. At the inner end the Wronskian normalization of $(B_l,B_r)$ is $1-\gamma$. At the outer end there is a minus sign from $dy/dx=-1$. The determinant of the connection matrix is consequently $-e^{-\alpha}(1-\tilde\gamma)/(1-\gamma)$. At zero,
$$
 t t_l-e b=-1 . \tag{2}
$$

## Evaluation from the conserved flux

The unnumbered limit of (6.47) immediately preceding Sbierski's Proposition 6.48 is
$$
 q=|t|^2-\frac{4h_-^2}{C^2}|e|^2.
$$
The first part of (1) and $h_-/h_+=q$ reduce this to $q=|t|^2-|t+p q|^2$. Hence $\Re t=-p(1+q)/2$. To fix its imaginary part, reflection $z=\cos\theta\mapsto-z$ conjugates the $m=0$ angular operator at $\omega$ to the one at $-\omega$, including its regular endpoint conditions. The simple angular eigenvalue labelled by $\ell$ is real and even for real frequency. Complex conjugation therefore sends the radial equation and each normalized Frobenius branch at $\omega$ to the same branch at $-\omega$. Uniqueness gives $T_r(-\omega)=\overline{T_r(\omega)}$. In particular $t=-p(1+q)/2$.

Substituting (1) into (2) gives $p t-p c_A b=-1$, and hence $b=4pM/C$. Equation (1) now fixes $t_l=pM/r_-$ and $e=-p C d^2/(16Ma^2)$. Using $u=i\omega$ gives the stated signs.

## Independent evaluation by differentiating the regular branches

A second computation determines $b$ directly from the radial equation, without the flux law. A dot denotes differentiation at $u=0$. Evenness of the angular eigenvalue implies that its derivative vanishes. The derivative of the radial operator is
$$
 D=K(x)\,\partial_x-6r,\qquad K=2dx^2+4r_-x+h_-,\qquad r=r_-+dx .
$$
Set $w_B(x)=\dot B_r(x)$, $w_A(x)=\dot A_l(1-x)$. Then $L_0w_B=-DP$ and $L_0w_A=-pDP$. The identity
$$
 \bigl(W(P,w)/g\bigr)'=P L_0w/g^2
$$
follows by differentiating. At the regular defining horizon each differentiated solution is $O(z^2(1+|\log z|))$, with $z=x$ or $1-x$, and its spatial derivative is $O(z(1+|\log z|))$. Thus $W(P,w_B)/g$ tends to zero at the inner end, and $W(P,w_A)/g$ tends to zero at the outer end.

For clarity about the singular branch, write $B_l=U_B+f(u)B_r$, where $f(u)=c_B/u+O(1)$, using the subtraction in Sbierski's proof of Proposition 6.27. The resulting $U_B$ is analytic in $u$ at fixed $0<x<1$. It satisfies $U_B(x,0)=1+O(x)+O(x^2\log x)$ with differentiable Frobenius expansion at $x=0$. In particular $W(P,U_B)/g\to-2$ there. Writing $A_l=X(u)B_r+R_l U_B$ gives $X(0)=p$, so $w_A-p w_B=X'(0)P+bU_B(\cdot,0)$. Integrating the two preceding Lagrange identities from their respective horizons yields
$$
 -2b=p\int_0^1 P(KP'-6rP)/g^2\,dx .
$$
All integrals converge at both ends since $P=O(g^2)$. Integration by parts in the $KPP'$ term gives an integrand $P^2[Kg'/g^3-8r/g^2]$, because $K'=4r$. Reflecting $x$ about $1/2$ leaves $P^2$ and $g$ invariant. The averages of $r$ and $Kg'$ are $M$ and $-2M(g')^2$, respectively. Since $(g')^2+4g=1$,
$$
 b=pM\int_0^1 P^2/g^3\,dx . \tag{3}
$$

With $L_\ell$ the Legendre polynomial normalized by $L_\ell(1)=1$, its twice-differentiated equation, or the Jacobi formula, gives $P=(8/C)g^2 L_\ell''(1-2x)$. To evaluate (3), let $L=\ell(\ell+1)$ and use $z=1-2x$. Orthogonality with $L_\ell''$ and integration by parts give $\int_{-1}^1(L_\ell')^2\,dz=[L_\ell L_\ell']_{-1}^{1}=L$. Differentiating Legendre's equation gives $((1-z^2)L_\ell'')'=2zL_\ell''-(L-2)L_\ell'$. Multiply by $L_\ell'$ and integrate to find
$$
 \int_{-1}^1 (1-z^2)(L_\ell'')^2\,dz
 =(L-1)L-[z(L_\ell')^2]_{-1}^1
 =(L-1)L-L^2/2=C/2 .
$$
Here $L_\ell'(1)=L/2$ follows from the endpoint equation, and parity supplies the other endpoint. The change of variables in (3) multiplies this integral by $8/C^2$. Thus $b=4pM/C$, recovering all four entries using (1) and (2).

## Prior calculations and scope

McMaken and Hamilton gave horizon-to-horizon infinite-series coefficients in Appendix A. Alberti, Zilberman, Casals and Ottewill give general-spin series in Appendix D, (106) and (111), flag a discrepancy for nonzero spin in the earlier formulas and explicitly expand the scalar amplitudes. The radial field and horizon normalization matter in making comparisons. The derivations above use Sbierski's spin $+2$ normalized branches and do not require summing the MST series. [McMaken and Hamilton (2024)](https://doi.org/10.1103/PhysRevD.109.065023) · [Alberti et al. (2026), Appendix D](https://arxiv.org/html/2606.27859v1#A4)

Gurriaran derived physical-space asymptotics for linear spin $+2$ perturbations. Sbierski subsequently strengthened the linear instability result, and Luk–Sbierski and Gurriaran obtained nonlinear instability results under horizon or interior data hypotheses. These address spacetime conclusions beyond this fixed-frequency calculation. [Gurriaran on linear perturbations](https://arxiv.org/abs/2409.02670) · [Sbierski's 2026 note](https://arxiv.org/abs/2604.06283) · [Luk and Sbierski](https://arxiv.org/abs/2604.04877) · [Gurriaran on nonlinear instability](https://arxiv.org/abs/2603.17911)

## Reproducing the checks

Run **python3 check.py** using the Python standard library. Exact rational arithmetic verifies the zero-mode equation and parity, the raw differentiated integral, its normalization, both connection identities, the determinant and the flux relation for $\ell=2,\ldots,20$ at three rational horizon pairs. A separate floating-point diagnostic matches both horizon Frobenius series and their derivatives at $x=1/2$, with the spheroidal eigenvalue approximated in an associated-Legendre basis. It samples 18 positive/negative frequency pairs over six geometries and modes. At $M|\omega|=0.0005$, the largest relative discrepancy of the symmetrized four rescaled entries from the analytic limits is $3.6\times10^{-5}$. The all-mode theorem and its analytic justifications are in the manuscript. The numerical diagnostic has no role in establishing the limits.
