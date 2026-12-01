# No Gaussian exponential-kernel potential on a five-dimensional ball

For every radius $R>0$ and rate $\lambda>0$, there is no finite signed Borel measure supported on the closed five-dimensional ball whose potential
$$u(x)=\int e^{-\lambda|x-y|}\,d\nu(y)$$
equals $e^{-|x|^2/2}$ throughout the ball. This settles the five-dimensional existence question and in particular excludes positive measures. It is a companion to the three-dimensional existence and sign classification. The exterior modes for odd-dimensional balls are classical in work on magnitude. Here the prescribed Gaussian supplies two incompatible boundary conditions. [Boby’s original question](https://mathoverflow.net/questions/477360) · [Barceló and Carbery](https://arxiv.org/abs/1507.02502) · [Willerton](https://arxiv.org/abs/1804.02174)

## Regularity and exterior modes

Average a putative measure over rotations. The result is again finite and signed, supported on the ball, with the same Gaussian interior potential. The averaged potential is a mixture of spherical averages of the kernel, with radial mixing measure of finite total variation on $[0,R]$. Near $r=R$ this mixture is $C^4$ in the radial variable, including for measures charging the boundary.

To justify the last assertion, take $r\in(3R/4,5R/4)$. Source shells of radius $\rho<R/2$ stay a fixed distance from the observation point. For $\rho\ge R/2$, let $\theta$ be the angle between the observation ray and the source. Then $d^2=(r-\rho)^2+2r\rho(1-\cos\theta)$, so $d\ge c_R\theta$. Away from $d=0$, radial derivatives of $e^{-\lambda d}$ of orders $j=1,\ldots,4$ are bounded by $C(1+d^{1-j})$, by the ordinary derivatives of the Euclidean norm. The five-dimensional angular weight is proportional to $\sin^3\theta$. Multiplying by this weight gives an integrable bound independent of $r,\rho$ even for $j=4$. The point $\theta=0$ has zero angular mass. Repeated differentiation under both integrals and dominated convergence give the matching of the four interior and exterior derivatives.

Write $L=\lambda^2-(\partial_r^2+4r^{-1}\partial_r)$. For a single kernel centered at the origin, direct differentiation gives
$$
 L(e^{-\lambda r})=4\lambda e^{-\lambda r}/r,\qquad
 L(e^{-\lambda r}/r)=2e^{-\lambda r}(1+\lambda r)/r^3,\qquad
 L\!\left(e^{-\lambda r}(1+\lambda r)/r^3\right)=0 .
$$
The translated kernel therefore solves $(\lambda^2-\Delta)^3K=0$ away from its center. Differentiating the potential on compact subsets of $r>R$ yields $L^3 u=0$. The three displayed modes and their versions with $\lambda$ replaced by $-\lambda$ are six independent solutions, by their distinct exponential or inverse-power behavior at infinity. They span the solutions of the sixth-order equation on $(R,\infty)$. The potential obeys $|u(r)|\le\|\nu\|_{\rm TV}e^{-\lambda(r-R)}$ there, eliminating all three growing modes. Thus $r^3e^{\lambda r}u(r)$ is the cubic $Ar^3+Br^2+C(1+\lambda r)$ outside the ball.

## The Gaussian boundary conditions

Set $t=R^2$, $s=R(\lambda-R)$ and $v=r/R-1$. Normalize $r^3 e^{\lambda r}u(r)$ by its positive value at $R$. On the interior the resulting function is
$$F(v)=(1+v)^3\exp(sv-tv^2/2).$$
On the exterior it is a cubic $Q(v)$ satisfying $Q'(-1)=(s+t)Q(-1)$. Four derivatives match at zero. Hence $F^{(4)}(0)=0$, while $Q$ equals the Taylor cubic of $F$ at zero. Expanding those two conditions gives
$$
\begin{aligned}
0&=s^4+12s^3+36s^2+24s-(6s^2+36s+36)t+3t^2,\\
0&=s^4+9s^3+27s^2+24s+(s^3+3s^2-9s-21)t-(3s+6)t^2 .
\end{aligned}
$$
These equations are incompatible with $t>0$ and $s+t=R\lambda>0$.

For the exact algebra, put $D=5s^3+45s^2+117s+93$ and $M=s^5+15s^4+69s^3+123s^2+72s$. Adding the second equation to $s+2$ times the first gives $Dt=M$. Multiplying the first by $D^2$ and substituting this identity gives $-2sP(s)=0$, where
$$
P(s)=s^9+30s^8+369s^7+2556s^6+11187s^5+32346s^4+61911s^3+75600s^2+53460s+16740 .
$$
If $s=0$, then $93t=0$. For $s\le-12$ all coefficients of $-P(-12-z)$ are positive in $z\ge0$. For $s\ge0$ all coefficients of $P(s)$ are positive. On the intervening intervals the following exact lower bounds suffice.

| Polynomial | Interval | Lower bound |
|---|---|---:|
| $P$ | $[-11,-3]$ | $216$ |
| $P$ | $[-3,-2]$ | $1$ |
| $P$ | $[-2,0]$ | $4$ |
| $-D$ | $[-12,-11]$ | $2404$ |
| $sD+M$ | $[-12,-11]$ | $1476$ |

For a degree-$n$ polynomial $B$ on $[a,b]$, write $B(a+(b-a)z)=\sum c_j z^j$. Its Bernstein coefficients are $\sum_{j\le i}c_j\binom ij/\binom nj$, whose minimum is a lower bound because the Bernstein weights are nonnegative and sum to one. These finite expansions give the table and are also explicit polynomial identities in the companion Lean file. Every remaining zero of $P$ would have $s\in[-12,-11]$. There $D<0$ and $D(s+t)=sD+M>0$, contradicting $s+t>0$. This finishes the five-dimensional nonexistence proof. [Exact Lean algebra certificate](GaussianFive.lean)
