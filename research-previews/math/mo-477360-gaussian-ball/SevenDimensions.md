# The Gaussian potential is also impossible in seven dimensions

For every $R>0$ and $\lambda>0$, no finite signed measure supported in the closed seven-dimensional ball of radius $R$ has potential $e^{-|x|^2/2}$ throughout the ball for the kernel $e^{-\lambda |x-y|}$. The contradiction reduces to a polynomial identity forcing $R^2=0$. The boundary mechanism extends the five-dimensional argument. The basis of decaying exterior modes for odd-dimensional exponential kernels also appears in the magnitude literature. [Original question](https://mathoverflow.net/questions/477360) · [Five-dimensional argument](FiveDimensions.md) · [Barceló and Carbery](https://arxiv.org/abs/1507.02502)

As in five dimensions, rotate-average a hypothetical finite signed measure. For $r$ in a sufficiently small neighborhood of $R$, radial differentiation of the spherical kernel of order $j\le6$ is dominated, after multiplication by the angular weight, by a constant times $(1+\theta^{1-j})\sin^5\theta$ when the shell radius is at least $R/2$. The Euclidean distance is bounded below by a multiple of the angle $\theta$, and shells of radius less than $R/2$ stay a fixed positive distance away. These bounds are integrable uniformly with respect to the finite radial mixing measure. Six radial derivatives of the interior and exterior potential therefore match at $R$.

Let $D=-r^{-1}\partial_r$ and $e(r)=e^{-\lambda r}$. Write $L_n=\lambda^2-\partial_r^2-(n-1)r^{-1}\partial_r$. Direct differentiation gives $L_{n+2}D=DL_n$ and $L_n e=(n-1)De$. Thus $L_7 D^j e=(6-2j)D^{j+1}e$ for $0\le j\le3$. In particular, $(\lambda^2-\Delta)^4 e^{-\lambda|x-y|}=0$ away from $y$. Integration over the supported measure gives $L_7^4u=0$ in the exterior. The four modes $D^je$ and their partners with $\lambda$ replaced by $-\lambda$ are linearly independent by their leading asymptotics $r^{-j}e^{\mp\lambda r}$. They span the solutions of the eighth-order exterior equation. The bound $|u(r)|\le\|\nu\|_{\rm TV}e^{-\lambda(r-R)}$ eliminates the growing modes.

Set $w=r/R$, $t=R^2$, $s=R(\lambda-R)$ and $z=s+t=R\lambda$. After multiplying the potential by $r^5e^{\lambda r}$ and normalizing by its value at $R$, its exterior is a linear combination of
$$
w^5,\qquad w^4,\qquad w^2+zw^3,\qquad 3+3zw+z^2w^2 .
$$
The interior, in the coordinate $v=w-1$, equals $(1+v)^5\exp(sv-tv^2/2)$. Call the sixth derivative of this expression at zero $a_6$. Let $Q(w)$ be its Taylor polynomial through degree five at $w=1$, and write $b_i=120[w^i]Q(w)$. Matching six derivatives requires $a_6=0$ and makes $Q$ equal the exterior polynomial. Inspection of the displayed basis then gives two more constraints,
$$
b_1-zb_0=0,\qquad 3zb_2-3b_3-z^3b_0=0.
$$

Here is a reproducible finite formula for every coefficient involved. Take $H_0=1,H_1=s,H_{j+1}=sH_j-jtH_{j-1}$, the derivatives of $\exp(sv-tv^2/2)$ at zero. Set
$$
a_j=\sum_{i=0}^{\min(j,5)}\binom ji\frac{5!}{(5-i)!}H_{j-i},\qquad
b_i=\sum_{j=i}^5\frac{120}{j!}(-1)^{j-i}\binom ji a_j.
$$
The Lean certificate expands these three constraints as polynomials $p_1,p_2,p_3$ in $s,t$. It gives explicit integer-coefficient polynomial multipliers $m_1,m_2,m_3$ and a nonzero integer $c$ for which
$$
c t=m_1p_1+m_2p_2+m_3p_3 .
$$
The identity is verified by ring normalization. Thus the three boundary equations force $t=0$, contradicting $R>0$. The certificate concerns the exact Gaussian boundary equations. The rotation averaging, regularity and exterior differential equation are established above. [Lean source](GaussianSeven.lean)
