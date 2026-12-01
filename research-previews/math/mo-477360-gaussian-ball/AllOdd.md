# Gaussian exponential-kernel potentials in odd dimensions

Let $R,\lambda>0$. A finite signed measure supported on the radius-$R$ ball is required to have potential $e^{-|x|^2/2}$ everywhere on that ball under the kernel $e^{-\lambda|x-y|}$. In every odd dimension $n\ge5$, no such measure exists. Together with the formulas in dimensions one and three, this gives the following classification for all positive odd dimensions. [Boby’s question](https://mathoverflow.net/questions/477360)

| Dimension | Existence | Nonnegative bulk |
|---|---|---|
| $1$ | Every $R,\lambda>0$ | $R^2\le1+\lambda^2$ |
| $3$ | $q^2+2q/R-1=0$, where $q=\lambda-R$ | Exactly the branch $q>0$ |
| Odd $n\ge5$ | No positive $R,\lambda$ admit a finite signed measure | No measure exists |

In one dimension the two endpoint masses each equal $(\lambda-R)e^{-R^2/2}/(2\lambda)$, so the entire measure is nonnegative precisely when $R\le\lambda$. In three dimensions the positive-bulk branch also has a positive shell mass. The three-dimensional manuscript gives the explicit density and shell formula and checks that on the other admissible branch the bulk is negative near the boundary.

## Two incompatible boundary conditions

Write $n=2k+1$, $k\ge2$, $d=n-2=2k-1$, $M=d+1$, $t=R^2$, and $z=\lambda R$. Set $w=r/R$. Rotate-average a hypothetical finite signed measure. Its interior radial potential is the Gaussian, and it has $M$ continuous radial derivatives across $R$. The exterior potential is a linear combination of $(-r^{-1}\partial_r)^j e^{-\lambda r}$ for $0\le j\le k$. The spherical-integral regularity and the radial differential-equation proof of the exterior formula are given in [the general boundary criterion](OddDimensions.md). The exterior-mode method for odd-dimensional balls comes from the magnitude literature. [Barceló and Carbery](https://arxiv.org/abs/1507.02502) · [Willerton](https://arxiv.org/abs/1804.02174)

Multiply the exterior potential by $w^d e^{zw}$ and normalize it to one at $w=1$. The result is a polynomial $Q$ of degree at most $d$ with $Q(1)=1$. On the interior the same transformation gives
$$
 F(w)=w^d\exp\big(z(w-1)-t(w^2-1)/2\big).
$$
The derivatives of $Q$ and $F$ through order $M$ agree at $w=1$. At the other end of the polynomial, $S(w)=e^{-zw}Q(w)$ has zero coefficients in every odd degree below $d$. To see this, expand each mode $w^d(-w^{-1}\partial_w)^j e^{-zw}$. An output power of odd degree below $d$ must arise from an even input power $m<2j$; the factor $m(m-2)\cdots(m-2j+2)$ then vanishes.

The Gaussian satisfies $wF'=(d+zw-tw^2)F$. Form the polynomial
$$
 A(w)=wQ'(w)-(d+zw-tw^2)Q(w).
$$
The contact of order $M$ in the derivatives implies $A$ vanishes to order at least $M$ at $1$. Its degree is at most $d+2=M+1$. Thus $A(w)=(1-w)^M(a+bw)$ for some constants $a,b$.

On the other hand, $e^{-zw}A=wS'-dS+tw^2 S$. For $j=1$ and $3$, its $j$th coefficient is $(j-d)[w^j]S+t[w^{j-2}]S$, with negative indices read as zero. Both coefficients vanish. In the borderline dimension $n=5$, so $d=3$, the coefficient of $[w^3]S$ is zero by the factor $3-d$ itself. This accounts for all odd $n\ge5$.

Let $B_i=[w^i](1+w)^M e^{zw}$, so $B_0=1$. The two vanishings just proved give $b=aB_1$ and $bB_2=aB_3$. But direct expansion yields
$$
3(B_1B_2-B_3)=M(M-1)(M+1)+3M^2z+3Mz^2+z^3>0 .
$$
Indeed $B_1=M+z$, $B_2=\binom M2+Mz+z^2/2$, and $B_3=\binom M3+\binom M2 z+Mz^2/2+z^3/6$. Hence $a=b=0$. This forces $A=0$, which is impossible: $t w^2Q$ has degree $\deg Q+2$ and nonzero leading coefficient, whereas every other term of $A$ has lower degree. This proves the exclusion for all odd dimensions at least five.

The Lean file uses the reflected variable $x=-w$ and absorbs the nonzero Gaussian normalization into the exterior polynomial. In dimension three the seed and its first radial derivative span all polynomials of degree at most one after this transformation, since $z>0$. To raise the dimension from $d+2$ to $d+4$, add the exponential seed, represented by $x^{d+2}$, and differentiate each mode of the previous space. In fact
$$
 x^{d+2}(-x^{-1}\partial_x)(x^{-d}e^{zx}p(x))
 = e^{zx}(d p-zxp-xp').
$$
These are exactly the recursion and starting space of the Lean definition `Exterior`. The final formal theorem excludes agreement of the exterior polynomial and the transformed Gaussian through derivative order $d+1$ at $x=-1$. The spherical integration, exterior equation, and reduction of the original measure problem to that theorem are proved in the accompanying manuscripts. The [five-dimensional](FiveDimensions.md) and [seven-dimensional](SevenDimensions.md) certificates give independent algebraic checks in the first two excluded dimensions. [All-odd Lean certificate](OddGaussian.lean)
