# One function for every fractional dimension

There is a continuous nondecreasing function $g:[0,1]\to[0,1]$ and a set $E\subset[0,1]$ of Hausdorff dimension zero with the following properties. Outside $E$ the derivative exists and takes only the values zero and one. The set where it equals one has zero length and full Hausdorff dimension. For the **same** function, every $0<t<1$ therefore gives
$$
\|g'\|_{L^\infty(\mathcal H^t)}=1,\qquad
\|g'\|_{L^\infty(dx)}=0 .
$$
For every $n\ge1$, the function $f_n(x)=g(x_1)$ on $(0,1)^n$ realizes this discrepancy simultaneously for all $n-1<k<n$. This strengthens the quantifiers in the dimension classification for Nate River's question. [Original question](https://mathoverflow.net/questions/472391) · [Dimension classification](https://github.com/jh005479-sudo/open-math-agents/blob/d18fcbccb4acb11c760331053f1c17b570d94523/research-previews/math/mo-472391-hausdorff-derivative/DimensionThreshold.md)

Fernández Sánchez, Viader, Paradís and Díaz Carrillo constructed singular functions whose nonzero finite derivatives occur on sets of full Hausdorff dimension. Kossaczka and Zajíček later characterized the sets that can be prescribed to carry a nonzero finite derivative of a strictly increasing singular function. Their Lemmas 2.2 and 2.3 use singular interpolation on a fine partition of complementary intervals. Here we choose a staircase supported on a zero-dimensional set to control the entire exceptional set for differentiability, as required to compare essential suprema for every fractional dimension. [Fernández Sánchez et al.](https://doi.org/10.1016/j.jmaa.2015.09.036) · [Kossaczka and Zajíček](https://arxiv.org/abs/2111.14519)

## Two fixed Cantor sets

Given lengths $L_0=1$, $0<2L_{j+1}<L_j$, retain the closed intervals of length $L_{j+1}$ at both ends of each level-$j$ interval. For the outer set $K$, use $L_j=2^{-j}/(j+1)$. Its level-$j$ cover has total length $1/(j+1)$, so $K$ is null. For the inner set $D$, use $L_j=4^{-j^2}$. Its covering cost at exponent $t>0$ is $2^j4^{-tj^2}$, which tends to zero. Thus $\mathcal H^t(D)=0$ for every $t>0$.

Send an address in $K$ to the number in $[0,1]$ with the same binary digits. This map is surjective. If two addresses first differ just after a common prefix of length $j$, their images differ by at most $2^{-j}$, while their original points are separated by at least the intervening gap
$$
\delta_j=L_j-2L_{j+1}=\frac{2^{-j}}{(j+1)(j+2)} .
$$
For every $0<t<1$, $2^{-j}/\delta_j^t=2^{-j(1-t)}[(j+1)(j+2)]^t$ is bounded over $j$. The address map is therefore $t$-Hölder on $K$. The positive length of its image implies $\mathcal H^t(K)>0$. Using any exponent $u$ with $t<u<1$ gives $\mathcal H^t(K)=\infty$. Removing the two endpoints leaves these conclusions unchanged.

## Prescribing the derivative

In fact, start with any compact $A\subset[0,1]$ containing $0,1$. Put $g(x)=x$ on $A$. The binary address map on $D$ extends to a continuous nondecreasing surjection $S:[0,1]\to[0,1]$ by making it constant across each complementary gap. The two gap endpoints have the same image because the binary expansions ending in all zeros and in all ones represent the same number.

For each gap $(a,b)$ of $A$, write $L=b-a$ and $u_j=(2/L+j)^{-1}$. Use the cells $[a+u_{j+1},a+u_j]$ on the left half and their reflections on the right half. On a cell $[c,e]$, put $g(x)=c+(e-c)S((x-c)/(e-c))$. These formulas agree at cell endpoints and preserve order on each cell and across cells. The countable union $E$ of the affine copies $c+(e-c)D$, together with $\{0,1\}$, has zero $\mathcal H^t$ measure for every $t>0$. For $x\notin A\cup E$, the function is constant on a neighborhood of $x$.

The cell length equals $u_ju_{j+1}$, and $u_j/u_{j+1}\le1+L/2\le3/2$. The distance from any point in the cell to $A$ is at least $u_{j+1}$. Both $x$ and $g(x)$ lie in the same cell, so
$$
 |g(x)-x|\le \tfrac32\operatorname{dist}(x,A)^2 .
$$
This proves continuity across $A$ and $g'(z)=1$ at every $z\in A\cap(0,1)$. Interior continuity in each gap follows from local finiteness of the mesh. Taking $A=K$ proves the real-line assertions. Constant extension outside $[0,1]$ gives the same two norms on the whole line.

## Euclidean products

Put $d=n-1$ and $k=d+t$ with $0<t<1$. The only possible nondifferentiability points of $f_n$ lie in $E\times(0,1)^d$. Cover $E$ by intervals of lengths $h_i\le\delta$ with arbitrarily small $\sum_i h_i^t$. Over the $i$th interval tile $[0,1]^d$ with at most $(2/h_i)^d$ boxes of side at most $h_i$, taking $\delta\le1$. The product cover has diameter at most $\sqrt n\,\delta$ and cost at most $2^d n^{k/2}\sum_i h_i^t$. Thus $f_n$ is differentiable $\mathcal H^k$-almost everywhere. Its gradient vanishes almost everywhere for volume by the length-null property of $K\cup E$.

The map from $(K\cap(0,1))\times(0,1)^d$ that decodes the first coordinate and fixes the others has image containing $(0,1)^n$. It sends a set of diameter $h$ into a rectangle with side lengths at most $C_t h^t,h,\ldots,h$. The volume-cover argument gives positive $\mathcal H^k$ measure of the domain. There the gradient has norm one. At all differentiability points outside the exceptional set its norm is either zero or one, which proves the two asserted essential suprema.

The accompanying Lean source proves the simultaneous essential-supremum theorem both on the real line and in the registered one-dimensional Euclidean space, using the operator norm of the Fréchet derivative. It also verifies the construction for every compact subset of the unit interval containing both endpoints. The product conclusion for higher dimensions follows from the covering argument above.
