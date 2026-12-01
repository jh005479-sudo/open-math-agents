# Hausdorff and Lebesgue essential suprema of the derivative can differ

Nate River asked in May 2024 whether continuity and differentiability almost everywhere for a lower-dimensional Hausdorff measure force the two essential suprema of the gradient to agree. Over real Hausdorff dimensions, the answer is negative. We construct a continuous, nondecreasing function on the interval with ordinary derivative 1 on a set of positive half-dimensional Hausdorff measure and derivative 0 Lebesgue almost everywhere. It is differentiable half-dimensional Hausdorff almost everywhere. [Original question](https://mathoverflow.net/questions/472391)

## Scope of the Lean companion

The accompanying file proves that the stated real-line witness refutes the exact registered theorem in one-dimensional Euclidean space. It verifies the quadratic derivative estimate, the mesh length estimate, compactness of the digit sets and the bounds comparing their addresses in bases 2, 4 and 16. The manuscript supplies the construction of the witness, including the measure estimates, the singular staircase and gluing across the countably many cells. Those construction steps and the positive theorem for integral dimensions are outside this version of the Lean file. The formal development uses the project’s registered statement module and pinned Mathlib.

## Two Cantor sets

For an integer $q\ge 3$, let $K_q$ consist of the numbers
$$
x=(q-1)\sum_{j\ge1}d_j q^{-j},\qquad d_j\in\{0,1\}.
$$
This is a compact subset of $[0,1]$. Its level $r$ construction consists of $2^r$ closed intervals of length $q^{-r}$. Thus $K_4$ is Lebesgue-null, and $K_{16}$ has zero $\mathcal H^{1/2}$ measure since $2^r(16^{-r})^{1/2}=2^{-r}$.

On $K_q$, send the sequence $(d_j)$ to $S_q(x)=\sum_{j\ge1} d_j2^{-j}$. This map is increasing and surjects onto $[0,1]$. Extend it to $[0,1]$ by taking a constant value on every complementary interval. The two endpoints of a gap have binary values of the form $.w0111\ldots=.w1000\ldots$, so this extension is continuous and nondecreasing. In particular, $S_{16}$ has derivative zero at every point of $(0,1)\setminus K_{16}$, where it is locally constant.

The outer set $K=K_4$ has positive $\mathcal H^{1/2}$ measure. If the digit strings of two points first differ in position $j$, their distance is at least $2\cdot4^{-j}$ and the difference of their $S_4$ values is at most $2^{1-j}$. Thus $|S_4(x)-S_4(y)|\le\sqrt{2}|x-y|^{1/2}$. For any countable covering of $K$, the images of its intersections with $K$ cover the unit interval, forcing the sum of the square roots of the covering diameters to be at least $1/\sqrt{2}$. Removing the two endpoints preserves positivity.

## A mesh on each gap

For a complementary interval $(a,b)$ of $K$ in $[0,1]$, put $L=b-a$ and $u_j=(2/L+j)^{-1}$ for $j=0,1,\ldots$. Subdivide the left half into the cells $[a+u_{j+1},a+u_j]$ and reflect these cells about the midpoint to cover the right half. Their union is $(a,b)$. Each cell $I=[c,d]$ satisfies
$$
d-c=u_j u_{j+1}\le(1+L/2)u_{j+1}^2\le\tfrac32\operatorname{dist}(x,K)^2\quad(x\in I).
$$
There are countably many cells, since the gaps are countable. On $K$ put $f(x)=x$. On each cell set
$$
f(x)=c+(d-c)S_{16}\!\left(\frac{x-c}{d-c}\right).
$$
Adjacent cells agree at their shared endpoint. Within a gap the cells accumulate only at its endpoints, and the function is continuous in its interior. Because $f(x)$ and $x$ lie in the same cell,
$$
|f(x)-x|\le\tfrac32\operatorname{dist}(x,K)^2.
$$
This proves continuity on $K$ as well. For any $z\in K\cap(0,1)$, use $f(z)=z$ and $\operatorname{dist}(x,K)\le|x-z|$ to obtain
$$
|f(x)-f(z)-(x-z)|\le\tfrac32|x-z|^2.
$$
Hence the ordinary, two-sided derivative at every such $z$ is 1.

## The two essential suprema

Let $E$ be the union over the cells $[c,d]$ of $c+(d-c)K_{16}$. This includes every interior mesh endpoint. Countable subadditivity and similarity invariance give $\mathcal H^{1/2}(E)=0$, and $E$ is also Lebesgue-null. Outside $K\cup E$ the function is locally constant and has derivative zero. On $K\cap(0,1)$ it has derivative one. Thus $f$ is differentiable $\mathcal H^{1/2}$-almost everywhere on $(0,1)$, and
$$
\lVert f'\rVert_{L^\infty(\mathcal H^{1/2})}=1,
\qquad
\lVert f'\rVert_{L^\infty(\mathcal H^1)}=0.
$$
Taking $\Omega=(0,1)$ and identifying the real line isometrically with one-dimensional Euclidean space yields the stated counterexample. The values assigned to the Fréchet derivative at points of nondifferentiability have no effect, since those points belong to $E$. This construction treats $k=1/2$. The complementary result below covers integral dimensions.

Related work constructs singular functions with a nonzero finite derivative on large Hausdorff-dimensional sets. The present construction uses a thin exceptional set for differentiability and explicitly computes both essential suprema, as required by the question. [Related 2016 article](https://www.sciencedirect.com/science/article/pii/S0022247X15008653)

## The complementary range

For $0\le k\le n-1$ the assertion does hold, including every admissible integral dimension. To see this, let $M$ be the Lebesgue essential supremum of the gradient norm. The lower-dimensional essential supremum is at least $M$, since $\mathcal H^k$-null sets are $\mathcal H^n$-null. Suppose $M<\infty$. The exceptional set where $f$ is not differentiable has zero $\mathcal H^k$ measure and hence zero $\mathcal H^{n-1}$ measure (for $k=0$ it is empty).

First consider a real function $g$, continuous on $[a,b]$ and differentiable at every interior point, with $|g'|\le M$ Lebesgue almost everywhere. Any such differentiable function $h$ sends interior null sets to null sets. Indeed, partition a null set into countably many pieces according to a bound $m$ on $|h(x)-h(z)|/|x-z|$ for $0<|x-z|<1/m$, with $z$ in the piece. After cutting each piece by intervals of length less than $1/m$, each restriction is Lipschitz. For $h(t)=g(t)-(M+\varepsilon)t$, let $N$ be the null exceptional set for the derivative bound. If $h(b)>h(a)$, take $y$ strictly between these values outside $h(N)$. The first point where $h$ reaches $y$ is interior, with all sufficiently close left difference quotients nonnegative. But it lies outside $N$ and $h'\le-\varepsilon$ there. Apply the same argument to $-g$ and let $\varepsilon$ decrease to zero. This gives $|g(b)-g(a)|\le M(b-a)$. The original question links to Pietro Majer’s related one-dimensional argument. [Related MathOverflow discussion](https://mathoverflow.net/questions/471848/is-the-w1-infty-limit-of-differentiable-functions-also-differentiable)

Now take any segment in an open ball compactly contained in $\Omega$ and fix its unit direction $v$. Orthogonal projection onto $v^\perp$ is Lipschitz. The projection of the nondifferentiability set therefore has zero $(n-1)$-dimensional measure. Almost every parallel line in a small cylinder around the segment avoids that set altogether. Fubini also shows that the gradient bound fails on a one-dimensional null set on almost every such line. Restriction to these lines gives a differentiable function to which the preceding lemma applies. Translate the segment back by continuity to conclude $|f(x)-f(y)|\le M|x-y|$ on the original segment. For $n=1,k=0$, apply the one-dimensional lemma directly. This local Lipschitz bound holds for every segment in every such ball, so at each differentiability point the operator norm of the derivative is at most $M$. This proves equality of the two essential suprema for $0\le k\le n-1$.
