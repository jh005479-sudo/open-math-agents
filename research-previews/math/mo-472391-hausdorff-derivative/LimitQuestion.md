# The limit question for Hausdorff-almost-everywhere differentiability

Nate River also asks whether convergence in the ordinary Sobolev norm preserves differentiability almost everywhere for a lower-dimensional Hausdorff measure. With continuous representatives and the usual distributional meaning of the input Sobolev norm, the answer is yes. In fact the argument applies to every measure on the open set. It does not require an identity between the two essential suprema of the gradient. Pietro Majer and Nate River discuss the everywhere-differentiable case and the classical limit-under-the-derivative theorem in the precursor question. [Original question](https://mathoverflow.net/questions/472391) · [Related discussion](https://mathoverflow.net/questions/471848)

Let $\Omega\subset\mathbb R^d$ be open and let $\mu$ be an arbitrary Borel measure on $\Omega$. Suppose $f_n$ are continuous and classically differentiable $\mu$-almost everywhere. Suppose that $h_n=f_n-f$ have continuous representatives in $W^{1,\infty}(\Omega,dx)$ with
$$
a_n=\|h_n\|_{L^\infty(dx)}\longrightarrow0,\qquad
c_n=\|\nabla_{\rm weak}h_n\|_{L^\infty(dx)}\longrightarrow0.
$$
Use the continuous representative of $f$. Equivalently, it is enough that these assumptions hold for all sufficiently large $n$. On a single $\mu$-conull set $f$ is differentiable and $\|Df_n(x)-Df(x)\|\le c_n$ for every such $n$. Also $\sup_\Omega |f_n-f|\le a_n$. In particular both the functions and their classical gradients converge in the indicated essential-supremum norms for $\mu=\mathcal H^k$, simultaneously on the common differentiability set.

To see the local Lipschitz bound, take a ball with compact closure in $\Omega$. On a smaller concentric ball the smooth mollifications of $h_n$ have gradients bounded by $c_n$, by convolving the weak gradient with a nonnegative kernel of mass one. Integration along segments and local uniform convergence to the continuous representative give $|h_n(y)-h_n(x)|\le c_n|y-x|$ there. The value bound follows from continuity and positive volume of every open ball.

Intersect the differentiability sets of the countably many $f_n$ and fix $x$ in the intersection. The function $f_n-f_m=h_n-h_m$ is locally Lipschitz with constant at most $c_n+c_m$. Differentiating at $x$ bounds $\|Df_n(x)-Df_m(x)\|$ by that number. The derivatives therefore have a limit $A$, with $\|Df_n(x)-A\|\le c_n$. For $v=y-x$ sufficiently small,
$$
|f(y)-f(x)-Av|
\le c_n|v|
   +|f_n(y)-f_n(x)-Df_n(x)v|
   +\|Df_n(x)-A\|\,|v|.
$$
Divide by $|v|$ and take the upper limit as $v\to0$. The result is bounded by $2c_n$ for each $n$, hence is zero. This proves differentiability and the asserted gradient bound. The local increment estimate used in this argument makes sense for functions with values in any Banach space.

Two distinctions matter in applying the claim. An ordinary Sobolev element specifies values only up to volume-null sets. For example, changing the zero function on the rationals leaves its Sobolev class unchanged and gives a nowhere-continuous representative. The conclusion concerns the continuous representative. And convergence of the essential suprema of *classical* derivatives with respect to volume is a weaker input than Sobolev convergence. The distinction is already visible in one dimension. Take the bounded continuous $g$ in the simultaneous counterexample and put $u_m(x)=g(mx)/m$ on the real line. Then $u_m\to0$ uniformly and $u_m'=0$ for volume-almost every $x$. For each $0<t<1$ and every $m\ge1$, $u_m'$ exists $\mathcal H^t$-almost everywhere and has $\mathcal H^t$-essential supremum one. Indeed $u_m'(x)=g'(mx)$ at the points of differentiability, and dilation preserves Hausdorff-null sets of fixed dimension. These functions have singular distributional derivatives. On the output side the result above is stated explicitly for the classical gradient and its $\mu$-essential supremum, with no choice of a weak differentiation theory for the possibly non-locally-finite measure $\mathcal H^k$.

The companion Lean file verifies the pointwise Banach-space criterion, its almost-everywhere statement for an arbitrary measure, and the essential-supremum convergence of the Fréchet gradients. The mollification argument identifying the Sobolev input with local Lipschitz control, and the final rescaling example, are proved in this text. [Lean source](OneFunction.lean) · [Simultaneous counterexample](OneFunction.md)
