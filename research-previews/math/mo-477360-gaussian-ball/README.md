# Which exponential kernels reproduce a Gaussian on a ball?

For the kernel $e^{-\lambda|x-y|}$, Boby asks when a finite signed measure on the closed ball of radius $R$ produces the potential $e^{-|x|^2/2}$ throughout the ball. Both parameters are positive. The answer depends on the dimension. [Original question](https://mathoverflow.net/questions/477360)

| Dimension | Existence and sign |
| --- | --- |
| 1 | A solution exists for every positive rate and radius. Its bulk is nonnegative exactly when $R^2\le\lambda^2+1$, and the whole measure is nonnegative exactly when $R\le\lambda$. [Normalized formula and correction to the source](OneDimension.md) |
| 3 | The unique measure exists exactly for $\lambda=R-R^{-1}\pm\sqrt{1+R^{-2}}$, retaining positive rates. The upper branch has positive bulk and shell. The lower branch exists only for $R>\sqrt3$ and has a sign-changing bulk and a negative shell. [Proof and formula](ThreeDimensions.md) |
| Every odd dimension at least 5 | No finite signed solution exists for any $R,\lambda>0$. [All-odd theorem](AllOdd.md) · [Exterior boundary criterion](OddDimensions.md) |
| Every even dimension | Every finite signed solution has zero boundary charge and a globally absolutely continuous bulk. Positivity forces $\lambda>R$ and $R(\lambda^2+n)>(n-1)\lambda$, with an additional moment constraint for $n\ge4$. For each sufficiently small disk in dimension two, exactly one rate gives a nonnegative measure. For each fixed even dimension at least four, every sufficiently small ball excludes nonnegative measures at every rate. General signed existence in even dimensions is open beyond the branch constructed here. [Small-radius classification](SmallDisks.md) [Even-dimensional theorem](EvenDimensions.md) |

In one dimension, Lean verifies the convolution with the normalized Gaussian at every point of the closed interval, along with the exact bulk and endpoint sign criteria. [One-dimensional Lean file](GaussianLine.lean)

The three-dimensional Lean file evaluates the spherical angular integral, differentiates finite weighted mixtures at the outer radius, and derives both candidate rates. It checks the boundary matching algebra and the signs of the bulk density and shell. The manuscript supplies the passage from Euclidean measures to radial mixtures and the distributional construction of the solution. [Three-dimensional Lean file](GaussianThree.lean)

For odd dimensions at least five, vanishing boundary derivatives would force incompatible conditions on the polynomial representing the exterior potential. The corresponding algebra and derivative conditions have a [general Lean certificate](OddGaussian.lean). Independent certificates in dimensions five and seven check the first two instances directly. [Five-dimensional certificate](GaussianFive.lean) · [Seven-dimensional certificate](GaussianSeven.lean)

In even dimensions the angular estimates in the manuscript show how a logarithmic boundary singularity detects a sphere charge. Lean checks the nonzero Taylor coefficients, the extraction of a signed atom from bounded tests, and the convex moment inequality. [Even-dimensional supporting Lean](GaussianEven.lean)

The registered Left to Solve theorem asks about the structure of a solution assuming its existence. The registrant, `manolosake`, reported a complete formal proof of that implication in the project desk. The existence and sign results here address the additional questions in Boby's original post. [Registered problem](https://lefttosolve.com/p/mo-477360)
