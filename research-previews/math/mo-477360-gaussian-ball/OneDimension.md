# The normalized one-dimensional solution and its signs

Mateusz Kwaśnicki gave the Green-function method for the one-dimensional case. For the kernel and Gaussian as stated in Boby's question, two details of the displayed answer require correction. The distributional identity has coefficient $2\lambda$ at the origin, and the bulk polynomial depends on $\lambda^2$. The resulting endpoint mass has an elementary expression. [Kwaśnicki’s original answer](https://mathoverflow.net/a/478602) · [Boby’s question](https://mathoverflow.net/questions/477360)

Write $g(x)=e^{-x^2/2}$ and $K_\lambda(x)=e^{-\lambda|x|}$, with $R,\lambda>0$. For every such pair the unique finite signed solution on $[-R,R]$ is
$$
\nu=\frac{\lambda^2+1-x^2}{2\lambda}\,g(x)\,1_{(-R,R)}\,dx
+\frac{\lambda-R}{2\lambda}\,g(R)(\delta_{-R}+\delta_R).
$$
Indeed $(\lambda^2-\partial_x^2)K_\lambda=2\lambda\delta_0$, since $K_\lambda'$ has jump $-2\lambda$ at zero. Any solution has the displayed interior density by applying this identity there. The following direct verification also gives existence, including at $x=\pm R$. Write $p(y)=(\lambda^2+1-y^2)g(y)/(2\lambda)$. The integrand $K_\lambda(x-y)p(y)$ has the elementary antiderivatives
$$
\frac{(\lambda+y)g(y)e^{-\lambda(x-y)}}{2\lambda}\quad(y\le x),\qquad
\frac{(y-\lambda)g(y)e^{-\lambda(y-x)}}{2\lambda}\quad(y\ge x).
$$
Split the integral on $[-R,R]$ at $x$. The terms at $x$ sum to $g(x)$, and the two endpoint terms cancel the potentials of the atoms in the formula. For uniqueness, subtract two solutions. Their difference is supported at $-R$ and $R$ by the interior density identity. Evaluating its potential at those two endpoints yields a two-by-two homogeneous linear system with determinant $1-e^{-4\lambda R}>0$.

The bulk density is nonnegative throughout the interior exactly when $R^2\le\lambda^2+1$. When $R^2>\lambda^2+1$, it is negative near each endpoint. Each endpoint mass is nonnegative exactly when $R\le\lambda$. Thus the entire measure is nonnegative exactly when $R\le\lambda$. The coefficient of the Gaussian in the question has been set to one. A positive normalization multiplies all masses and densities by the same positive number.

[Lean verification of the convolution and the two sign criteria](GaussianLine.lean)
