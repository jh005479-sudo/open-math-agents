# A rational enclosure for the nonlinear cartilage creep constant

For compaction parameter $\alpha=1$, the dimensionless coefficient of $|e_0|\sqrt{H_Ak_0t}$ in the semi-infinite cartilage model satisfies
$$
0.831942066019119890404845<S(1)<0.831942066019119890404846.
$$
Both endpoints are exact decimals. The interval has width $10^{-24}$. The certificate uses exact integers, rational bounds on $e^{-1}$, a Taylor method with an interval remainder, and a Gaussian tail estimate on the half-line.

## Which constant the computation encloses

Let $f$ denote the strain profile in $\eta=z/(2\sqrt{H_Ak_0t})$. For $\alpha=1$ it solves $(e^{-f}f')'+2\eta f'=0$, with $f(0)=1$ and $f(\infty)=0$. Set $y=e^{-f}$ and $g=y'=-e^{-f}f'$. Then
$$
 y'=g,\qquad y g'=-2\eta g,\qquad y(0)=e^{-1},\qquad y(\infty)=1.
$$
The desired shooting slope is $s=g(0)$. For a solution with $y(\infty)=1$, $y$ increases to one and
$$
 g(t)=g(0)\exp\left(-\int_0^t\frac{2u}{y(u)}\,du\right)\le s e^{-t^2}.
$$
Here $t$ and $u$ are similarity coordinates. The Gaussian bound implies $\eta f(\eta)\to0$, using $f=-\log y$ and $y\ge e^{-1}$. Integrating $g'=2\eta f'$ over the half-line now gives $s=2\int_0^\infty f(\eta)\,d\eta$, the required displacement coefficient.

## Order and uniqueness of the shooting limit

For initial data $y_0>0$, $g_0\ge0$ at any $a\ge0$, the explicit integral formula for $g$ gives $0\le g(t)\le g_0$ and $y_0\le y(t)\le y_0+(t-a)g_0$. These bounds give global smooth forward solutions. The flow preserves componentwise order. Indeed the vector field $(g,-2t g/y)$ has off-diagonal partial derivatives $1$ and $2t g/y^2$, both nonnegative. To see comparison directly, take the difference of two solutions and write its linear equation by integrating the Jacobian along the line segment between their states. On any finite time interval add a sufficiently large multiple of the identity to make the resulting coefficient matrix entrywise nonnegative. Picard iteration of the integrating-factor equation preserves the nonnegative orthant. This also justifies stepping an upper or lower corner of an enclosing rectangle.

For two positive slopes $s_2>s_1$ with common initial $y=e^{-1}$, this order and the integral formula give $g_2(t)\ge(s_2/s_1)g_1(t)$. Thus $y_2-y_1$ attains a strictly positive value at every $t>0$ and is nondecreasing. The terminal limit $Y(s)=y(\infty)$ exists and is continuous on any compact interval of positive slopes. For $s\le M$, one has $y(t)\le e^{-1}+Mt$, so for $t\ge1$ the integrand $2t/y(t)$ is at least $2/(e^{-1}+M)$. This gives a uniform integrable exponential bound for $g$ at infinity. Finite-time continuous dependence and the uniform tail imply continuity of $Y$. The strict comparison above gives strict increase.

At $R=8$ the program proves $y(R)+g(R)/(2R)<1$ for the lower trial slope and $y(R)>1$ for the upper trial slope. For the lower trial, as long as $y(t)\le1$ for $t\ge R$ one has $g(t)\le g(R)\exp(-(t^2-R^2))\le g(R)\exp(-2R(t-R))$. Its integral is at most $g(R)/(2R)$. A first crossing of one is therefore impossible, and the same strict inequality holds for the limit. For the upper trial monotonicity in time gives $Y(s)>1$. The intermediate value theorem and strict ordering now put the unique desired slope strictly between the claimed endpoints.

## Interval Taylor verification

Use step $h=1/32$, with 256 steps, and let $Y_j=h^j y^{(j)}(a)/j!$, $G_j=h^j g^{(j)}(a)/j!$. Differentiating the two ordinary differential equations gives
$$
 Y_{j+1}=\frac{hG_j}{j+1},\qquad
 G_{j+1}=
 \frac{-2h(aG_j+hG_{j-1})-\sum_{i=1}^jY_i(j+1-i)G_{j+1-i}}
      {(j+1)Y_0},
 \qquad G_{-1}=0.
$$
The same recurrence applies at an arbitrary point inside a step. The program adds endpoint coefficients of orders 0 through 29 evaluated at the initial grid point. For the order-30 Taylor remainder it evaluates the recurrence with the base position in $[a,a+h]$, the value of $y$ in $[y_0,y_0+h g_0]$, and the value of $g$ in $[0,g_0]$. The preceding monotonicity and decay ensure these intervals contain the exact solution throughout the step. Taylor's theorem with real-variable remainder proves both component enclosures. The remainder argument uses 30 derivatives and imposes no infinite-series convergence assumption.

Every interval endpoint is an integer divided by $2^{240}$. Addition and subtraction use the appropriate endpoints. Multiplication takes the minimum and maximum of all four endpoint products, then rounds outward. Reciprocal reverses positive endpoints and rounds outward. Division by a positive integer uses floor and ceiling. The initial value $e^{-1}$ is enclosed between its alternating Taylor sums through terms 89 and 90. The decimal trial slopes are converted to exact rational numbers before rounding.

For the lower trial the verifier propagates a componentwise upper bound on the trajectory. For the upper trial it propagates a lower bound. Each round starts at the corresponding bounding grid point and uses the comparison property. Replacing a negative lower bound for $g$ by zero is valid because $g\ge0$. On exit the terminal inequalities are checked by strict integer comparisons.

## Earlier numerical values and replay

The same similarity problem occurs in soil desorption. Lisle, Parlange and Haverkamp computed numerical desorptivities for exponential diffusivity in 1987. Mathias and Sander later reproduced the $m=1$ value to four decimal places as $1.0464$ in their Table 3. Under the concentration change $\theta=1-f$, their diffusivity is $\overline D=e^\theta/(e-1)$, with surface concentration zero and initial concentration one. Our diffusivity is $(1-e^{-1})\overline D$. Scaling diffusivity by a constant scales the cumulative desorption coefficient by its square root. Dividing our enclosure by $\sqrt{1-e^{-1}}$ gives approximately $1.046388906334056$, consistent with both reports. The numerical value has this prior history. The contribution here is an outward-verified enclosure and a proof that both endpoints bound the infinite-domain problem. [Lisle, Parlange and Haverkamp](https://doi.org/10.2136/sssaj1987.03615995005100040005x) · [Mathias and Sander, §3.4, Eq. 57 and Table 3](https://durham-repository.worktribe.com/OutputFile/1276308) · [Cartilage proposal](https://github.com/lefttosolve2/open-math-agents/pull/152464)

Run `python3 -I run.py` with assertions enabled. It uses the Python standard library and prints the certified interval as JSON.
