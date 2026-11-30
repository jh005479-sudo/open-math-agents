# A Fourier stability bound for three-dimensional Lennard–Jones clusters

**Certified quantity for this submission.** The total ground-state energy of the free **38-atom** cluster, in units of the pair well depth, satisfies

$$
\boxed{-231.52720123\ \le E_{38}^* < -173.928426590628.}
$$

The lower endpoint covers every configuration in three-dimensional Euclidean space, including configurations without any lattice or point symmetry. The upper endpoint comes from an exhibited truncated octahedron. The global optimality of that structure remains open. Table 3 of Li's November 2026 preprint gives the earlier enclosure $[-544.008,-173.928426511]$ for the same normalization. The Cambridge Cluster Database reports the truncated-octahedron energy to six decimal places. [Li, §6 and Table 3](https://arxiv.org/html/2611.37098v1#S6), [Cambridge Cluster Database](https://www-wales.ch.cam.ac.uk/~wales/CCD/jon/structures/LJ/tables.150.html)

A second certificate gives $E_N\geq -9.1517505\,N$ for every finite configuration of $N$ distinct atoms. In the usual stability convention this proves $B_{\rm LJ}\leq9.1517505$. Yuhjtman's Theorem 5.1 gives $B_{\rm LJ}\leq14.316$, the uniform bound used by Kuznetsov and Sahinidis and by Li. The method below supplies explicit rational functions for the classical Fisher–Ruelle positive-Fourier-transform criterion. Separate certificates for finite cluster sizes exploit the known number of unordered pairs. [Yuhjtman](https://arxiv.org/abs/1501.05248), [Kuznetsov and Sahinidis](https://doi.org/10.1007/s10898-025-01476-7), [Fisher and Ruelle](https://doi.org/10.1063/1.1704928)

| $N$ | Certified lower bound on $E_N^*$ |
| ---: | ---: |
| 13 | $-53.20869528$ |
| 38 | $-231.52720123$ |
| 55 | $-370.11867585$ |
| 100 | $-738.971591$ |

## From pair energies to a global lower bound

Measure lengths in units of the two-atom equilibrium separation. If $r_{\mathrm{proposal}}=2^{1/6}r$, then $4(r_{\mathrm{proposal}}^{-12}-r_{\mathrm{proposal}}^{-6})=v(r)=r^{-12}-2r^{-6}$. This dilation is a bijection on free configurations and preserves every pair energy.

Let $f$ be a real radial integrable function with integrable, nonnegative Fourier transform on $\mathbb R^3$, and suppose $f(r)\le v(r)+\gamma$ for all $r>0$. Fourier inversion gives
$$
\sum_{i,j}f(|x_i-x_j|)=\frac1{(2\pi)^3}\int_{\mathbb R^3}\widehat f(k)\left|\sum_j e^{ik\cdot x_j}\right|^2\,dk\ \geq\ 0.
$$
Removing the $N$ diagonal terms and counting each pair once gives
$$
E_N\ge -\frac N2 f(0)-\binom N2\gamma.
$$
We use $\gamma=0$ for the uniform stability bound. For a prescribed finite $N$, the cost of positive $\gamma$ is explicit, and the associated certificate can have a smaller $f(0)$.

## The radial functions and the two sign checks

For a rational $c>0$, integer $d$ and rational coefficients $b_0,\ldots,b_d$, set $x=(r/c)^2$ and $t=1/(1+x)$. Our functions are
$$
f(r)=t^3\sum_{j=0}^d b_j\binom dj t^j(1-t)^{d-j}
=\frac{A(x)}{(1+x)^{d+3}},\qquad
A(x)=\sum_{j=0}^d b_j\binom dj x^{d-j}.
$$
In particular $f(0)=b_d$. The verifier lists all coefficients. They were obtained by numerical linear programming on sample points followed by rational rounding. Verification uses only the rational coefficients.

**Pair-potential inequality.** Multiplication of $v(r)+\gamma-f(r)$ by $c^{12}x^6(1+x)^{d+3}>0$ gives the polynomial
$$
G(x)=(1-2c^6x^3+\gamma c^{12}x^6)(1+x)^{d+3}-c^{12}x^6 A(x).
$$
The first sign check proves $G(x)>0$ for all $x\ge0$.

**Fourier inequality.** Use $\widehat f(k)=\int e^{-ik\cdot u} f(|u|)\,du$ and $z=c|k|$. For $\ell\geq2$, the transform of $(1+x)^{-\ell}$ is $\pi^2c^3e^{-z}q_\ell(z)$, with
$$
q_2=1,\qquad q_{\ell+1}=\frac{(2\ell-3+z)q_\ell-zq_\ell'}{2\ell}.
$$
For the base case the three-dimensional radial transform of $(r^2+c^2)^{-2}$ is $(4\pi/|k|)\int_0^\infty r\sin(|k|r)/(r^2+c^2)^2\,dr$. Integration by parts reduces this to $2\pi\int_0^\infty\cos(|k|r)/(r^2+c^2)\,dr=\pi^2e^{-c|k|}/c$. The cosine integral follows by closing the complex exponential contour in the upper half-plane at the pole $ic$, with continuity at $k=0$. Multiplication by $c^4$ gives $q_2=1$. For the recurrence differentiate $(r^2+c^2)^{-\ell}$ with respect to $c$, multiply by $-1/(2\ell c)$, and restore the normalization $c^{2\ell+2}$. The integrable power decay justifies differentiation under the integral. Expanding $x^{d-j}=((1+x)-1)^{d-j}$ now gives $\widehat f(k)=\pi^2 c^3e^{-z}Q(z)$ for an explicitly computed rational polynomial $Q$. The second sign check proves $Q(z)>0$ for every $z\ge0$. Both Fourier inversion integrability requirements follow from these real-space and Fourier-space formulas.

Each sign check clears denominators by a positive factor. Sturm's theorem gives the number of positive real roots as the sign variations at $0$ minus those at positive infinity, where leading coefficients determine the signs. Both endpoints have positive polynomial sign. The code computes the negative remainders with integer arithmetic, multiplying by the absolute leading coefficient of the divisor and removing only positive common factors. Accordingly the signs coincide with the usual Sturm sequence. For the uniform degree-36 witness the two variation pairs are $(20,20)$ and $(18,18)$. For $N=38$ they are $(21,21)$ and $(17,17)$. Thus both root counts vanish in each case.

A short separate certificate already gives $B_{\rm LJ}\leq13.5$. Take $c=1$, $d=5$, $\gamma=0$ and
$$
(b_0,b_1,b_2,b_3,b_4,b_5)=(-22,46,-91,35,13,27).
$$
Its Fourier polynomial is proportional by a positive factor to the polynomial with ascending coefficients $(3150,3150,204225,-92505,86415,-15288,737)$. The two variation pairs are $(5,5)$ and $(3,3)$. The stronger uniform witness uses $c=13/10$, $d=36$, and $b_{36}=18.303501$.

## The 38-atom upper witness

Generate the signed coordinate permutations of $(a,0,0)$, $(b,b,b)$ and $(0,c_1,c_2)$. This gives $6+8+24=38$ distinct points. In the equilibrium-separation units above, the four lengths $(a,b,c_1,c_2)$ are exactly
$$
10^{-12}(691275895509,\ 694010925587,\ 695693404421,\ 1394776548410).
$$
All squared pair distances are rational. The verifier evaluates $s^{-6}-2s^{-3}$ at each squared distance $s>0$, counts all 703 unordered pairs, and proves that the sum is strictly below the stated upper endpoint.

## Replay

Run `python3 -I run.py`. The verifier uses Python integers and standard-library rational arithmetic. Every real-space and frequency-space inequality is checked on its entire half-line. On Python 3.12.14 the complete replay took 1.06 seconds with a measured maximum resident size of 18.9 MiB. During development, a second implementation obtained the same signs for all six witnesses using midpoint subdivision in a Bernstein basis and a separate reverse-Bessel-polynomial formula for the Fourier transform.
