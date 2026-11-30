# Exact one-bit simulation for a larger interval of entangled qubit pairs

For the pure state $\sqrt p\,|00\rangle+\sqrt{1-p}\,|11\rangle$, shared randomness and one classical bit from Alice to Bob reproduce the joint outcome probabilities of **all local projective measurements** whenever $29/40\le p\le1$. The previous protocol of Renner and Quintino covers approximately $0.835\le p\le1$. The new interval includes intermediate entanglement for which their envelope has mass greater than one. The maximally entangled case $p=1/2$ has the Toner–Bacon protocol. The interval $1/2<p<29/40$ remains open here. [Renner and Quintino, Protocols 0 and 5](https://arxiv.org/abs/2207.12457) · [Toner and Bacon](https://arxiv.org/abs/quant-ph/0304076) · [Left to Solve problem](https://github.com/lefttosolve2/open-math-agents/pull/158817)

## A shared direction suffices

Let $C=2p-1$, $s=\sqrt{1-C^2}$, $D=\operatorname{diag}(s,s,1)$ and let $e_z$ denote the north pole. Use uniform **probability** measure $d\sigma=d\Omega/(4\pi)$ on the unit sphere. Reflect the second coordinate of Alice's input $x$ in the formulas below to account for the minus sign in the two-qubit correlation tensor. Write $t=\lambda_z$ and $r_+=\max(r,0)$. The Renner–Quintino steering density for the shared direction $\lambda$ can be written

$$
\rho_x=C E+f_x,\qquad E(\lambda)=4(t)_+,
\qquad f_x(\lambda)=2\big(|x\cdot D\lambda|-C|t|\big)_+ .
$$

In these units $E$ has integral one and the nonnegative even function $f_x$ has integral $R=1-C$. Indeed Alice's Born probabilities and Bob's conditional unit vectors obey $p_\pm v_\pm=(C e_z\pm Dx)/2$. Renner and Quintino's density is $4\sum_a p_a(\lambda\cdot v_a)_+$, giving the preceding formula by expanding the positive parts. From a shared $\lambda$ drawn with this density Alice chooses $a$ with probability proportional to $p_a(\lambda\cdot v_a)_+$ and Bob outputs the sign of $y\cdot\lambda$. On each conditional density $4(\lambda\cdot v_a)_+$ Bob obtains the Born rule for $v_a$. Values on zero-density events may be assigned arbitrarily. [Renner and Quintino, Lemma 1, Protocol 0 and Appendix C](https://arxiv.org/abs/2207.12457)

The pointwise envelope over $x$ and its mass are

$$
M(\lambda)=2\big(\sqrt{1-C^2+C^2 t^2}-C|t|\big),\qquad
N=1-C+\frac{1-C^2}{C}\operatorname{atanh} C.
$$

The first formula follows by aligning $x$ with $D\lambda$. The second follows by integration, since $|t|$ is uniform on $[0,1]$. This $N$ equals the proposal's $h(p)$. The envelope decreases with $C$, and so does $N$. For $N\le1$ the published one-bit algorithm applies. In particular $N(0.670)<1$, as checked by the replay. We henceforth take $N>1$ and set $\delta=N-1$.

## When one bit can select the required distribution

For independent shared candidate directions $L_1,L_2$ with probability laws $\mu_1,\mu_2$, Alice can pick one with law $\rho$ if and only if, for every Borel set $S$,

$$
\rho(S)\ \le\ \mu_1(S)+\mu_2(S)-\mu_1(S)\mu_2(S).
\tag{1}
$$

Necessity follows because at least one candidate must land in $S$. For sufficiency, let $q(L_1,L_2)\in[0,1]$ be a measurable probability for selecting the first candidate. These functions form a weak-star compact convex subset of $L^\infty(\mu_1\otimes\mu_2)$. Their output probability laws form a convex weakly compact set, since integration against a continuous function $h$ depends weak-star continuously on $q$. The maximum of $\int h$ over this set equals $\mathbb E\max(h(L_1),h(L_2))$, by choosing the larger value. Apply (1) to the superlevel sets of $h$ and integrate over the levels, after shifting $h$ to be nonnegative. The separating hyperplane theorem implies that $\rho$ belongs to the set. This is the two-candidate case of Artstein's selection theorem. [Artstein, *Distributions of random sets and random selections*](https://weizmann.elsevierpure.com/en/publications/distributions-of-random-sets-and-random-selections/)

Tang, Wang and Bai also identify this fixed-target selection criterion in their preprint on exact simulations with finitely many nonsignalling boxes. They construct a longer list using a partition of the sphere. Here the bound for a list of exactly two independent candidates allows its index to fit in one classical bit. [Tang, Wang and Bai, Supplemental Material S2.3](https://arxiv.org/html/2610.32319v1#A2.SS3)

Use the following sufficient conditions, with densities relative to $\sigma$. Choose $L>0$ such that

$$
\int \min(L E,M)\,d\sigma\ge\delta,\qquad
G_x(w):=\int\min\left(\frac{M-f_x}{w},\frac{f_x}{1-w}\right)d\sigma\ge L
\quad(0<w<1,~x\in S^2).
\tag{2}
$$

Scale $\min(L E,M)$ down to a function $d$ of mass $\delta$. Set $\mu_1=(M-d)d\sigma$ and $\mu_2=E\,d\sigma$. These are probability measures chosen independently of the measurement setting. For any $S$, write $w=\mu_2(S)$, $m=\int_S M$, $f=\int_S f_x$ and $b=\int_S d\le Lw$, with integrals against $\sigma$. Splitting the integral in (2) over $S$ and its complement gives

$$
L\le G_x(w)\le\frac{m-f}{w}+\frac{R-f}{1-w}.
$$

Multiplying by $w(1-w)$ shows that the excess of the right side of (1) over $f+Cw$ is nonnegative, since it equals

$$
(1-w)(m-f)+w(R-f)-(1-w)b .
$$

For $w=0$ this follows from $b=0$, $M\ge f_x$. For $w=1$ the right side of (1) is one. Thus there is a measurable selector for each fixed $x$. Both parties share $L_1,L_2$ and independent uniforms. Alice uses one uniform for selection and sends the candidate index, then uses another for the conditional Born outcome described above. Bob only needs the index, the candidates and his input. The same shared probability space works for every $x$. The proposal asks for measurability in the random variable at every fixed input. The argument gives existence of the selection probabilities, without an efficiency bound for evaluating them.

## Verifying the two integrals for all directions

The first integral in (2) reduces to a one-dimensional integral on the northern hemisphere,

$$
\int_0^1\min\big(2L z,\sqrt{1-C^2+C^2z^2}-Cz\big)\,dz .
\tag{3}
$$

For the second, change variables to $\nu=D\lambda/\|D\lambda\|$. The inverse radial normalization has solid-angle Jacobian $|\det D^{-1}|/\|D^{-1}\nu\|^3=s/(1-C^2\nu_z^2)^{3/2}$. This follows also by differentiating the direction map on a pair of tangent vectors and taking their determinant with the radial vector. Moreover $\|D\lambda\|=s/\sqrt{1-C^2\nu_z^2}$ and $|\lambda_z|=\|D\lambda\|\,|\nu_z|$. With $r=|x\cdot\nu|$ and $z=|\nu_z|$ we get

$$
G_x(w)=\mathbb E_{\nu\sim\sigma}\!
\left[\frac{2(1-C^2)}{(1-C^2 z^2)^2}
\min\left(\frac{1-r}{w},\frac{(r-C z)_+}{1-w}\right)\right].
\tag{4}
$$

Where $r\le Cz$ both minima in (2) and (4) vanish. Elsewhere factor out $\|D\lambda\|$ from both densities to obtain the expression. By axial rotation and reflection take $x=(\sin\alpha,0,\cos\alpha)$, $0\le\alpha\le\pi/2$. Antipodal symmetry restricts $\nu$ to the northern hemisphere, with $z$ uniform on $[0,1]$ and azimuth uniform. Splitting the azimuth into two equally weighted signs gives

$$
r=\left|z\cos\alpha\ \pm\ \sqrt{1-z^2}\sin\alpha\cos\phi\right|,
\qquad 0\le\phi\le\pi/2.
$$

Each sign contributes with density $d\phi/\pi$. For $t=\tan(\phi/2)$ this is $2\,dt/[\pi(1+t^2)]$ on $[0,1]$.

The verifier covers $0.450\le C\le0.670$. Each fixed $C$ interval has a displayed rational $L$. It bounds (3) below by a 2048-cell lower sum, using the larger $C$ for the decreasing envelope, and bounds $\delta$ above at the smaller $C$ using the positive series for $\operatorname{atanh}(C)/C$. It bounds (4) below on a grid of the integration variables $z$ and $\tan(\phi/2)$. It subdivides both parameter intervals $\tan(\alpha/2)\in[0,1]$ and $w\in[0,1]$ until the lower sum reaches $L$ throughout each box. Replacing the two denominators by the upper endpoints of $w$ and $1-w$ avoids a singular calculation at the ends. The azimuth weight uses $\pi<22/7$. Binary fixed-point division, multiplication and square roots always round in the indicated direction. The grids prove inequalities over continuous intervals.

## Replay and scope

Compile and run `cc -O2 -std=c11 verify.c -o verify && ./verify`. All accept-or-reject decisions use integer arithmetic. Decimal diagnostics are for human reading. The 18 parameter intervals used 49,942 boxes at the published binary precision. The run took 10.8 seconds on one core with about 1.35 MB maximum resident storage. An alternate fixed-point denominator of $2^{23}$ passed with 49,944 boxes, and an independent undefined-behavior-sanitizer build passed all 18 intervals. The verifier checks the integral certificate. The implication from those integrals to an exact continuum protocol is the written proof.

Run `lake env lean Selection.lean` with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1. The three declarations check the scalar probability comparison, the pointwise minimum on a partition, and normalization of the trimmed density. A full Lean proof of the continuum protocol and a solution for all admissible $p$ remain outstanding.
