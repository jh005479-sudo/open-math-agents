# The least integral derivative of a Bernoulli polynomial

For Peter Luschny’s OEIS A366189, write $a(n)$ for the least order at which a derivative of $B_n(x)$ has all its coefficients in $\mathbb Z$. Throughout, $n\ge1$. Let $p_+(k)$ denote the smallest prime greater than or equal to $k$, and $s_p(n)$ the sum of the base-$p$ digits of $n$.

1. An exact finite formula for $a(n)$ is

   $$a(n)=1+\max_{p\le n+1,\ p\ \mathrm{prime}}\min\{n\bmod p,\ \max(0,s_p(n)+1-p)\}.$$

2. The first positive degree having index $k$ is **exactly** $k\,p_+(k)-1$, for every $k\ge1$.
3. One has $a(n)\le\lfloor\sqrt n\rfloor+1$. Equality holds exactly when $n+1$ is the square of a prime.
4. As $n\to\infty$, one has

   $$a(n)=\sqrt n+O\!\left(n^{49/100}(\log n)^2\right).$$

   In particular $a(n)/\sqrt n\to1$.

The standalone Lean file proves assertions 1–3 directly for Mathlib’s rational Bernoulli polynomials. It also checks the arithmetic inequality used in assertion 4. The analytic proof of assertion 4 below uses published prime-distribution estimates. The original fixed-order finiteness theorem is due to Bernd C. Kellner. Sudharsan Rajendiran registered the statement for Left to Solve. [OEIS entry](https://oeis.org/A366189) · [Kellner, Theorems 13–14](https://arxiv.org/html/2310.01325v2) · [Registration](https://github.com/lefttosolve2/open-math-agents/pull/58360)

## The digit obstruction

For each prime $p$, put $r=n\bmod p$ and $T_p(n)=\min\{r,(s_p(n)+1-p)_+\}$, where $x_+=\max(0,x)$. We give two proofs of the formula.

Kellner’s Theorem 13, equation (15), says that for $1\le k\le n$, the prime $p$ divides the denominator of $B_n^{(k)}(x)$ precisely if $p\nmid(n)_k$ and $s_p(n-k+1)\ge p$. Here $(n)_k$ is the falling factorial. Its $k$ consecutive factors avoid multiples of $p$ precisely when $k\le r$. Then subtraction of $k-1$ changes only the units digit, so $s_p(n-k+1)=s_p(n)-k+1$. Thus $p$ obstructs exactly the positive orders $k\le T_p(n)$. Every $p>n+1$ has $T_p(n)=0$, and the first formula follows. Order zero is never integral for $n>0$, as also shown below. [Kellner, equation (15)](https://arxiv.org/html/2310.01325v2#S3)

The Lean proof derives the criterion directly. For integers $C,m\ge0$,

$$C B_m(x)\in\mathbb Z[x]\quad\Longleftrightarrow\quad
  (\forall p\text{ prime})\quad s_p(m)\ge p-1\ \Longrightarrow\ p\mid C.$$

Indeed a coefficient is $C\binom mj B_j$. For positive even $j$, the von Staudt–Clausen theorem gives the squarefree denominator of $B_j$, with prime factors exactly the $p$ such that $p-1\mid j$. The other relevant index is $j=1$, where $B_1=-1/2$. Every odd $j>1$ gives zero. Lucas’s theorem says that $p\nmid\binom mj$ exactly when the digits of $j$ are each bounded by the corresponding digit of $m$. Consequently $s_p(j)\le s_p(m)$. If $p-1\mid j$ then $p-1\mid s_p(j)$. Conversely, whenever $s_p(m)\ge p-1$, we can select digit units with total $p-1$, giving $j>0$ with $s_p(j)=p-1$ and $p\nmid\binom mj$. For odd $p$, this $j$ is even and divisible by $p-1$. For $p=2$ the selected $j$ has a single set bit and is either 1 or even. This proves the equivalence, including $m=0$.

Apply it to $B_n^{(k)}=(n)_k B_{n-k}$. For $1\le k\le n$, any surviving $p$ satisfies $k\le n\bmod p$, so $s_p(n-k)=s_p(n)-k$. This recovers $k\le T_p(n)$. Taking $p=2,\ C=1,\ m=n>0$ shows that $B_n$ itself is nonintegral. Taking $k=n$ gives the integral constant $n!$.

## First occurrences and the sharp upper bound

Fix $k\ge2$. If $a(n)\ge k$, some prime $p$ has $T_p(n)\ge k-1$, forcing $p\ge k$. We claim $n+1\ge kp$. Otherwise $n<kp\le p^2$. Write $n=qp+r$ with $q,r<p$. In this two-digit range,

$$T_p(n)=(r+q+1-p)_+.$$

Since $q\le k-1$, $r\le p-1$, and $T_p(n)\ge k-1>0$, we must have $q=k-1$ and $r=p-1$. This gives $n+1=kp$, a contradiction. We conclude that $a(n)\ge k$ requires $n+1\ge k\,p_+(k)$.

Now put $p=p_+(k)$, $n=kp-1$. The base-$p$ digits of $n$ are $k-1$ and $p-1$, so $T_p(n)=k-1$ and $a(n)\ge k$. The lower bound for order $k+1$ gives $(k+1)p_+(k+1)>k p_+(k)$, so $a(n)=k$. Order 1 starts at degree 1, also given by the formula. For example, the first degrees of orders 1 through 8 are $1,3,8,19,24,41,48,87$.

For the pointwise bound, put $h=\lfloor\sqrt n\rfloor$. Primes $p\le h$ have $T_p(n)\le p-1<h$. Every $p>h$ has $n<p^2$ and $q=\lfloor n/p\rfloor\le h$. Its two-digit obstruction is at most $q$. Therefore $a(n)\le h+1$. Equality forces $q=h$, $r=p-1$, and $n+1=(h+1)p$. Since $n+1\le(h+1)^2$ and $p>h$, we have $p=h+1$. Conversely, for $n=p^2-1$, $h=p-1$ and the two digits are both $p-1$, so equality holds.

## Asymptotic growth

Write $X=\sqrt n$, $L=\log X$, $\eta=X^{-1/50}L^2$, $Y=\eta X$, $H=\lfloor X^{1/50}\rfloor$. We take $X$ sufficiently large that $0<\eta<1/2$. We show there is a prime $X<p\le X+Y$ with $\{n/p\}\in[1-\eta,1)$.

Let $W=\sum_{X<p\le X+Y}\log p$. The prime number theorem in short intervals gives $W\sim Y$. For specificity, Guth–Maynard’s Corollary 1.3 applies because $Y=X^{49/50}L^2$ lies between $X^{17/30+1/10}$ and $X^{0.99}$ for all sufficiently large $X$. Throughout the interval $\log p\sim\log X$. [Guth and Maynard, Corollary 1.3](https://arxiv.org/html/2405.20552v2#S1)

With $e(t)=\exp(2\pi it)$, put $S_h=\sum_{X<p\le X+Y}(\log p)e(hn/p)$. Lemma 4.5 of Bordellès, Luca, Moree and Shparlinski, obtained from Granville and Ramaré’s Theorem 9, gives uniformly for $1\le h\le H$

$$|S_h|\ll h^{1/12}X^{23/24}L^{11/4}+X^{1/2}L^2.$$

In that lemma take $M=X,\ N=X+Y,\ x=hn$. Its conditions $M<N\le2M$ and $M\le x^{3/5}/5$ hold for all sufficiently large $X$, including $h=1$. The bound $(x^2M^{19})^{1/24}$ becomes $h^{1/12}X^{23/24}$. Removing proper prime powers from the von Mangoldt sum costs $O(X^{1/2}L^2)$ by counting their possible bases and exponents up to $2X$. [Bordellès, Luca, Moree and Shparlinski, Lemma 4.5](https://arxiv.org/pdf/1706.09804#page=16)

Let $W_J$ be the same prime weight restricted to $\{n/p\}\in J=[1-\eta,1)$. The weighted Erdős–Turán discrepancy inequality gives

$$|W_J-\eta W|\ll W/H+\sum_{h=1}^H |S_h|/h.$$

This form also follows by applying the Vaaler upper and lower approximants to the two sawtooth functions in $\mathbf1_J(\{u\})=\eta+\psi(u)-\psi(u+\eta)$, where $\psi(u)=\{u\}-1/2$. The constant Fourier error is $O(1/H)$ and the other coefficients are $O(1/h)$. Sum these inequalities with the nonnegative weights $\log p$. [Vaaler’s approximation in Bordellès et al., §4.2](https://arxiv.org/pdf/1706.09804#page=14)

The main term is $\eta W\sim X^{24/25}L^4$. The first error is $O(X^{24/25}L^2)$. The other is

$$O\!\left(X^{23/24}L^{11/4}H^{1/12}
           +X^{1/2}L^2\log(2H)\right)
 =O\!\left(X^{24/25}L^{11/4}+X^{1/2}L^3\right).$$

Both are little-oh of the main term, so $W_J>0$.

For such a prime write $n=qp+r$. Then $q\ge X/(1+\eta)-1$ and $p-r\le\eta p\le\eta(1+\eta)X$. The two-digit formula implies $a(n)\ge q+2-(p-r)$, hence $a(n)\ge X-O(\eta X)$. Combining this with the pointwise upper bound proves assertion 4. Kellner’s fixed-order finiteness follows immediately.

## Reproducible checks

The Lean development uses Mathlib’s <code>Polynomial.bernoulli</code>, <code>Polynomial.derivative</code>, and the same infimum over derivative orders as the registration. Its central declarations are <code>integralIndex_eq</code>, <code>first_occurrence</code>, <code>sharp_bound</code>, and <code>large_base_lower</code> in <code>OMA.BernoulliIndex</code>. The file proves the finite digit criterion from Mathlib’s von Staudt–Clausen and Lucas theorems. The analytic estimates and their application are proved in this note.

The Python 3 checker uses standard-library exact rational arithmetic to differentiate Bernoulli polynomials through degree 160. Its prime-and-digit formula, square-root equality condition, and record positions agree with the 4,000 entries of Peter Luschny’s published table. Run <code>python3 check.py b366189.txt</code> with the published table or omit the argument for the independent checks. [Peter Luschny’s table](https://oeis.org/A366189/b366189.txt)
