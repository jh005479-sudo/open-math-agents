# Countable exceptions force a supersmooth function to be a polynomial

Joseph Van Name asked what happens when the exceptional set in the definition of supersmoothness must be countable. Let $f:\mathbb R\to\mathbb R$ be smooth. Suppose that for every real sequence $(a_n)$, the sequence $a_n f^{(n)}(x)$ tends to zero outside a countable set that can depend on $(a_n)$. Then $f$ is a polynomial. Conversely, a polynomial satisfies the condition at every point. Pietro Majer supplied an example for the Lebesgue-null and meager versions. The Left to Solve statement registered by @rynkatze and the proposed proof in #144387 concern those two versions. [Original question](https://mathoverflow.net/questions/182325) · [Example cited by Majer](https://mathoverflow.net/a/94157) · [Registered scope](https://github.com/lefttosolve2/open-math-agents/pull/118705) · [Proposed proof of the registered statement](https://github.com/lefttosolve2/open-math-agents/pull/144387)

## Choosing one sequence for an uncountable set

Manfred Krüppel’s Theorem 7 shows that a nonpolynomial smooth function on a compact interval has continuum many points where **all** its derivatives are nonzero, including the derivative of order zero. A smooth nonpolynomial on the real line fails to be polynomial on some compact interval. Indeed, polynomial descriptions on the nested intervals $[-j,j]$ must agree on their common interior and hence must be the same polynomial. Rescaling the chosen interval to $[0,1]$ preserves the property that a given derivative is nonzero. [Krüppel, *On the Zeros of an Infinitely Often Differentiable Function and their Derivatives* (2005), Theorem 7](https://www.math.uni-rostock.de/math/pub/romako/heft59/kru59.pdf)

The simultaneous nonzero set is a countable intersection of open sets. An uncountable set of this form in the real line contains a compact set $K$ homeomorphic to Cantor space. For each $n$, continuity and compactness give a strictly positive minimum $m_n=\min_{x\in K}|f^{(n)}(x)|$. Set $a_n=1/m_n$. Then $|a_nf^{(n)}(x)|\ge1$ for every $x\in K$ and every $n$. A single coefficient sequence therefore witnesses failure on an uncountable set.

One way to obtain the required compact set using only the closed-set version of the perfect-set theorem is to consider
$$
 C=\{(x,y)\in\mathbb R\times\mathbb R^{\mathbb N}:\quad f^{(n)}(x)y_n=1\text{ for every }n\}.
$$
This is a closed subset of a Polish space. Its projection onto the first coordinate maps bijectively onto the simultaneous nonzero set, so $C$ is uncountable. The perfect-set theorem gives a continuous injection of Cantor space into $C$. Projecting its image to the first coordinate produces the desired compact uncountable $K$. The same argument applies to any sequence of continuous real-valued functions in place of the derivatives.

The Lean companion also formalizes the derivative result used above by a local polynomial argument. Let $B$ be the complement of the open set of points around which $f$ agrees with a polynomial. Polynomial expressions agreeing on an interval are identical. If $f$ is nonpolynomial, $B$ is nonempty and perfect. An isolated point would have polynomial neighbors on both sides; continuity of all derivatives gives those two polynomials identical Taylor coefficients at the point, making it locally polynomial there too.

For any open interval meeting $B$ and any $n$, the $n$-th derivative cannot vanish on its entire intersection with $B$. If it did, successive differentiation along the perfect set would force every higher derivative to vanish there. In each complementary subinterval the function agrees with one polynomial. At its endpoint in $B$ that polynomial has zero derivatives in degrees $n$ and higher, so it has degree less than $n$ (or is zero). This extends the vanishing of $f^{(n)}$ to a neighborhood of the chosen point of $B$. Taylor’s theorem then gives a polynomial there, a contradiction. Thus for each $n$ the nonzero locus of $f^{(n)}$ is relatively open and dense in $B$. Baire’s theorem, applied also to complements of countably many individual points of $B$, proves the simultaneous nonzero set is uncountable.

The accompanying file proves the entire real-line characterization and the compact uncountable witness in Lean. The following finite-dimensional extension is a written proof.

## Finite-dimensional version

For a smooth scalar function $f$ on $\mathbb R^d$, require that for every scalar sequence $(a_n)$, $|a_n|\,\|D^n f(x)\|$ tends to zero outside a countable exceptional set. Here the norm is the operator norm of the full multilinear derivative. This convention agrees with the one-dimensional question. The condition again holds exactly for polynomials.

For each direction $v\ne0$, the restriction $t\mapsto f(tv)$ satisfies the one-dimensional condition. Indeed its $n$-th derivative is $D^n f(tv)[v,\ldots,v]$. For a prescribed scalar sequence on the line, apply the hypothesis in the ambient space with the sequence multiplied by $\|v\|^n$. The inverse image of the countable exceptional set under the injective map $t\mapsto tv$ is countable. The zero direction gives a constant restriction.

For $n\ge0$ write $P_n(v)=D^n f(0)[v,\ldots,v]/n!$. Each $P_n$ is a homogeneous polynomial, with $P_0=f(0)$. Every line restriction is polynomial, so for each $v$ there is an $N$ such that $P_n(v)=0$ for all $n>N$. The closed sets $C_N=\bigcap_{n>N}\{v:P_n(v)=0\}$ cover $\mathbb R^d$. By Baire’s theorem some $C_N$ contains an open ball. Every $P_n$ for $n>N$ thus vanishes identically, since a real polynomial vanishing on an open ball is zero. Evaluating the Taylor polynomial of each line restriction at $t=1$ gives $f(v)=\sum_{n=0}^N P_n(v)$ for all $v$. The converse follows from vanishing of derivatives above total degree.

