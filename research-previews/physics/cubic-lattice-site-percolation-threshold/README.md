# Two cavity shapes in cubic site percolation

For independent nearest-neighbour site percolation on the simple cubic lattice,

$$
   0.2759117\ \le p_c^{\rm site}(\mathbb Z^3)<1/2.
$$

We obtain the lower endpoint by using the exact spatial symmetries of two-step cavities in Caleb Ashton's finite path criterion. His archived 30-type certificate gives 0.275908. The change in the endpoint is 0.0000037. The upper endpoint is the Campanino–Russo theorem. Ashton also reports a separate computer-assisted upper bound of 0.4427. The exact threshold remains open. [Ashton's results and manuscript status](https://kaust-a-laut.github.io/) · [Ashton's numerical data](https://doi.org/10.5281/zenodo.23489793) · [Campanino and Russo](https://doi.org/10.1214/aop/1176993004) · [Georgakopoulos and Panagiotis, earlier lower bound](https://doi.org/10.1017/S0963548323000214)

The same calculation gives quantitative bounds on the radius and size of subcritical clusters. Put $T(R)=\Pr(0\leftrightarrow \{x:\|x\|_1\ge R\})$, $m=\liminf_{R\to\infty} -\log T(R)/R$, and $\chi=\mathbb E|C(0)|$, with $C(0)$ empty when the origin is closed. The following strict bounds use rational arithmetic.

| Occupation probability $p$ | Lower bound on $m$ | Upper bound on $\chi$ |
|---:|---:|---:|
| 0.25 | 0.0838 | 12.04 |
| 0.26 | 0.0500 | 21.72 |
| 0.27 | 0.0182 | 64.20 |
| 0.275 | 0.00278 | 434.58 |
| 0.2759 | 0.0000357 | 34,055 |
| 0.2759117 | 0.000000067 | 17,966,178 |

For example, at $p=0.27$ finite mean cluster size persists when independent extra bonds, of arbitrary ranges, are added with total expected degree at most $1/65$ per site.

## The two-row comparison

Use directed steps $+x,-x,+y,-y,+z,-z$, numbered $0,\ldots,5$. A two-step history from the origin visits $q=e_j$ and $r=q+e_k$, where the second step cannot undo the first. Write $N[u]$ for $u$ and its six neighbours. Delete $X_{jk}=(N[q]\cup N[r])\setminus\{0\}$ deterministically. Each of the 30 resulting root environments belongs to one of two classes under signed coordinate permutations, straight ($j=k$) and bent (steps on different axes). The physical cluster observables $T_i(R)$ and $\chi_i$ on these two punctured graphs are consequently invariant within each class. This equality holds although the direction order used to assign a preferred parent need not be preserved by the rotation.

In each punctured graph, connect every occupied site in the root cluster to the first of its neighbours, in the given direction order viewed from that site, whose intrinsic distance from the root is one smaller. A path in this tree is a shortest open path and has no chord. Ashton's typed table counts possible tree prefixes $W=(v_0=0,\ldots,v_N,y=v_{N+1})$. It records the starting type $i$, the next type $j$ given by the two backwards steps from $y$, the number $f$ of forced closed sites outside the original hole, and counts $a,b$ of selected disjoint forbidden open chains of two and three sites. The individual sites are forced closed by a shorter or preferred two-step route. Each of the selected chains, if open, would give a shorter route or a preferred parent. The disjoint chains avoid the path, the original hole and the forced individual sites. For definitions and enumeration order see §§1–4 of `review/SPEC.md` inside the typed archive. [Typed specification and tables](https://zenodo.org/records/23489793/files/z3-site-lower-bound-0.275908.zip)

Take $N=16$. With Ashton's zero-based lexicographic numbering select row 5 (steps $-x,-x$) for straight and row 28 ($-z,-y$) for bent. For each row sum the columns by the *shape* of the backwards steps. Every prefix counted in the resulting $2\times2$ matrix $A(p)$ has weight

$$
 h(W)=p^{17}(1-p)^f(1-p^2)^a(1-p^3)^b.
$$

Here $v_0,\ldots,v_{16}$ must be open. The occupation of $y$ is reserved for the continuation. This choice of one row per shape uses the equality of physical observables. It requires no averaging and no invariance of the individual matrix entries.

For $R\ge17$, choose any distant occupied endpoint and follow its canonical tree path. From $y$ onward that path avoids every site in $\bigcup_{k=0}^{16}N[v_k]\setminus\{y\}$, since any later visit or adjacency to an earlier vertex would shorten the path. The continuation is in a subgraph of the new two-step cavity at $y$, and the endpoint is at $\ell^1$ distance at least $R-17$ from $y$. Define the increasing continuation event first in the graph with the entire old hole and the displayed deleted prefix neighbourhood. This separates its variables from the required open vertices and individually forced closed sites. Each individually forced site neighbours a prefix vertex with index at most 16. After factoring out those independent states, the event that none of the selected chains is all open is decreasing, so the Harris product inequality bounds its intersection with the increasing continuation event by the product of probabilities. The chain sets are disjoint, which gives the last two factors of $h(W)$. Finally enlarge the continuation graph to the new two-step cavity and apply a union bound. This proves

$$
 (T_S(R),T_B(R))^\top\le A(p)(T_S(R-17),T_B(R-17))^\top.
$$

The same reasoning works for a specified endpoint with no distance requirement.

For $v=(1,w)>0$, let $\rho=\max_i(Av)_i/v_i$. Iteration using $T_i(r)\le p$ gives $T_i(R)\le p\,v_i\rho^{\lfloor R/17\rfloor}/\min(1,w)$. From an unrestricted root, a canonical path of length at least two has six possible straight and 24 possible bent two-step starts. The first two occupied sites are independent of the continuation in the next cavity; the start then contributes at most $p^2(6T_S(R-2)+24T_B(R-2))$ to $T(R)$ for $R\ge2$. Thus $\rho<1$ proves extinction and $m\ge -\log\rho/17$. At the advertised endpoint, $w=827273441/10^9$ gives $\rho<0.99999885$. The other rate bounds use the positive first four terms of $-\log\rho=2\sum_{j\ge0} z^{2j+1}/(2j+1)$, $z=(1-\rho)/(1+\rho)$.

## Expected cluster size

Exponential decay of the radius implies finite susceptibility, by summing over cubic-lattice spheres of polynomial size. Let $L_i$ bound the expected number of sites at intrinsic distance at most 16 in cavity $i$. Count all farther sites by their canonical tree prefixes of length 17. For each given prefix and target, the preceding product bound for connectivity to that target applies. Summing over targets bounds the continuation by $\chi_j$. Consequently

$$
 \binom{\chi_S}{\chi_B}\le (I-A)^{-1}\binom{L_S}{L_B},\qquad
 \chi\le p+6p^2+p^2(6\chi_S+24\chi_B).
$$

The resolvent is positive by the positive contraction just proved. Open sites of depth zero and one give the first two terms of the unrestricted estimate.

To compute $L_i$, split the intrinsic ball at depth 11. Under the natural coupling, every vertex reached within 11 steps in a cavity belongs to the *ball* of radius 11 in the unrestricted graph. Bound this whole ball by first counting unrestricted canonical endpoints at each depth. For depths $0,1,2,3$ the numbers of possible chordless paths are $1,6,30,126$, with probability cost $p^{\ell+1}$ at depth $\ell$. At depths $4\le\ell\le11$, use Ashton's untyped extension histogram $c_f(\ell-1)$: open the $\ell$ prefix sites and the last site, and close the $f$ forced sites of the prefix. The contribution is at most $\sum_f c_f(\ell-1)p^{\ell+1}(1-p)^f$. This comparison of the two balls allows intrinsic distances of individual sites to shorten when the hole is filled. [Untyped proof and histograms](https://zenodo.org/records/23489793/files/z3-site-lower-bound-0.263376.zip)

For depths $12\le\ell\le16$ stay in each *actual cavity* and use its chosen typed row at $N=\ell-1$. The terminal site is required open and is disjoint from all the forced closures and chains. The expected number of endpoints is therefore at most the sum of the row's weights $p^{\ell+1}(1-p)^f(1-p^2)^a(1-p^3)^b$, over both terminal shapes. Adding these five bounds to the first ball estimate gives the two polynomials $L_S,L_B$ used above.

### Stability under independent extra bonds

Add independent undirected bonds between distinct sites, independent of the occupation variables and with translation-invariant probabilities $b_z=b_{-z}$ and $\lambda=\sum_{z\ne0} b_z<\infty$. A site-simple augmented path using $k$ extra bonds consists of $k+1$ vertex-disjoint occupied ordinary segments, interleaved with distinct open extra bonds. A segment of length zero requires its one site to be occupied. Apply the van den Berg–Kesten inequality to disjoint occurrence of the ordinary increasing connectivity events and independently multiply the probabilities of the distinct extra bonds. After union bounding over the segments' endpoints and bond displacements, dropping distinctness in the sum of these nonnegative product weights gives at most $\chi^{k+1}\lambda^k$ for the contribution to the augmented susceptibility. One may work first in finite boxes and take monotone limits. Thus $\chi_{\rm aug}\le\chi/(1-\lambda\chi)$ whenever $\lambda\chi<1$. At $p=0.27$, $\lambda\le1/65$ works because $\chi<64.20$. [Van den Berg and Kesten, 1985](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/inequalities-with-applications-to-percolation-and-reliability/C6084209E58C01DDC8CA9221862C0AD8)

## Arithmetic, source data and credit

Run `python3 run.py` using the standard library. The checker evaluates six integer polynomials in the monomial basis, checks the rational positive-vector, log-series and susceptibility inequalities and prints the interval. Its upper side imports the published Campanino–Russo theorem. To rebuild all six polynomials from the archived histograms, download the two linked ZIP files and run

```sh
python3 run.py --rebuild z3-site-lower-bound-0.275908.zip z3-site-lower-bound-0.263376.zip
```

The rebuild verifies SHA-256 on the original archives, streams the selected rows, expands each product by the binomial theorem and checks all coefficients against the packaged data. Neither run re-enumerates the full length-17 paths from scratch. Ashton's archive includes the enumeration specification, original and independent implementations and their reproduction reports. His author page describes the 0.275908 result as submitted for publication. The printed endpoint and the auxiliary estimates remain research results for review. [Source archive](https://doi.org/10.5281/zenodo.23489793)

The numerical histograms are by Caleb Ashton, licensed under CC BY 4.0. This adaptation selects two representative rows, groups the two column orbits, and combines shorter histograms into two local-size bounds. The checking and transformation code here was written independently. [Data and attribution](https://doi.org/10.5281/zenodo.23489793) · [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)
