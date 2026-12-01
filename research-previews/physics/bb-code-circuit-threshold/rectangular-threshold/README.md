# When a rectangular Gross-code memory has a positive circuit threshold

Consider the two bivariate-bicycle checks $A=x^3+y+y^2$, $B=y^3+x+x^2$ on an untwisted $\ell\times m$ torus. Use Bravyi et al.'s depth-eight syndrome circuit with independent circuit-level depolarizing faults of common probability $p$, $d$ noisy syndrome cycles, and a final perfect syndrome. Here $d$ is the actual minimum code distance. Recovery succeeds when the decoder's final data Pauli is correct modulo the stabilizer group. In the proposal the three samples have $(\ell,m)=(6,6),(9,6),(12,6)$ and use BP-OSD decoding. Here we vary the dimensions and analyze the optimum over all decoders. [Original circuit and noise convention, §§5–6, Table 5](https://arxiv.org/html/2308.07915v2#S5) · [Physics proposal](https://github.com/lefttosolve2/open-math-agents/pull/145696)

Take any sequence with both dimensions divisible by three and $L=\max(\ell,m)\to\infty$. Write $s=\min(\ell,m)$, and let $P_{\rm opt}(p)$ denote the optimal probability of a block failure after all $d$ cycles on each member. We prove two different criteria.

1. There exists $p_0>0$ such that **for every fixed $0<p<p_0$, $P_{\rm opt}(p)\to0$**, if and only if $\liminf s/\log L>0$.
2. For **each fixed $0<p\le1$**, the reported per-cycle quantity $1-(1-P_{\rm opt}(p))^{1/d}$ tends to zero if and only if $s\to\infty$. At $p=3/4$ a terminal layer of idles uniformly randomizes the data and optimal block success is exactly $4^{-k}$, where $k$ is the number of encoded qubits. Even there the per-cycle quantity vanishes if $s\to\infty$.

For example, width of order $\sqrt{\log L}$ can have a vanishing normalized per-cycle value at every fixed noise rate while every positive fixed rate has block failure bounded away from zero. Width of order $\log L$ suffices for a positive block threshold, with the guaranteed rate depending on the constant multiplying $\log L$. The result supplies an asymptotic interpretation of continuations of the three small instances. The three finite BP-OSD crossing probabilities, curves and bootstrap fit requested in the proposal still require the specified experiment.

## Known geometry and a short logical operator

Let $R=\mathbb F_2[x^{\pm1},y^{\pm1}]$ and impose $x^\ell=y^m=1$ on the torus. A Z cycle $(u,v)$ satisfies $Au+Bv=0$ there. Z stabilizers have form $(Bt,At)$. Simultaneous inversion of the variables and interchange of the two components identify the X and Z complexes, preserving weight. The code dimension $k$ is twice the vector-space dimension of the periodic quotient by $(A,B)$. It is zero unless $3\mid\gcd(\ell,m)$, and is respectively $8,12,16$ as the gcd is a multiple of three but not six, of six but not twelve, or of twelve. Chen et al. obtained the finite-size ideals and this size dependence for the Gross family. Liang et al. identify the translation period twelve and the sixteen-qubit maximum on the untwisted torus. Chen et al. also prove infinite-plane exactness for this family. We give the next elementary polynomial checks to make the distance estimate independent of their calculations. [Chen et al., supplemental Table S2 and finite-size analysis](https://arxiv.org/abs/2503.04699) · [Liang et al., Example 3 and §IV](https://doi.org/10.1103/rmy6-9n89)

We prove the uniform bounds
$$
             s/3\ \le d\ \le 2s .
$$
For the lower bound it suffices that $A,B$ are coprime in $R$. Set $U=1+x^3$, $V=x^3+x^2+x$. Then $B+(y+1)A=Uy+V$, and
$$
U^2 A+(Uy+V)(Uy+V+U)=x^9+x^5+x .
$$
Interchanging $x,y$ gives a nonzero polynomial in $y$ alone in the same ideal. An irreducible common divisor would divide nonzero polynomials in $x$ alone and $y$ alone, and so cannot exist in this Laurent polynomial ring. Every compactly supported cycle on the plane is consequently a boundary, since $Au=Bv$ implies $B\mid u$ and then $(u,v)=(Bt,At)$. If a periodic word has weight strictly below $s/3$, there are three consecutive empty columns and also three consecutive empty rows: otherwise every cyclic interval of length three in that direction would meet its support. Translate the cuts to the ends. Neither component of the word, nor their syndromes after multiplication by monomials of offsets at most three, wraps around the resulting rectangle. A cycle lifts to a plane cycle and hence is a boundary on the torus. For a CSS Pauli with both X and Z parts, at least one part of a nontrivial logical word is itself nontrivial, with weight at most the joint weight.

For the upper bound take $m=s$, allowing exchange of the axes and code components when $\ell=s$. Put $H=xy+x+y$, $D=1+y$ and $E=(1+x)(1+y)$. Direct multiplication gives
$$
 A+(1+x)B=(1+y+y^2)H,\qquad AD+BE=(1+y^3)H.
$$
Thus for $T_m=1+y^3+\cdots+y^{m-3}$, the word $z=(DT_m,ET_m)$ is a cycle on the torus. It is contained in two columns and has weight $2m$. Each copy of $D$ contains two sites, and each copy of $E$ contains four. The copies shifted by multiples of three rows have disjoint supports.

To prove nontriviality, suppose $z$ were a boundary on the torus. Lift that identity to $R^2$ and write $z=(Bt,At)+(1+x^\ell)a+(1+y^m)b$ with polynomial pairs $a,b$. Taking the syndrome yields
$$
(1+y^m)(H-Ab_1-Bb_2)=(1+x^\ell)(Aa_1+Ba_2).
$$
The two single-variable period polynomials are coprime, hence $1+x^\ell$ divides $H-Ab_1-Bb_2$. Evaluate at $x=y=\omega$ in $\mathbb F_4$, with $\omega^2+\omega+1=0$. Both checks and the period polynomial vanish there, but $H(\omega,\omega)=\omega^2\ne0$. This contradiction certifies the logical class. Translation by any number of columns preserves nontriviality. The $\lfloor\ell/2\rfloor$ translates by successive even offsets, starting with zero, have pairwise disjoint physical supports. They need not be different logical directions. To place a polynomial Z word on the physical extraction circuit, negate both site coordinates: the circuit sends a data Z error to X checks at the data coordinate minus their offsets, whereas polynomial multiplication above adds offsets. For a shorter first circumference first exchange the two coordinate axes **and** the two data components, then negate the two coordinates. These permutations preserve supports, checks and logical classes.

## A failure lower bound that holds for every decoder

In the last noisy cycle, the two data registers are entirely idle at round eight. On each of the $\lfloor\ell/2\rfloor$ disjoint strings just constructed, toggle every one of its $w=2m$ idle errors by that string's Z Pauli. Both alternatives have the same complete syndrome record, including the final perfect syndrome, and produce different logical Pauli classes. In fact, at each site select the event that the actual idle error is either of the *other* two Paulis X and Y. This event has probability $2p/3$. On the event that it holds on all $w$ sites, the full idle word and its Z toggle are equally likely, including conditional on their unordered pair. Distinct strings have independent such events.

Give the decoder all faults if no event occurs. Otherwise choose the first successful event in a fixed order, reveal all other faults and give the unordered pair on this one string. Those disclosures still leave one fair binary choice; swapping its orientation changes the logical class and none of the observations. The choice of the successful string is unaffected by the toggle. This argument needs only one hidden bit irrespective of linear dependencies between the translated logicals. It gives
$$
 P_{\rm opt}(p)\ \ge\ \tfrac12\!\left[1-\left(1-(2p/3)^{2s}\right)^{\lfloor L/2\rfloor}\right].
$$
If $s/\log L\to0$ on a subsequence, $L(2p/3)^{2s}\to\infty$ on that subsequence for every fixed $0<p\le1$. Its failure lower limit is at least $1/2$. This proves the necessary half of the first criterion, including sequences with oscillating aspect ratios.

## A circuit-level failure upper bound

Use a decoder that chooses a circuit-fault history with the fewest faulty locations consistent with the entire observed record. Its existence bounds the optimal decoder's failure probability even when finding the minimum-weight history is computationally expensive. Each candidate location has its prescribed Pauli alternatives, with two alternatives including the clean case for preparations and measurements. Pauli labels add modulo phase, and a difference of two allowed histories is again an allowed labeling of the same types of locations. The analysis uses the connected-fault counting principle for sparse quantum codes, applied to the circuit's actual two-qubit fault and detector patterns. [Kovalev and Pryadko](https://doi.org/10.1103/PhysRevA.87.020304) · [Dumer, Kovalev and Pryadko](https://arxiv.org/abs/1412.6172)

Use the differences of successive measured syndromes as detectors, starting from the known zero initial syndrome and ending with the perfect measurement. This is an invertible record transformation. Assign the Z preparation from the end of the previous cycle to the start of the one that uses it; it acts on its own ancilla and this relabeling includes the first Z preparation. The original eight-layer circuit then has 20 location templates per cell per noisy cycle: twelve CNOTs, four data idles, two ancilla initializations and two readouts. There are $N=20\ell m d$ locations. Given a fault in a single cycle with a clean input, write $e$ for its final data Pauli and $r$ for its flipped readouts in that cycle. An ideal later cycle preserves the input data Pauli and reports its syndrome $\partial e$. This can also be seen from the gate directions: a data X error propagates only into target Z-check ancillas, and a data Z error propagates only into control X-check ancillas. Neither such ancilla error propagates back into the data. The fault therefore flips detection events $r$ in its own cycle and $r+\partial e$ one step later, including at the perfect final boundary.

Join two locations if their possible detection-event sets have a common bit. An exact enumeration of all 196 nonidentity fault labels in the 20 templates yields a graph of maximum degree at most $\Delta=520$, and a representative of every individual final data error modulo stabilizers with weight at most three. The circuit verifier propagates single Paulis under the Table 5 CNOTs, computes the two consecutive sets of detectors, and tests all nearby single X and Z stabilizer additions for the weight bound. Translations suffice on the infinite plane. Reduction onto a torus can only cancel detector bits, identify locations, or lower the weight of a representative, so these upper bounds remain valid for small rectangles as well. Omitting start and end locations outside the simulated time window only removes possible neighbors. The two effects of a fault remain linear in the presence of all other faults.

Take the actual and chosen histories, and split the locations with different labels into connected components in this graph. Each component separately has zero detection vector, since a detector cannot meet two different components. Consequently each component's final data difference has zero syndrome: summing all differences through the final perfect boundary gives the final syndrome. If recovery fails, at least one such component implements a nontrivial logical Pauli. The light-cone weight bound then implies that this component has size $r\ge d/3$. At least $r/2$ of its locations must have been faulty in the actual history. Otherwise the chosen history would have strictly more faults on this component (their two supports cover it), and replacing that component of the choice by the actual labels would reduce its weight while preserving every detection bit.

For any fixed set of $r$ locations, independence bounds the probability of at least $r/2$ faults by $2^r p^{r/2}$. The number of connected $r$-sets containing one specified root is at most $(4\Delta)^{r-1}$. A deterministic spanning traversal encodes each set by a rooted ordered tree with $r$ vertices and a neighbor number for each of its $r-1$ edges. There are at most $4^{r-1}$ such tree shapes by the usual balanced-parenthesis encoding. Hence for $\kappa=8\Delta\sqrt p<1$ we have
$$
 P_{\rm opt}(p)\ \le\ N\frac{\kappa^{\lceil d/3\rceil}}{1-\kappa}
 \ \le\ \frac{40L^3}{1-\kappa}\,\kappa^{s/9}.
$$
This is a conservative existence bound. If $s\ge c\log L$ eventually, with any $c>0$ and natural logarithm, each fixed $p<e^{-54/c}/4160^2$ makes the right side tend to zero. In particular $1/4160^2$ suffices as a lower bound on the block accuracy threshold when $s/\log L\to\infty$. We have not inferred efficient decoding or the location of a crossing from this bound.

## The normalized per-cycle value

After a final perfect syndrome, there are exactly $4^k$ logically different Pauli classes compatible with that syndrome, since the kernel of the syndrome modulo the stabilizer group is the logical Pauli group modulo phase. The most likely one therefore has conditional probability at least $4^{-k}$ under every observed record of positive probability. Since $k\le16$ for this family,
$$
 0\le1-(1-P_{\rm opt})^{1/d}\le 1-4^{-16/d}.
$$
It follows from $d\ge s/3$ that this expression goes to zero whenever $s\to\infty$, at every fixed $p$. If $s\le M$ on a subsequence, the terminal-string bound gives $\liminf P_{\rm opt}\ge1/2$ there while $d\le2M$. The per-cycle value on that subsequence has lower limit at least $1-2^{-1/(2M)}>0$. This proves the second criterion. At $p=3/4$ the final data idles apply a uniform global Pauli independent of all earlier operations. The noisy readouts preceding those idles contain no information about this Pauli. Conditional on the perfect syndrome, all $4^k$ logical classes are then equiprobable, giving the stated equality. The per-cycle result refers to optimal recovery; the sublogarithmic block-failure obstruction applies to every decoder, including BP-OSD.

## Comparison and replay

Wang, Xu, Liao, Song and Liu already analyze the parent Gross phase in the thermodynamic limit. Their November 2026 preprint estimates a threshold of $0.029(2)$ with independent data-qubit and measurement faults in separate CSS sectors. Here the noise is the Bravyi et al. gate-level model, including correlated two-qubit Pauli alternatives after CNOTs. Our bounds classify the rectangular growth laws that admit a positive optimal block threshold and determine when the normalized quantity vanishes. The earlier width-six contribution gives the sharper exact distance twelve on the long strip. [Wang et al., Table I and Eq. (4)](https://arxiv.org/html/2611.37575v1) · [Prior width-six analysis](https://github.com/jh005479-sudo/open-math-agents/tree/f1c92783f7d222dabc5f3f5118266d88a1df273f/research-previews/physics/bb-code-circuit-threshold)

Both following scripts use only the standard library. Run with CPython 3.12. The geometry replay verifies the Laurent identities, quotient and stabilizer dimensions on 441 finite rectangles and direct nonmembership in the stabilizer space of every tested disjoint logical translate. The circuit replay checks all 196 elementary labels, their persistent syndrome, the twenty interaction degrees and the finite single-fault weight reduction. It also inserts reflected Z logicals into a complete ideal cycle on eight nonsquare periodic rectangles, with both axis orientations and all the disjoint translates. The arguments covering infinite families, optimal recovery and the two limits are in this manuscript.

    python3 -I -S geometry.py
    python3 -I -S circuit.py
