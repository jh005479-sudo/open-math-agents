# The width-six bivariate-bicycle strip has distance twelve and zero asymptotic circuit threshold

The three quantum memories in the proposal have circumferences $(\ell,m)=(6,6),(9,6),(12,6)$ and identical check polynomials. Keep $m=6$ and these polynomials fixed, and let $\ell$ grow through multiples of three. For this continuation the code distance stops growing at the third specified size. At every fixed physical fault probability $0<p\leq1$, even optimal recovery from the entire syndrome record has a block-failure probability bounded away from zero. More precisely, for the proposed $N_c=d$ noisy rounds and final perfect syndrome,

$$
\liminf_{\ell\to\infty,\;\ell\equiv3\ (6)}P_L\ \geq\ 255/256,
\qquad
\liminf_{\ell\to\infty,\;6\mid\ell}P_L\ \geq\ 4095/4096 .
$$

For the per-cycle quantity $p_L=1-(1-P_L)^{1/d}$ the lower limits are $1-2^{-2/3}$ and $1/2$, respectively. Thus the conventional accuracy threshold, the supremum of the interval of physical error rates on which logical failure vanishes with length, is zero. The three finite Monte Carlo curves, pairwise crossings and bootstrap fit in the proposal remain separate numerical questions. A sequence increasing the two circumferences together can have different asymptotic behavior. [Proposal](https://github.com/lefttosolve2/open-math-agents/pull/145696) · [Bravyi, Cross, Gambetta, Maslov, Rall and Yoder, Tables 3 and 5 and §§5–6](https://arxiv.org/html/2308.07915v2)

## Parameters and short logical operators

Write $R_\ell=\mathbb F_2[x,y]/(x^\ell+1,y^6+1)$, $A=x^3+y+y^2$ and $B=y^3+x+x^2$. For the column-vector convention $H_X=[A\ B]$, $H_Z=[B^T\ A^T]$, a Z word $(u,v)$ is a cycle when $Au+Bv=0$. The Z stabilizers are the boundaries $(Bt,At)$. Inverting $x,y$ represents a matrix transpose. The weight-preserving map $J(u,v)=(v^*,u^*)$, where the star inverts both variables, interchanges Z and X cycles and boundaries. Multiplying $J$ by $x^2$ places the image of columns $0,1,2$ back in those same columns. Pauli words are taken modulo scalar phases. [Rowshan and Devitt, §§II and IV-D and Proposition 3](https://arxiv.org/html/2609.39395v1)

For every positive integer $\ell$, the encoded-qubit count and, when the code encodes information, the minimum distance are

| Condition | Encoded qubits $k$ | Distance $d$ |
|---|---:|---:|
| $3\nmid\ell$ | 0 | — |
| $\ell=3$ | 8 | 4 |
| $\ell=6$ | 12 | 6 |
| $\ell=9$ | 8 | 10 |
| $\ell\ge12,\ \ell\equiv3\pmod6$ | 8 | 12 |
| $\ell\ge12,\ 6\mid\ell$ | 12 | 12 |

For the dimension, multiplication by $[A\ B]$ has image the ideal $(A,B)$, and $H_Z$ has the same rank by inversion and block swap. Consequently $k=2\dim_{\mathbb F_2}R_\ell/(A,B)$. Extend scalars to $\mathbb F_4=\mathbb F_2[\omega]$, $\omega^2+\omega+1=0$. This preserves the numerical dimension. The three $y$ sectors have $y=\eta+\epsilon$ with $\eta\in\{1,\omega,\omega^2\}$ and $\epsilon^2=0$, by factoring $y^6+1$. In the $\eta=1$ sector $A$ reduces to the unit $x^3$ modulo $\epsilon$, hence is a unit. For the other two sectors, $B=0$ gives $x^2+x+1+\eta^2\epsilon=0$. Its two roots $\xi+\eta^2\epsilon$ for $\xi=\omega,\omega^2$ differ by a unit, so each sector splits into two copies of the dual-number ring. If $3\nmid\ell$ then $x^\ell+1$ is a unit on all four components. Otherwise $A=(1+\xi^2\eta^2)\epsilon$ there. The two components with $\xi=\eta$ have length one. The other two have $\xi\eta=1$ and length two for even $\ell$, length one for odd $\ell$ since $x^\ell+1$ then kills $\epsilon$. This gives the stated $k$.

To construct the short operators first work over the infinite strip $T=\mathbb F_2[y]/(y^6+1)[x,x^{-1}]$. Put
$$
F=y^2+y+1,\quad U=(y+1)^2,\quad V=UF,\quad P=x^2+x+1,\quad H=xy+x+y .
$$
Direct multiplication gives $VF=0$, $B=P+(y+1)F$, $A+(x+1)B=FH$ and $(x+y)H=(y+1)P+(x+1)F$. Define the pairs
$$
L=(V,(x+1)V),\quad u=U(x+y),\quad
G=L+(u,(x+1)u+(y+1)V).
$$
Both are cycles. The syndrome of $L$ is $FHV=0$. The syndrome of the second summand of $G$ is $UF[H(x+y)+(y+1)B]=UF^2[(x+1)+(y+1)^2]=0$. Each of $L,G$ has weight twelve. For direct inspection the successive columns of their two components, encoded as integers $\sum_{j=0}^5 c_j2^j$, are $(27,0,0;\ 27,27,0)$ and $(17,5,0;\ 60,20,5)$.

The Z directions used at odd $\ell$ are $L,yL,G,yG$. At even $\ell$ also use $xL,xyL$. Take their $x^2J$ images for the X directions. All representatives have weight twelve and fit within three consecutive columns. We now show independence up to stabilizers, even if each direction has been translated independently by a multiple of three columns. This stronger statement permits disjoint fault placements.

Use the following three evaluations in $E=\mathbb F_4[\epsilon]/(\epsilon^2)$, writing $[\epsilon]$ for coefficient extraction.

| Evaluation | $x$ | $y$ | Detector on $(u,v)$ |
|---|---|---|---|
| I | $\omega$ | $\omega+\epsilon$ | $\phi_1=[\epsilon](u+\omega^2v)$ |
| II | $\omega$ | $\omega^2$ | $\phi_2=u$ |
| III, for even $\ell$ | $\omega+\omega\epsilon$ | $\omega^2+\epsilon$ | $\phi_3=[\epsilon]u$ |

The required periodicities hold. At I, $(A,B)=(\epsilon,\omega^2\epsilon)$, so $u+\omega^2v$ vanishes on each boundary. Both $A,B$ vanish at II and III. Thus each detector descends to cycles modulo boundaries. The six Z words have values

| Word | $\phi_1$ | $\phi_2$ | $\phi_3$ |
|---|---|---|---|
| $L$ | $1$ | $0$ | $\omega^2$ |
| $yL$ | $\omega$ | $0$ | $\omega$ |
| $G$ | $\omega^2$ | $\omega^2$ | $1$ |
| $yG$ | $1$ | $\omega$ | $0$ |
| $xL$ | $\omega$ | $0$ | $1$ |
| $xyL$ | $\omega^2$ | $0$ | $\omega^2$ |

The second detector first forces the coefficients of $G,yG$ to vanish in any binary dependence. For odd $\ell$ the first detector then settles $L,yL$. For even $\ell$ the pairs $(\phi_1,\phi_3)$ on $L,yL,xL,xyL$ have binary rank four, by expanding the displayed entries in the basis $(1,\omega)$. A translation $x^{3j}$ leaves the first two detectors unchanged. At III it multiplies by $(1+\epsilon)^j$, which adds $(j\bmod2)\phi_2$ to $\phi_3$. This affects only the two directions already eliminated. The argument allows negative $j$, as needed on applying the inverse of $x^2J$ to independently translated X directions. The X and Z quotients are separate coordinates of the CSS Pauli quotient, so together these $k$ directions are independent. In particular $d\le12$.

## Matching distance lower bound

Reduction from the infinite strip to length twelve injects the homology of compactly supported cycles into the finite Z-logical quotient. To see this, set $w=x^{12}+1$. The relation
$$
x^6+1=(x+1)^2 B^2
$$
holds in $T$, by squaring $B$ and using $y^6=1$. Also $B$ annihilates the homology of any cycle $z=(u,v)$, because $Bz=(Bu,Au)$ is the boundary of $u$. Hence $w$ annihilates the same homology. If $z$ becomes a boundary modulo $w$, lift its boundary coefficient to $t\in T$ and write $z=(Bt,At)+wr$. The syndrome of $r$ is zero since $w$ is a non-zero-divisor in $T$. Indeed a Laurent polynomial with nonzero highest coefficient stays nonzero on multiplication by the monic $w$. Therefore $wr$ is a boundary and so is $z$ in $T$.

Every cycle has even weight because the sum of its syndrome bits is three times the total weight modulo two. If $\ell\ge33$, a cycle of weight below twelve occupies at most ten columns. Hence some cyclic gap has at least three consecutive empty columns, since absence of such a gap would imply $\ell\le3\cdot10$. After translation the support lies between columns $0$ and $\ell-4$. Its syndrome polynomial has $x$ degree at most $\ell-1$ and reduces to zero modulo $x^\ell+1$, so it already vanishes in $T$. Project to $\ell=12$. Its weight stays below twelve, hence it is a boundary by the known distance of the Gross code. Injectivity makes the original strip word a boundary, including on reduction back to its initial length. This proves $d\ge12$ whenever $3\mid\ell$ and $\ell\ge33$. The finite Gross-code distance has a separate exact search in the literature and is also recomputed in this package. [Bravyi et al., Table 3](https://arxiv.org/html/2308.07915v2) · [Rowshan and Devitt, §VI-A](https://arxiv.org/html/2609.39395v1)

For $3\le\ell\le30$, in steps of three, the second checker implements the two-anchor syndrome search of Rowshan–Devitt, Algorithm 1. It starts with the proven weight-twelve upper bound. Binary elimination recognizes stabilizers. A minimum logical has no nonempty proper zero-syndrome subset, since that subset and its complement would be shorter cycles, at least one nontrivial. Translate a minimum word to the left origin when it meets the left block, or to the right origin otherwise. For each unsatisfied check, a new qubit in the word must meet it. Branching on the first such check is exhaustive. With $s$ unsatisfied checks, at least $\lceil s/3\rceil$ further qubits are necessary. Parity lets the search discard any branch unable to improve the best even upper bound by two. The search counts, in increasing order of $\ell$, are 59, 549, 20,871, 125,071, and 123,600 for each of the other six lengths. This gives the table including the transition lengths preceding the infinite-strip argument. [Rowshan and Devitt, Theorem 4 and Algorithm 1](https://arxiv.org/html/2609.39395v1)

## A decoder-independent finite error bound

The circuit in Table 5 of Bravyi et al. has seven CNOT stages and eight rounds including preparation and readout. Round 8 idles every data qubit. At the end of each of the $N_c$ noisy cycles, choose disjoint groups of twelve such idles on the support of the selected logical words. There are $\ell/3$ available disjoint three-column blocks per cycle. Distribute the $S=N_c\ell/3$ opportunities among the $k$ directions as evenly as possible. Let $m_i$ denote the number assigned to direction $i$, each equal to $\lfloor S/k\rfloor$ or $\lceil S/k\rceil$. In each assigned block translate the representative by the block offset $3j$. Reuse of physical qubits in different cycles uses independent fault locations. [Bravyi et al., Table 5 and §6](https://arxiv.org/html/2308.07915v2#S5)

Write $s=1-p$, $r=p/3$. Each terminal idle has Pauli probabilities $(s,r,r,r)$. For a twelve-qubit support let $\mu(e)$ denote the product law of its fault word. Toggle $e$ by the whole chosen logical word $L'$ (all X or all Z on its support). The common probability mass of the two fault distributions is
$$
q(p)=\sum_e\min(\mu(e),\mu(eL'))
=\sum_{\substack{i,j\ge0\\i+j\le12}}
 {12\choose i}{12-i\choose j}2^{12-i-j}
 \min\bigl(s^i r^{12-i},s^j r^{12-j}\bigr).
$$
Here $i,j$ are the numbers of identity and selected Pauli entries, interchanged by the toggle. We use $0^0=1$. The remaining entries use the other two Paulis, giving $q(p)\ge(2p/3)^{12}>0$ even at $p=1$.

Decompose the actual law into a flagged part of mass $q$ and the remaining nonnegative measure. The flagged part assigns $\min(\mu(e),\mu(eL'))$ to $e$; conditioned on the unordered pair $\{e,eL'\}$ its orientation is a fair bit. Choices for disjoint spacetime groups are independent. Grant the decoder the flags, the pairs, the other noise, and all but one of the fair bits for each direction that has a flag. Inserting a logical Pauli at the post-cycle data idles does not affect that cycle's readings. On subsequent complete cycles its propagated difference is the same logical Pauli on the output data and has zero measurement difference. This follows from the logical identity action of the ideal syndrome circuit in §5. Other realized Pauli faults only change commutation phases, and classical readout flips are shared. The final noiseless syndrome is identical. Thus the still-hidden bits remain uniform given the entire record. The relevant translated directions are independent by the detector argument, so with $t$ flagged directions a syndrome decoder succeeds with probability at most $2^{-t}$. This includes joint decoders and the specified separate BP-OSD decoder. Success here means recovering the final Pauli modulo stabilizers, as in §6. [Bravyi et al., §§5–6](https://arxiv.org/html/2308.07915v2#S6)

Averaging over independent flags gives the explicit inequality
$$
P_L(p)\ \ge\ 1-\prod_{i=1}^k \frac{1+(1-q(p))^{m_i}}{2}.
$$
For fixed $p>0$, every $m_i$ tends to infinity, giving the two stated floors. Only $k$ of the $2k$ binary logical Pauli coordinates were used. For perspective, at $p=0.01$ the three finite-size lower bounds are approximately $9.616\cdot10^{-12}$, $2.404\cdot10^{-11}$, and $3.846\cdot10^{-11}$. The asymptotic obstruction can coexist with strong finite-size performance.

## Replay and context

Run the following with Python 3.12 in this directory. Both programs use only the standard library, on one core.

~~~sh
python3.12 -B check.py
python3.12 -B distance.py
~~~

The first program verifies the strip identities, six weights, field evaluations, ranks under all 64 independent translation parities and matrix quotient ranks at every multiple of three from six through sixty. It also expands the Pauli overlap directly at small weights and evaluates the twelve-qubit formula with rational arithmetic. The second program checks the ten finite distances by exhaustive exact search. The infinite-length, circuit and probability arguments are supplied in the manuscript. The finite exclusion search is an independent implementation of the cited algorithm.

The fixed-width code is one-dimensional with a constant number of qubits per column. The general distance bound for geometrically local stabilizer checks already gives $d=O(1)$ in one dimension. The calculation here determines all the distances, identifies the independent short fault directions and quantifies their effect on the entire syndrome record for this circuit. The three original parameter triples appear in Bravyi et al. Their larger examples include different polynomials or circumferences. Pandey studies finite-size scaling on the erasure channel. These baselines and three finite crossings by themselves do not specify a unique infinite family. [Bravyi and Terhal, Theorem 1](https://arxiv.org/pdf/0810.1983) · [Bravyi et al., Table 3](https://arxiv.org/html/2308.07915v2) · [Pandey, §2](https://arxiv.org/html/2603.19062v1)
