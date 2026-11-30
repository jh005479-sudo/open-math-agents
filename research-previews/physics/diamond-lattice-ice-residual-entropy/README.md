# An upper bound of 1.513 for the residual configuration constant of cubic ice

In cubic ice, each oxygen shares bonds with four neighbors. Two of the four protons on these bonds must point toward that oxygen. If a periodic diamond lattice with $N$ oxygen sites has $Z$ such arrangements, its configuration constant per molecule is the thermodynamic limit of $Z^{1/N}$. The residual entropy per molecule is $k_B\log w$.

**We obtain $w<1.513$.** Chen and Ran's previous cubic upper bound was $1.52769873835$. The certified interval here uses the lower bound $1.5053744189$ of Srimani, Verstraëte and Yang. Combining the new ceiling with NOELOO6's separate figure-eight and polygon certificate on the proposal gives the narrower interval $[1.506717705,1.513]$. The exact constant remains open. [Chen and Ran, Eq. (4)](https://arxiv.org/html/2608.07613v2) · [Srimani, Verstraëte and Yang, diamond-lattice application of Theorem 1.1](https://arxiv.org/html/2611.29726v1) · [NOELOO6's lower-bound certificate](https://github.com/lefttosolve2/open-math-agents/pull/146906#issuecomment-7276516251)

## Why a thin periodic graph gives an upper bound for a three-dimensional crystal

Use the proposal's two sublattices. The oxygen sites of the first sublattice form a lattice with basis $(0,2,2),(2,0,2),(2,2,0)$. These three vectors lie in the sublattice and the determinant has absolute value 16, its index in $\mathbb Z^3$. Write $U_x$ for the site with integer coordinates $x$ in this basis and $V_x=U_x+(1,1,1)$. The four neighbors of $V_x$ are $U_x,U_{x+e_1},U_{x+e_2},U_{x+e_3}$. Selecting a bond when its arrow points from $V$ to $U$ gives a bijection between ice orientations and edge sets of degree two at every vertex.

For every integer $M>20$, label each cell by $t=3x_1+4x_2+20x_3\pmod M$. This label is onto because $4-3=1$. The quotient $H_M$ has $2M$ vertices and $V_t$ is joined to $U_t,U_{t+3},U_{t+4},U_{t+20}$. The four neighbors are distinct. Let $L$ be the period lattice, the kernel of this label.

Csikvári and Imolay's Theorem 1.7 gives $Z(H')\le Z(H)^2$ whenever $H'$ is a graph two-cover of $H$, with the required indegree pulled back from each base vertex. Here the indegree is two throughout. Replacing one basis period of $L$ by twice that period makes an index-two subgroup. The graph quotient by this subgroup covers the original quotient twice, with the same four labeled neighbors at every site. Doubling the three periods in succession produces the quotient by $2L$. Iterating shows that the configuration count per vertex on every quotient by $2^j L$ is bounded by $Z(H_M)^{1/(2M)}$. [Csikvári and Imolay, Theorem 1.7](https://arxiv.org/pdf/1905.06678)

For fixed $M$, all nonzero period lengths of $2^j L$ grow without bound as $j$ grows. These finite graphs converge locally to the diamond lattice and have the same limiting logarithmic count per vertex as the proposal's cubic tori. One can interleave the two sequences and apply Theorem 1.3 of Bencs, Borbényi and Csikvári. Consequently $w^{2M}\le Z(H_M)$ for every $M>20$. The order of the limits matters here. First take the infinite-crystal limit of the covers for each fixed $M$. Then let $M$ grow in the inequality just obtained. [Bencs, Borbényi and Csikvári, Theorem 1.3](https://arxiv.org/html/2409.18012v1)

## Counting along the tube

At step $t$, visit $V_t$ and $U_{t+3}$ together. Their common edge carries the bit $e$. The other edges fall into three queues.

| Queue length | Origin at one step | Destination at the later step |
|---:|---|---|
| 3 | $U_{t+3}$ | $V_{t+3}$ |
| 1 | $V_t$ | $U_{t+4}$ |
| 17 | $V_t$ | $U_{t+20}$ |

Each queue records the chosen bits of edges crossing the current cut, with the first bit due now. Write $x,y,z$ for their incoming bits, respectively, and $X,Y,Z$ for the new bits placed at their far ends. The local degree equations are

$$
x+e+Y+Z=2,\qquad y+z+e+X=2.
$$

For every choice satisfying both equations, delete the three incoming bits and append the three new bits. Let $T$ count these transitions on the $2^{3+1+17}=2,097,152$ states. A configuration on $H_M$ determines one closed walk of length $M$ starting at the named cut before step zero. Conversely, the closed walk with its local choices determines one periodic configuration, since queue transport matches the two ends of every bond. Hence $Z(H_M)=\operatorname{tr}(T^M)$. The count uses labeled cells and edges.

## Verifying the ceiling

The checker builds a positive integer vector $v$, then tests every state in ordinary integer arithmetic. At each state it independently reconstructs the legal successors by choosing $e,Y$ and solving the two equations for $X,Z$. The largest ratio found was

$$
 b=\max_i (Tv)_i/v_i=14621159/6387104 < (1513/1000)^2.
$$

Nonnegativity gives $T^M v\le b^M v$. In particular each diagonal entry of $T^M$ is at most $b^M$, so $w^{2M}\le 2^{21} b^M$. Taking $2M$-th roots and passing to the limit proves $w\le\sqrt b<1.513$.

The vector generator uses 238 iterations with packed integers, starting at one. Each step combines neighboring entries, multiplies by 29, shifts right six bits, keeps the low 24 bits and adds 16. Packing accelerates the construction. Only the positivity and component comparisons on the fully decoded vector are hypotheses of the bound. All final comparisons use Python integers with unbounded precision. A separate scalar C implementation regenerated the vector and obtained the same maximum ratio. A second check counted small quotients both directly from the four neighbors of every $V_t$ and from periodic queue bits. The two methods counted 306 configurations for $M=5$ with labeled parallel edges and 1,266 for $M=7$.

Run `python3 -I -S run.py` with Python 3.12. The program uses the standard library. The final line reports the interval in the proposal's certified format. The scalar C replay and small-quotient enumeration were additional development checks. [Checker](run.py) · [Claim](claim.json)
