# Minimum experimental resources for many-copy Bell nonlocality of a noisy singlet

Consider the two-qubit Werner state $W_F=F P+(1-F)(I-P)/3$, where $P$ projects onto the singlet. At **$F=51/100$**, every Bell violation by collective local finite-outcome measurements on copies of $W_F$ must satisfy all of the following bounds.

| Resource | Necessary for a violation |
| --- | ---: |
| Copies in the collective measurement | at least 11 |
| Input settings in one nonlocal connected component | at least 51 for each observer |
| Independent graph cycles in that component | at least 99 |
| Scored input pairs in that component | at least 200 |
| Treewidth of that component | at least 50 |
| Distinct opposing settings scored against a single setting in that component | at least 26 |

Cavalcanti, Acín, Brunner and Vértesi proved that any state with fully entangled fraction above $1/d$ violates a Bell inequality on some finite tensor power. This guarantees a violation for the state above. Our bounds constrain the resources of such a witness. The mixed-state conjecture in the proposal remains open. [Cavalcanti et al.](https://doi.org/10.1103/PhysRevA.87.042104) · [Proposed problem](https://github.com/lefttosolve2/open-math-agents/blob/d21fe1ee9b25e1f5681aa2919e25f5ff2b4c876a/content/physics/problems/many-copy-bell-nonlocality-entangled-mixed-states.json)

The *support graph* of a Bell functional has one vertex for each scored setting of each observer, and an edge for each distinct pair entering its score. Single-party marginal terms can be included on an incident edge by summing the opposing outcome, or treated as singleton tests. The result applies to any representation of a score on such a support. A local joint law on all single-setting outcomes reproducing the observed edge marginals suffices to bound its score by the classical maximum. Sampling a whole outcome assignment specifies a deterministic response at every setting. Unscored pairs need not have the same law in this construction. Disconnected components can be combined by independent sampling. A violation therefore needs at least one component with nonlocal observed marginals.

## Tree decompositions and repeated copies

Suppose a state $W$ has an extension on $k$ Alice registers and $k$ Bob registers that is independently invariant under permutations in each group and has marginal $W$ on every Alice–Bob pair. Consider any tree decomposition of the support graph having at most $k$ settings of each observer in each bag. Take $n$ independent copies of the extension and group together corresponding registers. On any one bag, assign its left and right settings to distinct registers of their respective observer and measure the full setting POVM jointly on its group of $n$ qubits. All the assigned registers for different settings are disjoint. This gives the right $W^{\otimes n}$ marginal for each scored edge in the bag. Independent permutation invariance and POVM completeness imply that marginalizing to any intersection gives exactly the same law from either bag. Assignments of the intersecting settings to register indices can differ between bags because the extensions are exchangeable.

The bags of a tree decomposition cover each graph edge, and the bags containing a given vertex form a connected subtree. Glue the bags outward from a root. At each step, the intersection of the arriving bag with all earlier bags is its intersection with its parent. For separator outcome $s$ and the remaining outcomes $x,y$, join the old and new probabilities $p(s,x)$ and $q(s,y)$ by
$$
r(s,x,y)=p(s,x)q(s,y)/m(s),\qquad m(s)=\sum_xp(s,x)=\sum_yq(s,y).
$$
Use $r=0$ at a zero-mass separator. The joined law has both marginals, since both nonnegative fibers also vanish at zero mass. Induction gives a global law realizing every scored probability at any finite copy count. This is the finite running-intersection argument of Vorob'ev, applied to the larger joint laws supplied by a symmetric extension. Terhal, Doherty and Schwab used extensions to control a prescribed number of settings. Measurement compatibility graphs and their chordal completions have also been used to construct local models. [Vorob'ev (1962)](https://doi.org/10.1137/1107014) · [Terhal, Doherty and Schwab (2003)](https://arxiv.org/abs/quant-ph/0210053) · [Jia et al., §2](https://doi.org/10.3390/e23060744)

For $1/2<F\le (k+1)/(2k)$ such an extension exists. Put the $k$ spins on each side in their symmetric spin-$s$ representation, $s=k/2$, and couple the two collective spins to a singlet. Global spin rotation invariance and separate permutation symmetry make every cross-pair marginal the same Werner state. The singlet satisfies $\langle\mathbf S_A\cdot\mathbf S_B\rangle=-s(s+1)$. Summing the $k^2$ identical single-pair dot products gives singlet fraction $1/4+s(s+1)/k^2=(k+1)/(2k)$. Mixing with the common-rotation twirl of an antiparallel product assignment interpolates down to $F=1/2$. This is a qubit case of the established Werner shareability theory. [Johnson and Viola (2013)](https://arxiv.org/abs/1305.1342) · [Jakab, Solymos and Zimborás (2022)](https://arxiv.org/abs/2208.13743)

If at most $k$ settings occur on one side, take one bag per setting on the other side, each containing all the settings of the former side. These bags form a path. The criterion thus recovers the usual one-sided setting lower bound. More generally treewidth at most $k-1$ gives a decomposition with at most $k$ vertices total in each bag. An arbitrarily long simple cycle can be triangulated by a fan from one vertex. For $k\ge2$ these bags have at most two settings on each side, so the entire chained Bell family fails even at arbitrarily large copy count.

Consider a connected component with $e$ edges, $a$ left settings, $b$ right settings and cycle rank $r=e-a-b+1$. If $r\le2k-2$, select endpoints of all edges outside a spanning tree, choosing left endpoints on at most $k-1$ of those edges and right endpoints on the rest, also at most $k-1$. Deleting the selected vertices leaves a forest. A forest has a tree decomposition with its edges and isolated vertices as bags, for example by rooting each tree and assigning each vertex its parent-edge bag. Connect decomposition trees of different components arbitrarily. Add every deleted vertex to every bag. Each bag of the resulting tree has at most $k$ settings of either observer and covers every original edge. If the remaining forest is empty, one bag of deleted vertices suffices. Hence nonlocality on a component requires $r\ge2k-1$, $a,b\ge k+1$ and $e\ge4k$. At $F=51/100$ take $k=50$.

## A bounded-degree obstruction at any graph size

A joint quantum state with one distinct register per graph vertex, whose marginal on each scored edge is $W$, gives an immediate local model on every tensor power. Group the corresponding registers across copies, measure each setting on its own group, and use the full measurement outcomes as the shared random variable.

Here is an explicit such state on any finite bipartite support graph of maximum degree at most $D$, even when its treewidth and number of cycles grow without bound. Attach private degree-one vertices so that every original vertex has degree exactly $D$. Put the computational state $|0\rangle$ on all Alice vertices and $|1\rangle$ on all Bob vertices, including leaves according to their bipartition. Apply the mutually commuting gates $\exp(-i\theta X_iY_j)$ on all edges $ij$, with $i$ on Alice's side. This specializes the entangled trial circuit of Anshu, Gosset and Morenz for quantum Max Cut. The application here uses each edge marginal separately. [Anshu, Gosset and Morenz, §5](https://arxiv.org/abs/2003.14394)

Set $c=\cos(2\theta)$, $s=\sin(2\theta)$ for $0\le\theta\le\pi/4$. Before padding, write $d_i,d_j$ for the degrees in whichever graph is used by the circuit. On an edge $ij$ the three correlations are
$$
\langle X_iX_j\rangle=-s c^{d_j-1},\quad
\langle Y_iY_j\rangle=-s c^{d_i-1},\quad
\langle Z_iZ_j\rangle=-c^{d_i+d_j-2}.
$$
For a gate generator $T=X_uY_v$ anticommuting with a Pauli observable $O$, conjugation in the Heisenberg picture gives $cO+i sTO$. For $X_iX_j$ only gates at $j$ anticommute. A sine choice from any other neighbor leaves an uncancelled $X$ there, so only the sine choice on $ij$ with cosines on all other incident edges survives in the initial product-state expectation. The resulting operator is $Z_j$, with expectation $-1$. Likewise for $Y_iY_j$ the only surviving sine choice produces $-Z_i$, with expectation $-1$. For $Z_iZ_j$ the gate on $ij$ commutes, and every other incident gate in the sine term leaves an off-diagonal operator on a distinct third vertex. Bipartiteness ensures the two lists of third vertices are disjoint. The all-cosine term gives the stated result.

After padding, put $z=c^{D-1}$. Every original edge has singlet fraction $F_D=(1+z^2+2sz)/4$. Twirling all the vertices by one common spin rotation makes every edge marginal exactly $W_{F_D}$, and tracing out the leaves preserves these marginals. Mixing the whole state with a twirled antiparallel product gives every fraction between $1/2$ and $F_D$ when $F_D\ge1/2$. At $D=25$ and $\tan\theta=1/48$ we have $s=96/2305$, $c=2303/2305$ and $0.5101923<F_D<0.5101924$. Consequently every nonlocal component for $W_{51/100}$ contains a vertex of degree at least 26.

## A finite-copy bound from a known decomposition

Zhang and Chen's Proposition 1 gives two-qubit states whose initial powers are unsteerable for any specified finite number of copies. Their equation (17) yields an explicit count on this same Werner line. The state $W_{5/8}$ has an all-POVM local hidden-state model by the qubit visibility-$1/2$ theorems of Zhang and Chitambar and of Renner. Both $B=W_{1/2}$ and $A=W_0$ are separable, from common-rotation twirls of antiparallel and parallel products respectively. Write $U=W_{5/8}=(5B-A)/4$ and $W_F=(1+u)B-uA$ for $u=2F-1>0$. [Zhang and Chen (2026 preprint), Proposition 1 and equation (17)](https://arxiv.org/html/2611.09321v1#S3) · [Zhang and Chitambar (2024)](https://doi.org/10.1103/PhysRevLett.132.250201) · [Renner (2024)](https://doi.org/10.1103/PhysRevLett.132.250202)

Let $S_j$ be the symmetrized product of $j$ copies of $A$ and $n-j$ of $B$. In the expansion $W_F^{\otimes n}=\sum_j c_j S_j$ we have $c_j=\binom{n}{j}(1+u)^{n-j}(-u)^j$. For $j<n$, the symmetrized product with one of the $B$'s replaced by $U$ is $T_j=(5S_j-S_{j+1})/4$. Its product factors other than $U$ are separable ancillary states, so any joint POVMs have a local model, by conditioning on their shared classical product-state decomposition and absorbing each local ancillary state into the measurement. For each even $j<n$ rewrite
$$
c_j S_j+c_{j+1}S_{j+1}=(c_j+5c_{j+1})S_j-4c_{j+1}T_j .
$$
Every coefficient is nonnegative when $5nu\le1+u$, since $|c_{j+1}|/c_j=(n-j)u/[(j+1)(1+u)]$. Any unpaired final even term is nonnegative, and all mixture weights sum to one by taking traces. Thus with completely unrestricted finite POVM families, every $n$ such that $5n(2F-1)\le2F$ is Bell local. For $F=51/100$ this includes $n=1,\ldots,10$. The results above impose independent constraints on the support of any measurement that works at a larger $n$.

## Verification and scope

The quantum constructions, graph argument and resource bounds are analytic results for review. `Gluing.lean` checks the finite joining formula, nonnegativity, both marginals including zero masses, the arithmetic implication for the edge count, and the exact degree-25 circuit interval. To replay with the proposal environment, run `lake env lean -j 1 Gluing.lean` in Lean 4.33.1 with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The operator and graph theorems are in this manuscript.

Run `python3 -B check.py` with a standard Python 3.10+ interpreter. It applies the gates in state space on all 511 nonempty labeled subgraphs of $K_{3,3}$, checks all 2,304 edge fidelities against the formula, and checks the degree-25 fidelity with exact rational arithmetic. A separate computation prepares two copies of the spin-one singlet extension, assembles a joint law on all 256 binary outcome assignments for an eight-cycle, and verifies every one of its 32 measured edge probabilities directly against the two-copy Werner density operator and collective POVMs. It also reconstructs all ten normalized finite-copy mixtures coefficient by coefficient. These finite examples test the formulas and indexing. The general many-copy Bell conjecture remains unresolved.
