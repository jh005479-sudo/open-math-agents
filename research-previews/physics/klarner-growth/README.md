# A sharper upper bound for Klarner's constant

For connected sets of square-lattice cells counted up to translation, let $A_n$ be the number of shapes of area $n$ and let $\lambda=\lim_n A_n^{1/n}$. The following enclosure uses an existing lower bound and a new upper certificate.
$$
4.00253\ \le\ \lambda\ \le\ 4.29434 .
$$
The lower endpoint is due to Barequet, Rote and Shalah. The upper endpoint improves the 4.29569 reported by BakeLab's Épi project by 0.00135. The exact growth rate, and hence the exact entropy per monomer of the square-lattice animal model, remains open. [Lower-bound theorem](https://page.mi.fu-berlin.de/rote/Papers/pdf/Lambda-4.pdf) · [Épi's comparison and certificate](https://github.com/BakeLab/Epi-results/tree/97fa6a420f417458e11723c8bceb70f1529e447a/mathematics/klarner)

## What enters the calculation

Vuong Bui bounded the growth rate by writing inequalities for generating functions of rooted local patterns and exhibiting a rational supersolution. The 17-type construction in his Theorem 2 gives 4.5238. Épi's subsequent certificate uses 1,186 patterns and 10,539 terms before collecting repetitions. We use those pattern coordinates and geometric decompositions as a starting point. We reselected 411 relaxations or component embeddings to use tighter existing types, and the checker validates every embedding in the modified certificate. The new estimates correct two distinct sources of overcount by exhaustive, bounded-size enumeration. [Bui, Sections 3–4](https://arxiv.org/abs/2511.00461) · [Épi's original immutable data](https://github.com/BakeLab/Epi-results/blob/97fa6a420f417458e11723c8bceb70f1529e447a/mathematics/klarner/certificate.json.gz)

A local pattern $(O,F)$ specifies occupied and forbidden lattice cells in a fixed coordinate system. Let $S_i(z)=\sum_{n\ge1}s_{i,n}z^n$ count the finite connected cell sets meeting the conditions of the $i$th pattern, by area. The root requires the origin occupied and the four cells $(-1,-1),(-1,0),(-1,1),(0,-1)$ forbidden. Anchoring the lowest cell in the leftmost occupied column at the origin injects all fixed shapes into this class. In particular $A_n\le s_{\rm root,n}$. The same shape can have further admissible anchors. At area four the root counts 20 rooted configurations, whereas $A_4=19$.

## Checking the geometry

The checker replays each finite decomposition into terms of the form $z^b\prod_j S_j(z)$.

* **Split** on a cell whose status has yet to be decided. The two branches partition the possibilities.
* **Close** when every external neighbor of the prescribed occupied cells is forbidden. The only possible connected completion consists of the prescribed cells, giving the upper term $z^{|O|}$. If the core is disconnected this term still bounds the empty class.
* **Relax** to a listed type when a translation, rotation or reflection sends its required cells into the known occupied cells and its forbidden cells into the known forbidden cells. Applying the inverse isometry embeds all source completions into the target completions. This preserves the number of fixed-coordinate completions, including distinct orientations.
* **Peel** a block $B\subseteq O$ when the retained core is connected and every neighbor of $B$ outside $O\cup F$ is also adjacent to the retained core. Any external component of a valid completion then touches the retained core. Deleting $B$ leaves a connected completion with $B$ forbidden and contributes $z^{|B|}$.
* **Cut** into nonempty, connected, disjoint groups partitioning $O\setminus B$, with the same external-neighbor condition on $B$. A listed assignment can reserve an undecided site for a group only when the site is adjacent to that group. For a given completion, seed each group with its core and whichever of its reserved cells are occupied. Assign every remaining occupied site by a simultaneous flood from the seeds along occupied edges outside $B$, breaking ties in a fixed order. Every external component is reached since it touches the retained core. This partitions the completion into connected pieces. Their union together with $B$ recovers the original completion, so the map is injective. For each piece, all other core cells and all sites reserved for other groups are forbidden. The program checks these conditions and the rigid embedding of each resulting piece into its declared type.

The only steps that can retain the full area in one child are single-factor terms with zero removed area. The checker verifies that their type-dependency graph is acyclic. Every multifactor term has positive area in every factor, so each child contributing to area $n$ has area strictly below $n$.

## Two finite corrections

For a relaxed component $\ell$, let $t(\ell)$ be its listed type. The embedding gives $c_{\ell,n}\le s_{t(\ell),n}$ for its count $c_{\ell,n}$. We count both sides exactly through $h=9$ and set
$$
D_\ell(z)=\sum_{n=1}^h (s_{t(\ell),n}-c_{\ell,n})z^n .
$$
The corrected factor $S_{t(\ell)}-D_\ell$ still majorizes the component coefficientwise. This correction applies even when other components in the same product have arbitrarily large area.

Let $P_i$ denote the sum of leaf terms for type $i$, acting on the corrected factors. All corrected factors have nonnegative coefficients and dominate the corresponding actual classes, so $P_i(S-D)\ge S_i$ coefficientwise. We enumerate every parent type through $m=13$. With $B_i(z)=\sum_{n=1}^m s_{i,n}z^n$, remove the additional overcount
$$
L_i(z)=[P_i(B-D)]_{\le m}-B_i(z).
$$
Truncation through area $m$ makes $[P_i(B-D)]_{\le m}=[P_i(S-D)]_{\le m}$. The executable checks every coefficient of every $D_\ell$ and $L_i$ is nonnegative. The parent correction acts on what remains after the component correction.

The enumeration starts with a connected occupied core and a frontier of adjacent choices. At each node, process frontier cells in a fixed order. The branch that includes one cell carries forward all still-available cells and newly exposed neighbors, while previously rejected frontier cells stay unavailable. Every larger connected completion extends via a unique first included frontier cell. Its branch exists by connectedness, proving completeness and uniqueness by induction. For area at most $k$, a forbidden cell at lattice distance greater than $k-|O|$ from the starting core cannot occur. Rotation, reflection and translation of the whole local geometry permit sharing identical counts. The bit board has checked margins exceeding the remaining growth radius. A separate set-based enumeration agreed for all 1,186 parent types through area 10.

## Why the rational certificate bounds every area

Set $z=1/4.29434$. The payload supplies one rational $v_i$ per type, in units of $10^{-14}$. The verifier checks exactly that
$$
v_i\ge B_i(z),\qquad v_i\ge P_i(v-D(z))-L_i(z).
$$
Each occurrence of a factor uses its own $D_\ell$, including when several occurrences refer to the same type.

Write the unknown tail as $T=S-B$. Starting with zero tail, the coefficientwise majorant iteration uses
$$
T'_i=P_i(B+T-D)-P_i(B-D)+[P_i(B-D)]_{>m}.
$$
Each $B_{t(\ell)}-D_\ell$ is coefficientwise nonnegative. Expanding the difference of products gives nonnegative coefficients and an increasing map of tails. The rational inequalities say that $v-B(z)$ bounds its value at $v-B(z)$. Starting at zero, every numerical iterate stays below that bound. The formal iterates increase coefficientwise and eventually dominate the actual count at any specified area above $m$. This follows by induction on area and, at the same area, the verified acyclic single-factor order. The lower areas are exact. Nonnegativity now bounds every finite partial sum of $S_i(z)$ by $v_i$. The root series converges, giving $\limsup A_n^{1/n}\le 1/z$.

## Reproduction

This preview distributes the new verifier, rational supersolution, 411 edits to the geometric witness, and machine-readable claim. Obtain the original certificate separately from its authors. The verifier checks its SHA-256 before reading it. From this directory run the following commands using Python 3.12.

~~~sh
curl -fL https://raw.githubusercontent.com/BakeLab/Epi-results/97fa6a420f417458e11723c8bceb70f1529e447a/mathematics/klarner/certificate.json.gz -o epi-certificate.json.gz
python3 -I verify.py epi-certificate.json.gz
~~~

The final line is the JSON interval. The program uses only the Python standard library and operates offline once the source file is present. It checks all geometry and enumerates all finite counts before evaluating the rational inequalities. Floating-point search was used to find the candidate numbers. The cited theorem supplies the lower endpoint. To prepare a local standalone copy for an offline sandbox, run the following commands. The pack operation creates a new file and leaves an existing output file intact.

~~~sh
python3 -I verify.py epi-certificate.json.gz --pack run.py
python3 -I run.py
~~~

In the overlay, each edit gives the upstream state name, a path, a component index and a replacement type. The path letters e, f and p select an empty branch, a full branch and the continuation after peeling. Index -1 selects a terminal relaxation. A nonnegative index selects a component of a cut.

## Research data attribution

Epi Team, *Épi Results*, dataset version 1.1.0, September 11, 2026. The original Klarner certificate is pinned at Git commit 97fa6a420f417458e11723c8bceb70f1529e447a, with SHA-256 921fcaac5e43f69b2fceb311146215e5aa01d5492e00045c78fc5354a72675f2. The collection requests this citation for uses of its results or constructions. The pinned repository provides no explicit redistribution license. [Dataset citation](https://github.com/BakeLab/Epi-results/blob/97fa6a420f417458e11723c8bceb70f1529e447a/CITATION.cff)
