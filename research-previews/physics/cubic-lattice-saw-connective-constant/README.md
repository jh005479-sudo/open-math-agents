# A lower bound for the simple cubic self-avoiding-walk connective constant

The certified lower endpoint is **4.6310999**. It improves the Hara–Slade–Sokal bound 4.572140 by 0.0589599. The proposal prescribes the trivial opposite endpoint 5 for a one-sided contribution. Independently, Proposition 5.1 of Qiu's November 2026 preprint gives an upper endpoint 4.73195; combining the results gives the narrower interval [4.6310999, 4.73195]. Our computation concerns the lower endpoint. [Hara, Slade and Sokal (1993)](https://arxiv.org/abs/hep-lat/9302003), [Qiu, Proposition 5.1 (preprint)](https://arxiv.org/html/2611.31872v1#S5.SS1)

We study nearest-neighbour walks on the simple cubic lattice, starting at the origin, with six distinguished directions. Write \(c_n\) for the number of length-\(n\) walks with no repeated vertex, and \(\mu=\lim c_n^{1/n}\). In the lattice model of a polymer, this is the exponential growth rate of the number of available conformations. The result concerns an enclosure; the exact value of \(\mu\) remains open.

## From chronological loop erasure to a moment bound

Use Hara, Slade and Sokal's decomposition of a nearest-neighbour nonbacktracking walk into a self-avoiding backbone and attached loops. Give each original step weight \(z=1/5\). For a finite forbidden set \(A\) and an allowed neighbour \(e\) of the origin, let \(w(A,e)\) be the mass of all rooted nonbacktracking loops avoiding \(A\) whose last edge does not come from \(e\). Include the empty loop. We retain the individual weights indexed by the recent backbone and the direction of its next step. [Hara, Slade and Sokal, §§2 and 3](https://arxiv.org/abs/hep-lat/9302003)

Here is the counting inequality with all endpoint factors. Starting at the first vertex of a finite walk, retain its last occurrence, take the following edge, and repeat, stopping at the final vertex. This records the successive vertices of its chronological loop erasure, the retained edges, and a rooted loop before each such edge and at the end. Each loop avoids all earlier retained vertices. Its last edge, when followed by a retained edge, cannot reverse that edge, because the original walk is nonbacktracking. Fix \(d\) and, at a backbone index \(j\ge d\), use just the last \(d\) earlier retained sites as the forbidden set, translated to the current vertex. Write \(w_j\ge w(A_j,e_j)\) for the corresponding rounded-up weight. Drop all other restrictions relating successive loops. The generating function of original walks is bounded above by the sum over all backbones of the products of these loop masses times \(z^n\). The terminal loop and the first at most \(d\) loops each have mass at most \(C=C_2(0,0;1/5)<\infty\), even with all their restrictions dropped. Finiteness follows from the free Green identity below. The number of nonbacktracking walks of length \(m\ge1\) is \(6\,5^{m-1}\), so their total weighted mass diverges. Consequently, for
\[
W_n=\sum_{\rho\,\mathrm{SAW},\,|\rho|=n}
             \prod_{j=d}^{n-1} w_j(\rho),
\qquad \limsup_{n\to\infty}W_n^{1/n}\ge 5 .
\]
The factor \(C^{d+1}\) is independent of the backbone length.

Choose an integer \(s>1\). Consider all walks that never repeat a vertex within the previous \(K\) steps, where \(K-1\ge d\). Define \(T_s\) on the states given by all length-\((K-1)\) self-avoiding direction words modulo signed permutations of the three coordinate axes. A legal direction \(e\) produces one transition with weight \(w(A,e)^s\), rounded upwards, where \(A\) is constructed from the last \(d\) steps. If different directions have the same destination, each contributes separately. Every true self-avoiding walk appears with its ordinary multiplicity. Its initial \(K-1\) steps contribute a bounded factor to any of the moments. A positive vector \(v\) with \(T_s v\le Rv\) therefore bounds the exponential growth of the full \(s\)-th moment by \(R\). For each length, Hölder's inequality applied on the genuine self-avoiding walks yields
\[
W_n \le c_n^{1-1/s}
       \left(\sum_{\rho\,\mathrm{SAW}}\prod_j w_j(\rho)^s\right)^{1/s}.
\]
Canonicalization scans a word from oldest to newest. Its first distinct axis becomes axis 0, the next new one axis 1, and so on. A direction on its first appearance is positive; its opposite takes the negative sign. Canonical words agree exactly for pairs related by a signed axis permutation. To lift a transition, keep the physical frame of the current word. Complete its unused axes by increasing physical index with positive sign. Interpret the chosen one of the six canonical directions in that frame, shift the word, and recanonicalize by the same rule. With a fixed physical initial word this recovers each physical walk uniquely. In particular, the four possible turns from a straight backbone each remain separate edges even when they reach the same state. The verifier generates all states recursively from the empty word, including classes potentially isolated from a straight initial word.

The product here starts at \(j=d\) as above. Combining the inequalities gives
\[
                 \boxed{\mu^{s-1}R\ge 5^s}.
\]
This is the step converting a *weighted upper* transfer bound into a *lower* bound on the ordinary connective constant. The finite-memory automaton alone gives an upper bound on the unweighted growth rate. Finite automata for that purpose were developed by Pönitz and Tittmann. [Pönitz and Tittmann (2000)](https://doi.org/10.37236/1499)

## Restricted loop masses from the cubic Green function

For the graph induced on \(S=\mathbb Z^3\setminus A\), denote its adjacency and degree operators by \(J,D\), and let \(C_z(x,y)\) be its nonbacktracking walk generating function including the empty walk. The nonbacktracking recurrence gives
\[
[I-zJ+z^2(D-I)]C_z=(1-z^2)I .
\]
Indeed the length-two count is \(J^2-D\). For longer walks, when a first edge immediately reverses, the number of choices for that edge is the degree of the starting vertex less the forbidden first edge of the remaining nonempty walk. This proves the coefficient identity also on the infinite graph. On the full lattice it gives \(C_{1/5}=(4/5)G\), where \(G=(I-J_{\mathbb Z^3}/6)^{-1}\) denotes the transient simple-walk Green kernel, in the sense of its convergent walk series. On a deleted graph the critical entries are dominated by those free entries. Equivalently, for \(z<1/5\) first take the free random-walk Green series at parameter \(6z/(1+5z^2)\), then use monotone convergence as \(z\uparrow1/5\). All kernel entries at the critical weight are finite.

Write \(d_A(b)\) for the number of neighbours of \(b\in S\) lying in \(A\), and \(B=\{b\in S:d_A(b)>0\}\). Extend \(h(x)=(5/4)C_{1/5}(x,0)\) by zero on \(A\). The recurrence gives on \(S\)
\[
 (I-J_{\mathbb Z^3}/6)h(x)=\mathbf{1}_{x=0}+d_A(x)h(x)/30 .
\]
At each deleted site write the value of the left side as \(-q_a\). Consequently
\[
 h(x)=G(x)-\sum_{a\in A} G(x-a)q_a
             +\sum_{b\in B}G(x-b)d_A(b)h(b)/30.
\]
The difference of the two sides is harmonic on the full lattice and vanishes at infinity, since \(0\le h(x)\le G(x)\), finite translates of \(G\) vanish at infinity, and \(A,B\) are finite. The maximum principle gives equality. The free Green kernel vanishes at infinity by Fourier inversion and the integrability of its symbol in three dimensions. Evaluating the formula on \(A\) and \(B\), with \(h|_A=0\), produces the one finite system solved by the verifier for each taboo geometry. Every pivot is interval-separated from zero.

The mass of nonempty loops at the origin with penultimate vertex \(e\) equals \(z\) times the mass of nonbacktracking paths from 0 to \(e\) whose last edge is not from 0. The complementary paths ending at \(e\) from 0 have mass \(z w(A,e)\). Reversal gives \(C_z(0,e)=C_z(e,0)\). Thus
\[
 (1-z^2)w(A,e)=C_z(0,0)-zC_z(0,e),\qquad
 w(A,e)=(5h(0)-h(e))/6
\]
at \(z=1/5\). This is the final-edge restriction of Hara, Slade and Sokal, equation (2.40). Only neighbours outside \(A\) are used. Notice that the unrestricted empty path at 0 is included throughout.

## Green data and arithmetic

For \(g(x)=G(x)/3\), Glasser and Boersma give
\(g(x)=r_1 g_0+r_2/(\pi^2g_0)+r_3\), with \(g_0=g(0)\). The verifier uses exact rational entries from their Table 1 when the two largest absolute coordinates differ by at most one. For each remaining displacement \((l,m,n)\) with \(l\ge m+2\), solve the discrete harmonic equation at \((l-1,m,n)\) for \(G(l,m,n)\). All five other neighbours have smaller largest coordinate, so the recursion terminates. Coefficient vectors are propagated in rational arithmetic. [Glasser and Boersma, equations (2), (14) and Table 1](https://doi.org/10.1088/0305-4470/33/28/306)

To enclose the Watson constant, let \(k=(2-\sqrt3)(\sqrt3-\sqrt2)\).
Equation (2) of the same paper yields
\[
g_0=(18+12\sqrt2-10\sqrt3-7\sqrt6)
 \left[\sum_{n\ge0}\binom{2n}{n}^2(k^2/16)^n\right]^2 .
\]
Take terms \(0\) through \(19\). Since \(\binom{2n}{n}^2/16^n\le1\), the omitted tail is bounded by \((k^2)^{20}/(1-k^2)\). Integer square roots enclose the three radicals. The verifier encloses \(\pi\) by Machin's formula and the alternating arctangent series. All interval operations use signed integer bounds rounded outwards on a \(10^{-31}\) grid. The only rational data taken from Glasser and Boersma are the kernel identities, with the tabulated affine expressions evaluated from scratch. The implementation also checks the corrected Hara–Slade–Sokal Green data at four sites, and all six of their two-site restoration weights. [Hara, Slade and Sokal, 1995 erratum](https://doi.org/10.1007/BF02183717)

## The finite certificate

Use eight taboo sites, an avoidance memory of ten steps and moment order sixteen. The verifier solves 8,453 distinct deleted-set systems. With each allowed outgoing edge it evaluates 39,640 symmetry classes of taboo-and-edge pairs. The nine-step direction histories giving the transfer states also have 39,640 symmetry classes. They give 188,332 directed transitions with multiplicity. Each exact restoration weight is rounded up on a grid of width \(10^{-9}\).

For every directed transition with upper weight \(w\), store the integer \(a=\lceil 10^{11}(w/1.09)^{16}\rceil\). The code builds a positive integer vector by 40 iterations of the integer matrix, scaling each new vector and replacing a zero by one. This iteration only supplies a candidate. In a separate final application it verifies every component of the inequality \(\sum_j a_{ij}v_j\le397588460957\,v_i\). Thus an upper bound on \(T_{16}\) is
\[
 R=(109/100)^{16}\,397588460957/10^{11}.
\]
The checker proves by integer cross-multiplication that \((46310999/10^7)^{15}R<5^{16}\). This makes the lower inequality strict. Finally, \(c_n\le6\,5^{n-1}\) gives the upper endpoint 5 requested by the proposal for a one-sided contribution.

From the submission directory run

```sh
python3 -I run.py
```

A CPython 3.12.14 replay on one Apple-silicon core took 139.30 seconds, with a maximum resident set of 43,352,064 bytes (41.35 MiB). A separate transfer implementation expanded the symmetry orbits to recover 1,853,886 nine-step walks and 8,809,878 ten-step walks, and reproduced the same integer bound. An independent diagnostic quadrature in Fourier coordinates agreed with each Green displacement of Manhattan norm at most ten within 7 × 10⁻¹⁵. The integer interval calculation supplies the proof.

The default entry point rebuilds every Green enclosure, linear system, state, direction multiplicity and positive-vector inequality from the source. It prints the integer transfer bound followed by the contracted interval. It uses the Python standard library and needs no input files or network connection. The analytical argument in this manuscript and the Glasser–Boersma Green identities are the mathematical inputs to the exact computation.
