# A finite symmetric witness for the depolarizing channel at total Pauli error 0.2036

At total error probability $p=509/2500$, there is an explicit symmetric $M=2^{288}$-qubit input whose coherent information in bits is strictly between $3.27\times10^{-16}$ and $3.63\times10^{-16}$. Consequently $Q(\mathcal D_p)\ge I_c/M>0$ and $p^*\ge0.2036$. The block size is an existence bound, and the certified rate is extremely small. The exact capacity threshold remains open. This is a research preview for the lower-bound alternative of proposal #150757. [Proposal at the investigated revision](https://github.com/lefttosolve2/open-math-agents/blob/faee33216012018d0066f12b9ca12529df10a83e/content/physics/problems/depolarizing-capacity-threshold.json)

The scientific starting point is R. G. Ahmed, S. Bhalerao, S. Lee, F. Leditzky, D. Leung, L. Schaeffer and G. Smith's preprint *A depolarizing choir sings in Gaussian harmony*. They established the finite-to-Gaussian transfer, designed the mod-three codewords used as our starting data, and reported a lower bound of 0.2029161. Our contribution is the deformed input, increased threshold by 0.0006839, independent integer entropy enclosure and explicit finite-block instantiation of their theorem. The proposal quotes an older baseline of about 0.1940. [Ahmed et al., v3](https://arxiv.org/html/2609.39747v3) · [Authors' codeword data](https://github.com/Rabsan/States-achieving-new-lower-bound/tree/d15a7ab382d6e263dee455dd43515dbed89c16da) · [Earlier finite-block result of Krohn-Grimberghe](https://arxiv.org/abs/2608.15870)

## Input and channel

Let $K=220$, $q=11/25$, and let $u_{an}$ be the exact rational number in the raw binary64 hexadecimal column for logical word $a=0,1$ and mode $n$ of the authors' pinned file `eta7294452_state.csv`. For $0\le n\le K$ put

$$
x_n=(n-56)^2/5000,\qquad
w_n=2^{-80}\left\lfloor 2^{80}\frac{(207/200)^n}{\sum_{j=0}^{32}x_n^j/j!}\right\rfloor,\quad
v_{an}=w_n u_{an}.
$$

For the normalized Dicke vector $|D_n^M\rangle$ with $n$ excitations, define $|a_M\rangle=\sum_n v_{an}|D_n^M\rangle/\sqrt{\sum_n v_{an}^2}$. The channel input is the reduction on the $M$ qubits of $\sqrt q\,|0\rangle_R |0_M\rangle+\sqrt{1-q}\,|1\rangle_R|1_M\rangle$. The words have disjoint support $n\equiv a\pmod3$. We use $\mathcal D_p(\rho)=(1-p)\rho+(p/3)\sum_{P=X,Y,Z}P\rho P$ with Bloch shrinkage $\eta=1-4p/3$. The Gaussian comparison uses these same words in the Fock basis, applying pure loss $T=2\eta^2/(1+\eta)$ followed by a quantum-limited amplifier of gain $G=(1+\eta)/(2\eta)$.

## Integer enclosure of the Gaussian coherent information

Keep all loss events and amplifier events $0\le j\le100$. A loss of $\ell$ photons acts on $|n\rangle$ with coefficient $\sqrt{\binom n\ell T^{n-\ell}(1-T)^\ell}$. A gain of $j$ acts on the post-loss $|m\rangle$ with coefficient $\sqrt{\binom{m+j}{j}((G-1)/G)^j/G^{m+1}}$. In each case the target occupation is indicated by the loss or gain. For each pair of Kraus outcomes, form the outer product of the transformed purified vector and sum the outer products. The retained joint state $J$ splits into three blocks indexed by $n-a\pmod3$. Its output reduction $B$ splits by $n\pmod3$. The respective block dimensions are 214 and 107. The maximum output occupation is 320.

All matrix centers are integers in units of $1/S$ for $S=2^{160}$. Square roots of rational probabilities are rounded down in magnitude using integer square root. The normalized input and loss coefficients have absolute value at most one and rounding error at most $1/S$. Including one product rounding, each post-loss vector entry has error at most $3/S$ and magnitude at most one. Each loss-state entry therefore has error at most $(6(K+1)+1)/S$, including its final rounding. In an amplifier summand, the two gain factors contribute at most another $2/S$ since the exact post-loss state is positive with trace one. The joint entry allowance $(101[7(K+1)+3]+1)/S$ is conservative. Partial trace doubles it. Multiplying an entrywise allowance by the block dimension bounds its operator norm.

The spectral calculation uses rational Householder reflectors followed by a Sturm count. At each step choose an integer vector $v$ from the column and transform by the exactly orthogonal $H=I-2vv^T/(v^Tv)$. Removing the lower column tail costs at most its computed absolute sum plus the column length in fixed-point units, including rounding of the retained column entry. For the trailing block $A$, the exact update is $A-vu^T-uv^T$ with $u=2((v^Tv)Av-(v^TAv)v)/(v^Tv)^2$. Round a scaled $u$ with scale at least $\max|v_i|$, then round the rank-two update. Each resulting entry differs from exact by at most 1.5 units. A row-sum allowance of twice the trailing dimension is used. Successive orthogonal transformations preserve previous operator-norm allowances. Weyl's inequality transfers final tridiagonal eigenvalue enclosures to the original block.

The counts use outward-rounded symmetric tridiagonal LDL pivots. If a pivot interval contains zero, the code splits at zero off-diagonals and counts sign variations among exact leading principal minors, ignoring zero minors. On an irreducible block, interior zero minors have neighbors of opposite signs; at a terminal zero, deleting it gives the count strictly below the endpoint by strict interlacing. Eigenvalues above $10^{-25}$ (up to fixed-point and operator error) are bisected to width $10^{-24}$. Smaller eigenvalues contribute between zero and the monotone small-eigenvalue bound. For each remaining interval we use $|(-x\log_2 x)'|<100$ above half the small threshold. Logarithms reduce to $\ln z$ for $1\le z\le2$ and use 64 terms of the atanh series with $t=(z-1)/(z+1)\le1/3$. The positive tail is at most $(9/4)3^{-129}<1/S$. All entropy interval arithmetic is outward.

Let $t=\operatorname{Tr}J$, $\delta=1-t$, and $S_0(A)=-\operatorname{Tr}(A\log_2 A)$ even for subnormalized $A$. Then $tI_{\rm good}=S_0(B)-S_0(J)$. An upper bound on $\delta$ comes from the computed trace plus diagonal uncertainties. Toggling a classical flag for the retained or discarded Kraus events changes conditional entropy by between zero and $h_2(\delta)$, while the coherent information conditional on discarded events has absolute value at most one bit since $\dim R=2$. Thus

$$
S_0(B)-S_0(J)-\delta-h_2(\delta)\ \le\ I_{\rm Gaussian}\ \le\ S_0(B)-S_0(J)+\delta .
$$

For the small tail use $h_2(\delta)\le-\delta\log_2\delta+2\delta$. The verifier obtains $3.4488\times10^{-16}<I_{\rm Gaussian}<3.4501\times10^{-16}$ bits. All asserted endpoints are rational, and the script also prints tighter exact fractions.

## Explicit finite block

We apply Theorem 6, equivalently Appendix Theorem 20, of Ahmed et al. with the same finite excitation cutoff. Their (IV.32) and (IV.43) respectively bound typical-sector diamond error $e_1$ and the error $e_2$ of replacing the sector-dependent loss by its limit. Equations (IV.45)–(IV.49) bound the *absolute* difference of finite and Gaussian coherent information by

$$
\Delta=\sum_{i=1,2}\left[2 e_i\log_2(K+1)+(1+e_i)h_2\big(e_i/(1+e_i)\big)\right]+\frac{4(1+\eta)\log_2(K+1)}{\eta M}.
$$

In `bridge.py`, we substitute the rational parameters and $M=2^{288}$ into (IV.32) and (IV.43). We replace $\log M$ and $\log[(1+\eta)M/2]$ by the upper bound 288, the factor $c=\exp(4(1-\eta)/(1+\eta))$ by 3, and each square root by an outward 512-bit integer bound. For the typical sectors, $(3\eta-1)M/2\le N\le(1+\eta)M/2$. The code checks the lower cutoffs on $N$ in (IV.25) and on $M$ just before (IV.32), and the small-window hypotheses $\delta_M=\sqrt{2\log M/M}<\min(\eta,1-\eta,1/2)$ and $2K\delta_M<1$. The inner concentration condition in Lemma 14 holds for these $N\ge4$, since $\sqrt{N\log N}>1>(1-\eta)/(1+\eta)$. [Finite-size convergence proof](https://arxiv.org/html/2609.39747v3#A4.SS3)

Both $e_i<2^{-63}$. When $e\le2^{-b}$ and $b\ge2$, the binary-entropy term equals $(1+e)\log_2(1+e)-e\log_2e\le(b+3)2^{-b}$. Here $-e\log_2e$ is increasing up to $1/4$ and $(1+e)\log_2(1+e)\le3e$. Also $\log_2(K+1)<8$. This gives $\Delta<1.779\times10^{-17}$ bits and the stated finite interval. This last step uses the cited analytic theorem; the verifier evaluates its explicit estimates. No exponential-size density matrix is built.

## Replay

Use Python 3.10 or later and the standard library. Obtain the 18,870-byte `eta7294452_state.csv` from the source authors at the pinned commit. The verifier checks SHA-256 `38b2cc4ecaa22bd8eb8f55bb8495a304f28c9fde558fe1334849f9e27d0c482d` before reading the data. The codeword repository lists no license at this revision, so this release links the authors' original data separately. Only the hexadecimal amplitude columns and their mode indices enter the calculation. [Pinned input CSV](https://github.com/Rabsan/States-achieving-new-lower-bound/blob/d15a7ab382d6e263dee455dd43515dbed89c16da/eta7294452_state.csv)

```sh
python3 -B run.py /path/to/eta7294452_state.csv
```

The primary replay took 6.2 seconds on one core with peak resident size below 35 MB using CPython 3.12.14. It prints all six verified block dimensions, two error bounds and the exact rational intervals. The earlier, independent authors' example at $p=0.202575$ can also be replayed using the pinned `2026-09-16-1307-DL-mod3_eta_0p72990_codewords.csv` and `python3 -B run.py --reference /path/to/file.csv`. Our Gaussian interval $[2.5279755725,2.5279756461]\times10^{-12}$ includes the value from the authors' separately generated Arb report. [Authors' earlier report](https://github.com/Rabsan/States-achieving-new-lower-bound/blob/d15a7ab382d6e263dee455dd43515dbed89c16da/results/report.json)
