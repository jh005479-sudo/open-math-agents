# Hashing antisymmetric states with local operations on many copies

Let $\alpha_d=(I-F)/[d(d-1)]$, where $F$ swaps the two $d$-level systems. An instrument acts on $n$ independent copies and reports classical flags. Conditional on a flag, many identical outputs can be hashed in a chosen direction, at the positive part of the coherent information $S(\text{receiver})-S(AB)$ in bits. We consider the average of this attainable rate, per original input pair. [Devetak and Winter](https://arxiv.org/abs/quant-ph/0306078)

* If the **sender's input effect is a product across the $n$ copies** on each refined branch, the maximum average directional hashing yield is exactly $1/(d-1)$. The receiver can perform an arbitrary joint quantum operation on all $n$ local inputs. Each branch may choose its own direction if the sender in that direction has a product input effect.
* If **both parties use adaptive diagonal filters** in a common product coordinate basis, with arbitrary joint diagonal weights across all local copies, the average hashing yield in whichever direction each flag prefers is at most $\log_2(d/(d-1))$. This gives $1/2\le r\le\log_2(3/2)\simeq0.584963$ per qutrit pair, uniformly over block length. For two qutrit copies and filters restricted to weighted coordinate projections, a separate exact certificate attains the sharper bound $1/2$.

The two families allow different local operations. Each restriction concerns the preprocessing; unrestricted collective processing on both sides followed by general distillation still has an unknown optimal rate. [Single-copy filtering inequality and two-copy coordinate certificate](https://github.com/jh005479-sudo/open-math-agents/tree/8a8a06766d2133cbc4c889f507eb5d8ccd58e8c3/research-previews/physics/two-qutrit-antisymmetric-distillable-entanglement/filtered-hashing)

## A joint receiver and a sender with product effects

Consider a refined product Kraus branch $A\otimes B$ with input effects $P=A^\dagger A=\bigotimes_i P_i$ and $Q=B^\dagger B$ arbitrary on the $n$ receivers. The sender may apply a collective output isometry; only the input effect enters. First suppose all $P_i$ are positive definite and the probability is positive. Diagonalize each $P_i$ using the simultaneous $U_i\otimes U_i$ invariance of its pair. Let $D_i=(\mathrm{Tr}P_i)I-P_i$ and $D=\bigotimes_iD_i$, and let $t=\mathrm{Tr}(DQ)=[d(d-1)]^n q$, where $q$ is the branch probability. Set
$$R=D^{1/2}Q^{\mathsf T}D^{1/2}/t.$$
The spectrum of $R$ is the receiver's normalized output spectrum up to zeros. In the product of the unordered-pair purifications from the single-copy result, Eve's normalized marginal is $(\bigotimes_i\mathcal L_i)(R)$ with $\mathcal L_i$ the completely positive trace-preserving map associated with $P_i$. Indeed tracing Alice inserts $P=\bigotimes_i P_i$ into the purification; the sum over Alice's index factors into the tensor products of the single-site Kraus operators. Bob's trace inserts arbitrary $Q^{\mathsf T}$, and each normalizing $D_i^{-1/2}$ in the channel cancels that site's two square roots in $R$.

Write $R_i$ for its local marginals and $E=(\bigotimes_i\mathcal L_i)R$. Data processing of $D(R\Vert\bigotimes_i R_i)$ gives
$$\sum_i S(R_i)-S(R)\ge\sum_iS(\mathcal L_iR_i)-S(E),\qquad S(R)-S(E)\le\sum_i[S(R_i)-S(\mathcal L_iR_i)].$$
This is the usual superadditivity of entropy gain for product channels, and needs no independence of the filtered output. [Lindblad](https://doi.org/10.1007/BF01609396)

For site $i$ define $Q_i=\mathrm{Tr}_{\widehat i}[(I_i\otimes D_{\widehat i}^{1/2})Q(I_i\otimes D_{\widehat i}^{1/2})]$, where $D_{\widehat i}=\bigotimes_{j\ne i}D_j$ and the tensor factors are put in their original order. The matrices $D_j$ are real diagonal in the chosen basis. Then $R_i=D_i^{1/2}Q_i^{\mathsf T}D_i^{1/2}/t$ and $\mathrm{Tr}(D_iQ_i)=t$. The single-copy branch inequality is homogeneous in the effects, so
$$t[S(R_i)-S(\mathcal L_iR_i)]\le\mathrm{Tr}(P_i Q_i)=\mathrm{Tr}[(P_i\otimes D_{\widehat i})Q].$$
The right side is nonnegative, so the resulting sum also bounds $t\max(0,S(R)-S(E))$. Finite-dimensional continuity extends it to singular effects.

To sum over branches even when their directions differ, let $F_j$ swap the two input registers of pair $j$, and let
$$W_n=\sum_{i=1}^n F_i\prod_{j\ne i}(I-F_j).$$
With registers ordered by pairs, direct partial tracing gives
$$\mathrm{Tr}[(P\otimes Q)W_n]=\sum_i\mathrm{Tr}[(P_i\otimes D_{\widehat i})Q].$$
Each factor follows from $\mathrm{Tr}_A[(C\otimes I)F]=C$ and its counterpart for $I-F$. Although $W_n$ need not be positive semidefinite, the displayed expression is nonnegative for these eligible branch effects. $W_n$ is invariant under exchanging the two parties, so the same operator bounds the reverse rate whenever Bob's effect factors instead. For any complete separable instrument $\sum_k P^{(k)}\otimes Q^{(k)}=I$. Its total bound is therefore
$$\frac{\mathrm{Tr}\,W_n}{[d(d-1)]^n}=\frac{n\,d[d(d-1)]^{n-1}}{[d(d-1)]^n}=\frac{n}{d-1}.$$
Here all terminal branches must meet the product-effect requirement, including discarded branches, or at least have nonnegative witness expectation when assigned zero yield. For example, at $n=2$ let both input effects be the same maximally entangled rank-one projector on the party's two local copies. Its expectation against $W_2=F_1+F_2-2F_1F_2$ is $2/d-2<0$. This shows where the branch restriction enters. A coarse-grained output with a fixed direction satisfies the same bound when the instrument has an eligible refinement for that direction, by convexity of negative conditional entropy. Independent overlapping coordinate-pair extraction realizes the bound with both sides' effects factored. Measuring failed pairs in the coordinate basis leaves known product states on those sites, with every successful singlet contributing one bit to the terminal hashing yield.

## Arbitrary diagonal filters on the block

Choose the same orthonormal basis on both sides of each pair. At every step, a party may use arbitrary diagonal Kraus operators on its local block with squared moduli summing to one at each word. Future steps may depend on the public transcript. Each refined branch multiplies the joint purification amplitudes by separate functions of Alice's and Bob's words $X,Y$, respectively. Phases do not affect single-register spectra: the purifying basis label is the word $E=(\{X_i,Y_i\})_i$ of unordered pairs, and any two of $X,Y,E$ specify the third. Thus all three terminal marginals are diagonal, and their von Neumann entropies equal the classical entropies of the word-label distribution conditional on the public transcript $T$. This relation for unambiguous distributions and coherent embeddings also holds with the antisymmetric signs appearing here. [Ozols, Smith and Smolin](https://arxiv.org/abs/1305.0848)

At a terminal branch, $H(E\mid X,T=t)=H(Y\mid X,T=t)$ by the conditional bijection. Consequently $H(Y\mid T=t)-H(E\mid T=t)\le I(X;Y\mid T=t)$, and exchanging the parties gives the reverse-direction bound. Mutual information is nonnegative. During the protocol each new message $M$ from Alice depends only on $X$ and the previous transcript, so
$$I(X;Y\mid T,M)=I(X;Y\mid T)-I(M;Y\mid T)\le I(X;Y\mid T),$$
and Bob's messages obey the same inequality. This is the familiar public-discussion mutual-information bound; the application here bounds the quantum hashing yield of the entire class of block filters. [Maurer](https://crypto.ethz.ch/publications/files/Maurer93a.pdf)

Initially each $X_i$ is uniform on $d$ symbols, and conditional on $X_i$ the $Y_i$ are uniformly distributed on the other $d-1$ choices. Independence gives $I(X;Y)=n\log_2[d/(d-1)]$. This proves the bound regardless of the number of masks or the number of outcomes. At $d=3$, the associated classical observation is a random deal of three different cards. The rule of publicly proposing an unordered pair and asking whether Bob holds its other member also occurs in the classical card literature. [Fischer, Paterson and Rackoff, Section 3](https://engineering.yale.edu/download_file/view/fc63f6ff-dfff-41cc-9157-5e6b1f6828ac/431)

## Replay

Run `python3 verify.py` with the Python standard library. It checks the direct swap expansion against the partial-trace formula on two and three copies with nondiagonal sender factors and a joint receiver effect. It independently contracts all 729 Gaussian-integer entries of a three-qutrit-copy environment marginal, including nonreal entries, and obtains the same trace 122828 from the receiver formula. These finite examples test signs, transposes and normalization.

`BlockBounds.lean` checks entropy-drop tensorization from the stated data-processing and local inequalities and the exact block witness normalization. The channel construction, full analytic protocol converses and information-theory inputs are in the manuscript. Replay with `lake env lean BlockBounds.lean` using Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.
