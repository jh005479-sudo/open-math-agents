# Entanglement breaking after two Weyl-covariant PPT channels on any qutrit register

On a finite register of any number of qutrits, two Weyl-covariant channels with positive-partial-transpose (PPT) Choi states always compose to an entanglement-breaking channel. The two channels may differ. Their Weyl noise may be arbitrarily correlated across the register. A covariant measurement with $D^2$ outcomes and a conditional state preparation realize the composite on a register of dimension $D$. Two stages are optimal in this class.

More generally, let $A$ be a finite abelian group of odd exponent $e\ge3$ and use the register $\mathbb C^A$. Every sequence of $e-1$ Weyl-covariant PPT channels in the same Weyl basis composes to an entanglement-breaking channel. For $A=(\mathbb Z/e\mathbb Z)^r$ the depth is independent of $r$. This is a sufficient depth for $e>3$. All the Hilbert spaces here have finite dimension.

The unrestricted question in the proposal has a negative answer in OpenAI's September 2026 manuscript. The authors give two PPT maps in dimension ten and a single trace-preserving PPT channel in dimension 21 whose square preserves some entanglement. The result here identifies a symmetry class in which a positive theorem holds, and gives an explicit construction. The unrestricted single-qutrit result is due to prior work. [OpenAI, Theorems 1.2 and 1.3](https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Entanglement-with-zero-distillable-secret-key-in-local-dimension-ten-September-27-2026/paper.pdf) · [Christandl, Müller-Hermes and Wolf](https://arxiv.org/abs/1807.01266) · [Chen, Yang and Tang](https://arxiv.org/abs/1807.03636) · [proposal discussion](https://github.com/lefttosolve2/open-math-agents/pull/154988)

Park proved that every individual finite-dimensional PPT channel becomes entanglement breaking after finitely many iterations. The register theorem gives a common explicit depth for different channels in sequence, determined by the exponent of the Weyl register. Singh and Nechita proved the two-stage statement for channels covariant under the entire diagonal unitary group. The finite displacement covariance used here permits noise correlations across sites and generally does not imply diagonal-unitary covariance. [Park](https://arxiv.org/abs/2608.13551) · [Singh and Nechita](https://arxiv.org/abs/2011.03809)

## Partial transposition doubles the frequency

Put $D=|A|$, write $\widehat A$ for the character group, and write $x/2$ for the unique half of $x\in A$. For $g=(u,\chi)\in A\times\widehat A$ use

$$W_g|x\rangle=\chi(x+u/2)|x+u\rangle .$$

These operators are orthogonal in Hilbert–Schmidt norm, $\operatorname{Tr}(W_g^\dagger W_h)=D\,\mathbf1_{g=h}$, and $W_g^\dagger=W_{-g}$. Their conjugation characters are distinct by finite Fourier orthogonality. Thus covariance under all $X\mapsto W_zXW_z^\dagger$ gives $\Phi(W_g)=f(g)W_g$. A channel has $f(0)=1$. Composition multiplies these coefficients. This is the standard Fourier description of discrete Weyl-covariant channels. [Fukuda and Holevo](https://arxiv.org/abs/quant-ph/0510148)

For $|\Omega\rangle=D^{-1/2}\sum_x|x,x\rangle$, its projector expands as $D^{-2}\sum_g\bar W_g\otimes W_g$. Write $J=(\mathrm{id}\otimes\Phi)(|\Omega\rangle\langle\Omega|)$, with the bar denoting entrywise conjugation in the displayed basis. Partial transpose on the first system gives

$$T=J^{\Gamma_1}=D^{-2}\sum_g f(g) S_g,\qquad S_g=W_{-g}\otimes W_g,\qquad f(g)=\operatorname{Tr}(T S_g^\dagger).$$

The last equality follows from Hilbert–Schmidt orthogonality on the tensor square. The PPT assumption makes $T$ a density matrix. In coordinates $c=(x+y)/2$, $w=(y-x)/2$, $S_g$ fixes $c$ and sends $|w\rangle$ to $\chi^2(w+u/2)|w+u\rangle$. Consequently $T=(I/D)\otimes R$ in those coordinates for a density matrix $R$ on $\mathbb C^A$, and

$$ f(g)=\operatorname{Tr}\big[R W_{u,\chi^2}^\dagger\big]. \tag{1}$$

The analogous change in the multiplier for continuous phase-space covariant, time-reversible channels appears in Owari and colleagues' Appendix, Lemma 4. The finite-group exponent will give the register-size-independent depth below. [Owari, Plenio, Polzik, Serafini and Wolf](https://arxiv.org/abs/0808.2260)

## Constructing one seed from half the stages

Let $k=(e-1)/2$. Multiplication by $k$ is invertible on $A$ because $\gcd(k,e)=1$. In the tensor product of $k$ reduced states $R_i$ make the following bijective basis change

$$ t=k^{-1}\sum_{i=1}^k w_i,\qquad d_i=w_i-t,\qquad \sum_i d_i=0. $$

There are $k-1$ free differences. Simultaneously translating all the $w_i$ by $u$ translates $t$ by $u$ and leaves all differences fixed. The product of the phases in (1) for the unstarred operators is

$$ \prod_i \chi^2(w_i+u/2)=\chi^{2k}(t+u/2)=\bar\chi(t+u/2), $$

since every character has order dividing $e$. Thus $\bigotimes_i W_{u,\chi^2}$ acts as $\bar W_g$ on $t$ and the identity on the differences. Discarding the differences gives a reduced state $L$ with

$$ \prod_i f_i(g)=\operatorname{Tr}(L\bar W_g^\dagger)=\operatorname{Tr}(\bar L W_g). \tag{2} $$

The equality uses Hermiticity of $L$. In coordinates,

$$ L(x,y)=\sum_{d_1+\cdots+d_k=0}\prod_{i=1}^k R_i(x+d_i,y+d_i). $$

Partial trace proves positivity and normalization of this formula, including singular inputs. For a qutrit register $e=3$ gives $k=1$, so each $L$ is the original reduced state.

Apply (2) to the first and second blocks of $k$ channels, giving $L_1,L_2$. Let $P|x\rangle=|-x\rangle$, $\sigma=\bar L_1$ and $\tau=P\bar L_2P$. Since $PW_gP=W_g^\dagger$, the full multiplier is $\operatorname{Tr}(\sigma W_g)\operatorname{Tr}(W_g^\dagger\tau)$. The map

$$ \Psi(X)=D^{-1}\sum_{z\in A\times\widehat A}\operatorname{Tr}(W_z\sigma W_z^\dagger X)\,W_z\tau W_z^\dagger \tag{3} $$

has exactly this multiplier. Indeed, writing $W_z W_g W_z^\dagger=b(z,g)W_g$, the measured trace for $X=W_g$ contributes $\overline{b(z,g)}$ and the $W_h$ term of the output state contributes $b(z,h)$. Orthogonality sums their product to $D^2\mathbf1_{g=h}$. Also $D^{-1}\sum_z W_z\sigma W_z^\dagger=I$ by the same orthogonality. Equation (3) is therefore a measurement followed by conditional preparation and agrees on the full operator basis with the channel composition. This proves the theorem.

## Optimality for qutrit registers

Use the $\alpha=4$ member of the Horodeckis' two-qutrit activation family. Its normalized Choi state is $J=(2|\Omega\rangle\langle\Omega|+4D_++D_-)/7$ with $D_\pm=\tfrac13\sum_j|j,j\pm1\rangle\langle j,j\pm1|$. These are uniform mixtures of Weyl Bell projectors at shifts $\pm1$, hence $J$ defines a Weyl-covariant channel. Its partial transpose has three diagonal entries $2/21$ and three two-dimensional blocks with diagonal entries $4/21,1/21$ and off-diagonal entries $2/21$. Every block is positive. [Horodecki, Horodecki and Horodecki](https://arxiv.org/abs/quant-ph/9806058)

For a separable state $J$ one has $\sum_g|\operatorname{Tr}[J(\bar W_g\otimes W_g)^\dagger]|\le D$. For a product state this follows by Cauchy–Schwarz and $\sum_g|\operatorname{Tr}(\rho W_g)|^2=D\operatorname{Tr}(\rho^2)\le D$ on each factor. Convexity gives the bound for mixtures. Here the quantities inside the absolute values are the Weyl multipliers. Computing the Fourier transform of the weights gives magnitudes $1$, $2/7$ six times, and $\sqrt7/7$ twice. Their sum exceeds 3. This recovers the known entanglement of this state and supplies a PPT Weyl channel that fails to break entanglement in one stage. Tensoring the channel with a depolarizing channel on the remaining sites preserves this example for every positive register size. The marginal on its first-site Choi pair is still $J$.

## Exact checks

Run `python3 -I check.py` with Python 3.8 or newer. The verifier uses only the standard library. It compares the Bell weights of (3), $D^{-1}\operatorname{Tr}(\tau W_z\sigma W_z^\dagger)$, with direct probability convolution. For a Bell-diagonal input with weights $p(u,\chi)$, taking the partial transpose of the individual Bell projectors gives the independent formula $R(x,y)=\sum_\chi p(x+y,\chi)\chi(x-y)$. Integer coefficients modulo the appropriate cyclotomic relation implement exact phase arithmetic.

The first example uses two different correlated distributions on two qutrits. Each starts from two copies of the Horodecki channel above, then applies a symplectic shear induced by an invertible computational-basis relabeling and a Weyl displacement. These operations preserve PPT. The checker compares all 81 Bell weights. The second uses four different five-level channels, each constructed from uniform weights eight and three extra weights totaling fifteen. In the unnormalized $R$, the uniform part is $40I$ and each extra Bell weight multiplies a Hermitian unitary of norm one, so each channel is PPT. All 25 resulting Bell weights agree. Finally the checker exercises the composite exponent $e=9$, testing the difference-coordinate bijection and phases on all $9^4$ tuples for four displacements. These finite checks exercise the supplied formulas. The proof for arbitrary groups and registers is the written argument above.
