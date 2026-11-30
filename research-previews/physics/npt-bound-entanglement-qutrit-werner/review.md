# How many copies can fail to distill a weakly NPT qutrit Werner state?

This is a finite-copy result for proposal [#154868](https://github.com/lefttosolve2/open-math-agents/pull/154868). In the proposal's convention, the Werner state on two qutrits is `ρ = (I−αF)/(9−3α)`, with swap operator `F`. Its partial transpose has a negative eigenvalue precisely when α > 1/3. The question asks whether many copies of such a state can yield a nearly perfect entangled qubit pair by local operations and classical communication.

For every integer n ≥ 1, the state is **n-copy undistillable** throughout

```text
1/3 < α ≤ min(1/2, 1/3 + 191/(300n)).
```

The strengthened upper endpoints for six through ten copies are below. These are sufficient bounds. The proof uses earlier two- through five-copy theorems. Section 2 also gives a separate elementary result, with endpoint `1/3 + log((1+√5)/2)/(3n)`, that requires none of those theorems. Both windows shrink to the PPT boundary. Whether any *fixed* NPT two-qutrit Werner state remains undistillable for every number of copies stays open.

| Copies | Certified upper endpoint α |
|---:|---:|
| 6 | 0.4458 |
| 7 | 0.4289 |
| 8 | 0.4165 |
| 9 | 0.4069 |
| 10 | 0.3993 |

## 1. Schmidt rank and separable conditioning

Write `P_d = |Φ_d⟩⟨Φ_d|`, where `|Φ_d⟩ = Σ_i |i,i⟩/√d`, and `Q_d = I−P_d`. Ignoring the positive normalizing factor, the one-copy partial transpose is `I−dαP_d = Q_d−βP_d`, where `β=dα−1`. The criterion in the proposal is nonnegative expectation of its n-fold tensor product on every vector of Schmidt rank at most two across all of Alice's systems versus all of Bob's.

Two facts control the conditioning. First, if a test operator on some pairs is nonnegative on Schmidt-rank-at-most-r vectors, tensoring it with separable positive operators on the other pairs preserves that property. Decompose each separable operator into positive sums of rank-one product effects. Contracting a vector written as at most r simple tensors with a product bra leaves a sum of at most r simple tensors on the tested pairs. Sum the resulting nonnegative inequalities.

Second, both `Q_d` and `Q_d+(d+1)P_d = I+dP_d` are separable. If x is Haar-uniform on the complex unit sphere and `X=|x⟩⟨x|`, then `E X=I/d` and `E(X⊗X)=(I+F)/(d(d+1))`. The latter follows by unitary invariance on the symmetric square and its dimension d(d+1)/2. Transpose the second factor to get `E(X⊗Xᵀ)=(I+dP_d)/(d(d+1))`. Subtract this from `E(X⊗I)` to obtain `E(X⊗(I−Xᵀ))=Q_d/(d+1)`. These averages of product positive operators are separable by finite-dimensional closedness.

On a pair of local dimension D, a unit vector of Schmidt rank at most r has Bell overlap at most r/D. Indeed its coefficient matrix C has Frobenius norm one, and `|tr C|≤Σ_i σ_i(C)≤√r`. Its squared overlap with the Bell vector is `|tr C|²/D`. The same inequality holds without normalization when the right hand side is multiplied by the vector's squared norm.

## 2. A relative sector bound and a heterogeneous theorem

Take possibly different local dimensions dᵢ > r. For a unit vector ψ of global Schmidt rank at most r, let p_S denote the expectation of P at the positions in S and Q everywhere else. The p_S are nonnegative and sum to one. Define `a_S=⟨I_S Q_complement(S)⟩`, with products over disjoint positions understood. Group the sites of S as one local space. Its Bell projector is the tensor product of their Bell projectors, so contracting the separable Q operators outside S gives

```text
p_S ≤ r a_S / ∏_{i∈S} dᵢ                         (S nonempty).
```

Alternatively, insert each Q inside S successively. At each insertion all other operators are either I or Q, hence separable. The one-site Bell bound gives a retained fraction at least 1−r/dᵢ. Thus

```text
p_∅ ≥ a_S ∏_{i∈S}(1−r/dᵢ),     p_∅ ≥ ∏_i(1−r/dᵢ) > 0,
p_S / p_∅ ≤ r / ∏_{i∈S}(dᵢ−r).
```

Expand the expectation of `⊗ᵢ(Qᵢ−βᵢPᵢ)`, with βᵢ ≥ 0, in these sectors. Keep the constant term and discard the other nonnegative even terms. With `xᵢ=βᵢ/(dᵢ−r)`, a sufficient condition for nonnegativity is `r Σ_{|S| odd} ∏_{i∈S} xᵢ ≤ 1`. For k-element sets this sum without the factor r is at most `(Σ xᵢ)^k/k!`, by the multinomial expansion. In particular,

```text
r sinh(Σᵢ βᵢ/(dᵢ−r)) ≤ 1
```

suffices. At dᵢ=3, r=2 and βᵢ=3α−1 this gives the elementary result in the introduction. The ratio compares each alternating term with the all-Q term of the *same witness*. Dür, Cirac, Lewenstein and Bruß used separable Q conditioning and absolute bounds on the two kinds of terms. Their Section III.C and Appendix C, equations (46)–(47), give an exponentially shrinking sufficient interval in the same β. [Original paper](https://arxiv.org/abs/quant-ph/9910022)

## 3. Inequalities from groups of copies

Return to qutrits and r=2. Define `b_s=Σ_{|S|=s}p_S/(binom(n,s)p_∅)`. Then `b₀=1` and `0≤b_s≤2` for s≥1 by Section 2. For any tensor-product expression diagonal in the P,Q sectors, record its eigenvalue for each exact subset S and sum those eigenvalues by its cardinality. This gives a polynomial g(z). After uniformly permuting all sites, its expectation divided by p_∅ equals `Σ_s g_s b_s`, where `g_s=[z^s]g(z)`. More explicitly, each weighted subset of size s lands uniformly on all `binom(n,s)` subsets. Tensoring expressions on disjoint site sets multiplies their polynomials.

A group of h sites has local dimension D=3ʰ. The operator `I−a D P_D` has polynomial `(1+z)^h−a 3^h z^h`, since the identity has eigenvalue one in every exact sector and `P_D` selects all P's. For groups of sizes `h₁,…,h_k`, take the product of these k polynomials. We use the following positive parameters, in the sign convention of this note.

| Groups | Parameter a | Source of Schmidt-rank-two nonnegativity |
|---|---:|---|
| One group | 1/2 | Bell-overlap calculation in Section 1 |
| Two groups | 1/2 | Two-copy Werner theorem |
| Three groups | 1/2 | Tomar, Theorems 1.1–1.2 |
| Four groups | 79/160 | Tomar, Theorem 1.3 |
| Five groups, all single qutrits | 47/100 | Tomar, Theorem 1.4 |

Unequal group dimensions cause no difficulty. Work first at the largest group dimension D and restrict Alice and Bob on each factor to its first Dᵢ coordinate vectors. This compression sends `D P_D` to `Dᵢ P_{Dᵢ}` and preserves the Schmidt-rank condition by local embedding. All unused sites carry Q. One seven-copy row also uses one spectator with Q+4P, which multiplies its polynomial by 1+4z. These effects are separable by Section 1. Consequently each row polynomial gives `Σ_s g_s b_s ≥ 0`.

The inputs are prior results. Tomar already grouped copies for linear inequalities on averaged partial traces. His Section 9 gives 0.368683 for six copies in every dimension. For seven and above the dimension-independent bounds in his Table 1 fall within the qutrit PPT region. Here we group **within sectors conditioned on Q**, use a qutrit-specific five-copy input, and bound the remaining odd tail by its ratio to p_∅. We compare only the stated bounds. [Tomar, Theorems 1.1–1.5 and Section 9](https://hexagonmath.org/pdf/2611.00464v1) · [Tomar's certificates and scope](https://www.mefyi.com/papers/werner-states-copies/) · [Bharti, Gajjala and Haug on two copies](https://arxiv.org/abs/2607.24479) · [Independent work on the sharp three-copy qutrit curve by MacCormack and Bao](https://github.com/physical-superintelligence/oqp-batch-2026/blob/7049357c42a8fe85262da08fdc10d57b4d9e67a0/oqp02-three-copy-werner/paper/oqp02-three-copy-werner.pdf)

## 4. The finite certificates and the infinite range of n

Our normalized objective is `Σ_{s=0}^n binom(n,s)(−β)^s b_s`. For n=6,7,8,9 use its full coefficient vector. For n=10 drop its nonnegative final degree-ten term. The checker constructs the row polynomials from Section 3 and computes rational multipliers for them. For each objective it verifies every multiplier is nonnegative and the objective minus this combination is coefficientwise nonnegative, with a strictly positive constant. Since every b_s≥0 and b₀=1, this proves the five fixed-copy claims.

For all n≥9 set `x=191/100`, `β=x/n` and `t=9/n∈[0,1]`. Through s=9 the coefficient of b_s is the polynomial

```text
c_s(t) = (−x)^s/s! · ∏_{j=0}^{s−1}(1−jt/9).
```

The coefficient for s=0 is one. The largest degree in t is eight. The absolute total of the omitted *odd* terms, including b_s, is at most

```text
T = 2 x¹¹ / (11! (1−x²/(12·13))).
```

Indeed `binom(n,s)/n^s ≤ 1/s!`, `b_s≤2`, and successive odd terms of the factorial series from s=11 have ratio at most x²/(12·13). The omitted even terms only improve the objective.

Write the coefficient vector `c(t)=(c₀(t),…,c₉(t))` in the degree-eight Bernstein basis `B_k(t)=binom(8,k)t^k(1−t)^(8−k)`. For each monomial tʲ its k-th control coefficient is `binom(k,j)/binom(8,j)` when j≤k and zero otherwise, by the binomial theorem. The nine resulting control vectors C_k are rational and `c(t)=Σ_k B_k(t) C_k`. For each control vector the checker subtracts a nonnegative combination of valid rows. Every positive-degree residual coefficient is nonnegative and the constant remaining after subtracting T exceeds 3/1000. Since the Bernstein weights are nonnegative and sum to one throughout [0,1], the normalized objective is positive for every integer n≥9. The finite checks also imply this endpoint at n=6,7,8. The values for n=1,…,5 follow from the earlier one- through five-copy results listed above and the qutrit four-copy bound 0.4979 of Tomar's Theorem 1.4.

Finally, undistillability at an endpoint β*>0 implies undistillability at each β in [0,β*] for the same n. First the j-copy endpoint form for any j≤n is nonnegative on Schmidt-rank-two vectors. Append orthogonal-coordinate local product vectors on the other n−j sites, where K*=Q−β*P has expectation one. Next write `Q−βP = (1−β/β*)Q + (β/β*)K*` and expand its n-th tensor power. Each term has a nonnegative j-copy form on its active sites and separable Q on the rest. Section 1 supplies the claim, including β=0.

## Replay and scope

Run `python3 -B check.py` from this directory. It uses only Python's standard library and rational arithmetic. The code specifies the groups for each certificate, obtains multipliers from a square rational linear system, and independently checks the signs of **all** residual coefficients. Five fixed-copy checks and nine uniform control-vector checks must pass. No numerical optimization or external data are required to replay these implications. Checking the cited finite-copy theorems requires their authors' underlying arguments and certificates.

The original conjecture also appears in [DiVincenzo, Shor, Smolin, Terhal and Thapliyal](https://arxiv.org/abs/quant-ph/9910026). Faisal's November 2026 preprint claims an all-copy example in local dimension eight at α=3/23. Its theorem concerns a different local dimension. We cite it for the broader NPT question and do not use it as an input. [Faisal, Theorem 1](https://arxiv.org/abs/2611.34921)
