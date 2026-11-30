# The fixed-ratio digit permutations of A212958

Alexander R. Povolotsky registered A212958 following a prediction by R. J. Cano. Their base-four example uses each of the four digits 0,1,2,3 once, permitting a leading zero. This paper follows that example in every base. It proves all five numbered observations about that version of the sequence. The registered Lean statement takes the alphabet through the base itself, and two earlier submissions already disprove its first two written assertions in base two. The distinction matters here. [OEIS A212958](https://oeis.org/A212958) · [Original question and program](https://math.stackexchange.com/questions/210578/permutation-identities-similar-to-7901234568-9876543210-cdot-1234567890) · [First queued disproof](https://github.com/lefttosolve2/open-math-agents/pull/158026) · [Second queued disproof](https://github.com/lefttosolve2/open-math-agents/pull/158038)

## Which pairs have the prescribed ratio?

Fix a base $b\ge2$ and write $p=b-1$. A word has exactly $b$ positions, one for each digit from $0$ through $p$. Let $X$ have the digits $0,1,\ldots,p$ in order from left to right and let $Y$ have the digits $0,p,p-1,\ldots,1$. Both are positive. Write $R=1+b+\cdots+b^p$. The ordered pairs of values $(x,y)$ with $Xy=Yx$ are exactly

$$
(x,y)=(tX,tY),\qquad 1\le t\le b,\qquad \gcd(t,p)=1.
$$

The endpoints $t=1$ and $t=b$ are distinct, including in base two, where the ratio is 1 and the pairs are $(1,1),(2,2)$. Thus the answer is $\varphi(b-1)+1$, proving conjectures 1 and 2. In base four the multipliers $1,2,4$ give $(27,57),(54,114),(108,228)$, as in the original computation. If the two members of a pair must themselves be unequal, base two instead gives zero. Above base two the ratio is strictly greater than one. The discussion also suggested that the count might always be prime. Base sixteen already gives a composite count, since $\varphi(15)+1=9$.

**Proof that the list is exhaustive.** The digit sums give the identities
$$
pX=R-b,\quad X+Y=R-1,\quad Y=(p-1)X+p.
$$
The first follows by multiplying the ascending digit sum by $b-1$ and subtracting shifted sums. The second follows by adding complementary digits in the lower $p$ positions. Multiplying $X,Y$ by $p^2$ now gives respectively $b^{p+1}-p^2-p-1$ and $(p^2-1)b^p+1$. Thus $Y/X$ is exactly Povolotsky's specified ratio. Every digit permutation has residue $S=bp/2$ modulo $p$, since $b\equiv1\pmod p$. In particular $p\mid x+y$. Write $x+y=pk$. The ratio condition gives $X(x+y)=(X+Y)x=p(X+1)x$, so $x=(k-x)X$. Positivity gives an integer $t=k-x\ge1$ and then $y=tY$. The largest value of any permutation is $p,p-1,\ldots,1,0$, namely $bY$. Hence $t\le b$.

**The admissible multipliers.** David Wolfe's 2007 paper proves that for $1\le t\le b$ the multiples of each of these increasing and decreasing digit strings are pandigital exactly when $\gcd(t,p)=1$. Wolfe credits David Molnar with recognizing the coprimality criterion. His convention also allows a string with precisely the nonzero digits. Padding such a string on the left by zero gives exactly the words used here. This criterion and the exhaustiveness argument give the stated classification. [Wolfe, *When Multiplication Mixes Up Digits*, Mathematics Magazine 80 (2007), 380–383](https://doi.org/10.1080/0025570X.2007.11953514)

One direct verification of the criterion follows. The endpoint $t=b$ moves the leading zero to the units place. For $1\le t\le p$, let $v_k$ be the representative of $kt$ in $1,\ldots,p$ and put $q_k=(kt-v_k)/p$, for $k\ge1$. When multiplying $Y$ from the units place, the first output digit is $t$ and the carry after the input digit $k$ is $q_k$. At the transition $k-1\to k$, for $2\le k\le p$, $q_k-q_{k-1}$ equals the indicator of $v_k\le t$. Indeed $v_k=v_{k-1}+t$ when that sum is at most $p$, and otherwise one subtracts $p$. Thus the output digit is $g(v_k)$, where $g(v)=v-\mathbf1_{v\le t}$. The final output digit from the initial zero is $t-1=g(v_1)$. Hence the entire multiset consists of $t$ and the $p$ values $g(v_k)$ for $1\le k\le p$. The map $g$ takes $1,\ldots,p$ bijectively onto $0,\ldots,p$ with $t$ omitted. This proves the criterion for $Y$ because the residues form one complete system precisely when $\gcd(t,p)=1$.

For $X$, let $r_k$ be the representative of $kt$ in $0,\ldots,p-1$ and let $c_k=\lfloor kt/p\rfloor$. The input digits from the right are $p,p-1,\ldots,1,0$. The first output is $p+1-t$ with carry $t-1$. The $p-1$ input gives output $p-t$ and carry $c_{p-1}$. This calculation also holds if $p=1$: the final zero then gives output and carry zero. The remaining input digits $k=p-2,\ldots,0$ give output $g'(r_k)$ with carry $c_k$, where $g'(r)=r+\mathbf1_{r\ge p-t}$. Indeed $c_{k+1}-c_k=\mathbf1_{r_k+t\ge p}$. The first output was $g'(r_{p-1})$, because $r_{p-1}=p-t$ for $t<p$ and is zero for $t=p$. Thus the digits have the same multiset as $p-t$ together with $g'(r_k)$, $0\le k<p$. Since $g'$ skips exactly $p-t$, the criterion follows for $X$ as well.

## The zero, the last entry, and the cross-row predecessor

To form a row, evaluate each participating digit word as a polynomial at 10, subtract the decimal polynomial value of the ascending word, and divide by 9. For $b>10$ this still permits coefficients larger than 9, as M. F. Hasler and R. J. Cano explain for the closely linked A215940. The division is integral because permutation words have the same digit sum. Sorting the words by their decimal polynomial values gives the ascending word as the minimum and its full reversal as the maximum. An exchange of any out-of-order pair proves these extremal claims, since the positional weights strictly decrease from left to right. [OEIS A215940, comments and definition of the decimal evaluation](https://oeis.org/A215940)

The multiplier $1$ includes the ascending word $X$. The multiplier $b$ includes the full reversed word $bY$. Therefore the first entry is zero and the last entry is the same maximum attained at permutation index $b!$ in A215940. This proves conjectures 3 and 4. The decimal polynomial interpretation just given yields a consistent extension beyond the range $b\le10$ in the header of A215940.

For conjecture 5 compare the row in base $b\ge3$ with the row in base $b-1$. In the new row take $t=b-2=p-1$, which is coprime to $p$. Its first component is
$$
(p-1)X=Y-p .
$$
Its digits are obtained from $0,p,p-1,\ldots,2,1$ by swapping the last two to $1,2$. In fact this swap decreases the base-$b$ value by $b-1=p$. Before the swap, discard the initial zero from the new word and the new ascending word. Each resulting word is its old counterpart (old maximum and old ascending word, respectively) with each digit increased by one. The two equal increases cancel when the words are subtracted in decimal evaluation. Swapping $21$ to $12$ then subtracts exactly 9 from the difference. The new row consequently contains the old row maximum minus one. This argument applies to the comparison of bases two and three, where the new word is simply $012$.

## Lean statements

The standalone file uses a list permutation of `List.range b` and an ordinary base evaluation, with the least significant digit first. `fixed_iff` identifies all ordered pairs, and `pair_count` counts their actual subtype in every base. `extremes` compares the decimal-polynomial evaluation of every digit permutation with the two endpoint words. `first_last_members` supplies the pairs attaining them. `next_row_predecessor` gives both an actual new-row pair and the exact equality of the two divided decimal offsets. Finally `base_four_doubles` computes the complete set at the competing ratio two. All these results are unconditional.

## Corrections to the displayed data

Exhaustive independent enumeration of all permutations in bases two through eight gives the rows predicted by the classification. The first four rows agree with the OEIS data. In the next three rows, direct computation of the decimal offsets gives the following corrections.

| Base | Differences from the published row |
| --- | --- |
| 6 | Insert 4664, 15633, 26562 and 37531. The row contains ten entries, including the two endpoints. |
| 7 | Replace 23456 by 123456. |
| 8 | Insert 5100162 between 4002993 and 6197531. |

The sequence's 45-line b-file reproduces the same displayed terms. The accompanying standard-library Python script exhausts all words through base eight, independently verifies both multiplier tests and the two row endpoints through base 100, and compares its exact reconstruction against all 45 listed entries with these six corrections. [OEIS b-file](https://oeis.org/A212958/b212958.txt) · [Cano's original program](https://oeis.org/w/images/b/b8/PovolotskyPairs.gp.txt)

## A separate maximum question

The MathOverflow question asks for the *largest* equivalence class among all ratios strictly between 1 and $b$. The fixed-ratio count above does not give this maximum: in base four the ratio 2 occurs at the eight smaller values $27,39,54,57,78,99,108,114$, while the prescribed ratio $19/9$ occurs three times. The true general maximum is a separate problem. In base ten, JBL's existing formula for a divisor of the base already gives $230{,}400$ ordered pairs at ratio two. [MathOverflow question 176028](https://mathoverflow.net/questions/176028) · [JBL's counting argument, reproduced and linked here](https://puzzling.stackexchange.com/questions/120243/save-now-all-the-digits-at-half-the-price/120248)
