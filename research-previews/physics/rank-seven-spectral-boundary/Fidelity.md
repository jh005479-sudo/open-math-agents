# Sharp fourth Pauli moment at high stabilizer fidelity

Let a normalized pure qubit state have probability $p\ge1/2$ on a specified stabilizer state, and put $s=1-p$. Its stabilizer purity (fourth Pauli moment, divided by the Hilbert dimension) obeys
\[
                   F(\psi)\le p^4+14p^2s^2+s^4 .
\]
This is attained for every $p$ in the interval by the real superposition $\sqrt p\,|0\rangle+\sqrt s\,|1\rangle$ tensored with any number of fixed computational qubits. For $p\ge\cos^2(\pi/8)$ this is also the **exact maximum at a given closest-stabilizer fidelity** $\max_\phi|\langle\phi,\psi\rangle|^2=p$. For intermediate $p$ the first statement still addresses the specified stabilizer state. We work with pure states and the fourth moment throughout.

The Pauli-moment/Gowers-cube relation and the use of higher-order Fourier analysis in stabilizer estimation are established. Arunachalam–Dutt and Arunachalam–Bravyi–Dutt give inverse theorems for the quantum Gowers norm. Haug–Lee–Kim relate stabilizer entropies to magic monotones. Grewal–Iyer–Kretschmer–Liang identify the same $\cos^2(\pi/8)$ threshold in an estimation algorithm. The argument here gives an explicit extremal polynomial in the specified regime that can be checked directly. [Arunachalam and Dutt](https://arxiv.org/abs/2408.06289) · [Arunachalam, Bravyi and Dutt](https://arxiv.org/abs/2410.22220) · [Haug, Lee and Kim](https://doi.org/10.1103/PhysRevLett.132.240602) · [Grewal, Iyer, Kretschmer and Liang](https://arxiv.org/abs/2304.13915)

## Arbitrary internal code states

More generally, measure commuting stabilizer generators defining a stabilizer code, in a normalized pure state. By a Clifford coordinate change their joint syndrome is an ordinary binary word $x\in G=\mathbb F_2^m$, with unnormalized internal vectors $v_x$ on the remaining qubits. Write $p_x=\|v_x\|^2$, $p=p_0\ge1/2$, $s=\sum_{x\ne0}p_x$. Then
\[
              F(\psi)\le F(v_0)+14p^2s^2+s^4 . \tag{F1}
\]
Here $F(v_0)=p^4F(v_0/\sqrt p)$ by homogeneity. We do not measure the syndromes in applying the bound; the vectors are coordinates of the original coherent state.

Let $D$ be the internal dimension. A Pauli on all qubits has a syndrome shift $a$, a syndrome phase label $b$ and an internal Pauli $P$. Up to a phase its expectation is $\sum_x(-1)^{b\cdot x}c_x$, where $c_x=\langle v_{x+a},Pv_x\rangle$. Expanding its absolute fourth power and averaging over $b$ selects four indices with XOR zero, written $x,x+h,x+k,x+h+k$. For any one $x$, the internal Pauli basis identity gives $D^{-1}\sum_P|c_x|^2=p_xp_{x+a}$, and $|c_x|\le\sqrt{p_xp_{x+a}}$. Hölder therefore bounds the absolute internal $D^{-1}\sum_P$ of any fourth-order product by the product of four factors $\sqrt{p_xp_{x+a}}$, with their respective indices. The unique term $x=h=k=a=0$ is exactly $F(v_0)$ and may be retained separately. Consequently all other terms in the full purity are at most the sum, over nonzero affine maps $L:\mathbb F_2^3\to G$, of
\[
                        \prod_{v\in\mathbb F_2^3}\sqrt{p_{L(v)}} .
\]
The map sends the cube origin to $x$ and its basis directions to the increments $h,k,a$. When the internal space is one-dimensional and all amplitudes are real nonnegative, every inequality in this expansion is an equality.

Put $g_x=p_x$ for $x\ne0$, $g_0=0$, and $T=\sum_xg_x^2$. The fiber over zero of an affine map is empty or an affine subspace of the cube. Its possible nonzero sizes are $8,4,2,1$. The constant zero case has already been extracted.

* For each of the fourteen affine planes that can be a four-point zero fiber, the contribution is exactly $p^2 T$: the remaining four vertices have the same nonzero image.
* For each of the 28 possible two-point zero fibers, the quotient sends the remaining three pairs to $u,v,u+v$ for distinct nonzero $u,v$. Their contribution is $p\sum_{u,v}g_u g_v g_{u+v}$ with those restrictions. In each unordered triple with $u+v+w=0$, writing its weights as $A,B,C$, one has $9ABC\le(A+B+C)(AB+BC+CA)\le s(AB+BC+CA)$ by arithmetic–geometric mean. Each pair belongs to one triple (zero weights can be retained). Thus this sum per fiber is at most $p(s/3)(s^2-T)$.
* A specified single zero vertex leaves an injective linear map on the seven nonzero differences. For each injective map write $G_1,\ldots,G_7$ for the seven image weights. They sum to at most $s$. The sevenfold product to the power $1/2$ is bounded by $\sqrt{s/7}$ times the arithmetic mean of $G_iG_jG_k$ over unordered binary bases $\{i,j,k\}$ in the seven nonzero cube vectors. Indeed each of the seven nonzero directions occurs in the same fraction $3/7$ of these bases; the geometric mean of their products is $(\prod G_i)^{3/7}$, and the remaining factor $(\prod G_i)^{1/14}$ is at most $\sqrt{s/7}$. Summing over injective maps for any fixed basis amounts to summing over ordered linearly independent triples of images. Keeping just the condition that the first two nonzero images differ bounds this sum by $s(s^2-T)$. There are eight possible single zero vertices.
* The contribution from maps avoiding zero is the full cube sum for amplitudes $\sqrt{g_x}$. This is the stabilizer purity of a nonnegative vector of norm squared $s$. It is at most $s^4$: for each Pauli its expectation has modulus at most $s$, and the expectations have total squared modulus divided by dimension equal to $s^2$ by Parseval.

Adding these estimates shows that the remainder after $F(v_0)$ is at most
\[
 14p^2 T + \left(\tfrac{28}{3}ps+\tfrac8{\sqrt7}\sqrt p\,s^{3/2}\right)(s^2-T)+s^4.
\]
Since $0\le s\le p$ and $28/3+8/\sqrt7<14$, this proves (F1). For $0<s\le p$, equality in (F1) requires $T=s^2$, hence at most one nonzero syndrome outside zero. This is a necessary condition for internal states; their relative orientations can impose further restrictions.

For a specified stabilizer vector, apply a Clifford taking it to the all-zero computational vector and take the internal space one-dimensional. For the two-word state described above, the nonnegative cube expansion has one rank-one image and no larger image. It attains the displayed polynomial. Conversely, equality at $0<s\le p$ requires exactly two computational words after this Clifford. A basis-preserving linear Clifford puts their difference on one qubit. Its relative phase must be a multiple of $\pi/2$, as its one-qubit $X,Y$ contribution is proportional to $\cos^4\theta+\sin^4\theta$.

For the real two-word state the largest squared stabilizer overlap on the active qubit is $\max(p,1/2+\sqrt{ps})$. Tensoring fixed ancillas does not increase that overlap: projecting any many-qubit stabilizer state onto their fixed computational outcomes gives a scalar of modulus at most one times a one-qubit stabilizer state, or zero. Thus the specified dominant word is indeed a closest stabilizer exactly when $p\ge(2+\sqrt2)/4=\cos^2(\pi/8)$. At $p=1$ the bound is attained by the reference state itself. The determined maximum here is a statement about fourth Pauli moments of pure states; the application to the rank-seven Schmidt problem is in [the main manuscript](README.md).
