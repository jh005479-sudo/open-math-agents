"""Exact Pauli-frame, branch, trace-zero, inertia and equality sanity checks."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def mul(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def rotate(z, exponent):
    a, b = z
    return ((a,b), (-b,a), (-a,-b), (b,-a))[exponent % 4]


def pop(v):
    return bin(v).count("1")


def pauli(x, z, j):
    # P = i^(|x & z|) X^x Z^z, a Hermitian tensor Pauli.
    return j^x, (pop(x&z) + 2*pop(j&z)) % 4


def columns(d):
    # A stabilizer encoding: all-ones GHZ pair, and its X_0 translate.
    return ({0:0,d-1:1}, {1:0,d-2:1})


def compression(ket, bra, x, z):
    # Returns twice the matrix entry. Each listed amplitude has modulus 1/sqrt(2).
    result = (0,0)
    for j, power in ket.items():
        i, phase = pauli(x,z,j)
        if i in bra:
            result = add(result, rotate((1,0), power+phase-bra[i]))
    return result


def frame_check(n):
    d = 2**n
    u = columns(d)
    kernel, nonscalar = set(), set()
    covariance = [[0]*3 for _ in range(3)]
    norm_x, norm_c = 0, 0
    for x,z in product(range(d),repeat=2):
        m = [[compression(ket,bra,x,z) for ket in u] for bra in u]
        a,b = m[0][0][0], m[1][1][0]
        assert m[0][0][1] == m[1][1][1] == 0
        c = a+b
        h = (2*m[0][1][0],-2*m[0][1][1],a-b)  # c,h divided by 4.
        expect = c+sum(h)  # logical Bloch vector (1,1,1).
        hsq = sum(v*v for v in h)
        assert expect**2 == c*c+hsq
        if hsq:
            assert hsq == 16 and c == 0 and abs(expect) == 4
            nonscalar.add((x,z))
        elif abs(c)==4:
            kernel.add((x,z))
        else:
            assert expect == 0
        for j,k in product(range(3),repeat=2):
            covariance[j][k] += h[j]*h[k]
        norm_c += c*c
        norm_x += expect**2
    assert norm_c == 8*d and norm_x == 32*d
    assert covariance == [[8*d*int(j==k) for k in range(3)] for j in range(3)]
    assert len(kernel) == d//2 and len(nonscalar) == 3*d//2
    for x,z in kernel:
        for y,w in kernel:
            assert pop((x&w)^(z&y)) % 2 == 0
            assert (x^y,z^w) in kernel
    return d*d


def matrix(d):
    # Four times U((I+X+Y+Z)/2)U*. Rows represent the first qubit logically.
    logical = [[(2,0),(1,-1)],[(1,1),(0,0)]]
    out = [[(0,0) for _ in range(d)] for _ in range(d)]
    for a,ua in enumerate(columns(d)):
        for b,ub in enumerate(columns(d)):
            for i,phase in ua.items():
                for j,power in ub.items():
                    out[i][j] = add(out[i][j],rotate(logical[a][b],phase-power))
    return out


def exact_sum(values):
    out = (0,0)
    for v in values:
        out = add(out,v)
    return out


def branch_check(d,mixed):
    a = matrix(d)
    den = 4
    if mixed:
        # 3A/4 + I/(4d) retains a negative eigenvalue and has full rank.
        a = [[(3*d*re+4*int(i==j),3*d*im) for j,(re,im) in enumerate(row)]
             for i,row in enumerate(a)]
        den = 16*d
    assert sum(a[i][i][0] for i in range(d)) == den
    a2 = [[exact_sum(mul(a[i][k],a[k][j]) for k in range(d))
           for j in range(d)] for i in range(d)]
    q = F(sum(a2[i][i][0] for i in range(d)),den**2)
    t = F(sum(mul(a[i][j],a2[j][i])[0] for i,j in product(range(d),repeat=2)),den**3)
    total, zero_branches = 0, 0
    for x,z in product(range(d),repeat=2):
        if x==z==0:
            continue
        phases = [pauli(x,z,j)[1] for j in range(d)]
        val = exact_sum(rotate(a[j][j^x],phases[j]) for j in range(d))
        assert val[1] == 0
        expect = F(val[0],den)
        for e in (1,-1):
            power = 0 if e==1 else 2
            out = []
            for i,j in product(range(d),repeat=2):
                # Unnormalized (I+eP) A (I+eP), in the original register.
                out.append(exact_sum((a[i][j], rotate(a[i^x][j],power+phases[i^x]),
                                      rotate(a[i][j^x],power+phases[j]),
                                      rotate(a[i^x][j^x],phases[i^x]+phases[j]))))
            p = (1+e*expect)/2
            qbranch = F(sum(re*re+im*im for re,im in out),16*den**2)
            deficit = 2*p*p-qbranch
            assert p >= 0 and deficit >= 0
            if p==0:
                assert all(v==(0,0) for v in out)
                zero_branches += 1
            total += 4*(1-e*expect)*deficit/2
    assert total == d*(2*t-2*q-1-d*(q-2))
    if mixed:
        assert q<2 and total>0 and zero_branches==0
    else:
        assert q==2 and total==0 and zero_branches==2*d-1
    return 2*(d*d-1)


def spectra_check():
    tested = 0
    for k in range(1,6):
        for l in combinations_with_replacement(range(1,8),k):
            p = [F(i,5) for i in l]
            s = sum(p)
            nu = s-1
            if nu<=0:
                continue
            u = sum(a*b for a,b in combinations(p,2))
            v = sum(a*b*c for a,b,c in combinations(p,3))
            q = nu**2+sum(a*a for a in p)
            e = v-nu*u
            t = -nu**3+sum(a**3 for a in p)
            assert s*v<=u*u and 2*t==3*q-1+6*e
            if q>=2:
                assert s*e<=-u/2
                assert (k==1 and e==0) or (k>=2 and e<0)
            tested += 1
    return tested


if __name__ == "__main__":
    print("PASS exact Pauli compressions and kernel groups on",
          sum(frame_check(n) for n in range(2,7)), "labels from two through six qubits")
    print("PASS direct projection, deficit, trace-zero and global identity on",
          sum(branch_check(d,m) for d in (4,8) for m in (False,True)), "branches")
    print("PASS Newton and sign estimates on", spectra_check(), "rational spectra")
