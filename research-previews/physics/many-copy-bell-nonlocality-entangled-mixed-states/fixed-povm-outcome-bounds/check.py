"""Exact rational checks of the sign-pair local model and its two applications."""
from fractions import Fraction as Q
from itertools import combinations, product


def constants():
    z = Q(41421, 100000)
    assert (1 + z)**2 < 2
    # 2 log(1+sqrt(2)) = 4 arctanh(sqrt(2)-1).
    log_lower = 4 * sum(z**(2*k + 1)/(2*k + 1) for k in range(8))

    def arctan(x, terms):
        return sum((-1)**k * x**(2*k+1)/(2*k+1) for k in range(terms))

    # Machin identity and alternating bounds (last positive vs last negative).
    pi_upper = 16*arctan(Q(1, 5), 7) - 4*arctan(Q(1, 239), 4)
    floor = Q(561, 1000)
    assert log_lower > floor * pi_upper
    assert Q(26, 75)*Q(309, 191) == Q(2678, 4775) < floor
    assert Q(1, 100)*2*(1-Q(1, 30))**2/Q(1, 30) == Q(841, 1500) < floor
    for d, v in [(2, Q(26, 75)), (100, Q(1, 100))]:
        overlap = v + (1-v) / d**2
        assert overlap > Q(1, d)
        assert v < Q((3*d-1)*(d-1)**(d-1), (d+1)*d**d)
    print("PASS analytic constant and both single-copy / finite-power baselines")


def matrix(n, f):
    return tuple(tuple(Q(f(i,j)) for j in range(n)) for i in range(n))


def linear(a, A, b, B):
    return matrix(len(A), lambda i,j: a*A[i][j] + b*B[i][j])


def multiply(A, B):
    return matrix(len(A), lambda i,j: sum(A[i][k]*B[k][j] for k in range(len(A))))


def inner(A, B):
    return sum(a*b for row_a,row_b in zip(A,B) for a,b in zip(row_a,row_b))


def trace(A):
    return sum(row[i] for i,row in enumerate(A))


I = matrix(4, lambda i,j: i == j)
VIS = Q(26, 75)


def rotation(i, j, c=Q(3, 5), s=Q(4, 5)):
    assert c*c+s*s == 1
    return matrix(4, lambda r,k: c if r == k and r in (i,j) else
                  -s if (r,k) == (i,j) else s if (r,k) == (j,i) else r == k)


def setting(basis, groups, noise):
    """Mix a projective measurement with state-independent biased outputs."""
    assert sorted(sum((list(g) for g in groups), [])) == list(range(4))
    assert sum(noise) == 1 and min(noise) > 0
    effects = []
    for group,bias in zip(groups, noise):
        P = matrix(4, lambda i,j: sum(basis[i][k]*basis[j][k] for k in group))
        effects.append(linear(Q(1,3), P, Q(2,3)*bias, I))
    assert all(sum(E[i][j] for E in effects) == I[i][j] for i,j in product(range(4), repeat=2))
    p = [trace(E)/4 for E in effects]
    c = 1/(1-min(p))
    events = []
    diffs = {}
    max_h2 = 0
    for i,pi in enumerate(p):
        events.append(((i,), pi*(1-c*(1-pi))))
        for r in range(i+1, len(p)):
            events.append(((i,r), 2*c*pi*p[r]))
            D = linear(1/pi, effects[i], -1/p[r], effects[r])
            assert trace(D) == 0
            diffs[i,r] = D
            max_h2 = max(max_h2, inner(D,D)/(4*c*c))
    assert min(w for _,w in events) >= 0 and sum(w for _,w in events) == 1
    return effects, p, c, events, diffs, max_h2


def two_copy_density():
    def one(a,b,c,d):
        return VIS*Q(int(a == b and c == d),2) + (1-VIS)*Q(int(a == c and b == d),4)

    def element(i,j):
        a,b = divmod(i,4)
        c,d = divmod(j,4)
        return one(a//2,b//2,c//2,d//2) * one(a%2,b%2,c%2,d%2)

    rho = matrix(16, element)
    assert trace(rho) == 1
    return rho


def channel(E):
    # (v id+(1-v)R) ⊗ (v id+(1-v)R), R(X) = Tr(X) I/2.
    def entry(i,j):
        a,b = divmod(i,2)
        c,d = divmod(j,2)
        left = int(a == c)*sum(E[2*k+b][2*k+d] for k in range(2))/2
        right = int(b == d)*sum(E[2*a+k][2*c+k] for k in range(2))/2
        both = int(i == j)*trace(E)/4
        return VIS**2*E[i][j] + VIS*(1-VIS)*(left+right) + (1-VIS)**2*both

    return matrix(4, entry)


def experiment():
    alice = [
        setting(multiply(rotation(0,3),rotation(1,2)), [(0,),(1,),(2,3)], [Q(1,3),Q(1,4),Q(5,12)]),
        setting(rotation(0,1), [(0,2),(1,3)], [Q(2,5),Q(3,5)]),
    ]
    bob = [
        setting(multiply(rotation(0,2),rotation(1,3)), [(0,),(1,3),(2,)], [Q(2,9),Q(1,3),Q(4,9)]),
        setting(multiply(rotation(0,3,Q(5,13),Q(12,13)),rotation(1,2)),
                [(0,),(1,),(2,),(3,)], [Q(1,10),Q(1,5),Q(3,10),Q(2,5)]),
    ]
    for left,right in [alice,bob]:
        X, Y = left[0][0], right[0][0]
        assert multiply(X,Y) != multiply(Y,X)
    assert VIS**2 * max(a[-1] for a in alice) * max(b[-1] for b in bob) < Q(561,1000)**2

    rho = two_copy_density()
    laws, subevents, nonproduct = 0, 0, 0
    for (EA,p,c,eventsA,D,_), (EB,q,f,eventsB,K,_) in product(alice,bob):
        corrs = {(u,v):inner(U, channel(V))/(4*c*f) for u,U in D.items() for v,V in K.items()}
        observed = [[0 for _ in q] for _ in p]
        for (u,w),(v,z) in product(eventsA,eventsB):
            corr = corrs.get((u,v), 0)
            assert abs(corr) <= 1
            for a,b in product(range(len(u)), range(len(v))):
                factor = Q(1, len(u)*len(v))
                if len(u) == len(v) == 2:
                    factor *= 1 + (-1)**(a+b)*corr
                assert factor >= 0
                observed[u[a]][v[b]] += w*z*factor
                subevents += 1
        for i,j in product(range(len(p)),range(len(q))):
            effect = matrix(16, lambda k,l: EA[i][k//4][l//4]*EB[j][k%4][l%4])
            born = inner(rho,effect)
            assert observed[i][j] == born
            nonproduct += born != p[i]*q[j]
            laws += 1
        assert [sum(row) for row in observed] == p
        assert [sum(col) for col in zip(*observed)] == q
    assert nonproduct > 0
    print(f"PASS {laws} two-copy joint probabilities ({nonproduct} correlated), {subevents} event outcomes")


if __name__ == "__main__":
    constants()
    experiment()
