"""Integer and rational checks for two constructions of local laws on sparse inputs."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb


def circuit_edge_test(alice, bob, edges, denominator):
    """Apply every real gate directly to a state vector, retaining a common norm."""
    dimension = 1 << (alice+bob)
    vector = [0]*dimension
    vector[((1<<bob)-1)<<alice] = 1
    degrees = Counter()
    for x,y in edges:
        a,b = 1<<x, 1<<(alice+y)
        degrees[x] += 1
        degrees[alice+y] += 1
        # Gate numerator q I - i X_x Y_y, where tan(theta) = 1/q.
        next_vector = [denominator*amplitude for amplitude in vector]
        for state,amplitude in enumerate(vector):
            next_vector[state^a^b] += -amplitude if state&b else amplitude
        vector = next_vector
    norm = sum(z*z for z in vector)
    assert norm == (denominator**2+1)**len(edges)
    cosine = Fraction(denominator**2-1,denominator**2+1)
    sine = Fraction(2*denominator,denominator**2+1)
    for x,y in edges:
        a,b = 1<<x, 1<<(alice+y)
        # Contract with (|01>-|10>)/sqrt(2) on the two endpoint registers.
        numerator = sum((vector[state|a]-vector[state|b])**2 for state in range(dimension)
                        if not state & (a|b))
        edge_fidelity = Fraction(numerator,2*norm)
        u,v = cosine**(degrees[x]-1), cosine**(degrees[alice+y]-1)
        assert edge_fidelity == (1+u*v+sine*(u+v))/4


def effects(index):
    # Each vector defines a rank-one outcome on TWO copies at one observer.
    vectors = ((1,0,0,1),(0,1,1,0),(1,1,-1,1),(1,2,-1,1),
               (1,0,0,-1),(0,1,-1,0),(1,-1,1,1),(1,1,1,-2))
    v = vectors[index]
    scale = sum(x*x for x in v)
    return ([[[int(i==j)*scale - v[i]*v[j] for j in range(4)] for i in range(4)],
             [[v[i]*v[j] for j in range(4)] for i in range(4)]], scale)


def extension_two_copies():
    # Blocks are A1,A2,B1,B2. This vector is 2 sqrt(3) times the spin-1 singlet.
    one = {}
    for a,b in product(range(4),repeat=2):
        if a.bit_count()+b.bit_count() == 2:
            one[a+4*b] = 2 if a in (0,3) else -1
    assert sum(w*w for w in one.values()) == 12
    two = {}
    for a,w in one.items():
        for b,v in one.items():
            word = tuple(((a>>i)&1)+2*((b>>i)&1) for i in range(4))
            two[word] = w*v
    return two


def bag_law(bag, extension):
    registers = {}
    for party in (0,1):
        local = [v for v in bag if v%2 == party]
        assert len(local) <= 2
        for index,v in enumerate(local):
            registers[2*party+index] = v
    used = list(registers)
    unused = set(range(4))-set(used)
    tables = {v:effects(v) for v in bag}
    denominator = 144
    for _,scale in tables.values():
        denominator *= scale
    law = {}
    for outcomes in product((0,1),repeat=len(bag)):
        effects_at = {v:tables[v][0][o] for v,o in zip(bag,outcomes)}
        total = 0
        for r,w in extension.items():
            for s,z in extension.items():
                if any(r[j] != s[j] for j in unused):
                    continue
                term = w*z
                for j in used:
                    term *= effects_at[registers[j]][r[j]][s[j]]
                total += term
        law[outcomes] = Fraction(total,denominator)
    assert min(law.values()) >= 0 and sum(law.values()) == 1
    return law


def direct_edge(x,y):
    # Werner state F=3/4, multiplied by 12, in little-endian A,B bit order.
    rho = [[1,0,0,0],[0,5,-4,0],[0,-4,5,0],[0,0,0,1]]
    (mx,dx),(my,dy) = effects(x),effects(y)
    prob = {}
    for a,b in product((0,1),repeat=2):
        q = 0
        for i,j,k,l in product(range(4),repeat=4):
            ai,aj = (i&1)+2*(k&1),(j&1)+2*(l&1)
            bi,bj = (i>>1)+2*(k>>1),(j>>1)+2*(l>>1)
            q += rho[i][j]*rho[k][l]*mx[a][aj][ai]*my[b][bj][bi]
        prob[a,b] = Fraction(q,144*dx*dy)
    return prob


def cycle_test():
    # A fan triangulation of the eight-cycle whose root vertex is 0.
    extension = extension_two_copies()
    views = [((0,i,i+1),bag_law((0,i,i+1),extension)) for i in range(1,7)]
    joint = views[0][1]
    for (v0,i,j),bag in views[1:]:
        joined = {}
        separator = {s:sum(bag[s+(c,)] for c in (0,1))
                     for s in product((0,1),repeat=2)}
        for outcomes,p in joint.items():
            s = (outcomes[v0],outcomes[i])
            for c in (0,1):
                joined[outcomes+(c,)] = p*bag[s+(c,)]/separator[s] if separator[s] else 0
        joint = joined
    assert len(joint) == 256 and min(joint.values()) >= 0 and sum(joint.values()) == 1
    for i in range(8):
        x,y = i,(i+1)%8
        if x%2:
            x,y = y,x
        marginal = Counter()
        for outcome,p in joint.items():
            marginal[outcome[x],outcome[y]] += p
        assert marginal == direct_edge(x,y)
    print("Two-copy eight-cycle: all 32 edge probabilities match the global 256-outcome law.")


def copy_test():
    # Expand in symmetrized B,A products and reconstruct all ten mixtures exactly.
    u = Fraction(1,50)
    for n in range(1,11):
        coefficients = [comb(n,j)*(1+u)**(n-j)*(-u)**j for j in range(n+1)]
        reconstructed = [Fraction(0)]*(n+1)
        weights = []
        for j in range(0,n+1,2):
            if j == n:
                weights.append(coefficients[j])
                reconstructed[j] += coefficients[j]
                continue
            sep = coefficients[j]+5*coefficients[j+1]
            local = -4*coefficients[j+1]
            weights.extend((sep,local))
            reconstructed[j] += sep+local*5/4
            reconstructed[j+1] -= local/4
        assert min(weights) >= 0 and sum(weights) == 1
        assert reconstructed == coefficients
    print("Copy counts 1 through 10: ten exact normalized local-state mixtures verified.")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to execute verification assertions.")
    tested = 0
    pairs = list(product(range(3),repeat=2))
    for mask in range(1,1<<len(pairs)):
        edges = [e for i,e in enumerate(pairs) if mask & (1<<i)]
        circuit_edge_test(3,3,edges,3)
        tested += len(edges)
    print("Nonempty labeled subgraphs of K3,3: 511; exact edge marginals checked:",tested)
    d = 25
    q = 2*(d-1)
    z = Fraction(q*q-1,q*q+1)**(d-1)
    sine = Fraction(2*q,q*q+1)
    value = (1+z*z+2*sine*z)/4
    assert Fraction(5101923,10**7) < value < Fraction(5101924,10**7)
    print("Degree 25 circuit singlet fraction lies strictly in (0.5101923, 0.5101924).")
    cycle_test()
    copy_test()


if __name__ == '__main__':
    main()
