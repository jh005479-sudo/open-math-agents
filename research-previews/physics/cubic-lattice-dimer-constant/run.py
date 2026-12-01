"""Integer transfer and logarithm certificate for the 4x4x4 cube trial law."""
from functools import lru_cache
from hashlib import sha256
from math import prod

DEN = 32
AUX_EDGE = 80  # 80 / 32^2 = 5/64
SCALE = 1 << 66


def on_boundary(x, n):
    return int(x == 0 or x == n - 1)


def stub_weight(x, y, n):
    return 10 + on_boundary(x, n) + on_boundary(y, n)


def face_message(n):
    """D^|S| times the auxiliary monomer-dimer partition function on S."""
    weight = [1] * (1 << (n*n))
    for mask in range(1, len(weight)):
        site = mask.bit_length() - 1
        x, y = site % n, site // n
        rest = mask ^ (1 << site)
        value = stub_weight(x, y, n) * weight[rest]
        for allowed, neighbor in ((x > 0, site-1), (y > 0, site-n)):
            if allowed and rest & (1 << neighbor):
                value += AUX_EDGE * weight[rest ^ (1 << neighbor)]
        weight[mask] = value
    return weight


def completions(n):
    """D^(n^3-|S|) times the completion weight after pinning the bottom face."""
    size = 1 << (n*n)
    tail = [0] * size
    tail[0] = 1
    for site in reversed(range(n**3)):
        coord = (site % n, site // n % n, site // (n*n))
        faces = [d for d, x in enumerate(coord)
                 if on_boundary(x, n) and (d != 2 or x != 0)]
        single = sum(stub_weight(*(coord[j] for j in range(3) if j != f), n)
                     for f in faces)
        edges = [(1 << (offset-1), DEN**2 + AUX_EDGE*sum(f != d for f in faces))
                 for d, offset in enumerate((1, n, n*n)) if coord[d] < n-1]
        row = [0] * size
        for shifted in range(size // 2):
            row[2*shifted+1] = tail[shifted]
            value = single * tail[shifted]
            for bit, weight in edges:
                if not shifted & bit:
                    value += weight * tail[shifted | bit]
            row[2*shifted] = value
        tail = row
    return tail


def explicit_cube2():
    """All named local matchings in an eight-site cell, without a frontier transfer."""
    n = 2
    face = face_message(n)
    ports = [0] * 6
    totals = [0] * 16
    seen = 0

    def visit(free, internal):
        nonlocal seen
        if not free:
            seen += 1
            totals[ports[4]] += DEN**(2*internal) * prod(face[s] for s in ports)
            return
        bit = free & -free
        v = bit.bit_length()-1
        remain = free ^ bit
        for axis in range(3):
            neighbor = 1 << (v ^ (1 << axis))
            if remain & neighbor:
                visit(remain ^ neighbor, internal+1)
            f = 2*axis + ((v >> axis) & 1)
            face_bit = 1 << ((v & ((1 << axis)-1)) | ((v >> (axis+1)) << axis))
            ports[f] ^= face_bit
            visit(remain, internal)
            ports[f] ^= face_bit

    visit(255, 0)
    assert seen == 19116
    assert totals == [w*f for w, f in zip(face, completions(n))]


def ceiling(n, d):
    return -(-n // d)


def small_log(n, d):
    """Outward integer enclosure of SCALE * log(n/d) for 1 <= n/d <= 2."""
    assert d <= n <= 2*d
    low = SCALE*(n-d) // (n+d)
    high = ceiling(SCALE*(n-d), n+d)
    low2 = low*low // SCALE
    high2 = ceiling(high*high, SCALE)
    lower = upper = 0
    for j in range(24):
        lower += 2*low // (2*j+1)
        upper += ceiling(2*high, 2*j+1)
        low = low*low2 // SCALE
        high = ceiling(high*high2, SCALE)
    assert 18*SCALE < 8*49*3**49
    return lower, upper+1


LOG_TWO = small_log(2, 1)


@lru_cache(maxsize=12000)
def integer_log(n, d=1):
    e = n.bit_length() - d.bit_length()
    if e >= 0:
        d <<= e
    else:
        n <<= -e
    if n < d:
        e -= 1
        n <<= 1
    lo, hi = small_log(n, d)
    low2, high2 = LOG_TWO if e >= 0 else reversed(LOG_TWO)
    return lo + e*low2, hi + e*high2


def main():
    explicit_cube2()
    n = 4
    v = n**3
    face, rest = face_message(n), completions(n)
    masses = [w*f for w, f in zip(face, rest)]
    Z = sum(masses)
    lower = upper = 0
    for s, (w, f, mass) in enumerate(zip(face, rest, masses)):
        if mass:
            lo, hi = integer_log(f * DEN**(2*s.bit_count()), w)
            lower += 3*mass*lo
            upper += 3*mass*hi
    lo_z, hi_z = integer_log(Z)
    lo_d, hi_d = integer_log(DEN)
    lower -= Z*(2*hi_z + v*hi_d)
    upper -= Z*(2*lo_z + v*lo_d)
    denominator = v*Z*SCALE
    assert 44786048*denominator < lower*10**8
    assert upper*10**8 < 44786049*denominator
    digest = sha256('\n'.join(map(str, masses)).encode('ascii')).hexdigest()
    print('Named configurations on the 2x2x2 cross-check:', 19116)
    print('4x4 face masks:', len(masses), 'positive:', sum(m>0 for m in masses))
    print('SHA-256 of integer mask masses:', digest)
    print('Integer block partition:', Z)
    print('Trial entropy between', lower*10**14//denominator, 'and',
          ceiling(upper*10**14, denominator), 'in units of 1e-14')
    print('{"interval":["44786048/100000000","452010/1000000"]}')


if __name__ == '__main__':
    main()
