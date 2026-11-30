"""Reproduce the finite depolarizing-channel coherent information enclosure."""
import hashlib
import sys
from pathlib import Path
from fractions import Fraction as F
from bridge import transfer
from gaussian import bound, input_words

DIGEST = '38b2cc4ecaa22bd8eb8f55bb8495a304f28c9fde558fe1334849f9e27d0c482d'
REFERENCE = '208b1c04ab4b1c52ea41f65428ec45ae04c266519546d2172dd2950a119511a9'


def tilt(n):
    """Common nonnegative rational deformation of the two source codewords."""
    x = F((n-56)**2, 5000)
    denom = term = F(1)
    for i in range(1, 33):
        term *= x/i
        denom += term
    value = F(207,200)**n / denom
    return F((value.numerator << 80)//value.denominator, 1 << 80)


def run(path, reference):
    if not __debug__:
        raise RuntimeError('Run without -O so that verification checks are executed.')
    expected = REFERENCE if reference else DIGEST
    assert path.stat().st_size < 20000
    assert hashlib.sha256(path.read_bytes()).hexdigest() == expected, 'source CSV digest mismatch'
    raw, K = input_words(path)
    if reference:
        q = F(9136791332976767, 20000000000000000)
        lo, hi = bound(raw, q, F(7299,10000), 100)
        assert F('2.5279755e-12') < lo < hi < F('2.5279757e-12')
        print('independent comparison on published reference data:', lo, hi)
        return
    assert K == 220
    weights = [tilt(n) for n in range(K+1)]
    words = [[v*w for v,w in zip(word,weights)] for word in raw]
    p = F(509,2500)
    eta = 1-4*p/3
    lo, hi = bound(words, F(11,25), eta, 100)
    assert F('3.4488e-16') < lo < hi < F('3.4501e-16')
    diff = transfer(K, eta, 288)
    assert diff < F('1.779e-17')
    lower, upper = lo-diff, hi+diff
    assert F('3.27e-16') < lower < upper < F('3.63e-16')
    print('p =',p,'M = 2^288')
    print('Gaussian coherent information (bits):',lo,hi)
    print('finite-size error upper bound (bits):',diff)
    print('finite coherent information (bits):',lower,upper)
    print('verified 3.27e-16 < Ic < 3.63e-16 bits')


if __name__ == '__main__':
    args = sys.argv[1:]
    reference = args[:1] == ['--reference']
    if len(args) != 1+reference:
        raise SystemExit('usage: python3 run.py [--reference] PATH_TO_PINNED_CSV')
    run(Path(args[-1]),reference)
