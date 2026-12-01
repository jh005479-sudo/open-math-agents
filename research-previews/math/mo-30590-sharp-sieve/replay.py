"""Replay the finite arithmetic from Engelsma's published list using Python integers."""
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path


def primes_up_to(bound):
    return [n for n in range(2, bound + 1) if all(n % k for k in range(2, isqrt(n) + 1))]


def main():
    source = Path(__file__).resolve().with_name("engelsma-460.txt").read_bytes()
    if sha256(source).hexdigest() != "dc3c67cbd54afe21ec17a6abfe36aed7e918f910d70c2c50419bd14f8d235705":
        raise ValueError("The offset list differs from the cited MIT record")
    offsets = list(map(int, source.split()))
    assert len(offsets) == len(set(offsets)) == 460
    assert offsets == sorted(offsets) and offsets[0] == 0 and offsets[-1] == 3242
    assert len(primes_up_to(3243)) == 457
    assert 1482 not in offsets
    translation = 2074926542037785663910426555258137765613331601
    modulus = 1
    for prime in primes_up_to(460):
        residues = {h % prime for h in offsets}
        assert len(residues) < prime
        if prime > 113:
            continue
        assert set(range(prime)) - residues == {(-translation) % prime}
        if prime < 113:
            assert 1482 % prime in residues
        modulus *= prime
        alive = [j for j in range(3243) if gcd(translation + j, modulus) == 1]
        print(f"Cutoff {prime:3}: {len(alive)} survivors, {len(alive) - len(offsets)} extra")
    assert modulus == prod(primes_up_to(113)) == 31610054640417607788145206291543662493274686990
    assert alive == offsets
    print("Verified the list, the prime count, all missing classes, and the exact 113 cutoff.")


if __name__ == "__main__":
    main()
