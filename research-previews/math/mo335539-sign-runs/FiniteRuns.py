"""Compute the first 1,849 coefficients by direct truncated polynomial products."""
from hashlib import sha256
from math import comb
import json

def product(bound):
    c = [1] + [0] * bound
    for m in range(1, bound + 1):
        weights = [(-1)**j * comb(m, j) for j in range(1, min(m, bound // m) + 1)]
        for k in range(bound, m - 1, -1):
            for j in range(1, min(k // m, len(weights)) + 1):
                c[k] += weights[j - 1] * c[k - j*m]
    return c

def summarize(c):
    s = [0] + [i for i in range(1, len(c)) if (c[i] >= 0) != (c[i-1] >= 0)]
    assert s[82:85] == [1781, 1813, 1847]
    assert all(n>0 for n in c[1781:1813]) and all(n<0 for n in c[1813:1847])
    assert c[1780]<0 and c[1847]>0
    return {"last_degree":len(c)-1,"complete_earlier_runs":82,
            "run_83":{"start":1781,"end":1812,"length":32,"sign":"positive"},
            "run_84":{"start":1813,"end":1846,"length":34,"sign":"negative"},
            "next_positive":1847,"sha256":sha256((" ".join(map(str,c))).encode()).hexdigest()}

if __name__ == "__main__":
    print(json.dumps(summarize(product(1848)), indent=2))
