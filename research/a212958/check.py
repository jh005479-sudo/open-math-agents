"""Independent tests of the fixed ratio, digit criterion, and decimal row endpoints."""
from itertools import permutations
from math import gcd

def evaluate(digits, base):
    value = 0
    for digit in digits:
        value = value * base + digit
    return value

def digits(value, base):
    result = []
    for _ in range(base):
        value, digit = divmod(value, base)
        result.append(digit)
    assert value == 0
    return tuple(reversed(result))

def valid(value, base):
    return value < base**base and sorted(digits(value, base)) == list(range(base))

def fixed(base):
    p = base - 1
    x = evaluate(range(base), base)
    y = evaluate([0, *range(p, 0, -1)], base)
    assert p*p*x == base**base - p*p - p - 1
    assert p*p*y == (p*p-1)*base**p + 1
    return x, y

def main():
    for b in range(2, 9):
        x, y = fixed(b)
        predicted = {(t*x, t*y) for t in range(1,b+1) if gcd(t,b-1)==1}
        found = set()
        for permutation in permutations(range(b)):
            a = evaluate(permutation,b)
            v, rem = divmod(a*y,x)
            if rem == 0 and valid(v,b):
                found.add((a,v))
        assert found == predicted
    maxima = []
    first_rows = []
    for b in range(2, 101):
        x,y = fixed(b)
        row = []
        for t in range(1,b+1):
            assert valid(t*x,b) == valid(t*y,b) == (gcd(t,b-1)==1)
            if gcd(t,b-1)==1:
                for v in (t*x,t*y):
                    e,rem = divmod(evaluate(digits(v,b),10)-evaluate(range(b),10),9)
                    assert rem == 0
                    row.append(e)
        assert min(row) == 0
        highest = (evaluate(reversed(range(b)),10)-evaluate(range(b),10))//9
        assert max(row) == highest
        if maxima:
            assert maxima[-1]-1 in row
        maxima.append(highest)
        if b <= 8:
            first_rows += sorted(row)
    listed = [0,0,1,1,0,1,12,22,0,21,22,123,131,343,0,342,343,1234,2531,4664,
              0,1421,3242,4663,12345,58985,0,58984,58985,23456,497531,713306,
              0,137421,276842,436463,575884,713305,713306,1234567,1810675,2907844,4002993,6197531,8367627]
    corrected = listed[:24] + [4664] + listed[24:25] + [15633,26562,37531] + listed[25:29]
    corrected += [123456] + listed[30:43] + [5100162] + listed[43:]
    assert first_rows == corrected
    doubles = sorted(v for w in permutations(range(4)) if valid(2*(v:=evaluate(w,4)),4))
    assert doubles == [27,39,54,57,78,99,108,114]
    print('Exhaustive fixed-ratio classes through base 8, the six corrections to the 45 published entries, '
          'individual multiplier tests and both row endpoints through base 100, '
          'and the eight base-four doubles agree.')

if __name__ == '__main__':
    main()
