"""An integer certificate for subcritical nearest-neighbor bond percolation on Z^3."""
from array import array
from fractions import Fraction as F
import json


DEPTH = 9
STRIDES = (1,-1,64,-64,4096,-4096)
BOND = F(138,625)
UNIT = 10**14


def normalize(word):
    """Identify words under signed permutations of the three axes."""
    assigned = {}
    value = 0
    for letter in word:
        axis,sign = divmod(letter,2)
        if axis not in assigned:
            assigned[axis] = 2*len(assigned)+sign
        value = 6*value + (assigned[axis]^sign)
    return value


def unpack(code, length):
    word = [0]*length
    for i in range(length-1,-1,-1):
        code,word[i] = divmod(code,6)
    return word


def positions(word):
    path = [0]
    for d in word:
        path.append(path[-1]+STRIDES[d])
    return path


def extensions(path):
    return [(d,path[-1]+s) for d,s in enumerate(STRIDES) if path[-1]+s not in path]


def axis_preference(word, start, alternative):
    """-1 means the alternative first axis wins, +1 the actual one, 0 unresolved."""
    actual = word[start]//2
    other = STRIDES.index(alternative)//2
    for step in reversed(word[:start]):
        axis = step//2
        if axis == actual:
            return 1
        if axis == other:
            return -1
    return 0


def signature(word,path):
    # A ten-step window indexed 0..10. Newest point is 10, the latest interior point 9.
    short_count = sum(path[5]-path[i] in STRIDES for i in (0,2,8,10))
    long_count = sum(path[10]-path[i] in STRIDES for i in (1,3))
    factors = []
    for step in STRIDES:
        x = path[9]+step
        if x in (path[8],path[10]):
            continue
        prior = [i for i in (1,3,5,7) if x-path[i] in STRIDES and x not in (path[i-1],path[i+1])]
        if not prior:
            continue
        def preference(i):
            return axis_preference(word,i,x-path[i])
        pairs = sum(i+2 in prior and preference(i)==1 for i in prior)
        newest = int(7 in prior and preference(7)!=-1)
        factors.append((len(prior),pairs,newest))
    return short_count,long_count,tuple(sorted(factors))


def matrices():
    states = [0]
    for length in range(DEPTH):
        following = set()
        for code in states:
            word = unpack(code,length)
            for d,_ in extensions(positions(word)):
                following.add(normalize(word+[d]))
        states = sorted(following)
    indices = {code:i for i,code in enumerate(states)}
    offsets,children,features = array('I',[0]),array('I'),array('H')
    lookup = {}
    for code in states:
        word = unpack(code,DEPTH)
        path = positions(word)
        for d,u in extensions(path):
            key = signature(word+[d],path+[u])
            if key not in lookup:
                lookup[key] = len(lookup)
            features.append(lookup[key])
            children.append(indices[normalize(word[1:]+[d])])
        offsets.append(len(children))
    odds = BOND/(1-BOND)
    fourth = (1+3*odds)/(1+4*odds)
    odd,even = [],[]
    for short,long,history in lookup:
        shared = BOND*fourth**long
        star = F(1)
        for k,e,t in history:
            star *= (1-BOND)*(1+odds*(1+t*odds)/(1+k*odds+e*odds**2))
        odd.append(ceiling(UNIT*shared*star))
        even.append(ceiling(UNIT*shared/(1+short*odds)))
    return offsets,children,features,odd,even


def ceiling(value):
    return -((-value.numerator)//value.denominator)


def apply(offsets,children,features,weights,h):
    result = []
    for lo,hi in zip(offsets,offsets[1:]):
        total = sum(weights[features[i]]*h[children[i]] for i in range(lo,hi))
        result.append(-((-total)//UNIT))
    return result


def main():
    offsets,children,features,odd,even = matrices()
    h = [UNIT]*(len(offsets)-1)
    for k in range(30):
        half = apply(offsets,children,features,even,h)
        next_h = apply(offsets,children,features,odd,half)
        if all(x<y for x,y in zip(next_h,h)):
            break
        h = next_h
    else:
        raise ArithmeticError('entrywise contraction not reached')
    assert min(h)>0
    print('states',len(h),'transitions',len(children),'signatures',len(odd),'iterations',k+1,
          'minimum decrease',min(y-x for x,y in zip(next_h,h)))
    print(json.dumps({'interval':[str(BOND),'0.347297']}))


if __name__=='__main__':
    main()
