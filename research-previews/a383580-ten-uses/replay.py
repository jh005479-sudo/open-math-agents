"""Replay the four-weight computation. Python 3 and a C++20 compiler suffice."""
import argparse
import itertools
import json
import math
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent

def reach(n, weights):
    points = {0}
    for _ in range(n):
        points |= {s+sign*w for s in points for w in weights for sign in (-1,1)}
    return points

def direct(n, weights):
    points = reach(n, weights)
    return next(i for i in itertools.count(1) if i not in points) - 1

def run_search(binary, n, target, cap, folded):
    last = cap//2 if folded else cap
    lines = subprocess.check_output([str(binary),str(n),str(target),str(cap),'0',str(last)],text=True).splitlines()
    if folded:
        count, number = map(int,lines[0].split())
        winners = [tuple(map(int,line.split())) for line in lines[1:]]
        assert number == len(winners)
        return count, number, (winners[0] if winners else ())
    fields = lines[0].split()
    assert fields[:6] == ['n',str(n),'target',str(target),'cap',str(cap)]
    return int(fields[7]), int(fields[9]), tuple(map(int,fields[10:]))

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ten',action='store_true',help='also run all 280,231,943,167 ten-use candidates across both methods')
    args=parser.parse_args()
    totals={}
    with tempfile.TemporaryDirectory() as tmp:
        build=Path(tmp)
        for folded,source in [(False,'bitset'),(True,'minimum-cost')]:
            binary=build/source
            subprocess.run(['c++','-std=c++20','-O3',str(HERE/(source+'.cpp')),'-o',str(binary)],check=True)
            for n,cap in [(2,7),(3,9),(4,9)]:
                tuples=[q for q in itertools.combinations_with_replacement(range(cap+1),4) if not folded or q[-2]+q[-1]<=cap]
                ranges=[direct(n,q) for q in tuples]
                for target in (3,8,17):
                    expected=[q for q,k in zip(tuples,ranges) if k>=target]
                    result=run_search(binary,n,target,cap,folded)
                    assert result==(len(tuples),len(expected),expected[0] if expected else ())
            for n,t,V,w in [(4,104,129,(1,5,34,47))]+([(10,2135,1561,(1,11,355,416))] if args.ten else []):
                count=2*math.comb(V//2+4,4) if folded else math.comb(V+4,4)
                found=run_search(binary,n,t,V,folded)
                assert found==(count,1,w),found
                assert direct(n,w)==t
                totals[source+str(n)]={'candidates':count,'winner':w,'first_missing':t+1}
    print(json.dumps(totals,indent=2))

if __name__=='__main__':
    main()
