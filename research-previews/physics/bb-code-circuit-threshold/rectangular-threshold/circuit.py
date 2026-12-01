"""Infinite-lattice, exact Pauli propagation for the depth-eight Gross check circuit."""
from itertools import product

X, L, R, Z = "XLRZ"
A1, A2, A3 = (3,0), (0,1), (0,2)
B1, B2, B3 = (0,3), (1,0), (2,0)

# A gate maps (control,i) to (target,i+shift); each pattern is translated
# over all cells. Moving Z initialization to just before its next use leaves
# both the circuit and the independent fault law unchanged.
LAYERS = [
    [("init",Z)],
    [("init",X), ("gate",R,Z,A1), ("idle",L)],
    [("gate",X,L,A2), ("gate",R,Z,A3)],
    [("gate",X,R,B2), ("gate",L,Z,B1)],
    [("gate",X,R,B1), ("gate",L,Z,B2)],
    [("gate",X,R,B3), ("gate",L,Z,B3)],
    [("gate",X,L,A1), ("gate",R,Z,A2)],
    [("gate",X,L,A3), ("read",Z), ("idle",R)],
    [("read",X), ("idle",L), ("idle",R)]
]
LOCATIONS = [(r,i) for r,layer in enumerate(LAYERS) for i in range(len(layer))]


def toggle(items, key):
    items.symmetric_difference_update([key])


def step(layer, xp, zp):
    for op in layer:
        if op[0] != "gate":
            continue
        _,control,target,(dx,dy) = op
        xp ^= {(target,x+dx,y+dy) for t,x,y in xp if t==control}
        zp ^= {(control,x-dx,y-dy) for t,x,y in zp if t==target}


def apply_fault(op, value, xp, zp, bits):
    kind,t = op[:2]
    if kind=="read":
        toggle(bits,(t,0,0))
        return
    if kind=="init":
        toggle(zp if t==X else xp,(t,0,0))
        return
    qubits=[(t,0,0)]
    if kind=="gate":
        u,(dx,dy)=op[2:]
        qubits.append((u,dx,dy))
    for qubit,(xx,zz) in zip(qubits,value):
        if xx:
            toggle(xp,qubit)
        if zz:
            toggle(zp,qubit)


def run_cycle(initial=((),()), location=None, fault=None):
    xp,zp=map(set,initial)
    bits=set()
    for row,layer in enumerate(LAYERS):
        step(layer,xp,zp)
        for i,op in enumerate(layer):
            kind,t=op[:2]
            if kind=="init":
                assert all(q[0]!=t for q in xp|zp)
            if kind=="read":
                bits ^= {q for q in (zp if t==X else xp) if q[0]==t}
                xp={q for q in xp if q[0]!=t}
                zp={q for q in zp if q[0]!=t}
            if (row,i)==location:
                apply_fault(op,fault,xp,zp,bits)
    assert all(q[0] in (L,R) for q in xp|zp)
    return (xp,zp),bits


def ideal_syndrome(xp,zp):
    bits=set()
    for t,x,y in xp:
        for dx,dy in ((B1,B2,B3) if t==L else (A1,A2,A3)):
            toggle(bits,(Z,x+dx,y+dy))
    for t,x,y in zp:
        for dx,dy in ((A1,A2,A3) if t==L else (B1,B2,B3)):
            toggle(bits,(X,x-dx,y-dy))
    return bits


def equivalent_components(component, pauli):
    yield component
    templates=([(L,a,b) for a,b in (A1,A2,A3)]+[(R,a,b) for a,b in (B1,B2,B3)]
               if pauli=="X" else
               [(L,-a,-b) for a,b in (B1,B2,B3)]+[(R,-a,-b) for a,b in (A1,A2,A3)])
    anchors={(x-a,y-b) for t,x,y in component for u,a,b in templates if u==t}
    for xx,yy in anchors:
        yield component ^ {(t,xx+a,yy+b) for t,a,b in templates}


def values(op):
    if op[0] in ("init","read"):
        yield None
        return
    for v in product(((0,0),(0,1),(1,0),(1,1)),repeat=2 if op[0]=="gate" else 1):
        if any(x or z for x,z in v):
            yield v


def reflected_strings():
    # CSS polynomials use positive offsets. In the extraction circuit a Z
    # error is tested at data position minus each of its check offsets.
    # Swap axes AND data components when the first circumference is shorter.
    examples=0
    for n,m in ((6,3),(9,6),(12,9),(15,12),(3,6),(6,9),(9,12),(12,15)):
        short,long=sorted((n,m))
        for place in range(0,long-1,2):
            word=set()
            for j in range(0,short,3):
                for block,dx in ((L,0),(R,0),(R,1)):
                    for dy in (0,1):
                        x,y=place+dx,j+dy
                        name=block
                        if n<m:
                            x,y=y,x
                            name=R if block==L else L
                        toggle(word,(name,(-x)%n,(-y)%m))
            assert len(word)==2*short
            actual,readouts=run_cycle((set(),word))
            assert actual==(set(),word) and readouts==ideal_syndrome(set(),word)
            periodic=set()
            for kind,x,y in readouts:
                toggle(periodic,(kind,x%n,y%m))
            assert not periodic
            examples+=1
    return examples


def certificate():
    masks=[]
    max_weight=0
    max_reduced=0
    fault_types=0
    for row,i in LOCATIONS:
        group=set()
        for value in values(LAYERS[row][i]):
            output,now=run_cycle(location=(row,i),fault=value)
            actual_next,later=run_cycle(output)
            assert actual_next==output and later==ideal_syndrome(*output)
            for time,syndrome in enumerate((now,now^later)):
                group.update((time,t,x,y) for t,x,y in syndrome)
            max_weight=max(max_weight,len(output[0]|output[1]))
            least=min(len(a|b) for a in equivalent_components(output[0],"X")
                              for b in equivalent_components(output[1],"Z"))
            max_reduced=max(max_reduced,least)
            fault_types+=1
        masks.append(group)
    degrees=[]
    for i,left in enumerate(masks):
        neighbors=set()
        for j,right in enumerate(masks):
            for a,s,x,y in left:
                for b,t,xx,yy in right:
                    if s==t:
                        neighbors.add((j,a-b,x-xx,y-yy))
        neighbors.discard((i,0,0,0))
        degrees.append(len(neighbors))
    return fault_types,max_weight,max_reduced,degrees


if __name__=="__main__":
    count,weight,reduced,degrees=certificate()
    assert (len(LOCATIONS),count,weight,reduced,max(degrees))==(20,196,6,3,520)
    print('Location templates, elementary fault types and maximum final data weight:',
          len(LOCATIONS),count,weight)
    print('Maximum data weight modulo tested stabilizers:',reduced)
    print('Detector-intersection degrees:',degrees)
    print('Maximum degree:',max(degrees))
    translations=reflected_strings()
    assert translations==40
    print('Reflected logical translates with zero circuit syndrome:',translations)
