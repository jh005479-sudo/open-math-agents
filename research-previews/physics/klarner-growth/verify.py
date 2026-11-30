"""Verify a rational upper bound for the growth constant of fixed polyominoes."""
import base64
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from graphlib import TopologicalSorter
import hashlib
from itertools import product
import json
import zlib

M = 13
H = 9
UPPER = "4.29434"
SCALE = 10**14

# EXTERNAL DATA LOADER
import argparse
import gzip
from pathlib import Path


SOURCE_SHA256 = '921fcaac5e43f69b2fceb311146215e5aa01d5492e00045c78fc5354a72675f2'
SOURCE_BYTES = 216746


def read_inputs(path):
    if path.stat().st_size != SOURCE_BYTES:
        raise ValueError("wrong upstream file size")
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA256:
        raise ValueError("wrong upstream file SHA-256")
    from io import BytesIO
    with gzip.GzipFile(fileobj=BytesIO(raw)) as handle:
        data = handle.read(2_500_001)
    if len(data) > 2_500_000:
        raise ValueError("upstream certificate exceeds decompression limit")
    text = data.decode()
    del data, raw
    overlay_path = Path(__file__).with_name('overlay.json')
    if overlay_path.stat().st_size > 100_000:
        raise ValueError("oversized numerical overlay")
    overlay = json.loads(overlay_path.read_bytes())
    if (overlay['target'], overlay['state_degree'], overlay['factor_degree'], overlay['scale']) != (UPPER, M, H, SCALE):
        raise ValueError("overlay parameters disagree")
    if len(overlay['changes']) != 411:
        raise ValueError("incomplete geometric overlay")
    edits = {}
    for state, branch, slot, target in overlay['changes']:
        branch_edits = edits.setdefault(state, {})
        if (branch,slot) in branch_edits:
            raise ValueError("duplicate geometric edit")
        branch_edits[(branch,slot)] = target

    # The file hash identifies the precise schema. Decode one pattern or
    # derivation tree at a time, so the original and adapted full trees
    # never need to coexist in memory.
    decoder = json.JSONDecoder()
    def whitespace(i):
        while i < len(text) and text[i].isspace():
            i += 1
        return i
    def fields(i, consume):
        if text[i] != '{':
            raise ValueError("expected an upstream object")
        i = whitespace(i+1)
        while text[i] != '}':
            key, i = decoder.raw_decode(text,i)
            i = whitespace(i)
            if not isinstance(key,str) or text[i] != ':':
                raise ValueError("invalid upstream object field")
            i = whitespace(consume(key,whitespace(i+1)))
            if text[i] == '}':
                break
            if text[i] != ',':
                raise ValueError("invalid upstream object separator")
            i = whitespace(i+1)
        return i+1

    keys, specification, trees = [], [], []
    index = {}
    goal = None
    def pattern(key, i):
        value, i = decoder.raw_decode(text,i)
        index[key] = len(keys)
        keys.append(key)
        specification.append([value['occ'],value['forb']])
        trees.append(None)
        return i
    def encode(node):
        kind = node['rule']
        if kind == 'split':
            return [0, node['at'], encode(node['empty']), encode(node['full'])]
        if kind == 'closed':
            return [1]
        if kind == 'relax':
            return [2, index[node['to']]]
        if kind == 'peel':
            return [3, node['block'], encode(node['then'])]
        if kind == 'cut':
            return [4, node.get('block', []), node['groups'], node['assign'],
                    [index[key] for key in node['parts']]]
        raise ValueError("unknown upstream rule")
    def derivation(key, i):
        tree, i = decoder.raw_decode(text,i)
        for (branch,slot),target in edits.pop(key,{}).items():
            node = tree
            for step in branch:
                node = node[{'e':'empty','f':'full','p':'then'}[step]]
            if slot == -1 and node['rule'] == 'relax':
                node['to'] = target
            elif node['rule'] == 'cut' and 0 <= slot < len(node['parts']):
                node['parts'][slot] = target
            else:
                raise ValueError("edit does not identify a relaxed component")
        trees[index[key]] = encode(tree)
        return i
    def top(key,i):
        nonlocal goal
        if key == 'patterns':
            return fields(i,pattern)
        if key == 'derivations':
            return fields(i,derivation)
        obj, i = decoder.raw_decode(text,i)
        if key == 'goal':
            goal = obj
        return i
    end = fields(whitespace(0), top)
    if whitespace(end) != len(text) or edits or None in trees:
        raise ValueError("incomplete upstream decomposition or unused edits")
    if set(overlay['supersolution']) != set(keys):
        raise ValueError("incomplete rational supersolution")
    values = [overlay['supersolution'][key] for key in keys]
    if not all(type(n) is int and n >= 0 for n in values):
        raise ValueError("invalid rational numerator")
    return specification, trees, index[goal], values


def write_standalone(path, bundle):
    """Pack locally supplied data for an offline run without downloading anything."""
    data = json.dumps(bundle, separators=(',', ':')).encode()
    compressed = zlib.compress(data, 9)
    blocks = base64.b85encode(compressed).decode()
    payload = '\n'.join('    ' + repr(blocks[i:i+100].encode()) for i in range(0,len(blocks),100))
    program = Path(__file__).read_text()
    common = program.split('# GEOMETRIC CHECKER\n', 1)[1].split('# LOCAL ENTRY POINT\n', 1)[0]
    headers = program.split('# EXTERNAL DATA LOADER\n', 1)[0]
    loader = (
        'PAYLOAD = (\n' + payload + '\n)\n'
        'def unpack():\n'
        '    raw = base64.b85decode(PAYLOAD)\n'
        '    require(hashlib.sha256(raw).hexdigest() == ' + repr(hashlib.sha256(compressed).hexdigest()) + ', "certificate checksum")\n'
        '    decoder = zlib.decompressobj()\n'
        '    data = decoder.decompress(raw, 3_000_001)\n'
        '    require(len(data) <= 3_000_000 and decoder.eof and not decoder.unused_data, "payload size")\n'
        '    return json.loads(data)\n'
    )
    # Exclusive creation keeps an existing result or source file intact.
    with path.open('x') as handle:
        handle.write(headers + loader + '\n' + common + '\nif __name__ == "__main__":\n    verify(unpack())\n')


# GEOMETRIC CHECKER
def require(test, message):
    if not test:
        raise ValueError(message)


def unpack():
    raw = base64.b85decode(PAYLOAD)
    require(hashlib.sha256(raw).hexdigest() == DIGEST, "certificate checksum")
    inflater = zlib.decompressobj()
    data = inflater.decompress(raw, 3_000_001)
    require(len(data) <= 3_000_000 and inflater.eof and not inflater.unused_data,
            "malformed certificate")
    return json.loads(data)


def adjacent(points):
    return frozenset((x + dx, y + dy) for x, y in points
                     for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1))) - points


def connected(points):
    if not points:
        return False
    seen = {next(iter(points))}
    while True:
        more = (adjacent(seen) & points) - seen
        if not more:
            return len(seen) == len(points)
        seen.update(more)


def transformed(points, swap, sx, sy):
    return [(sx*y, sy*x) if swap else (sx*x, sy*y) for x, y in points]


def pointset(values):
    return frozenset(map(tuple, values))


def normalized(occupied, forbidden, degree):
    """Find a common key for equivalent finite enumeration problems."""
    forbidden = {p for p in forbidden
                 if min(abs(p[0]-x) + abs(p[1]-y) for x, y in occupied)
                 <= degree-len(occupied)}
    variants = []
    for swap, sx, sy in product((False, True), (-1, 1), (-1, 1)):
        occ = sorted(transformed(occupied, swap, sx, sy))
        dx, dy = occ[0]
        variants.append((tuple((x-dx, y-dy) for x, y in occ),
                         tuple(sorted((x-dx, y-dy)
                                      for x, y in transformed(forbidden, swap, sx, sy)))))
    occupied, forbidden = min(variants)
    return (bytes(c+32 for p in occupied for c in p),
            bytes(c+32 for p in forbidden for c in p))


@lru_cache(None)
def count_prefix(geometry, degree):
    def decode(raw):
        return [(raw[j]-32, raw[j+1]-32) for j in range(0,len(raw),2)]
    occupied, forbidden = map(decode, geometry)
    counts = [0] * (degree + 1)
    if len(occupied) > degree:
        return tuple(counts)
    if len(occupied) == degree:
        counts[degree] = 1
        return tuple(counts)
    side = 2*degree + 30
    offset = degree + 14
    require(all(1 <= n+offset < side-1 for p in forbidden for n in p),
            "forbidden cell falls outside bit board")
    reach = degree - len(occupied)
    require(all(reach+1 <= n+offset < side-reach-1 for p in occupied for n in p),
            "bit board has insufficient enumeration margin")
    def mask(cells):
        return sum(1 << ((y+offset)*side+x+offset) for x, y in cells)
    occ = mask(occupied)
    forb = mask(forbidden)
    front = ((occ << side) | (occ >> side) | (occ << 1) | (occ >> 1)) & ~(occ | forb)
    neighbors = board_neighbors(side)
    def visit(n, available, seen):
        counts[n] += 1
        if n == degree-1:
            counts[n+1] += available.bit_count()
            return
        while available:
            site = available & -available
            available -= site
            extra = neighbors[site.bit_length()-1] & ~seen
            visit(n+1, available | extra, seen | extra)
    visit(len(occupied), front, occ | forb | front)
    return tuple(counts)


@lru_cache(None)
def board_neighbors(side):
    neighbors = [0] * (side*side)
    for y in range(1, side-1):
        for x in range(1, side-1):
            i = y*side+x
            neighbors[i] = sum(1 << (i+d) for d in (1, -1, side, -side))
    return neighbors


def geometry_and_rules(specification, terms):
    occ = [pointset(t[0]) for t in specification]
    forb = [pointset(t[1]) for t in specification]
    require(all(not (o & f) and connected(o) for o, f in zip(occ, forb)),
            "invalid source pattern")
    @lru_cache(None)
    def symmetries(j):
        variants = []
        for swap, sx, sy in product((False, True), (-1, 1), (-1, 1)):
            o = transformed(occ[j], swap, sx, sy)
            x0, y0 = o[0]
            f = transformed(forb[j], swap, sx, sy)
            variants.append(([(x-x0, y-y0) for x,y in o],
                             [(x-x0, y-y0) for x,y in f]))
        return variants
    @lru_cache(128)
    def factor(j, o, f):
        require(0 <= j < len(occ) and connected(o), "bad relaxed type or core")
        valid = any(all((x+a,y+b) in o for x,y in so)
                    and all((x+a,y+b) in f for x,y in sf)
                    for so,sf in symmetries(j) for a,b in o)
        require(valid, "no rigid embedding into the relaxed type")
        geom = normalized(o, f, H)
        return j, count_prefix(geom, H)
    def walk(node, o, f, shift, row):
        require(bool(o) and not (f & o), "invalid occupied core")
        rule = node[0]
        if rule == 0:
            site = tuple(node[1])
            require(site not in o|f, "split already decided")
            walk(node[2], o, f|{site}, shift, row)
            walk(node[3], o|{site}, f, shift, row)
        elif rule == 1:
            require(adjacent(o) <= f, "closed pattern has a free neighbor")
            row[(shift+len(o), ())] += 1
        elif rule == 2:
            row[(shift, (factor(node[1], o, f),))] += 1
        else:
            block = pointset(node[1])
            rest = o - block
            require(block <= o and adjacent(block) <= o|f|adjacent(rest),
                    "a peeled vertex can strand a component")
            if rule == 3:
                require(connected(rest), "disconnected peel remainder")
                walk(node[2], rest, f|block, shift+len(block), row)
            else:
                require(rule == 4, "unknown decomposition operation")
                groups = [pointset(g) for g in node[2]]
                require(bool(groups) and all(map(connected, groups))
                        and frozenset().union(*groups) == rest
                        and sum(map(len, groups)) == len(rest), "invalid core partition")
                assign = {tuple(p): i for p,i in node[3]}
                require(len(assign) == len(node[3]), "duplicate attachment assignment")
                for p, i in assign.items():
                    require(0 <= i < len(groups) and p not in o|f
                            and p in adjacent(groups[i]), "invalid attachment")
                require(len(groups) == len(node[4]), "wrong number of factors")
                word = []
                for i, (group, j) in enumerate(zip(groups, node[4])):
                    excluded = f|(o-group)|{p for p,owner in assign.items() if owner != i}
                    word.append(factor(j, group, excluded))
                row[(shift+len(block), tuple(word))] += 1
    rows = []
    for i, tree in enumerate(terms):
        row = Counter()
        walk(tree, occ[i], forb[i], 0, row)
        rows.append(row)
        terms[i] = None
    factor.cache_clear()
    symmetries.cache_clear()
    count_prefix.cache_clear()
    return occ, forb, rows


def verify(bundle):
    specification, trees, root, numerators = bundle
    require(len(specification) == len(trees) == len(numerators) == 1186,
            "incomplete recurrence")
    occ, forb, rows = geometry_and_rules(specification, trees)
    trees.clear()
    specification.clear()
    require(occ[root] == {(0,0)} and forb[root] == {(-1,-1),(-1,0),(-1,1),(0,-1)},
            "root type cannot cover all fixed polyominoes")
    graph = {i: {w[0][0] for s,w in row if s==0 and len(w)==1}
             for i,row in enumerate(rows)}
    require(len(list(TopologicalSorter(graph).static_order())) == len(rows),
            "cyclic dependency at the same size")
    prefix = [count_prefix(normalized(o, f, M), M) for o, f in zip(occ, forb)]
    z = Fraction(1, 1) / Fraction(UPPER)
    powers = [z**i for i in range(max(M, max(s for row in rows for s,w in row))+1)]
    values = [Fraction(n, SCALE) for n in numerators]
    @lru_cache(None)
    def factor_value(factor):
        j, small = factor
        removed = [prefix[j][k]-small[k] for k in range(H+1)]
        require(min(removed)>=0, "invalid finite relaxation difference")
        return values[j] - sum(d*q for d,q in zip(removed,powers))
    @lru_cache(None)
    def coefficient(word, n):
        if n < 0:
            return 0
        if not word:
            return int(n == 0)
        j, small = word[0]
        def first(t):
            return small[t] if t <= H else prefix[j][t]
        if len(word) == 1:
            return first(n)
        return sum(first(k)*coefficient(word[1:],n-k) for k in range(1,n))
    for i,row in enumerate(rows):
        coefficient.cache_clear()
        require(values[i] >= sum(p*q for p,q in zip(prefix[i],powers)),
                "supersolution misses the enumerated prefix")
        raw_value = 0
        for (shift, word), mult in row.items():
            value = mult*powers[shift]
            for fac in word:
                value *= factor_value(fac)
            raw_value += value
        slack = [sum(mult*coefficient(word,n-shift) for (shift,word),mult in row.items())
                 -prefix[i][n] for n in range(M+1)]
        require(min(slack) >= 0, "invalid parent relaxation difference")
        require(values[i] >= raw_value - sum(d*q for d,q in zip(slack,powers)),
                "rational supersolution inequality failed")
    print(json.dumps({"interval": ["4.00253", UPPER]}))


# LOCAL ENTRY POINT
if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="original Épi certificate.json.gz at the published SHA-256")
    parser.add_argument("--pack", type=Path, help="write a new standalone offline verifier using the supplied data")
    args = parser.parse_args()
    bundle = read_inputs(args.source)
    if args.pack:
        write_standalone(args.pack, bundle)
    else:
        verify(bundle)
