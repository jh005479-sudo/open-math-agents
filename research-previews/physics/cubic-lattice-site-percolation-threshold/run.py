"""Exact cubic site-percolation bounds; standard library only."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import comb
from pathlib import Path
from zipfile import ZipFile
import json
import sys

# Derived from Caleb Ashton's CC BY 4.0 numerical tables. See README.md.
CERTIFICATE = [
    [
        [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8164161685,-50658055160,122638520438,-137974911428,77932218662,-95689338655,202564383323,-173505118245,47260961691,-82917678331,164226585066,-74456750971,1005866473,-66530103781,72679648417,-2036496690,6455693379,-37005382391,12474821060,4006962931,10430914823,-9716037319,-565075157,-1532726474,4165832007,-1050314983,196157133,-1286739253,781962244,-151931093,331100814,-321870824,100076350,-77724357,99323473,-46713123,21454483,-28111585,20073873,-10062864,9694227,-8508352,5227543,-3815682,3117545,-2024043,1236649,-836507,513511,-272671,147071,-78952,36337,-14822,6079,-2293,634,-106,8],
        [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26067188236,-174525293276,464796667069,-594529734346,367557509235,-296331261332,683164646474,-759906769959,273200263524,-185428625727,537464268798,-394589135485,22918557010,-128637944568,261335437472,-64807054657,-13392875692,-87809970104,60776158650,10792533426,13170086516,-28224001297,1948484832,863217665,8314743809,-3270898469,-568959202,-1772736467,1551421451,-82357678,305848576,-488862836,124752047,-46633938,109386822,-46030602,2070110,-13497067,8932264,2196740,-997590,-547871,-898690,859934,-180395,164295,-173825,40642,1750,6753,1517,-7516,4647,-2261,1563,-875,290,-52,4],
        [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6516797059,-39762817684,94228636075,-102687570555,55457762346,-71508809742,150993325031,-123235785731,30229910122,-62368458619,118960054542,-48777225263,609362296,-50729063595,50269355249,69169841,6996851067,-27032554601,7675341502,2093954035,8411869217,-6473536498,-473162620,-1584763670,2934056579,-563505554,255729754,-976233050,482406514,-112371793,279599768,-225005667,65412680,-68455474,73525043,-26336210,11115948,-15202809,6389535,280166,797868,-518800,-855241,645956,-233508,287082,-239095,102044,-56110,41660,-18469,5784,-2954,1311,-122,-114,40,-4],
        [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20803859169,-137121440960,358068215928,-444976644056,261738752647,-214657627408,508412559512,-545114121624,175696801287,-131163069086,389934526610,-266069947085,4447882852,-96714930732,181533762402,-35242826235,-8324844858,-63969495332,37647780007,9264346495,11078572325,-18485178986,-278667868,159734648,5747607442,-1507186179,-520944398,-1297391305,857843847,69740476,226377825,-300211924,37122991,-26764582,70932356,-18646086,-3776802,-7468614,2561941,4092086,-2020205,882343,-1599648,1204034,-579126,428552,-315436,164723,-88250,54612,-29315,13953,-6635,2936,-1168,430,-128,24,-2]
    ],
    [
        [0,1,6,30,126,534,1818,6710,24422,89298,321702,1168274,4188702,202229,43223281,64089269,360914338,1214995264,-30238479636,100177117144,-128765299519,61630700157,-46999273094,149170186706,-150288060560,29058960200,-36512934498,117145871320,-60793502342,-6550333070,-36292034548,48726528013,-2307790928,1626748670,-20687579460,7339028971,2025135303,5294102856,-4616567567,-241228441,-852098640,1741069241,-331652783,114931252,-495481781,230180005,-41885451,121448162,-94764880,26227849,-29471373,31082182,-12830042,7689405,-8672220,4935027,-2297811,2124558,-1506989,709191,-459640,337380,-169002,77748,-46405,23683,-8731,3170,-1306,444,-110,20,-2],
        [0,1,6,30,126,534,1818,6710,24422,89298,321702,1168274,4188702,-5909314,47968463,41550346,307013346,991887298,-23959209284,77408624384,-95935090131,42210227110,-33565168652,110847388022,-106061140894,15441958966,-26243195789,83792296407,-38610989170,-6682699964,-26652454522,32317531354,684142526,1544464874,-14125001336,3654651287,1659837047,3752479540,-2608946196,-508783177,-606568517,1034614889,-36601631,44526232,-299816652,83714510,3499616,68187782,-39745162,73494,-11263415,12058179,-985643,777423,-2617999,722403,23273,487463,-361039,91798,-106622,110566,-51843,24436,-18168,9777,-3474,1276,-542,166,-28,2]
    ]
]

TYPED = "0bf5c660dd90a21ab612dcc950c9a479658ea50808d3484702e8bb0dc1d40df0"
UNTYPED = "5695bd4ccb18bc13bfd4d7d04af9a5e4b2061c23a9dcf44c09540a1a581364ff"
TYPES = [(j,k) for j in range(6) for k in range(6) if k != (j ^ 1)]
PICKS = (5,28)
P = Q(2759117,10000000)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check_digest(path, expected):
    h = sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1048576), b""):
            h.update(block)
    require(h.hexdigest() == expected, "incorrect source-archive SHA-256")


def add_factor(poly, step, power):
    out = Counter()
    for j in range(power+1):
        weight = (-1)**j * comb(power,j)
        for degree, count in poly.items():
            out[degree + step*j] += count * weight
    return out


def expand(terms):
    out = Counter()
    for (power, f, pairs, triples), count in terms.items():
        monomial = {power: count}
        for step, exponent in ((1,f),(2,pairs),(3,triples)):
            monomial = add_factor(monomial,step,exponent)
        out.update(monomial)
    return [out[k] for k in range(max(k for k in out if out[k])+1)]


def rebuild(typed_path, untyped_path):
    """Stream pinned text tables without loading or executing their source code."""
    check_digest(typed_path,TYPED)
    check_digest(untyped_path,UNTYPED)
    matrix = [[Counter() for _ in range(2)] for _ in range(2)]
    local = [Counter() for _ in range(2)]
    # Exact open-simple-path overcounts for depths one to three on the full lattice.
    for row in local:
        row.update({(1,0,0,0):1, (2,0,0,0):6,
                    (3,0,0,0):30, (4,0,0,0):126})
    # The cavity intrinsic ball of radius 11 lies in the unrestricted intrinsic
    # ball of radius 11. Bound the latter by its canonical geodesic prefixes.
    with ZipFile(untyped_path) as archive:
        for n in range(3,11):
            member = f"z3-site-lower-bound-0.263376/object/outputs/small/p{n:02d}.txt"
            lines = archive.read(member).decode("ascii").splitlines()
            fields = next(x for x in lines if x.startswith(f"EXT {n} ")).split()[2:]
            for field in fields:
                closed, count = map(int, field.split(":"))
                for row in local:
                    row[n+2,closed,0,0] += count
    with ZipFile(typed_path) as archive:
        for n in range(11,17):
            member = f"z3-site-lower-bound-0.275908/object/tables/sc_{n}_K3.txt"
            with archive.open(member) as table:
                require(next(table).strip() == f"KILLERS sc N={n} MAXSIZE=3 ntypes=30".encode(), "bad table header")
                found_footer = False
                for line in table:
                    if line.startswith(b"END "):
                        found_footer = True
                        break
                    first = int(line.split(None,1)[0])
                    if first not in PICKS:
                        continue
                    i,j,f,a,b,zero,count = map(int,line.split())
                    require(zero == 0 and count > 0, "bad row")
                    u = PICKS.index(i)
                    v = int(TYPES[j][0] != TYPES[j][1])
                    if n == 16:
                        matrix[u][v][17,f,a,b] += count
                    else:
                        local[u][n+2,f,a,b] += count
                require(found_footer, "missing table footer")
    return [[expand(poly) for row in matrix for poly in row],
            [expand(poly) for poly in local]]


def evaluate(poly, x):
    result = 0
    for coefficient in reversed(poly):
        result = x * result + coefficient
    return result


def values(p):
    a,b,c,d = [evaluate(poly,p) for poly in CERTIFICATE[0]]
    l0,l1 = [evaluate(poly,p) for poly in CERTIFICATE[1]]
    return a,b,c,d,l0,l1


def column_ratio(p,w):
    a,b,c,d,_,_ = values(p)
    require(min(a,b,c,d)>0 and w>0, "invalid positive matrix/witness")
    return max(a+b*w, c/w+d)


def susceptibility(p):
    a,b,c,d,l0,l1 = values(p)
    delta = (1-a)*(1-d)-b*c
    require(1>a and 1>d and delta>0 and min(l0,l1)>0, "no positive resolvent")
    u = ((1-d)*l0+b*l1) / delta
    v = (c*l0+(1-a)*l1) / delta
    return p+6*p*p+p*p*(6*u+24*v)


def main():
    if len(sys.argv)>1:
        require(len(sys.argv)==4 and sys.argv[1]=="--rebuild", "usage: run.py [--rebuild typed.zip untyped.zip]")
        rebuilt = rebuild(Path(sys.argv[2]),Path(sys.argv[3]))
        require(rebuilt == CERTIFICATE, "compact data differ from pinned source")
        print("Rebuilt all six polynomials from pinned archives.")
    require(column_ratio(P,Q(827273441,10**9)) < Q(99999885,10**8),"endpoint witness failed")
    # Lower log bounds use the first four positive terms of the atanh series.
    # p, second positive coordinate scaled by 10^9, decay-rate floor, chi ceiling.
    for p,w,mass,upper in [
        ('.25', 823866624, '.0838', '301/25'),
        ('.26', 825160908, '.050', '543/25'),
        ('.27', 826480813, '.0182', '321/5'),
        ('.275', 827150596, '.00278', '21729/50'),
        ('.2759', 827271864, '.0000357', '34055'),
        ('.2759117', 827273441, '.000000067', '17966178')
    ]:
        p,mass,upper = map(Q,(p,mass,upper))
        rho = column_ratio(p,Q(w,10**9))
        z = (1-rho)/(1+rho)
        require(0<rho<1 and 2*(z+z**3/3+z**5/5+z**7/7)>17*mass, "rate check failed")
        require(susceptibility(p)<upper, "susceptibility check failed")
        print("p",str(p),"exponential rate >",str(mass),"susceptibility <",str(upper))
    print(json.dumps({"interval":[str(P),"1/2"]}))


if __name__ == "__main__":
    main()
