"""Build kernel-checkable modules. No predicates about the produced tables are assumed."""
from pathlib import Path
import json
from hashlib import sha256

import sys
work=Path(sys.argv[1]).resolve()
out=work/'modules'
out.mkdir(exist_ok=True)
rows=[json.loads(s) for s in (work/'colors.jsonl').read_text().splitlines()]
assert [g['r'] for g in rows]==list(range(379))+list(range(757,3659))
block=256
batch=8

def emit_row(g):
    r=g['r']
    ns='A057905Checked'+str(r)
    lines=[f'namespace {ns}',f'def table : ColorTable := ⟨'+','.join(str(g[k]) for k in ('a','b','c','d','low','high'))+'⟩']
    pieces=[]
    for j,lo in enumerate(range(0,6488,block)):
        hi=min(lo+block,6488)
        lines.extend([f'private theorem c{j} : every (colorTest table {r}) {lo} {hi-lo} = true := by decide +kernel',
                      f'private theorem b{j} {{x : ℕ}} (h : {lo}≤x) (k : x<{hi}) : colorTest table {r} x = true := every_sound c{j} h k'])
        pieces.append((lo,hi,f'b{j}'))
    while len(pieces)>1:
        new=[]
        for i in range(0,len(pieces),2):
            if i+1==len(pieces):
                new.append(pieces[i]);break
            lo,m,a=pieces[i]; mid,hi,b=pieces[i+1];assert m==mid
            name=f'from{lo}to{hi}'
            lines.extend([f'private theorem {name} {{x : ℕ}} (h : {lo}≤x) (k : x<{hi}) : colorTest table {r} x = true := by',
                          f'  by_cases v : x<{mid}',f'  · exact {a} h v',f'  · exact {b} (by omega) k'])
            new.append((lo,hi,name))
        pieces=new
    lines.extend([f'theorem clear : ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g {r} x.val = true :=',
                  f'  ⟨table,fun x => {pieces[0][2]} (Nat.zero_le _) x.isLt⟩',f'end {ns}',''])
    return lines

names=[]
for off in range(0,len(rows),batch):
    name=f'A057905ColorM{off//batch:03d}'
    names.append(name)
    lines=['import A057905Colors','open A057905Ternary','set_option maxHeartbeats 5000000','set_option maxRecDepth 16384','']
    for row in rows[off:off+batch]:lines.extend(emit_row(row))
    lines.append(f'#print axioms A057905Checked{rows[min(len(rows)-1,off+batch-1)]["r"]}.clear')
    (out/(name+'.lean')).write_text('\n'.join(lines)+'\n')
(out/'manifest.json').write_text(json.dumps(dict(modules=names,classes=len(rows),indices=6488,
                                                  table_sha256=sha256((work/'colors.jsonl').read_bytes()).hexdigest(),
                                                  class_batch=batch,bit_test_block=block))+'\n')
print(len(rows),'classes in',len(names),'modules')
