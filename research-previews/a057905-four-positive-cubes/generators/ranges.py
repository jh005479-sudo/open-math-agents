"""Combine the previously generated row lemmas into small batches of imports."""
from pathlib import Path
import json
import sys
d=Path(sys.argv[1]).resolve() / "range"
d.mkdir(exist_ok=True)
p=d.parent
m=json.loads((p/'modules/manifest.json').read_text())
count=len(m['modules']);assert count==411 and m['class_batch']==8
groups=[]
def combine(rows):
    lines=[]
    while len(rows)>1:
        merged=[]
        for i in range(0,len(rows),2):
            if i+1==len(rows):
                merged.append(rows[i]);break
            lo,mid,left=rows[i];mid2,hi,right=rows[i+1];assert mid==mid2
            name=f'cover{lo}To{hi}'
            lines.extend([f'theorem {name} (i : ℕ) (lo : {lo} ≤ i) (hi : i < {hi}) :',
                '    ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g (if i ≤ 378 then (i:ℤ) else (i:ℤ)+378) x.val=true := by',
                f'  by_cases cut : i < {mid}',f'  · exact {left} i lo cut',f'  · exact {right} i (by omega) hi',''])
            merged.append((lo,hi,name))
        rows=merged
    return lines,rows[0]
for off in range(0,count,32):
    end=min(count,off+32)
    dest=f'A057905Range{off//32:02d}'
    lines=['import '+k for k in m['modules'][off:end]]+['','open A057905Ternary','namespace A057905Batch','']
    leaves=[]
    for i in range(off,end):
        leaf=(p/'joins'/f'A057905Join{i:03d}.lean').read_text().splitlines()
        assert leaf[0]=='import '+m['modules'][i]
        lines.extend(leaf[4:-1]+[''])
        leaves.append((i*8,min(i*8+8,3281),f'group{i}'))
    branch,root=combine(leaves)
    (d/(dest+'.lean')).write_text('\n'.join(lines+branch+['end A057905Batch',''])+'\n')
    groups.append((dest,off,end,*root))
branch,root=combine([tuple(g[3:]) for g in groups]);assert tuple(root[:2])==(0,3281)
tail=(p/'joins/A057905FormalEndpoint.lean').read_text().split('theorem all_classes',1)[1]
tail=tail.replace('span0to3281',root[2]).replace('A057905Aggregate','A057905Batch')
name='A057905GroupedEndpoint'
s='\n'.join(['import '+g[0] for g in groups]+['import OMAReductions.R_oeis_a057905_R1','','open A057905Ternary','namespace A057905Batch','']+branch)
(d/(name+'.lean')).write_text(s+'\ntheorem all_classes'+tail)
(d/'manifest.json').write_text(json.dumps(dict(groups=groups,final=name))+'\n')
print('Wrote',len(groups),'groups and one final implication.')
