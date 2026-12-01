from pathlib import Path
import json
from itertools import chain
import sys
w=Path(sys.argv[1]).resolve();out=w/'joins';out.mkdir(exist_ok=True)
mf=json.loads((w/'modules/manifest.json').read_text())
rs=list(range(379))+list(range(757,3659))
# Compile each collection after its imported modules are available. The final
# implication is closed by these named, independently kernel-checkable lemmas.
common=['open A057905Ternary','namespace A057905Aggregate','']
rows=[];names=[]
for ii,mod in enumerate(mf['modules']):
 lo=ii*mf['class_batch'];hi=min(lo+mf['class_batch'],len(rs))
 n=f'A057905Join{ii:03d}';names.append(n);v=f'group{ii}'
 lines=['import '+mod]+common+[f'theorem {v} (i : ℕ) (lo : {lo} ≤ i) (hi : i < {hi}) :',
     '    ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g (if i ≤ 378 then (i:ℤ) else (i:ℤ)+378) x.val=true := by',
     '  interval_cases i']
 lines.extend(f'  · exact A057905Checked{rs[j]}.clear' for j in range(lo,hi))
 lines+=['end A057905Aggregate','']
 (out/(n+'.lean')).write_text('\n'.join(lines));rows.append((lo,hi,v,n))
level=0
while len(rows)>1:
 new=[]
 for i in range(0,len(rows),2):
    if i+1==len(rows):
       new.append(rows[i]);break
    lo,mid,a,am=rows[i];q,hi,b,bm=rows[i+1];assert q==mid
    v=f'span{lo}to{hi}';n=f'A057905Span{lo}To{hi}';names.append(n)
    lines=[f'import {am}',f'import {bm}']+common+[f'theorem {v} (i : ℕ) (lo : {lo} ≤ i) (hi : i < {hi}) :',
       '    ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g (if i ≤ 378 then (i:ℤ) else (i:ℤ)+378) x.val=true := by',
       f'  by_cases h : i < {mid}',f'  · exact {a} i lo h',f'  · exact {b} i (by omega) hi','end A057905Aggregate','']
    (out/(n+'.lean')).write_text('\n'.join(lines));new.append((lo,hi,v,n))
 rows=new;level+=1
lo,hi,v,mod=rows[0];assert lo==0 and hi==3281
s=f'''import {mod}
import OMAReductions.R_oeis_a057905_R1

open A057905Ternary

namespace A057905Aggregate

theorem all_classes (r : Fin 6561) (chosen : representative r.val) :
    ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g r.val x.val=true := by
  rcases chosen with h|⟨lo,hi⟩
  · have small := {v} r.val (Nat.zero_le _) (by omega)
    simpa only [if_pos h] using small
  · have k : 378<r.val-378 := by omega
    have val := {v} (r.val-378) (Nat.zero_le _) (by omega)
    rw [if_neg (by omega)] at val
    have e : ((r.val-378 : ℕ):ℤ)+378=(r.val:ℤ) := by omega
    rwa [e] at val

theorem endpoint_not_four_cubes := no_endpoint_of_colors all_classes

theorem main : OMA.R_oeis_a057905_R1.H1 :=
  ⟨by decide, endpoint_not_four_cubes⟩

end A057905Aggregate
#print axioms A057905Aggregate.main
'''
s=s.replace('theorem endpoint_not_four_cubes :=','theorem endpoint_not_four_cubes :\n    ¬ ∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a^3+b^3+c^3+d^3=endpoint :=')
(out/'A057905FormalEndpoint.lean').write_text(s)
(out/'manifest.json').write_text(json.dumps(dict(modules=names,final='A057905FormalEndpoint',count_classes=len(rs)))+'\n')
print('Built',len(names),'coverage modules with final range 0..3280.')
