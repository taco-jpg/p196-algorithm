"""Keep all successful map gate declarations 0..119 and split only the
failed/pending 120..343 checks into 5-state exact finite statements.
The aggregate all-state theorem is unchanged; no successful proof replayed.
"""
from pathlib import Path
import re
p=Path(__file__).resolve().parent;exact=p/'Center2Exact.lean';s=exact.read_text();files=(p/'Center2-modules.txt').read_text().split();keep={'Center2MapStepChecks1','Center2MapStepChecks2Part1','Center2MapStepChecks2Part2'};pending=[m for m in files if m.startswith('Center2MapStepChecks') and m not in keep];assert all(not (p/(m+'.olean')).exists() for m in pending)
header=(p/'Center2MapStepChecks1.lean').read_text().split('theorem ')[0];end='end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data\n';new=[];chunks=[(i,20,f'c2_map_step_chunk{i}') for i in range(0,120,20)]
for i in range(120,344,5):
 k=min(5,344-i);m=f'Center2MapStepFive{i}';n=f'c2_map_step_chunk{i}';new.append(m);chunks.append((i,k,n));(p/(m+'.lean')).write_text(header+f'theorem {n} : ∀ (a : Fin {k}) (q : Fin 19), let i : Fin 344 := ⟨a.val+{i},by have := a.isLt; omega⟩; c2Map (c2Raw.step i q.val)=c2Min.step (c2Map i) q.val := by decide +kernel\n#print axioms {n}\n'+end)
for j,m in enumerate(pending):s=s.replace('import '+m+'\n',''.join('import '+n+'\n' for n in new) if j==0 else '')
agg='theorem c2_map_step : ∀ (i : Fin 344) (q : Fin 19), c2Map (c2Raw.step i q.val)=c2Min.step (c2Map i) q.val := by\n  intro i q\n  have hbound := i.isLt\n'
for j,(i,k,n) in enumerate(chunks):
 ind='  '+'  '*j
 if i+k<344:agg+=f'{ind}by_cases hh{i} : i.val<{i+k}\n';ind+='  ';agg+=ind[:-2]+'· '
 else:agg+=ind
 agg+=f'have hh : i.val-{i}<{k} := by omega\n{ind}have he : (⟨(i.val-{i})+{i},by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-{i}+{i}=i.val; omega)\n{ind}simpa only [he] using ({n} ⟨i.val-{i},hh⟩ q)\n'
 if i+k<344:agg+=ind[:-2]+'·\n'
agg+='#print axioms c2_map_step\n';i=s.index('theorem c2_map_step :');j=s.index('theorem c2_final_exact :');s=s[:i]+agg+s[j:];exact.write_text(s)
result=[]
for m in files:
 if m==pending[0]:result+=new
 elif m not in pending:result.append(m)
(p/'Center2-modules.txt').write_text('\n'.join(result)+'\n');(p/'center-table-modules.txt').write_text('CenterRowsAdapter\n'+(p/'Center1-modules.txt').read_text()+(p/'Center2-modules.txt').read_text());print('retained existing 3 modules, new 5-state checks',len(new),'stage2 modules',len(result))
