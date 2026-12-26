from pathlib import Path
import json,hashlib
B=Path('/home/agent/uniform_u14four_zero_0001')
P=Path('/workspace/scratch/f86b97150128/current-recovery/four-fifteenth-full')
old='actual196_0001000_ten_eight_seventeen_fourteen_four_fifteenth_support'
new='actual196_0001000_ten_eight_seventeen_fourteen_four_fifteenth_zero_exclusion'
module='OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion'
s=(P/'OuterElevenTenEightSeventeenFourteenFourFifteenthSupport.lean').read_text()
decl=s[s.index('theorem '+old):s.index(' := by\n',s.index('theorem '+old))]
cut='columnSum d L 9 = 17 →\n'
prefix,conclusion=decl.split(cut,1)
newdecl=prefix.replace('theorem '+old,'theorem '+new,1)+cut+'    (\n'+conclusion+'\n    ) ∧\n    (columnSum d L 10 = 14 → columnSum d L 14 = 4 →\n      1 ≤ columnSum d L 15)'
(B/'public.lean.part').write_text(newdecl+' := by\n'+(B/'public_body.lean.part').read_text()+'\n#print axioms '+new+'\n\nend P196.Actual196NongrowthAdjacency.'+module+'\n')
a=(P/'AUDIT_OuterElevenTenEightSeventeenFourteenFourFifteenthSupport.lean').read_text()
start=a.index('example\n')
end=a.index(' :=\n',start)
atype=a[start:end]
aprefix,aconc=atype.split(cut,1)
newaudit=aprefix+cut+'    (\n'+aconc+'\n    ) ∧\n    (columnSum d L 10 = 14 → columnSum d L 14 = 4 →\n      1 ≤ columnSum d L 15)'
header=a[:start].replace('import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport','import P196.Actual196NongrowthAdjacency.'+module,1)
audit=header+newaudit+' :=\n  P196.Actual196NongrowthAdjacency.'+module+'.'+new+'\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n\n#print axioms P196.Actual196NongrowthAdjacency.'+module+'.'+new+'\n'
out=B/'packet';out.mkdir(exist_ok=True)
(out/('AUDIT_'+module+'.lean')).write_text(audit)
(B/'PUBLIC_TYPES_DRAFT.json').write_text(json.dumps({'endpoint':new,'source_type':newdecl[len('theorem '+new):],'literal_audit_type':newaudit[len('example'):],'old_source_type':decl[len('theorem '+old):],'old_literal_audit_type':atype[len('example'):],'old_conclusion':conclusion,'new_conclusion':'1 ≤ columnSum d L 15','binder_count':17,'premise_count':14,'branch_implications':5},indent=2)+'\n')
print(json.dumps({'audit_bytes':len(audit.encode()),'audit_sha256':hashlib.sha256(audit.encode()).hexdigest()}))
