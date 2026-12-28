from pathlib import Path
import re,json
r=Path(__file__).resolve().parent
oldname='same_seventeen_eight_matched_six_transition';newname='same_seventeen_eight_matched_six_excludes_fourteen'
s=(r/'FINAL_PROOF.lean.txt').read_text();h=s.split(' := by',1)[0]
d=0
for i,c in enumerate(h):
 if c=='(':d+=1
 elif c==')':d-=1
 elif c==':'and d==0:
  params=h[:i];conclusion=h[i+1:].strip();break
else:raise ValueError('colon')
args=[]
for group in re.findall(r'\(([A-Za-z_][A-Za-z0-9_ ]*)\s*:',params):args+=group.split()
header=params.replace(oldname,newname)+':\n    ('+conclusion+') ∧ Q U L (i + 1) ≠ 14'
proof=(r/'ADDITIONAL_PROOF.lean.txt').read_text().replace('PREVIOUS_APPLICATION',oldname+' '+' '.join(args))
(r/'ADDITIONAL_THEOREM.lean.txt').write_text(header+proof)
(r/'ADDITIONAL_CONCLUSION_PRESERVATION.json').write_text(json.dumps({'schema':1,'parent_name':oldname,'name':newname,'parent_complete_header':h,'parent_entire_conclusion':conclusion,'exact_telescope':params[len('theorem '+oldname):],'arguments':args,'added_hypotheses':0,'appended_conclusion':'Q U L (i + 1) ≠ 14','initial_parent_status':'Failed elaboration, preserved as history; both parent and appended theorem are checked together in the current attempt.'},indent=2)+'\n')
p=r/'prepare_execution.py';a=p.read_text();a=a.replace("'FINAL_PROOF.lean.txt','END.lean.txt'","'FINAL_PROOF.lean.txt','ADDITIONAL_SCALAR.lean.txt','ADDITIONAL_THEOREM.lean.txt','END.lean.txt'")
a=a.replace("#print axioms same_seventeen_eight_matched_six_transition\\nend", "#print axioms same_seventeen_eight_matched_six_transition\\n#print axioms same_seventeen_eight_matched_six_excludes_fourteen\\nend")
a=a.replace("(r/'verify_three_stages.py').write_text('\\n'.join(lines)+'\\n')", "(r/'verify_three_stages.py').write_text(('\\n'.join(lines)+'\\n').replace('len(groups)==4','len(groups)==6'))")
p.write_text(a)
print(len(args))
