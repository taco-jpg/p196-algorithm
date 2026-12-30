import hashlib,json
from pathlib import Path
B=Path(__file__).resolve().parent;P=B.parent
raw=(P/'execution01/RESULT_DATA.json').read_bytes()
assert len(raw)==1660569 and hashlib.sha256(raw).hexdigest()=='def1e8783dc5f42845f9c390f33408468b456c800ff65bf3e8e341de876feb09'
d=json.loads(raw);selected={}
for w in d['witnesses']:selected.setdefault(w['old_root_index'],w)
assert len(selected)==45 and len(d['witnesses'])==338
ws=list(selected.values());roots=[w['path'][0]['prefix'][:-1] for w in ws]
assert len({tuple(q) for q in roots})==45
for w in ws:
 assert [x['phase'] for x in w['path']]==list(range(65,80))
 assert w['path'][0]['extra']==w['extra']
 assert all(x['live'] for x in w['path'])
 assert all(x['chosen'] in (0,1) for x in w['path'][:-1])
 assert w['path'][-1]['chosen'] is None
def li(x):return '['+','.join(li(y) if isinstance(y,list) else str(y) for y in x)+']'
header='set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 100000\n'
for g in range(3):
 rows=[]
 for w in ws[15*g:15*(g+1)]:
  rows.append('  ⟨'+li(w['path'][0]['prefix'][:-1])+','+str(w['extra'])+','+li([x['prefix'] for x in w['path']])+','+li([x['chosen'] for x in w['path'][:-1]])+'⟩')
 name=f'FifthLiftPositive{g:02}'
 s='import P196.W20ScalarT240.FifthLiftWitness\n\nnamespace W20ScalarT240.Terminal65FifthLift.Positive'+str(g).zfill(2)+'\n'+header+'\n/-- Copied exact shared paths from the single original terminal5 result. -/\ndef entries : List Witness := [\n'+',\n'.join(rows)+'\n]\n\ntheorem checked : entries.all witnessB=true := by decide +kernel\n\n#print axioms checked\nend W20ScalarT240.Terminal65FifthLift.Positive'+str(g).zfill(2)+'\n'
 (B/(name+'.lean.txt')).write_text(s)
s=''.join('import P196.W20ScalarT240.FifthLiftPositive'+str(g).zfill(2)+'\n' for g in range(3))
s+='\nnamespace W20ScalarT240.Terminal65FifthLift\n'+header+'\ndef representatives : List Witness := Positive00.entries++Positive01.entries++Positive02.entries\n\ndef retainedRoots : List (List Nat) := '+li(roots)+'\n\ntheorem retained_roots_count : retainedRoots.length=45 := by decide\n\ntheorem representative_roots_exact : representatives.map Witness.shorter=retainedRoots := by decide\n\ntheorem representatives_checked : representatives.all witnessB=true := by\n  simp only [representatives,List.all_append,Positive00.checked,Positive01.checked,Positive02.checked,Bool.true_and]\n\n/-- Every one of the45 shorter surviving roots has an actual shared path\ninside the fifth-coefficient necessary-condition model. This does not\nconstruct a full cap and does not assert completeness of that model. -/\ntheorem each_retained_root_has_fifth_continuation\n    (q : List Nat) (hq : q∈retainedRoots) :\n    ∃ x : Nat, x≤18 ∧ HasContinuation (q++[x]) := by\n  have hm : q∈representatives.map Witness.shorter := by\n    rw [representative_roots_exact]\n    exact hq\n  obtain ⟨w,hw,he⟩ := List.mem_map.mp hm\n  have valid := List.all_eq_true.mp representatives_checked w hw\n  obtain ⟨hx,hpath⟩ := witness_sound w valid\n  exact ⟨w.extra,hx,by simpa only [he] using hpath⟩\n\n#print axioms retained_roots_count\n#print axioms representative_roots_exact\n#print axioms representatives_checked\n#print axioms each_retained_root_has_fifth_continuation\nend W20ScalarT240.Terminal65FifthLift\n'
(B/'FifthLiftAllRetainedRoots.lean.txt').write_text(s)
(B/'EXACT_SELECTED_RECORDS.json').write_text(json.dumps({'original_result':'075fb3f5e81801a1af88cf861b8c3332ca43c11c','selection':'first stored positive witness for each original root index, preserving original order','records':ws,'model_evaluations':0,'query_replays':0},sort_keys=True,indent=2)+'\n')
(B/'SERIALIZATION.json').write_text(json.dumps({'status':'SOURCE_ONLY_NOT_INVOKED','original_result':'075fb3f5e81801a1af88cf861b8c3332ca43c11c','representatives':45,'shared_rows':675,'shared_edges':630,'new_model_evaluations':0,'negative_claims_formalized':0,'mathematics':'Every old positive root has some five-prefix continuation; 517 negative labels remain computational-only.','sources':['Terminal65FifthLiftSpec.lean.txt','FifthLiftWitness.lean.txt','FifthLiftPositive00.lean.txt','FifthLiftPositive01.lean.txt','FifthLiftPositive02.lean.txt','FifthLiftAllRetainedRoots.lean.txt'],'prints':8},indent=2)+'\n')
print(json.dumps({'representatives':45,'rows':675,'edges':630,'source_files':6,'printed_endpoints':8,'new_model_evaluations':0}))
