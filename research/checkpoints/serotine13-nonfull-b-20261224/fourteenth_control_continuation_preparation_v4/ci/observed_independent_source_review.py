#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,re
R=Path('/workspace/scratch/4b38b451f007')
B=Path(__file__).resolve().parent
F=R/'nonfull_b_fourteenth_selective_run51693959393/evidence'
A=R/'nonfull_b_thirteenth_canonical_run51687877016'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def clean(s): return re.sub(r'\s+',' ',s).strip()
o=B/'original_failed_source.lean.txt';n=B/'BFourteenthNongrowthPrefixControl.lean.txt'
assert sha(o)=='9ef1019d603c52815e3b6c2e226a1ed04d276048a6c1c214d68837bff7861c47'
assert sha(n)=='4a0fea8ae33a3c812d73faef4f918708a99cf5052a7c354071ef43ae53ea9375'
old='  simp only [initial14,clock14,List.map_cons,List.map_nil,\n    controlPorts1,controlPorts2,controlPorts3,controlPorts4,\n    PhysicalStep,Transition] <;> decide +kernel'
new='  simp [initial14,clock14,List.map_cons,List.map_nil,\n    controlPorts1,controlPorts2,controlPorts3,controlPorts4,\n    PhysicalStep,Transition,initial,nextState,emit]'
assert o.read_text().count(old)==1
assert o.read_text().replace(old,new)==n.read_text()
pins=json.loads((F/'pins.json').read_text())
row=next(x for x in pins['modules'] if x['module']=='P196Research13.BFourteenthNongrowthPrefixControl')
assert o.read_bytes()==(F/'frozen_packet'/row['source_file']).read_bytes()
audit=F/'frozen_packet'/row['audit_file']
assert sha(audit)==row['audit_sha256']=='345ad3621eda5b7bb73be77b8d6adca7cd606cb304104b255a5de77a3bfc8200'
names=['four_column_physical_control','four_layer_counts_and_control']
examples=re.findall(r'^example\b(.*?)\s*:=',audit.read_text(),re.M|re.S)
assert len(examples)==2
for name,example in zip(names,examples):
 header=re.search(r'^theorem '+name+r'\b(.*?)\s*:=',n.read_text(),re.M|re.S).group(1)
 assert clean(header)==clean(example)
log=F/'logs/03_P196Research13.BFourteenthNongrowthPrefixControl_compile.log'
assert sha(log)=='4a78fba1980b4fa71ba7c9c752b8a3f9f35c8d20d30a681cf62ba24bf93746a6'
assert ':103:33: error: failed to synthesize\n  Decidable' in log.read_text()
tuples=json.loads((A/'accepted_tuples.json').read_text())
analogue=next(x for x in tuples['modules'] if x['module']=='P196Research13.BThirteenthPrefixDefs')
af=A/'evidence'/analogue['source_file_in_artifact']
assert sha(af)==analogue['source_sha256']
assert new.replace('initial14','initial13').replace('clock14','clock13') in af.read_text()
assert analogue['module_status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
assert len(analogue['original_steps'])==3
assert all(x['exit']==0 and x['status']=='PASSED' for x in analogue['original_steps'])
for k in range(1,5):
 literal=re.search(r'def controlPorts'+str(k)+r' : List FState :=\s*(\[.*?\])',n.read_text(),re.S).group(1)
 assert literal.count('⟨')==14
assert 'def clock14 : List Nat := [0,0,1,0,0,1,0,0,0,1,1,0,0,0]' in n.read_text()
report={
 'status':'INDEPENDENT_PROOF_LOCAL_SOURCE_REVIEW_PASSED_NATIVE_PENDING',
 'original_source_sha256':sha(o),'candidate_source_sha256':sha(n),
 'unchanged_audit_sha256':sha(audit),'full_imported_types_matched':2,
 'failed_run':51693959393,'failed_source_commit':'719b265f3b41366ca11309c28ad88d79f6f8683b',
 'genuine_failed_log':{'path':str(log),'sha256':sha(log)},
 'genuine_raw_receipt':{'path':str(F/'receipt.json'),'sha256':sha(F/'receipt.json')},
 'accepted_analogue':{'module':analogue['module'],'source_sha256':analogue['source_sha256'],
  'object_sha256':analogue['object_sha256'],'audit_sha256':analogue['audit_sha256'],
  'artifact':tuples['artifact_pin'],'original_steps':analogue['original_steps']},
 'exact_change':'Only the first theorem proof changes: complete simp unfolding of initial/nextState/emit replaces residual Decidable synthesis.',
 'mathematical_review':[
  'Exact clock00100100011000, four fourteen-port lists, input[2,17,1,6], target[11,11,0,0] unchanged.',
  'PhysicalStep still threads each emitted coefficient through every original port. No transition, carry condition or successor equality is dropped.',
  'Definitions, theorem types, imports, second proof, endpoint names and full audit are unchanged.',
  'Replacement proof is exactly the accepted BThirteenthPrefixDefs pattern with only initial/clock identifiers13 changed to14.',
  'The raw error retains nested initial/emit/nextState applications and state equalities. Full simplification normalizes those concrete terms without adding a Decidable instance or axiom.',
  'The theorem remains a four-column ordinary control, with no complete-word, centre or original196 membership conclusion.'],
 'new_native_processes':0,'new_physical_or_inverse_queries':0,
 'source_mutations_by_reviewer':0,'old_native_stages_repeated':0,'concrete_blocker_found':False}
p=B/'independent_source_review.json';p.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'review':str(p),'sha256':sha(p),'status':report['status']},indent=2))
