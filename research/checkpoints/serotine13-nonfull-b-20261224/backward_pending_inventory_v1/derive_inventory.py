"""Source/prior-acceptance identity inventory; no native processes or restores."""
from pathlib import Path
from collections import Counter
from copy import deepcopy
import hashlib,json,re
ROOT=Path('/workspace/scratch/4b38b451f007')
OUT=Path(__file__).resolve().parent
BASE=ROOT/'p196_original_thirteenth_search_pending_v2/source_closure.json'
def identity(path):
 p=Path(path)
 if not p.is_absolute():p=ROOT/p
 b=p.read_bytes()
 return {'path':str(p.relative_to(ROOT)),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
old=json.loads(BASE.read_text());catalog={r['module']:deepcopy(r) for r in old}
assert len(catalog)==len(old)
acceptances={};carriers=[]
for folder in ['nonfull_b_fourteenth_selective_run51693959393',
 'nonfull_b_fourteenth_control_run51696656971','nonfull_b_fourteenth_center_run51702638104']:
 directory=ROOT/folder
 tuples=json.loads((directory/'accepted_tuples.json').read_text())
 review=json.loads((directory/'evidence_review.json').read_text())
 publication=json.loads((directory/'publication_readback.json').read_text())
 raw=directory/'evidence/receipt.json'
 assert identity(raw)['sha256']==tuples['artifact_pin']['receipt_sha256']
 assert review['original_modules_accepted']==len(tuples['modules'])
 carrier={'accepted_tuples':identity(directory/'accepted_tuples.json'),
  'data_review':identity(directory/'evidence_review.json'),
  'publication_receipt':identity(directory/'publication_readback.json'),
  'artifact_pin':tuples['artifact_pin'],'permanent_commit':publication['commit'],
  'permanent_prefix':publication['prefix'],'raw_receipt':identity(raw)}
 carriers.append(carrier)
 for row in tuples['modules']:
  if row['module'] not in catalog or catalog[row['module']]['category']!='conditional_current_21':continue
  original=catalog[row['module']]
  assert original['source']['sha256']==row['source_sha256']
  source=identity(directory/'evidence'/row['source_file_in_artifact'])
  audit=identity(directory/'evidence'/row['audit_file_in_artifact'])
  assert source['sha256']==row['source_sha256'] and source['bytes']==row['source_bytes']
  assert audit['sha256']==row['audit_sha256'] and audit['bytes']==row['audit_bytes']
  imports=re.findall(r'^import\s+(\S+)\s*$',(ROOT/source['path']).read_text(),re.M)
  assert imports==original['imports']
  steps=row['original_steps']
  assert all(s['exit']==0 and s['status']=='PASSED' for s in steps)
  if row['module_status']=='PRIOR_COMPILE_REPLAY_WITH_FRESH_IMPORTED_AUDIT_PASSED':
   historical=row['historical_compile_replay_evidence']
   assert len(steps)==1 and len(historical['original_successful_native_steps'])==2
   assert all(s['exit']==0 and s['status']=='PASSED' for s in historical['original_successful_native_steps'])
   assert historical['object_sha256']==row['object_sha256']
  else:assert row['module_status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and len(steps)==3
  accepted={'module':row['module'],'category':'newly_accepted_fourteenth_dependency',
   'status':'GENUINE_PRIOR_THREE_STAGE_ACCEPTANCE_REUSED','source':source,'audit':audit,
   'imports':imports,'object_sha256':row['object_sha256'],'object_bytes':row['object_bytes'],
   'actual_accepted_tuple':row,'acceptance_carrier':carrier,
   'supersedes_inventory_status':original['status'],
   'new_native_processes_in_this_inventory':0,'object_restored_or_rehashed_in_this_inventory':False}
  catalog[row['module']]=accepted;acceptances[row['module']]=accepted
assert len(acceptances)==12

new_specs=[
 ('BThirteenthBackwardBoundarySpec','p196_thirteenth_backward_boundary',7),
 ('BThirteenthBackwardZeroSpec','p196_thirteenth_backward_zero',2),
 ('BThirteenthActualSearch','p196_thirteenth_actual_search_adapter',4),
 ('BOriginalThirteenthSearch','p196_original_thirteenth_search',2),
 ('BThirteenthActualBackwardBoundary','p196_thirteenth_actual_backward_boundary',2),
 ('BThirteenthActualBackwardZero','p196_thirteenth_actual_backward_zero',2),
 ('BOriginalThirteenthBackward','p196_original_thirteenth_backward',2),
 ('BThirteenthZeroEntry','p196_thirteenth_zero_entries',2),
]
new=[]
for name,directory,count in new_specs:
 module='P196Research13.'+name
 source_path=directory+'/'+name+'.lean.txt';audit_path=directory+'/'+name+'.ImportedAudit.lean.txt'
 source=identity(source_path);audit=identity(audit_path)
 body=(ROOT/source_path).read_text();audit_body=(ROOT/audit_path).read_text()
 namespaces=re.findall(r'^namespace\s+(\S+)\s*$',body,re.M);assert len(namespaces)==1
 declarations=re.findall(r'^theorem\s+(\S+)',body,re.M)
 declarations=[x.split('(')[0] for x in declarations]
 examples=len(re.findall(r'^example\b',audit_body,re.M))
 targets=re.findall(r'^#print axioms\s+(\S+)\s*$',audit_body,re.M)
 endpoints=[namespaces[0]+'.'+name for name in declarations]
 assert len(declarations)==examples==len(targets)==count,(module,examples,targets)
 assert [x.split('.')[-1] for x in targets]==declarations
 imports=re.findall(r'^import\s+(\S+)\s*$',body,re.M)
 assert re.findall(r'^import\s+(\S+)\s*$',audit_body,re.M)==[module]
 assert not re.search(r'\b(sorry|admit|native_decide)\b',body)
 if module in catalog:assert catalog[module]['source']['sha256']==source['sha256']
 row={'module':module,'category':'new_boundary_search_lane','status':'SOURCE_REVIEWED_NATIVE_PENDING',
  'source':source,'audit':audit,'imports':imports,'namespace':namespaces[0],
  'typed_examples':count,'audited_endpoints':endpoints,'native_processes':0,
  'object_sha256':None,'object_acceptance_claim':False}
 catalog[module]=row;new.append(row)

order=[];visited=set();active=set();runtime_imports=set()
def visit(module):
 if module=='Std':runtime_imports.add(module);return
 if module in visited:return
 assert module not in active,('import cycle',module)
 assert module in catalog,('missing dependency',module)
 active.add(module)
 for child in catalog[module]['imports']:visit(child)
 active.remove(module);visited.add(module);order.append(module)
for row in new:visit(row['module'])
closure=[catalog[m] for m in order]
assert len(closure)==194
new_names={r['module'] for r in new}
prerequisites=[r for r in closure if r['category']=='new_pending_11']
assert len(prerequisites)==5
accepted=[r for r in closure if r not in prerequisites and r['module'] not in new_names]
assert len(accepted)==181
assert sum(r['typed_examples'] for r in new)==23
counts=dict(Counter(r['category'] for r in closure))
inventory={'schema':'p196-r13-new-backward-boundary-lane-inventory-v1','status':'SOURCE_ONLY_NOT_A_RELEASE',
 'scope':'Separate8modules23endpoints; the fixed12modules50endpoints packet is unchanged.',
 'new_module_count':len(new),'new_endpoint_count':sum(r['typed_examples'] for r in new),
 'new_native_stage_count_if_later_authorized':24,
 'new_modules_in_dependency_order':[m for m in order if m in new_names],
 'new_modules':new,'transitive_closure_count':len(closure),'category_counts':counts,
 'accepted_dependency_count':len(accepted),
 'five_pending_prerequisites_from_unchanged_fixed12_packet':prerequisites,
 'pending_prerequisite_endpoints':sum(r['typed_examples'] for r in prerequisites),
 'base_inventory':identity(BASE),'newly_accepted_twelve_dependency_carriers':carriers,
 'pinned_standard_library_imports':sorted(runtime_imports),
 'runtime_identity_source':identity('nonfull_b_fourteenth_center_continuation_release_v6/gate/pins.json'),
 'new_object_restores':0,'new_native_processes':0,'new_physical_queries':0,
 'new_ordinary_orbit_evaluations':0,'workflow_changes':0,'ref_mutations':0,
 'qualification':'All8 new objects remain absent/unaccepted. Five imported modules must first receive genuine native acceptance in the separately fixed12/50 scope. Existing181 accepted dependency identities are reused; this inventory is not an acceptance gate.'}
outputs={'inventory.json':inventory,'source_closure.json':closure,
         'newly_accepted_twelve_handoff.json':list(acceptances.values())}
for name,value in outputs.items():
 path=OUT/name;assert not path.exists();path.write_text(json.dumps(value,indent=2)+'\n')
receipt={'status':'SOURCE_IDENTITY_AND_IMPORT_CLOSURE_INVENTORY_PASSED',
 'script':identity(__file__),'outputs':[identity(OUT/n) for n in outputs],
 'new_modules':8,'new_endpoints':23,'closure':194,'accepted_dependencies':181,
 'pending_fixed_packet_prerequisites':5,'native_processes':0,'object_restores':0,
 'physical_queries':0,'ordinary_orbit_evaluations':0,'ref_mutations':0}
path=OUT/'derivation_receipt.json';assert not path.exists();path.write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({'receipt':identity(path),'summary':{k:v for k,v in receipt.items() if k not in ['script','outputs']}}))
