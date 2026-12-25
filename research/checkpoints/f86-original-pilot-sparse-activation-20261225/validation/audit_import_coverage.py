#!/usr/bin/env python3
"""Read-only import coverage binding; no Lean, checker, or predicate execution."""
from pathlib import Path
import hashlib,importlib.util,json,zipfile
P=Path('/tmp/f86_original_sparse_pilot_activation_0001')
A=Path('/tmp/f86_physical_repair_actual_51701920970')
ZIP=Path('/home/agent/f86_physical_repair_artifact_51701920970/P196_Physical_Repair_51701920970_Original_Artifact.zip')
def sha(b):return hashlib.sha256(b).hexdigest()
def load(p):return json.loads(p.read_bytes())
bodymap=load(P/'PAYLOAD_STAGE1.json')
profile_path='research/checkpoints/f86-original-pilot-repaired-coverage-profile-20261225/pilot.json'
profile=json.loads(bodymap[profile_path])
assert sha(bodymap[profile_path].encode())=='e63eb4b73d5b82632f066075974913e7d6cc35c1928c85fb5b6c9521c90f79bb'
parser=A/'exact_members/accepted_objects/tools/lean_source.py'
assert sha(parser.read_bytes())=='95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
spec=importlib.util.spec_from_file_location('p196_exact_import_parser',parser)
lex=importlib.util.module_from_spec(spec);spec.loader.exec_module(lex)
manifest_path=A/'exact_members/accepted_objects/FILE_MANIFEST.json'
assert sha(manifest_path.read_bytes())=='5094b11fa7bb001ef10308352d12ecd3a42e2e81ef4eca21dbd3b79fb5a5d6b4'
manifest=load(manifest_path);old={r['module']:r for r in manifest['P196_import_closure']}
accept=load(A/'exact_members/acceptance_receipt.json')
report=load(A/'exact_members/round_0001/verification.json')
own=profile['source_modules'];assert len(own)==4 and not (set(own)&set(old))
graph={};pins={};externals=set();todo=list(own)
with zipfile.ZipFile(ZIP) as z:
 while todo:
  m=todo.pop()
  if m in graph:continue
  if m in own:
   r=own[m];raw=bodymap[r['path']].encode();assert sha(raw)==r['sha256'] and len(raw)==r['bytes']
  else:
   r=old[m];raw=z.read('accepted_objects/'+r['source'])
   assert sha(raw)==r['source_sha256']==report['source_modules_sha256'][m]
   pins[m]={'source':r['source'],'source_sha256':r['source_sha256'],'source_bytes':len(raw),'official_replay_key':r['official_replay_key'],'replay_scope':r['replay_scope']}
  imports=lex.imports(raw.decode());graph[m]=imports
  for child in imports:
   if child.startswith('P196.'):
    assert child in own or child in old,child
    todo.append(child)
   else:externals.add(child)
required=profile['required_prior_selected_modules']
assert len(required)==1
for m,h in required.items():
 assert m in pins and h==accept['own_source_modules'][m]==pins[m]['source_sha256']
 assert pins[m]['official_replay_key']==report['phases']['kernel_replay']['accepted_module_keys'][m]
lookup='P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Lookup'
assert lookup in pins and lookup not in accept['own_source_modules']
assert len(pins)==110
for row in profile['notes']:
 assert len(bodymap[row['path']].splitlines())<=15
registry=json.loads(bodymap[profile['registry_paths'][0]])
result={'status':'PASS_EXACT110_RETAINED_IMPORTS_AND_SELECTED_COVERAGE_BINDING',
 'profile_sha256':sha(bodymap[profile_path].encode()),'original_accepted_manifest_sha256':sha(manifest_path.read_bytes()),
 'artifact_id':17815636656,'source_equivalent_base':'2330d30ef6ed6e7baf95035ad86601f364eaec0b',
 'new_selected_modules':{m:r['sha256'] for m,r in own.items()},'new_selected_module_count':4,'endpoint_count':1,
 'required_old_module_count':len(pins),'export_module_count':len(old),'required_prior_selected_modules':required,
 'Lookup_is_retained_not_immediate_selected':True,'failed_pilot_modules_present_in_export':[],
 'required_old_modules':pins,'imports':graph,'external_imports':sorted(externals),
 'parser_sha256':sha(parser.read_bytes()),'inspection_source_sha256':sha(Path(__file__).read_bytes()),
 'Lean_or_checker_or_numerical_predicate_executed':False,'P196_resolved':False}
raw=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
(P/'IMPORT_COVERAGE.json').write_bytes(raw)
print(json.dumps({'sha256':sha(raw),'bytes':len(raw),'required_old':len(pins),'new_selected':len(own),'status':result['status'],'registry':registry}))

