#!/usr/bin/env python3
"""Metadata/source preflight only. Every proof-process entry is blocked."""
from pathlib import Path
import ast,hashlib,importlib.util,json,os,subprocess
OUT=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def canonical(x):return (json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
calls=[]
def blocked(*args,**kwargs):
 calls.append('blocked-process-entry')
 raise RuntimeError('No proof or child process is permitted in Python source preflight')
for name in ['Popen','run','call','check_call','check_output']:
 setattr(subprocess,name,blocked)
for name in ['fork','forkpty','posix_spawn','posix_spawnp','system']:
 if hasattr(os,name):setattr(os,name,blocked)
path=OUT/'gate.py';ast.parse(path.read_text())
spec=importlib.util.spec_from_file_location('successor_six_no_native',path)
gate=importlib.util.module_from_spec(spec);spec.loader.exec_module(gate)
request=json.loads((OUT/'review_request.json').read_text())
assert gate.review_identities()==request['identities']
assembly=gate.read(gate.ASSEMBLY)
verification=gate.verify_assembly(assembly)
prerequisite=gate.bridge_gate()
assert prerequisite['status']=='PASS',prerequisite
config=gate.read(gate.INPUT)
stages=gate.stage_specs(config)
assert [name for name,_ in stages]==['compile','replay','audit-group00','audit-group01']
assert [len(symbols) for _,symbols in stages]==[6,0,3,3]
for stage,symbols in stages:
 if stage.startswith('audit'):
  audit=gate.audit_text(gate.MODULE,symbols)
  assert audit.count('\nexample :')==3
plan,prepared_config,inputs=gate.prepare()
assert not calls
report={'schema':'p196-successor-six-source-python-preflight-v1',
 'status':'PASS_BINDINGS_AND_ACTUAL_ACCEPTED_V2_METADATA',
 'controller_sha256':sha(path),'identities':gate.review_identities(),
 'source_verification':verification,'dependency_status':prerequisite['status'],
 'accepted_pair_count':156,'typed_endpoints':6,'planned_stages':[name for name,_ in stages],
 'native_processes_launched':0,'process_entry_attempts':len(calls),
 'synthetic_native_receipts_created':0,'old_rebuilds':0,'old_replays':0,
 'full_runtime_library_preflight':not plan['blockers'],
 'actual_preparation_blockers':plan['blockers'],'current_new_object_exists':Path(config['target']['object']).exists(),
 'new_proof_credit':0,'P196':'UNRESOLVED'}
assert report['current_new_object_exists'] is False
output=OUT/'python_preflight.json';data=canonical(report)
if output.exists():assert output.read_bytes()==data
else:output.write_bytes(data)
print(json.dumps({'status':report['status'],'report_sha256':sha(output),
 'native_processes_launched':0,'blockers':plan['blockers']},sort_keys=True))
