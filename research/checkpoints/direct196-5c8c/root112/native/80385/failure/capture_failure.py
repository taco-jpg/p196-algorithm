#!/usr/bin/env python3
"""Capture the real first-target namespace failure. No proof execution."""
from pathlib import Path
import hashlib,json,os
D=Path(__file__).resolve().parent
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root110-six-continuations-native-v1')
A=W/'stage/attempts/BFiveNineFiveFourteenSelectedReturn/attempt01'
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def put(rel,b):
 p=D/rel;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,rel
 else:p.write_bytes(b)
 return dict(relative_path=rel,**pin(b))
def cp(p,rel):return put(rel,Path(p).read_bytes())
assert os.sched_getaffinity(0)=={6}
C=json.loads((W/'controls/config.json').read_bytes());O=json.loads((A/'outcome.json').read_bytes());a=json.loads((A/'strict-build.json').read_bytes())
assert O['status']=='FAILED_PRESERVED' and O['actions']==[a] and O['module']==C['targets'][0]['module']
assert a['name']=='strict-build' and a['status']=='failed' and a['exit_code']==1 and a['wall_timeout'] is False
assert a['cpu_affinity']==[7] and a['cpu_limit_seconds']==a['wall_limit_seconds']==1200 and a['address_space_limit_bytes']==8589934592 and a['LEAN_NUM_THREADS']=='1'
log=(A/'strict-build.log').read_bytes();assert pin(log)['sha256']==a['log_sha256']=='2e086dd74deeec6f157a033c3cdecc26bf9f22dc83f50c9a5f3c76b943d2ca6b'
assert b'ambiguous identifier' in log and b'unknown identifier' in log and b'sorryAx' in log
assert not (W/'stage/accepted.json').exists() and not (W/'stage/completion.json').exists()
assert [p.name for p in (W/'stage/attempts').iterdir()]==['BFiveNineFiveFourteenSelectedReturn']
rows=[]
for p in sorted(A.rglob('*')):
 if p.is_file():rows.append(cp(p,'attempt/'+str(p.relative_to(A))))
for rel in ['controls/config.json','controls/manifest.json','controls/run_six_continuations.py','controls/common.py','input/providers.json','path_map.json','stage/restoration.json','readiness.json']:
 rows.append(cp(W/rel,'original_context/'+rel))
obj=Path(C['ram_stage'])/'lib/P196/Direct196Overflow/BFiveNineFiveFourteenSelectedReturn.olean'
raw=None
if obj.is_file():raw=cp(obj,'unaccepted_raw/P196/Direct196Overflow/BFiveNineFiveFourteenSelectedReturn.olean')
capture=dict(schema='p196.six-continuations.actual-original-failure.v1',status='FAILED_PRESERVED_NO_TARGET_ACCEPTED',original_context=str(W),actual_original_session=80385,actual_exit_code=1,actual_actions=O['actions'],passed_actions=0,accepted_targets=[],remaining_targets={t['module']:'NOT_RUN' for t in C['targets'][1:]},source=O['source'],audit=O['audit'],original_outcome=pin((A/'outcome.json').read_bytes()),original_control_manifest=pin((W/'controls/manifest.json').read_bytes()),target_raw_object=raw,target_raw_object_acceptance=False,accepted_registry_present=False,completion_present=False,failure_qualification='Concrete Lean namespace ambiguity and cascading unresolved parent references. sorryAx appears only in the rejected failed strict diagnostic. No target is accepted; the five later targets were not invoked.',all_original_files_unchanged=True,exporter_native_actions=0,accepted_dependency_compilations=0,accepted_dependency_replays=0,files=rows)
put('capture.json',(json.dumps(capture,indent=2)+'\n').encode())
put('README.md',b'# Actual original six-target failure\n\nOriginal Root CPU7 session80385 exited1 after the first strict build. The log reports parent-name ambiguity and cascading unknown references; its sorryAx lines are rejected failure evidence. Zero targets were accepted and the five later targets were not invoked. No accepted registry or completion file exists.\n\nThis packet preserves all actual attempt files and exact original frozen control/source bindings. Any raw object, if present, is explicitly unaccepted. Source repairs and fresh successor controls belong to separate immutable packets. The exporter invokes no native tool and repeats no accepted proof.\n')
files=[]
for p in sorted(D.rglob('*')):
 if p.is_file() and p.name not in ('publication_plan.json','remote_map.json','publication_receipt.json') and 'unaccepted_raw' not in p.parts:
  files.append(dict(relative_path=str(p.relative_to(D)),**pin(p.read_bytes())))
put('publication_plan.json',(json.dumps(dict(root=str(D),files=files,raw=raw),indent=2)+'\n').encode())
print(json.dumps(dict(status=capture['status'],paths=len(files),unique_bodies=len({p['git_blob'] for p in files}),target_raw_object_present=raw is not None,actual_actions=1,passed_actions=0,later_not_run=5,exporter_native_actions=0)))
