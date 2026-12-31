"""Seal exact59514 RAM controls without native invocation."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parent
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def dump(p,d):assert not p.exists();p.write_text(json.dumps(d,indent=2)+'\n')
r=json.loads((W/'readiness.json').read_bytes());assert r['status']=='PASS_READY_ROOT_ONLY_NATIVE' and r['failed']==0 and r['error'] is None
assert not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists()
for x in r['checked_files']:assert dig((W/x['relative_path']).read_bytes())=={k:x[k] for k in ['bytes','sha256','git_blob']}
files=[W/x['relative_path'] for x in r['checked_files']]+[W/'readiness.json']
m=dict(schema='p196.59514.ram-frozen-controls.v1',status='PREPARED_UNEXECUTED',files=[rec(p) for p in sorted(files)],providers=124,graph_count=125,full_theorem_assertions=2,predicates=1,ram_stage=r['ram_stage'],persistent_evidence=r['persistent_evidence'],new_planned_actions=4,native_actions=0,accepted_dependency_replays=0)
dump(W/'controls/manifest.json',m)
dump(W/'path_map.json',dict(schema='p196.59514.ram-controls.v1',status='PREPARED_UNEXECUTED',files=[rec(p) for p in sorted(files)]+[rec(W/'controls/manifest.json')],manifest=pin(W/'controls/manifest.json'),config=pin(W/'controls/config.json'),runner=pin(W/'controls/run_five_nine_five_fourteen.py'),readiness=pin(W/'readiness.json'),delta=pin(W/'controls/control_delta.json'),native_actions=0))
print(json.dumps(dict(root=str(W),manifest=pin(W/'controls/manifest.json'),runner=pin(W/'controls/run_five_nine_five_fourteen.py'),readiness_passed=r['passed'],frozen_files=len(files),command='taskset -c 7 python '+str(W/'controls/run_five_nine_five_fourteen.py')+' '+pin(W/'controls/manifest.json')['sha256']),indent=2))
