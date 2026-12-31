"""Freeze exact fourth-only continuation after read-only authentication."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parent
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def write(p,o):assert not p.exists();p.write_text(json.dumps(o,indent=2)+'\n')
r=json.loads((W/'readiness.json').read_bytes())
assert r['status']=='PASS_READY_ROOT_ONLY_AUDIT' and r['failed']==0 and r['error'] is None
assert not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists()
for e in r['checked_files']:assert dig((W/e['relative_path']).read_bytes())=={k:e[k] for k in ('bytes','sha256','git_blob')}
files=sorted(p for p in W.rglob('*') if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and 'original_context/stage/lib/' not in str(p.relative_to(W)) and p not in (W/'path_map.json',W/'controls/manifest.json'))
assert {str(p.relative_to(W)) for p in files}=={e['relative_path'] for e in r['checked_files']}|{'readiness.json'}
m=dict(schema='p196.44.audit-only-frozen.v2',status='PREPARED_UNEXECUTED_AUDIT_ONLY',files=[rec(p) for p in files],new_native_actions=1,reused_original_successful_actions=3,source_unchanged=True,object_unchanged=True,original_failed_fourth_preserved=True,accepted_dependency_rebuilds=0,accepted_dependency_replays=0)
write(W/'controls/manifest.json',m)
write(W/'path_map.json',dict(schema='p196.44.audit-only-packet.v2',status=m['status'],control_root=str(W),files=[rec(p) for p in files+[W/'controls/manifest.json']],manifest=pin(W/'controls/manifest.json'),runner=pin(W/'controls/run_audit_only.py'),config=pin(W/'controls/config.json'),readiness=pin(W/'readiness.json'),new_native_actions=1,reused_original_successful_actions=3,original_failed_fourth_preserved=True,native_actions_by_preparer=0))
print(json.dumps(dict(path_map=pin(W/'path_map.json'),manifest=pin(W/'controls/manifest.json'),runner=pin(W/'controls/run_audit_only.py'),config=pin(W/'controls/config.json'),readiness=pin(W/'readiness.json'),checks=r['passed'],frozen_files=len(files),command='taskset -c 7 python '+str(W/'controls/run_audit_only.py')+' '+pin(W/'controls/manifest.json')['sha256']),indent=2))
