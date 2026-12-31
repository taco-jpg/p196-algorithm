#!/usr/bin/env python3
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parent
def pin(p):
 b=p.read_bytes();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
assert json.loads((W/'readiness.json').read_text())['status']=='PASS_NO_NATIVE'
assert not (W/'stage/attempts').exists() and not (W/'controls/manifest.json').exists()
files=[dict(relative_path=str(p.relative_to(W)),**pin(p)) for p in sorted(W.rglob('*')) if p.is_file() and '__pycache__' not in p.parts and p.name not in ('path_map.json','manifest.json')]
manifest=dict(schema='p196.1242.audit-only-frozen-manifest.v2',files=files,new_planned_native_actions=1,original_successful_actions_reused=3,source_changed=False,audit_changed=False,object_changed=False,accepted_dependency_replays=0)
(W/'controls/manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
mp=pin(W/'controls/manifest.json')
out=dict(schema='p196.1242.audit-only-control-map.v2',status='SEALED_READY_ROOT_NATIVE_ONLY',workspace=str(W),manifest=mp,files=files+[dict(relative_path='controls/manifest.json',**mp)],command=f'taskset -c 7 python {W}/controls/run_audit_only.py {mp["sha256"]}',native_actions=0)
(W/'path_map.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'files':len(out['files']),'manifest':mp,'path_map':pin(W/'path_map.json'),'command':out['command']}))
