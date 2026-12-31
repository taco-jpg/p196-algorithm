#!/usr/bin/env python3
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parent
def pin(p):
 b=p.read_bytes();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
cpu=json.loads((W/'input/hosted_cpu.json').read_bytes())
ready=json.loads((W/'readiness.json').read_bytes());assert ready['status']=='PASS_NO_NATIVE' and ready['failed']==0
assert not (W/'controls/manifest.json').exists() and not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists()
files=[dict(relative_path=str(p.relative_to(W)),**pin(p)) for p in sorted(W.rglob('*')) if p.is_file() and '__pycache__' not in p.parts and p not in (W/'path_map.json',W/'controls/manifest.json')]
m=dict(schema='p196.1510-unchanged-continuation.frozen-controls.v1',files=files,existing_accepted_providers=124,new_targets=1,graph_nodes=125,full_theorem_assertions=2,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=2,new_required_actions=4,accepted_dependency_compilations=0,accepted_dependency_replays=0)
(W/'controls/manifest.json').write_text(json.dumps(m,indent=2)+'\n');mp=pin(W/'controls/manifest.json')
out=dict(schema='p196.1510-unchanged-continuation.control-path-map.v1',status='SEALED_READY_ROOT_NATIVE_ONLY',workspace=str(W),manifest=mp,files=files+[dict(relative_path='controls/manifest.json',**mp)],readiness=pin(W/'readiness.json'),command=f'taskset -c {cpu["selected_cpu"]} python3 -B {W}/controls/run_pair.py {mp["sha256"]}',native_actions=0)
(W/'path_map.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'frozen_files':len(files),'manifest':mp,'path_map':pin(W/'path_map.json'),'command':out['command']}))
