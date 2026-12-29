"""Freeze exact reviewed preparation after its read-only preflight."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parent
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def write(p,j):assert not p.exists(),str(p);p.write_text(json.dumps(j,indent=2)+'\n')
assert not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists()
r=json.loads((W/'readiness.json').read_bytes());assert r['status']=='PASS_READY_ROOT_ONLY_NATIVE' and r['failed']==0
files=sorted(p for p in W.rglob('*') if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and not str(p.relative_to(W)).startswith('stage/lib/') and p not in (W/'path_map.json',W/'controls/manifest.json'))
manifest=dict(schema='p196.sixteen-thirteen-eight-plus-namespace-frozen-controls.v3',status='PREPARED_UNEXECUTED',files=[rec(p) for p in files],provider_count=129,target_count=1,graph_count=130,full_theorem_assertions=2,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=4,new_proof_actions=4,accepted_dependency_replays=0)
write(W/'controls/manifest.json',manifest)
write(W/'path_map.json',dict(schema='p196.sixteen-thirteen-eight-plus-namespace-control-packet.v3',status='PREPARED_UNEXECUTED',control_root=str(W),files=[rec(p) for p in files+[W/'controls/manifest.json']],frozen_manifest=pin(W/'controls/manifest.json'),runner=pin(W/'controls/run_sixteen_thirteen_eight_plus.py'),config=pin(W/'controls/config.json'),preflight=pin(W/'readiness.json'),selected_source_peer_maps=[json.loads((W/'input/peer_selection.json').read_bytes())['map']['git_blob'],json.loads((W/'input/namespace_delta_selection.json').read_bytes())['map']['git_blob']],native_actions=0,accepted_dependency_replays=0))
for f in manifest['files']:assert dig((W/f['relative_path']).read_bytes())=={k:f[k] for k in ('bytes','sha256','git_blob')}
print(json.dumps(dict(path_map=pin(W/'path_map.json'),manifest=pin(W/'controls/manifest.json'),runner=pin(W/'controls/run_sixteen_thirteen_eight_plus.py'),config=pin(W/'controls/config.json'),readiness=pin(W/'readiness.json'),checks=r['passed'],frozen_files=len(files),command='taskset -c 7 python '+str(W/'controls/run_sixteen_thirteen_eight_plus.py')+' '+pin(W/'controls/manifest.json')['sha256']),indent=2))
