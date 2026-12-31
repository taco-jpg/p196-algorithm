"""Seal the exact138/140 D9 controls after pure preflight; native remains Root-owned."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parent
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def write(p,j):assert not p.exists(),str(p);p.write_text(json.dumps(j,indent=2)+'\n')
assert not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists()
r=json.loads((W/'readiness.json').read_bytes())
assert r['status']=='PASS_READY_ROOT_ONLY_NATIVE' and r['failed']==0 and r['error'] is None
assert (r['providers'],r['graph_count'],r['targets'],r['full_theorems'],r['definition_signatures'],r['axiom_endpoints'])==(138,140,2,4,2,6)
for f in r['checked_files']:
 p=W/f['relative_path'];assert p.is_file() and not p.is_symlink()
 assert dig(p.read_bytes())=={k:f[k] for k in ('bytes','sha256','git_blob')}
files=sorted(p for p in W.rglob('*') if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and not str(p.relative_to(W)).startswith('stage/lib/') and p not in (W/'path_map.json',W/'controls/manifest.json'))
assert {str(p.relative_to(W)) for p in files}=={f['relative_path'] for f in r['checked_files']}|{'readiness.json'}
manifest=dict(schema='p196.root105.d9-exact138-frozen-controls.v1',status='PREPARED_UNEXECUTED',files=[rec(p) for p in files],
 provider_count=138,target_count=2,graph_count=140,component_nodes=[134,140],full_theorem_assertions=4,
 definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=6,new_planned_proof_actions=8,
 accepted_dependency_replays=0,accepted_dependency_rebuilds=0,partial_batch_parent_qualification_preserved=True)
write(W/'controls/manifest.json',manifest)
selection=json.loads((W/'input/peer_selection.json').read_bytes())
write(W/'path_map.json',dict(schema='p196.root105.d9-exact138-control-packet.v1',status='PREPARED_UNEXECUTED',control_root=str(W),
 files=[rec(p) for p in files+[W/'controls/manifest.json']],frozen_manifest=pin(W/'controls/manifest.json'),
 runner=pin(W/'controls/run_fourth_selected.py'),config=pin(W/'controls/config.json'),preflight=pin(W/'readiness.json'),
 selected_source_plan=pin(W/'input/source_packet/dependency_plan.json'),selected_source_peer=selection['report'],
 parent_repair_compatibility=pin(W/'input/parent_repair_compatibility.json'),
 accepted_parent_join=pin(W/'input/additive_parent_join.json'),original_accepted_base_join=pin(W/'input/preparation_records/base_inventory_join.json'),
 native_actions=0,accepted_dependency_replays=0,accepted_dependency_rebuilds=0))
for f in manifest['files']:assert dig((W/f['relative_path']).read_bytes())=={k:f[k] for k in ('bytes','sha256','git_blob')}
print(json.dumps(dict(path_map=pin(W/'path_map.json'),manifest=pin(W/'controls/manifest.json'),runner=pin(W/'controls/run_fourth_selected.py'),
 config=pin(W/'controls/config.json'),readiness=pin(W/'readiness.json'),checks=r['passed'],frozen_files=len(files),
 command='taskset -c 7 python '+str(W/'controls/run_fourth_selected.py')+' '+pin(W/'controls/manifest.json')['sha256']),indent=2))
