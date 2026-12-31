"""Seal exact128/129 thin-only controls without native execution or core replay."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parent
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def write(p,j):assert not p.exists(),str(p);p.write_text(json.dumps(j,indent=2)+'\n')
assert not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists() and not (W/'stage/completion.json').exists()
r=json.loads((W/'readiness.json').read_bytes())
assert r['status']=='PASS_READY_ROOT_ONLY_NATIVE' and r['failed']==0 and r['error'] is None
assert (r['providers'],r['graph_count'],r['targets'],r['full_theorems'],r['definition_signatures'],r['definition_body_assertions'],r['axiom_endpoints'])==(128,129,1,2,1,1,3)
assert r['native_actions']==r['accepted_dependency_compilations']==r['accepted_dependency_replays']==0
assert r['core_provider_recompiled'] is False and r['core_provider_replayed'] is False and r['original_partial_context_completion_imputed'] is False
for f in r['checked_files']:
    p=W/f['relative_path'];assert p.is_file() and not p.is_symlink()
    assert dig(p.read_bytes())=={k:f[k] for k in ('bytes','sha256','git_blob')}
files=sorted(p for p in W.rglob('*') if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and not str(p.relative_to(W)).startswith('stage/lib/') and p not in (W/'path_map.json',W/'controls/manifest.json'))
assert {str(p.relative_to(W)) for p in files}=={f['relative_path'] for f in r['checked_files']}|{'readiness.json'}
manifest=dict(schema='p196.boundary.thin-clock.exact128-frozen-controls.v1',status='PREPARED_UNEXECUTED',files=[rec(p) for p in files],
 provider_count=128,target_count=1,graph_count=129,full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=3,
 new_planned_proof_actions=4,accepted_dependency_replays=0,accepted_dependency_rebuilds=0,core_provider_recompiled=False,core_provider_replayed=False,
 original_partial_context_completion_imputed=False)
write(W/'controls/manifest.json',manifest)
C=json.loads((W/'controls/config.json').read_bytes())
write(W/'path_map.json',dict(schema='p196.boundary.thin-clock.exact128-control-packet.v1',status='PREPARED_UNEXECUTED',control_root=str(W),
 files=[rec(p) for p in files+[W/'controls/manifest.json']],frozen_manifest=pin(W/'controls/manifest.json'),runner=pin(W/'controls/run_thin.py'),
 config=pin(W/'controls/config.json'),preflight=pin(W/'readiness.json'),selected_source_plan=pin(W/'input/source_graph_plan.json'),
 frozen_author_plan=pin(W/'input/inherited_boundary/input/source_packet/dependency_plan.json'),
 original_source_peer=pin(W/'input/inherited_boundary/peers/independent/path_map.json'),
 name_delta_peer=pin(W/'input/inherited_boundary/peers/name_delta/report.json'),clock_delta_peer=pin(W/'peers/clock_delta/report.json'),
 repair=pin(W/'input/clock_repair/repair.json'),partial_core_publication=pin(W/'input/accepted_core/publication_map.json'),
 core_provider_record=C['retained_acceptances']['P196.Direct196Overflow.BSixFourteenFifteenBoundary'],
 native_actions=0,accepted_dependency_replays=0,accepted_dependency_rebuilds=0,original_partial_context_completion_imputed=False))
for f in manifest['files']:assert dig((W/f['relative_path']).read_bytes())=={k:f[k] for k in ('bytes','sha256','git_blob')}
print(json.dumps(dict(path_map=pin(W/'path_map.json'),manifest=pin(W/'controls/manifest.json'),runner=pin(W/'controls/run_thin.py'),
 config=pin(W/'controls/config.json'),readiness=pin(W/'readiness.json'),checks=r['passed'],frozen_files=len(files),
 command='taskset -c 7 python '+str(W/'controls/run_thin.py')+' '+pin(W/'controls/manifest.json')['sha256']),indent=2))
