#!/usr/bin/env python3
"""Create a fresh source-repair successor from the immutable failed v1 scope."""
from pathlib import Path
import copy, difflib, hashlib, json, os, shutil

B=Path(__file__).resolve().parent
O=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root124-next687-four-native-v1')
W=O.parent/'root125-next687-four-native-retry-v2'
R=Path('/dev/shm/p196-root125-next687-four-5c8c105226cc-v2')
X=Path('/workspace/library-files/p196-root124-next687-four-evidence-5c8c105226cc')
E=Path('/workspace/library-files/p196-root124-next687-controls-export-5c8c105226cc')

def pin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def write(rel,b):
 q=W/rel;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b);return dict(relative_path=rel,**pin(b))
def dump(rel,x):return write(rel,(json.dumps(x,indent=2)+'\n').encode())
def blob(g):
 b=(B/'blobs'/g).read_bytes();assert pin(b)['git_blob']==g;return b
def desc(rel):return dict(relative_path=rel,**pin((W/rel).read_bytes()))

assert os.sched_getaffinity(0)=={6}
assert not W.exists() and not R.exists(),'fresh successor paths required'
manifest=(O/'controls/manifest.json').read_bytes()
assert pin(manifest)['git_blob']=='227b6fc8bfcc83746a5d643fc37b33902d4f581e'
M=json.loads(manifest);oldC=json.loads((O/'controls/config.json').read_bytes())
assert pin((O/'controls/config.json').read_bytes())['git_blob']=='fff7818ccdcb29b3a140f461766512849c8cc2d4'
omitted={'readiness.json','readiness_attempt01.json','stage/restoration.json','adaptation_diff.json','build_result.json'}
for p in M['files']:
 b=(O/p['relative_path']).read_bytes();assert pin(b)==normal(p)
 if p['relative_path'] not in omitted:write(p['relative_path'],b)
write('reference/original_v1_config.json',(O/'controls/config.json').read_bytes())
write('reference/original_v1_manifest.json',manifest)
write('reference/provider131.original.py',(O/'controls/provider_authority.py').read_bytes())
write('reference/source_peer.original.py',(O/'controls/source_peer.py').read_bytes())
write('reference/original_v1_adaptation_diff.json',(O/'adaptation_diff.json').read_bytes())
write('reference/original_controller_peer_map.json',blob('38a65e6969098ec5636a27f3ac11fff41f05971a'))

failure_map=(X/'remote_map.json').read_bytes();assert pin(failure_map)['git_blob']=='35644f244378e40362266ffd90198f0b3954a62e'
fm=json.loads(failure_map)
write('input/original_failure/remote_map.json',failure_map)
for p in fm['files']:
 rel=p['relative_path'];q=E/rel.split('/',1)[1] if rel.startswith('capture_tools/') else X/rel
 b=q.read_bytes();assert pin(b)==normal(p);write('input/original_failure/'+rel,b)
assert fm['accepted_targets']==0 and fm['later_targets']=='NOT_RUN_NO_ATTEMPT'

pm=json.loads(blob('b488c21800c127b65b0b01982c83914983481dee'))
write('peers/generic15915_delta/path_map.json',blob('b488c21800c127b65b0b01982c83914983481dee'))
for p in pm['files']:
 b=blob(p['git_blob']);assert pin(b)==normal(p);write('peers/generic15915_delta/'+p['relative_path'],b)
for rel,g in [('path_map.json','f677f3d155e22de355228ddef8912a87321de215'),('repair.json','60a09206ec4f702d0e85da06c13822c33e0c90ea'),('source.diff','7c58eb178998484c4d30958218f1bd78b16016a5')]:
 write('input/source_repair/'+rel,blob(g))
oldSource=(O/oldC['targets'][0]['source_path']).read_bytes()
newSource=blob('d83a50ccb5999647363575300ba2e90314354fa0')
write('input/source_repair/original_source.lean.txt',oldSource)
write(oldC['targets'][0]['source_path'],newSource)
for f in ('source_repair.py','source_peer.py','provider_authority.py'):write('controls/'+f,(B/f).read_bytes())
C=copy.deepcopy(oldC)
C['targets'][0]['source']=pin(newSource)
C['ram_stage']=str(R);C['persistent_evidence_root']=str(W/'stage')
for n,root in C['retained_provider_reference_roots'].items():
 if root.startswith(str(O)+'/'):C['retained_provider_reference_roots'][n]=str(W)+root[len(str(O)):]
sat=next(t for t in C['targets'] if t['short']=='saturated')
sp=json.loads((W/sat['source_plan_path']).read_bytes());n=C['targets'][0]['module'];row=sp['providers'][n]
join=dict(schema='p196.generic15915.repaired-earlier-target-join.v1',consumer=sat['module'],module=n,frozen_provider_record=row,selected_source=pin(newSource),unchanged_audit=C['targets'][0]['audit'],delta_peer='b488c21800c127b65b0b01982c83914983481dee',repair_record='60a09206ec4f702d0e85da06c13822c33e0c90ea',activation='ONLY_AFTER_EARLIER_TARGET_ALL_FOUR_ACTUAL_GATES',original_plan_modified=False,accepted_provider_replays=0)
dump('input/source_repair/pending_source_join.json',join)
C['source_successor']=dict(
 module=n,original_context=str(O),original_session=39998,
 original_config=desc('reference/original_v1_config.json'),original_manifest=desc('reference/original_v1_manifest.json'),
 original_source=desc('input/source_repair/original_source.lean.txt'),repair_record=desc('input/source_repair/repair.json'),
 source_diff=desc('input/source_repair/source.diff'),delta_peer_map=desc('peers/generic15915_delta/path_map.json'),
 failure_map=desc('input/original_failure/remote_map.json'),original_controller_peer_map=desc('reference/original_controller_peer_map.json'),
 pending_source_join=desc('input/source_repair/pending_source_join.json'),
 literal_helpers={p:desc(p) for p in ('reference/provider131.original.py','reference/source_peer.original.py')},
 historical_view_policy='ONLY_ONE_SOURCE_PIN_FOR_LITERAL_ORIGINAL_PEER_AND_PROVIDER_CHECKS',
 no_original_context_mutation=True,source_plans_modified=False,native_actions=0)
C['repair_authorities']={n:desc('input/source_repair/repair.json')}
C['original_whole_review']={n:C['source_peers'][0]}
C['authority_inputs']=[desc(str(p.relative_to(W))) for root in ('input','peers') for p in sorted((W/root).rglob('*')) if p.is_file()]
config=dump('controls/config.json',C)
common=(O/'controls/common.py').read_text();oldHash=pin((O/'controls/config.json').read_bytes())['sha256']
assert common.count(oldHash)==1
write('controls/common.py',common.replace(oldHash,config['sha256']).encode())
ram=(O/'controls/ram_guard.py').read_text();assert ram.count(oldC['ram_stage'])==1
write('controls/ram_guard.py',ram.replace(oldC['ram_stage'],str(R)).encode())
readme='''# Next687 exact two-hunk successor

Original39998 failed only its first strict build. Complete original failure, action,
log, original controls and later-three NOT_RUN records are preserved. No original
gate passed, and no old acceptance is inferred. Original8810 remains UNKNOWN.

The reviewed generic15915 source changes exactly two proof expressions (+185 bytes).
All other sources and all four audits, source plans, provider rows, graph, full
public types and predicate bodies remain literal. The generic private scalar type
used by saturated68715 is unchanged. Its proof and one cut2 proof are the only edits.

The original131 provider verifier and four whole-source peer verifier are copied
literally. A new exact inverse/peer/failure verifier constructs a separately labelled
historical-source view for those two verifiers only. Actual target C and all runtime
source hashes remain the repaired source. The frozen saturated pending row is joined
explicitly to that source, activated only after generic15915 passes all four gates.

The runner, four gate bodies, failure/registration sequence, scope verifier,
check_inputs, compiler/checker, 1200s/8GiB/one-thread caps and CPU7 stay unchanged.
CPU6 stages exact131 already accepted pairs and four uncompiled targets into a new
owned RAM directory. No supplier compile or replay. Env alone invokes native.
'''
write('README.md',readme.encode())
changes=[]
for p in M['files']:
 rel=p['relative_path'];q=W/rel
 if q.is_file() and pin(q.read_bytes())!=normal(p):
  before=(O/rel).read_bytes();after=q.read_bytes()
  changes.append(dict(relative_path=rel,original=pin(before),selected=pin(after),diff=''.join(difflib.unified_diff(before.decode().splitlines(True),after.decode().splitlines(True),fromfile='original/'+rel,tofile='successor/'+rel))))
added=[desc(str(p.relative_to(W))) for p in sorted(W.rglob('*')) if p.is_file() and str(p.relative_to(W)) not in {x['relative_path'] for x in M['files']}]
dump('adaptation_diff.json',dict(schema='p196.next687.repair-successor-controller-delta.v1',original_context=str(O),original_manifest=pin(manifest),source_repair='60a09206ec4f702d0e85da06c13822c33e0c90ea',narrow_peer='b488c21800c127b65b0b01982c83914983481dee',changed=changes,added=added,omitted_prior_generated_outputs=sorted(omitted),literal_runner=(W/'controls/run_pair.py').read_bytes()==(O/'controls/run_pair.py').read_bytes(),literal_scope=(W/'controls/scope_authority.py').read_bytes()==(O/'controls/scope_authority.py').read_bytes(),unchanged_provider_rows=(W/'input/providers.json').read_bytes()==(O/'input/providers.json').read_bytes(),native_actions=0))
dump('build_result.json',dict(status='FRESH_SUCCESSOR_INPUTS_PREPARED_NO_NATIVE',workspace=str(W),ram_stage=str(R),config=config,changed_original_paths=[x['relative_path'] for x in changes],new_owned_paths=len(added),providers=131,targets=4,source_plans_modified=False,accepted_provider_replays=0,native_actions=0))
for p in M['files']:assert pin((O/p['relative_path']).read_bytes())==normal(p),'original frozen bytes changed'
print((W/'build_result.json').read_text())
