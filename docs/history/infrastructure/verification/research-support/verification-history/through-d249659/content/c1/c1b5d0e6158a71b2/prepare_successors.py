#!/usr/bin/env python3
"""Prepare two independent location-only successors; invoke no Lean/checker."""
from pathlib import Path
import copy,difflib,hashlib,json,os
S=Path(__file__).resolve().parent
B=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc')
RT=Path('/workspace/library-files/p196-root131-runtime-ram-recovery-5c8c105226cc')
PATHSOURCE=Path('/workspace/library-files/p196-root94-runtime-recovery-5c8c105226cc/official/lean-4.19.0-linux/src/lean/Lean/Util/Path.lean')
def pin(b):
 if isinstance(b,Path):b=b.read_bytes()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}
def jb(q):return (json.dumps(q,indent=2)+'\n').encode()
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists(),str(p);p.write_bytes(b);return pin(b)
assert os.sched_getaffinity(0)=={6}
rq=json.loads((RT/'restoration.json').read_bytes());assert rq['status']=='EXACT_OFFICIAL1471_OLEAN_RAM_COPY' and rq['file_count']==1471
specs=[('71110',B/'root129-seven-eleven-ten-native-v1',B/'root131-seven-eleven-ten-runtime-native-retry-v2',Path('/dev/shm/p196-root131-seven-eleven-ten-runtime-5c8c105226cc-v2'),6697),('3410',B/'root129-three-four-ten-native-v1',B/'root131-three-four-ten-runtime-native-v2',Path('/dev/shm/p196-root131-three-four-ten-runtime-5c8c105226cc-v2'),None)]
handoffs=[]
for label,O,W,R,session in specs:
 assert not W.exists() and not R.exists()
 oldC=json.loads((O/'controls/config.json').read_bytes());oldP=json.loads((O/'input/providers.json').read_bytes())
 if not (O/'controls/manifest.json').exists():
  assert label=='3410' and not (O/'stage/attempts').exists()
  ready=json.loads((O/'readiness.json').read_bytes());assert ready['status']=='PASS_NO_NATIVE' and ready['passed']==9789 and ready['failed']==0
  files=[]
  for p in sorted(O.rglob('*')):
   assert not p.is_symlink()
   if not p.is_file():continue
   rel=str(p.relative_to(O))
   if rel.startswith('stage/') and rel!='stage/restoration.json':continue
   assert p.suffix not in ('.olean','.pyc')
   files.append(dict(relative_path=rel,**pin(p)))
  put(O/'controls/manifest.json',jb(dict(schema='p196.three-four-ten.original-prepared-manifest.v1',status='SEALED_NEVER_INVOKED_LOCATION_SUCCESSOR_SELECTED',files=files,native_actions=0,providers=129,targets=1,full_theorem_assertions=5,definition_body_assertions=0)))
 M=json.loads((O/'controls/manifest.json').read_bytes())
 for p in M['files']:assert pin(O/p['relative_path'])==norm(p)
 assert len(oldC['targets'])==1 and oldC['limits']==dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1)
 if session:
  A=O/'stage/attempts/BSevenElevenTenFourthBound/attempt01';q=json.loads((A/'outcome.json').read_bytes())
  assert pin(A/'outcome.json')['git_blob']=='183279b217e77e551194d5f89a2ba02cc8dd7f6d'
  assert q['status']=='FAILED_PRESERVED' and len(q['actions'])==1 and q['actions'][0]['wall_timeout'] and q['actions'][0]['exit_code']==-9
  for p in sorted(A.iterdir()):
   if p.is_file():put(W/'reference/original6697'/p.name,p.read_bytes())
 for p in M['files']:
  rel=p['relative_path'];b=(O/rel).read_bytes()
  if rel.startswith('readiness') or rel.startswith('stage/'):
   put(W/'reference/location_original'/rel,b)
  else:put(W/rel,b)
 put(W/'reference/location_original/controls/manifest.json',(O/'controls/manifest.json').read_bytes())
 for rel in ['controls/config.json','controls/common.py','controls/run_pair.py','controls/ram_guard.py']:
  put(W/'reference/location_original'/rel,(O/rel).read_bytes())
 report=put(W/'input/runtime_location/restoration.json',(RT/'restoration.json').read_bytes())
 official=put(W/'input/runtime_location/runtime_manifest.json',(RT/'runtime_manifest.json').read_bytes())
 pathsource=put(W/'input/runtime_location/LeanUtilPath.lean.txt',PATHSOURCE.read_bytes())
 assert any(p['path']=='src/lean/Lean/Util/Path.lean' and p['bytes']==pathsource['bytes'] and p['sha256']==pathsource['sha256'] for p in json.loads((RT/'runtime_manifest.json').read_bytes())['files'])
 C=copy.deepcopy(oldC);C.update(schema='p196.runtime-location-singleton-successor.v2',status='SOURCE_PROVIDER_SCOPE_LITERAL_ONLY_RUNTIME_IMPORT_LOCATION_CHANGED',ram_stage=str(R),persistent_evidence_root=str(W/'stage'))
 C['runtime_library_relocation']=dict(kind='OFFICIAL1471_OLEAN_RAM_IMPORT_PATH_ONLY',root=rq['ram_root'],library_entry=rq['lean_path_entry'],lean_path=os.pathsep.join([str(R/'lib'),rq['lean_path_entry']]),report=dict(relative_path='input/runtime_location/restoration.json',**report),official_manifest=dict(relative_path='input/runtime_location/runtime_manifest.json',**official),lookup_implementation=dict(relative_path='input/runtime_location/LeanUtilPath.lean.txt',**pathsource),compiler_checker_paths_changed=False,new_limit_or_axiom_policy=False,source_provider_scope_unchanged=True)
 C['location_successor_origin']=dict(context=str(O),manifest=pin(O/'controls/manifest.json'),config=pin(O/'controls/config.json'),original_session=session,original_status='FAILED_PRESERVED_EMPTY_LOG_WALL_TIMEOUT' if session else 'PREPARED_NOT_RUN',original_readiness=pin(O/'readiness.json'),accepted_actions_carried=0,native_actions_by_preparation=0)
 C['authority_inputs']=list(oldC['authority_inputs'])+[dict(relative_path=str(p.relative_to(W)),**pin(p)) for p in sorted((W/'input/runtime_location').rglob('*')) if p.is_file()]
 cp=pin(jb(C));(W/'controls/config.json').write_bytes(jb(C))
 common=(O/'controls/common.py').read_text();original_common=common
 common=common.replace(pin(O/'controls/config.json')['sha256'],cp['sha256'])
 needle='    verify_ram_stage(C,W,R,need)\n';assert common.count(needle)==1
 common=common.replace(needle,needle+'    from runtime_location import verify_runtime_location\n    verify_runtime_location(C,W,R,exact,need)\n')
 assert common[common.index('def check_inputs('):]==original_common[original_common.index('def check_inputs('):]
 (W/'controls/common.py').write_text(common)
 runner=(O/'controls/run_pair.py').read_text();original_runner=runner
 needle="LEAN_PATH=str(R/'lib')";assert runner.count(needle)==1
 runner=runner.replace(needle,"LEAN_PATH=C['runtime_library_relocation']['lean_path']")
 block=lambda s:s[s.index("     text=action('strict-build'"):s.index('    except BaseException')]
 assert block(runner)==block(original_runner)
 (W/'controls/run_pair.py').write_text(runner)
 guard=(O/'controls/ram_guard.py').read_text();assert guard.count(oldC['ram_stage'])==1
 (W/'controls/ram_guard.py').write_text(guard.replace(oldC['ram_stage'],str(R)))
 put(W/'controls/runtime_location.py',(S/'runtime_location.py').read_bytes())
 put(W/'prepare_runtime_successor.py',Path(__file__).read_bytes())
 delta=''
 for rel in ['controls/config.json','controls/common.py','controls/run_pair.py','controls/ram_guard.py']:
  delta+=''.join(difflib.unified_diff((O/rel).read_text().splitlines(keepends=True),(W/rel).read_text().splitlines(keepends=True),fromfile='original/'+rel,tofile='selected/'+rel))
 put(W/'runtime_location_adaptation.diff',delta.encode())
 record=dict(schema='p196.runtime-library-location-delta.v1',context=str(W),source_context=str(O),selected_config=cp,original_config=pin(O/'controls/config.json'),original_manifest=pin(O/'controls/manifest.json'),runtime_report=report,source_audit_targets_literal=C['targets']==oldC['targets'],whole_providers_literal=(W/'input/providers.json').read_bytes()==(O/'input/providers.json').read_bytes(),runtime_executables_literal=C['runtime_paths']==oldC['runtime_paths'] and C['runtime']==oldC['runtime'],limits_axioms_literal=C['limits']==oldC['limits'] and C['allowed_axioms']==oldC['allowed_axioms'],literal_four_action_failure_registration_block=True,literal_shared_check_inputs=True,original_session=session,original_preserved=True,new_native_actions=0,accepted_provider_replays=0)
 put(W/'runtime_location_delta.json',jb(record))
 handoffs.append(dict(label=label,context=str(W),ram_stage=str(R),config=cp,native_actions=0))
put(S/'prepared_contexts.json',jb(dict(schema='p196.runtime-location-successors-prepared.v1',contexts=handoffs,native_actions=0)))
print(json.dumps(handoffs,indent=2))
