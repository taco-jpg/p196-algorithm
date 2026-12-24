#!/usr/bin/env python3
"""Prepare the separate depth2 hosted route. Never dispatch or launch native tools."""
import ast, hashlib, json, shutil, zipfile
from pathlib import Path

ROOT=Path('/workspace/scratch/ee28969dc423')
OUT=Path(__file__).resolve().parent
OLD=ROOT/'evidence/hosted_v2_run_51660725300/snapshot/hosted-packet'
GATE=ROOT/'evidence/depth2_gate'
MODULE='P196.NeutralNineCap.EightBulkWidthTwoActualInletPathExclusion'
SOURCE_SHA='703ea3e02342a4e087a239ea399114dbd6af7e37f710334a549b8a980fd45d7f'
CONTROLLER_SHA='f7a96e44674c73c7a8fae8476d88efc5cb909c238d5c06271b50a3d14be15363'
INPUT_SHA='7f73221a440ce6acc167128f42be237921adb4203dd35fb97182a25fcbd964fa'
REPO='taco-jpg/p196-algorithm'
CP='research/checkpoints/serotine24-same-tail-20261224/'
PACKET=CP+'hosted-depth2-width2-31'
BRANCH='research/serotine24-depth2-width2-hosted-31-20261224'
CHECKPOINT='10f4d40bfbb7ec293248883ee51f7178d0838ac4'
CONTROLLER_ZIP=ROOT/'evidence/depth2_reviewed_checkpoint/reviewed_controller_source.zip'
CONTROLLER_CARRIER={'commit':CHECKPOINT,'path':CP+'research/depth2_reviewed_gate/reviewed_controller_source.zip',
 'sha256':'e8f88eefd2db0f72184c556cfa13e8c5c2f48a47a175cfe7ad98468b987a4685','bytes':179151}
ADDITIONAL_ZIP=Path('/tmp/p196-r24-review/depth2_additional13.zip')
ADDITIONAL_CARRIER={'commit':'361fdff2f1eed499384c2c637e2be07d4c48c7e6',
 'path':CP+'research/depth2_lean_source/depth2_additional13.zip',
 'sha256':'529c204e0119e70b8a71df12493cb61ecfd2683306adb04d40074052f75eec7d','bytes':1615685}

def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(Path(p).read_text())
def canonical(v):return (json.dumps(v,indent=2,sort_keys=True)+'\n').encode()
def pin(p):return {'path':str(p),'sha256':sha(p),'bytes':Path(p).stat().st_size}
def save_bytes(path,data):
 path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
 if path.exists():assert path.read_bytes()==data,'Preserve existing differing route input first: '+str(path)
 else:path.write_bytes(data)
def save(path,value):save_bytes(path,canonical(value))
def member(path,name):
 with zipfile.ZipFile(path) as z:
  matches=[i for i in z.infolist() if i.filename==name]
  assert len(matches)==1 and not matches[0].is_dir()
  return z.read(matches[0])
def repo_locator(carrier,name):
 return {'provider':'github_repository','repository':REPO,'commit':carrier['commit'],
         'path':carrier['path'],'archive_member_chain':[name]}

assert sha(GATE/'gate.py')==CONTROLLER_SHA and sha(GATE/'input_manifest.json')==INPUT_SHA
assert sha(GATE/'delta_review.json')=='11d1cab4dc937071eba512e3e00f34a3ec58260f2d61182988335c453cf002f3'
assert sha(OLD/'host_runner.py')=='b1dcb5e9ad26c01637c1f460ad35382e74f531892d284fba461e8828ffc2d633'
for p,c in [(CONTROLLER_ZIP,CONTROLLER_CARRIER),(ADDITIONAL_ZIP,ADDITIONAL_CARRIER)]:
 assert sha(p)==c['sha256'] and p.stat().st_size==c['bytes']
source=OLD/'host_runner.py';wrapper=source.read_text()
replacements=[("one unchanged controller223 stage","one unchanged controllerf7a96 stage"),
 ("OUT = ROOT / 'evidence/continuation_v2_gate'","OUT = ROOT / 'evidence/depth2_gate'"),
 ('P196.NeutralNineCap.EightBulkCompleteWidthContinuationV2',MODULE),
 ('P196/NeutralNineCap/EightBulkCompleteWidthContinuationV2','P196/NeutralNineCap/EightBulkWidthTwoActualInletPathExclusion'),
 ('202ad93bdb2e74f248621579ed4517c3f281d183876e84c8832f2da20ce66fa4',SOURCE_SHA),
 ('223af09fd108f40a46988b01cbfdcf03e960acb3cea0394902de27f8a2b353c6',CONTROLLER_SHA),
 ('b3cb57232c2e962ad75ae66b3b41922759e2df76b2cbb55197c7cc91118f0a7d',INPUT_SHA),
 ('p196-isolated-hosted-v2','p196-isolated-hosted-depth2'),
 ('(31,155,13)','(31,103,13)'),
 ("[None,'','/root/fullwidth_boundary']","[None,'','/root/dependency_audit']"),
 ('AUTHORIZED_ISOLATED_HOSTED_V2','AUTHORIZED_ISOLATED_HOSTED_DEPTH2'),
 ("value.get('prior_local_request_withdrawn') is True","value.get('other_native_lanes_clear') is True"),
 ('Exclusivity or withdrawal pending','Native lane exclusivity pending'),
 ("'local_request_withdrawal_reference'","'lane_exclusivity_reference'"),
 ('Original controller223 differs','Frozen depth2 controller differs'),
 ("plan['bridge_gate']['status']","plan['dependency_gate']['status']"),
 ('[31,0]+[3]*10+[1]','[8,0]+[3]*10+[1]'),
 ("'separate_six_included':False","'physical_return_consumer_included':False,'v2_source_included':False"),
 ('p196-r24-hosted-logs','p196-r24-depth2-hosted-logs')]
for old,new in replacements:
 assert old in wrapper,old
 wrapper=wrapper.replace(old,new)
save_bytes(OUT/'host_runner.py',wrapper.encode())
workflow=(OLD/'workflow.yml.txt').read_text()
workflow=workflow.replace('research/serotine24-continuation-v2-hosted-31-20261224',BRANCH)
workflow=workflow.replace(CP+'hosted-v2-31',PACKET)
workflow=workflow.replace('Serotine24 frozen V2 hosted 31','Serotine24 width2 actual-inlet hosted 31')
workflow=workflow.replace('serotine24-frozen-v2-hosted-31','serotine24-depth2-width2-hosted-31')
workflow=workflow.replace('frozen-v2:','frozen-depth2:').replace('frozen V2 stage','frozen width2 stage')
workflow=workflow.replace('p196-r24-hosted-logs','p196-r24-depth2-hosted-logs')
workflow=workflow.replace('p196-r24-v2-','p196-r24-depth2-').replace('serotine24-v2-','serotine24-depth2-')
save_bytes(OUT/'workflow.yml.txt',workflow.encode())
save_bytes(OUT/'history/b1dcb5e9-host_runner.py',source.read_bytes())
save_bytes(OUT/'history/e404bec3-restore.py',(OLD/'restore.py').read_bytes())
save_bytes(OUT/'history/14bfd755-workflow.yml.txt',(OLD/'workflow.yml.txt').read_bytes())

old_inventory=read(OLD/'artifact_inventory.json');old_locators=read(OLD/'input_byte_locators.json')
manifest=read(GATE/'input_manifest.json')
old_rows={(r['module'],r['role']):r for r in old_locators['required_overlay_files']}
e8_archive=Path(next(x['local_exact_copy'] for x in old_locators['local_archives_indexed'] if x['artifact_id']==17787307302))
assert sha(e8_archive)==old_inventory['providers']['e8_artifact']['digest'].removeprefix('sha256:')
overlay_rows=[];partition={'existing_e8_files':0,'additional13_files':0}
for item in manifest['imports']:
 for role in ['source','object']:
  expected=item[role+'_sha256'];destination=Path(item[role]);old=old_rows.get((item['module'],role))
  if old and old['expected_sha256']==expected:
   locator=old['locator'];assert locator['artifact_id']==17787307302
   data=member(e8_archive,locator['archive_member_chain'][0]);partition['existing_e8_files']+=1
  else:
   name=('sources/' if role=='source' else 'lib/')+str(Path(*item['module'].split('.')).with_suffix('.lean' if role=='source' else '.olean'))
   locator=repo_locator(ADDITIONAL_CARRIER,name);data=member(ADDITIONAL_ZIP,name);partition['additional13_files']+=1
  assert hashlib.sha256(data).hexdigest()==expected and destination.read_bytes()==data
  overlay_rows.append({'module':item['module'],'role':role,'destination':str(destination),'expected_sha256':expected,
   'expected_bytes':len(data),'locator':locator,'actual_provider_bytes_read_and_matched':True})
assert partition=={'existing_e8_files':180,'additional13_files':26}
save(OUT/'input_byte_locators.json',{'schema':'p196-depth2-exact-existing-import-locators-v1','module':MODULE,
 'source_sha256':SOURCE_SHA,'controller_sha256':CONTROLLER_SHA,'pair_count':103,'file_count':206,
 'required_overlay_files':overlay_rows,'partition':partition,'native_processes_launched':0,'old_rebuilds':0,'old_replays':0})

extra=[]
with zipfile.ZipFile(CONTROLLER_ZIP) as z:
 for info in z.infolist():
  if info.is_dir() or info.filename=='controller.lock':continue
  destination=GATE/info.filename;data=z.read(info)
  assert destination.read_bytes()==data
  extra.append({'destination':str(destination),'expected_bytes':len(data),'expected_sha256':hashlib.sha256(data).hexdigest(),
   'locator':repo_locator(CONTROLLER_CARRIER,info.filename),'role':'reviewed_controller_source_and_acceptance_evidence'})
for item in manifest['preserved_history']:
 name=str(Path(item['snapshot']).relative_to(GATE));data=member(CONTROLLER_ZIP,name)
 assert Path(item['original']).read_bytes()==data and hashlib.sha256(data).hexdigest()==item['sha256']
 extra.append({'destination':item['original'],'expected_bytes':len(data),'expected_sha256':item['sha256'],
  'locator':repo_locator(CONTROLLER_CARRIER,name),'role':'exact_original_parent_control_history'})
name='source/P196/NeutralNineCap/EightBulkWidthTwoActualInletPathExclusion.lean';data=member(CONTROLLER_ZIP,name)
assert hashlib.sha256(data).hexdigest()==SOURCE_SHA
extra.append({'destination':manifest['target']['compile_source'],'expected_bytes':len(data),'expected_sha256':SOURCE_SHA,
 'locator':repo_locator(CONTROLLER_CARRIER,name),'role':'new_uncompiled_source_snapshot'})
assert len({x['destination'] for x in extra})==len(extra)==50
assert not any('PhysicalReturnExclusion' in x['destination'] or 'CompleteWidthContinuationV2.lean' in x['destination'] for x in extra)
save(OUT/'checkpoint_restore_map.json',{'schema':'p196-depth2-existing-checkpoint-restore-map-v1',
 'commit':CHECKPOINT,'repository':REPO,'controller_sha256':CONTROLLER_SHA,'source_sha256':SOURCE_SHA,
 'input_manifest_sha256':INPUT_SHA,'files':extra,'file_count':50,'excluded_sources':['EightBulkWidthTwoPhysicalReturnExclusion','EightBulkCompleteWidthContinuationV2'],
 'new_target_object_must_remain_absent':True,'native_processes_launched':0,'old_rebuilds':0,'old_replays':0})
inventory={'schema':'p196-depth2-existing-artifact-inventory-v1',
 'providers':{k:old_inventory['providers'][k] for k in ['runtime_artifact','e8_artifact']},
 'runtime':old_inventory['runtime'],'repository_carriers':[CONTROLLER_CARRIER,ADDITIONAL_CARRIER],
 'accepted_pair_partition':{'existing_e8_artifact':90,'existing_additional13_checkpoint':13},
 'provider_byte_verification':'All206 local provider source/object members were read and matched to the frozen103-pair overlay; no native rebuild or replay.',
 'runtime_provenance':'Same pinned runtime as actual restore-pass run51660725300. Fresh hosted download and exact archive/tar/binary checks remain mandatory.',
 'prior_runtime_restore_receipt':pin(OLD/'restore_receipt.json'),
 'source_or_object_bytes_missing':[],'new_dependency_archives_created':0,'native_processes_launched':0}
save(OUT/'artifact_inventory.json',inventory)

old_restore=(OLD/'restore.py').read_text();tree=ast.parse(old_restore)
replacement_text=(OUT/'restore_functions.py.txt').read_text();replacement_tree=ast.parse(replacement_text)
functions={n.name:ast.get_source_segment(replacement_text,n) for n in replacement_tree.body if isinstance(n,ast.FunctionDef)}
lines=old_restore.splitlines(keepends=True);changes=[]
for n in tree.body:
 if isinstance(n,ast.FunctionDef) and n.name in functions:changes.append((n.lineno-1,n.end_lineno,functions[n.name]+'\n'))
for begin,end,new in sorted(changes,reverse=True):lines[begin:end]=[new]
restore=''.join(lines).replace("CHECKPOINT='23c40522c67ab9f4482f0f2bebc7e962826c821a'",f'CHECKPOINT={CHECKPOINT!r}')
save_bytes(OUT/'restore.py',restore.encode())
for name in ['host_runner.py','restore.py']:
 compile((OUT/name).read_bytes(),str(OUT/name),'exec')
host_files=[]
for name in ['host_runner.py','restore.py','workflow.yml.txt','artifact_inventory.json','input_byte_locators.json','checkpoint_restore_map.json']:
 p=OUT/name;host_files.append({'path':name,'sha256':sha(p),'bytes':p.stat().st_size})
host_manifest={'schema':'p196-isolated-hosted-depth2-v1','module':MODULE,'source_sha256':SOURCE_SHA,
 'controller_sha256':CONTROLLER_SHA,'input_manifest_sha256':INPUT_SHA,'input_pair_count':103,'endpoint_count':31,
 'strict_compile_printed_endpoint_count':8,'stage_count':13,'strict_compile_count':1,
 'new_module_same_object_replay_count':1,'new_module_imported_audit_groups':11,'limits':manifest['limits'],
 'host_files':host_files,'runtime_artifact_id':17786433755,'accepted_import_artifact_ids':[17787307302],
 'repository_carriers':[CONTROLLER_CARRIER,ADDITIONAL_CARRIER],
 'restored_file_count':256,'checkpoint_source_commit':CHECKPOINT,'original_absolute_paths_preserved':True,
 'original_controller_modified':False,'accepted_proof_rebuilds':0,'accepted_proof_replays':0,
 'new_dependency_archive_created':False,'physical_return_consumer_or_v2_source_included':False,
 'status_at_freeze':'SOURCE_AND_PYTHON_ONLY_NOT_COMPILED','proof_credit_at_freeze':0,
 'workflow_filename':'research-serotine24-depth2-width2-hosted.yml','workflow_trigger_ref':'refs/heads/'+BRANCH,
 'native_dispatch_authorized':False}
save(OUT/'host_manifest.json',host_manifest)
save(OUT/'route_preparation.json',{'schema':'p196-depth2-hosted-route-preparation-v1','status':'PREPARED_REVIEW_AND_AUTHORIZATION_PENDING',
 'manifest':pin(OUT/'host_manifest.json'),'generator':pin(Path(__file__)),'prior_wrapper':pin(OLD/'host_runner.py'),
 'prior_restore':pin(OLD/'restore.py'),'prior_workflow':pin(OLD/'workflow.yml.txt'),
 'actual_import_files_verified':206,'existing_pair_partition':partition,'metadata_restore_files':50,
 'controller_unchanged':sha(GATE/'gate.py')==CONTROLLER_SHA,'source_unchanged':sha(manifest['target']['source'])==SOURCE_SHA,
 'native_processes_launched':0,'graph_queries':0,'refs_changed':0,'jobs_dispatched':0})
print(json.dumps({'manifest':pin(OUT/'host_manifest.json'),'wrapper':pin(OUT/'host_runner.py'),
 'restore':pin(OUT/'restore.py'),'accepted_pairs':103,'restored_files':256,'native_processes_launched':0}))
