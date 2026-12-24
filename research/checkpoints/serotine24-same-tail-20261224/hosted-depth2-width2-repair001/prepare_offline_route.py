"""Prepare offline depth2 retry transport; unresolved publication is explicit."""
import ast,copy,hashlib,json,re,zipfile
from pathlib import Path
ROOT=Path('/workspace/scratch/ee28969dc423')
OUT=ROOT/'evidence/depth2_repair_hosted';OLD=OUT/'history/original_hosted_route'
GATE=ROOT/'evidence/depth2_repair_gate';CP=ROOT/'evidence/depth2_repair_checkpoint'
REPO='taco-jpg/p196-algorithm'
CARRIER_PATH='research/checkpoints/serotine24-same-tail-20261224/research/depth2_reviewed_repair_gate/reviewed_controller_source.zip'
CARRIER_SHA='deb8225a182bde92d1674a63a69b09224fae2a5f2dc2c02ec1de4bc569e8a074'
OLD_GATE=ROOT/'evidence/depth2_gate'
def digest(b):return hashlib.sha256(b).hexdigest()
def sha(p):return digest(Path(p).read_bytes())
def read(p):return json.loads(Path(p).read_text())
def jb(v):return (json.dumps(v,indent=2,sort_keys=True)+'\n').encode()
def put(name,data):
 p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==data,str(p)
 else:p.write_bytes(data)
 return {'path':name,'sha256':digest(data),'bytes':len(data)}
original=read(OLD/'host_manifest.json');inputs=read(GATE/'input_manifest.json')
context=read(GATE/'source_context_verification.json');checkpoint=read(CP/'checkpoint.json')
assert sha(OLD/'host_manifest.json')=='c45d9feffc0ded4b5e619a312639ad3e1797787cdebb2955fea8729b49459191'
for e in original['host_files']:assert sha(OLD/e['path'])==e['sha256']
assert sha(CP/'reviewed_controller_source.zip')==CARRIER_SHA
assert sha(GATE/'gate.py')=='11dcd0a991f7dc26100d4d6fb007e53a3225473bdf64d38ec866999131b544f6'
assert sha(GATE/'delta_review.json')=='0359c0fc8093e721bd729c45e9d5e42f8ad7bdb856b9a703d451bda64996ce09'
assert sha(GATE/'root_runtime_preflight.json')=='f5383f8ce840acf2eb9238f69e0a010ee14036240546733c8eb7666241127dfe'
carrier={'commit':None,'path':CARRIER_PATH,'sha256':CARRIER_SHA,'bytes':262893}
locators=read(OLD/'input_byte_locators.json')
locators.update(schema='p196-depth2-repair-accepted-input-locators-v1',
 source_sha256=inputs['target']['source_sha256'],controller_sha256=sha(GATE/'gate.py'))
for row in locators['required_overlay_files']:
 row['destination']=row['destination'].replace(str(OLD_GATE)+'/',str(GATE)+'/')
 p=Path(row['destination']);assert sha(p)==row['expected_sha256'] and p.stat().st_size==row['expected_bytes']
pairs={(e['module'],role):e[role+'_sha256'] for e in inputs['imports'] for role in ['source','object']}
assert all(pairs[(e['module'],e['role'])]==e['expected_sha256'] for e in locators['required_overlay_files'])
covered={e['destination'] for e in locators['required_overlay_files']}
assert len(covered)==206
available={}
for row in read(OLD/'checkpoint_restore_map.json')['files']:
 available.setdefault((row['expected_sha256'],row['expected_bytes']),[]).append(copy.deepcopy(row['locator']))
with zipfile.ZipFile(CP/'reviewed_controller_source.zip') as z:
 for row in checkpoint['members']:
  data=z.read(row['member']);assert digest(data)==row['sha256'] and len(data)==row['bytes']
  locator={'provider':'github_repository','repository':REPO,'commit':None,'path':CARRIER_PATH,
           'archive_member_chain':[row['member']]}
  available.setdefault((row['sha256'],row['bytes']),[]).append(locator)
extras=[]
for path,item in sorted(context['nonruntime_input_files'].items()):
 p=Path(path);assert sha(p)==item['sha256'] and p.stat().st_size==item['bytes']
 if path in covered:continue
 candidates=available[(item['sha256'],item['bytes'])]
 locator=next((x for x in candidates if x['path']==CARRIER_PATH),candidates[0])
 extras.append({'destination':path,'expected_bytes':item['bytes'],'expected_sha256':item['sha256'],
    'locator':copy.deepcopy(locator),'role':'exact_repair_controller_or_preserved_provenance'})
all_rows=locators['required_overlay_files']+extras
assert len(all_rows)==len({r['destination'] for r in all_rows})==270
assert {r['destination'] for r in all_rows}==set(context['nonruntime_input_files'])
assert not any('EightBulkWidthTwoPhysicalReturnExclusion' in r['destination'] or
 'EightBulkCompleteWidthContinuationV2.lean' in r['destination'] for r in all_rows)
assert inputs['target']['object'] not in {r['destination'] for r in all_rows}
extra_map={'schema':'p196-depth2-repair-exact-restore-map-v1','repository':REPO,'repair_commit':None,
 'status':'PUBLICATION_COMMIT_UNRESOLVED_TEMPLATE_ONLY','source_sha256':inputs['target']['source_sha256'],
 'controller_sha256':sha(GATE/'gate.py'),'input_manifest_sha256':sha(GATE/'input_manifest.json'),
 'file_count':len(extras),'files':extras,'native_processes_launched':0,'old_rebuilds':0,'old_replays':0,
 'new_target_object_must_remain_absent':True}
inventory=read(OLD/'artifact_inventory.json')
inventory['repository_carriers'].append(carrier)
inventory['repair_carrier']=carrier
inventory['publication_status']='REPAIR_CARRIER_NOT_YET_PUBLISHED'
inventory['source_or_object_bytes_missing']=[]
wrapper=(OLD/'host_runner.py').read_text()
wrapper=wrapper.replace('one unchanged controllerf7a96 stage','one frozen controller11dc stage',1)
for old,new in [(str(OLD_GATE),str(GATE)),
 ("OUT = ROOT / 'evidence/depth2_gate'","OUT = ROOT / 'evidence/depth2_repair_gate'"),
 (original['source_sha256'],inputs['target']['source_sha256']),
 (original['controller_sha256'],sha(GATE/'gate.py')),
 (original['input_manifest_sha256'],sha(GATE/'input_manifest.json'))]:
 wrapper=wrapper.replace(old,new)
functions=lambda s:{n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
assert functions(wrapper)==functions((OLD/'host_runner.py').read_text())
restore=(OLD/'restore.py').read_text()
needle="REPO='taco-jpg/p196-algorithm'"
restore=restore.replace(needle,needle+"\nREPAIR_CARRIER_PATH="+repr(CARRIER_PATH)+"\nREPAIR_CARRIER_SHA="+repr(CARRIER_SHA),1)
old_block="""        host.need(locator['commit']==carrier['commit'] and locator['commit'] in
                  [CHECKPOINT,'361fdff2f1eed499384c2c637e2be07d4c48c7e6'],'Repository carrier commit differs')"""
new_block="""        repair=inventory['repair_carrier']
        host.need(repair['path']==REPAIR_CARRIER_PATH and repair['sha256']==REPAIR_CARRIER_SHA,
                  'Repair carrier identity differs')
        commit=repair['commit']
        host.need(isinstance(commit,str) and len(commit)==40 and all(c in '0123456789abcdef' for c in commit),
                  'Repair carrier publication is unresolved')
        host.need(locator['commit']==carrier['commit'] and locator['commit'] in
                  [CHECKPOINT,'361fdff2f1eed499384c2c637e2be07d4c48c7e6',commit],'Repository carrier commit differs')"""
assert restore.count(old_block)==1
restore=restore.replace(old_block,new_block,1)
assert restore.count("host.need(len(unique)==256,'Exact restore-file count differs')")==1
restore=restore.replace("host.need(len(unique)==256,'Exact restore-file count differs')",
                        "host.need(len(unique)==270,'Exact restore-file count differs')",1)
rf,of=functions(restore),functions((OLD/'restore.py').read_text())
assert sorted(k for k in of if of[k]!=rf.get(k))==['main','restore_file']
for name in ['download_artifact','member','restore_runtime']:assert of[name]==rf[name]
workflow=(OLD/'workflow.yml.txt').read_text()
workflow=workflow.replace('hosted-depth2-width2-31','hosted-depth2-width2-repair001')
workflow=workflow.replace('Serotine24 depth2 width2 frozen31','Serotine24 depth2 width2 repair001')
put('host_runner.py',wrapper.encode());put('restore.py',restore.encode());put('workflow.yml.txt',workflow.encode())
put('input_byte_locators.json',jb(locators))
put('artifact_inventory.template.json',jb(inventory));put('checkpoint_restore_map.template.json',jb(extra_map))
manifest=copy.deepcopy(original)
manifest.update(source_sha256=inputs['target']['source_sha256'],controller_sha256=sha(GATE/'gate.py'),
 input_manifest_sha256=sha(GATE/'input_manifest.json'),checkpoint_source_commit=None,
 repository_carriers=inventory['repository_carriers'],restored_file_count=270,
 original_controller_modified=True,native_engine_functions_unchanged=True,
 status_at_freeze='REPAIRED_SOURCE_AND_REVIEWED_BINDING_ONLY_NATIVE_PENDING',
 workflow_filename='research-serotine24-depth2-width2-hosted-repair001.yml',
 workflow_trigger_ref='refs/heads/research/serotine24-depth2-width2-hosted-31-20261224',
 failed_original_source_sha256=original['source_sha256'],actual_failed_run=51663436079,
 independent_gate_review_sha256=sha(GATE/'delta_review.json'),
 local_runtime_preflight='PASS_ACTUAL_LOCAL_SOURCE_INPUT_RUNTIME_PREFLIGHT_NO_NATIVE',
 local_runtime_preflight_sha256='f5383f8ce840acf2eb9238f69e0a010ee14036240546733c8eb7666241127dfe',
 actual_hosted_runtime_checks_mandatory=True,publication_status='REPAIR_CARRIER_NOT_YET_PUBLISHED')
manifest['host_files']=[]
for name in ['host_runner.py','restore.py','workflow.yml.txt','input_byte_locators.json']:
 manifest['host_files'].append({'path':name,'sha256':sha(OUT/name),'bytes':(OUT/name).stat().st_size})
manifest['host_files_pending_publication_binding']=['artifact_inventory.json','checkpoint_restore_map.json']
put('host_manifest.template.json',jb(manifest))
report={'schema':'p196-depth2-retry-offline-preparation-v1',
 'status':'OFFLINE_SOURCE_AND_BYTE_MAP_COMPLETE_PUBLICATION_REFERENCE_UNRESOLVED',
 'gate_controller_sha256':sha(GATE/'gate.py'),'gate_review_sha256':sha(GATE/'delta_review.json'),
 'repair_carrier_sha256':CARRIER_SHA,'repair_carrier_bytes':262893,
 'exact_old_provider_pairs':103,'restore_destination_count':270,'additional_restore_files':len(extras),
 'all_nonruntime_input_snapshot_files_covered':True,'new_object_restored':False,
 'wrapper_function_bodies_unchanged':True,'changed_restorer_functions':['main','restore_file'],
 'runtime_download_extraction_functions_unchanged':True,
 'publication_commit':None,'independent_hosted_review':None,'activation_created':False,
 'source_and_controller_native_status':'UNCOMPILED_REPAIR_NO_ACCEPTED_STAGE',
 'local_runtime_preflight':'PASS_ACTUAL_LOCAL_SOURCE_INPUT_RUNTIME_PREFLIGHT_NO_NATIVE',
 'local_runtime_preflight_sha256':'f5383f8ce840acf2eb9238f69e0a010ee14036240546733c8eb7666241127dfe',
 'native_processes_launched':0,'graph_queries':0,'refs_changed':0,'jobs_dispatched':0,'proof_credit':0,
 'files':[{'path':n,'sha256':sha(OUT/n),'bytes':(OUT/n).stat().st_size} for n in
 ['host_runner.py','restore.py','workflow.yml.txt','input_byte_locators.json',
 'artifact_inventory.template.json','checkpoint_restore_map.template.json','host_manifest.template.json']]}
put('offline_preparation.json',jb(report))
print(json.dumps({'status':report['status'],'files':report['files'],'restore_files':270,'native_processes_launched':0}))
