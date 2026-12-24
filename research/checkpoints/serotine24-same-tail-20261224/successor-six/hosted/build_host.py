#!/usr/bin/env python3
"""Bind the reviewed four-stage successor consumer to immutable existing bytes."""
from pathlib import Path
import argparse,ast,copy,difflib,hashlib,json,re
ROOT=Path('/workspace/scratch/ee28969dc423')
OUT=ROOT/'evidence/successor6_hosted'
GATE=ROOT/'evidence/successor6_gate'
PRIOR=ROOT/'evidence/hosted_v2_run_51672746052'
OLD=PRIOR/'snapshot/hosted-packet'
PREFIX='research/checkpoints/serotine24-same-tail-20261224/'
REPO='taco-jpg/p196-algorithm'
ACCEPTED_COMMIT='846c34444dbb2de1ee763d3ffa552682e810fc83'
OLD_CARRIER=PREFIX+'hosted-v2-31/runs/51672746052/verified_acceptance_carrier.zip'
OLD_CARRIER_SHA='5b976148778194278ca99226bee44ceac9cc34016817b7704fb2bd1841d4da0c'
BRANCH='research/serotine24-successor6-hosted-20261224'
PACKET=PREFIX+'successor-six/hosted'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(Path(p).read_text())
def canonical(x):return (json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
def pin(p):return {'path':str(p),'sha256':sha(p),'bytes':Path(p).stat().st_size}
def put(p,data):
 p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==data,'Refusing changed frozen file: '+str(p)
 else:p.write_bytes(data)
 return p
def save(p,value):return put(p,canonical(value))
def functions(text):
 lines=text.splitlines(keepends=True)
 return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)}
def assign(text,values):
 lines=text.splitlines(keepends=True)
 for n in sorted([n for n in ast.parse(text).body if isinstance(n,ast.Assign)],key=lambda n:n.lineno,reverse=True):
  if len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in values:
   key=n.targets[0].id;lines[n.lineno-1:n.end_lineno]=[key+' = '+values[key]+'\n']
 return ''.join(lines)
def replace_functions(text,values):
 lines=text.splitlines(keepends=True)
 for n in sorted([n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)],key=lambda n:n.lineno,reverse=True):
  if n.name in values:lines[n.lineno-1:n.end_lineno]=[values[n.name]+'\n']
 return ''.join(lines)
def repo_locator(commit,path,member=None,archive_sha=None):
 value={'provider':'github_repository','repository':REPO,'commit':commit,'path':path,
  'archive_member_chain':[] if member is None else [member]}
 if archive_sha:value['archive_sha256']=archive_sha
 return value

p=argparse.ArgumentParser();p.add_argument('--gate-commit',required=True);p.add_argument('--gate-catalog',type=Path,required=True)
args=p.parse_args();assert re.fullmatch('[0-9a-f]{40}',args.gate_commit)
catalog=read(args.gate_catalog);assert catalog['commit']==args.gate_commit
catalog_by_local={row['local_path']:row for row in catalog['files']}
request=read(GATE/'review_request.json');identities=request['identities'];module=identities['module']
review=read(GATE/'delta_review.json')
assert review['status']=='PASS' and review['reviewer']!='/root/fullwidth_boundary'
assert all(review[key]==value for key,value in identities.items())
input_manifest=read(GATE/'input_manifest.json');deps=read(GATE/'dependencies.json')
assert sha(GATE/'gate.py')==identities['controller_sha256']
old_imports=read(OLD/'input_byte_locators.json')
rows=[]
for row in old_imports['required_overlay_files']:
 new=copy.deepcopy(row);relative=Path(*row['module'].split('.')).with_suffix('.lean' if row['role']=='source' else '.olean')
 new['destination']=str(GATE/'overlay'/relative)
 new['historical_accepted_restoration_run']=51672746052
 new['current_destination_files_verified']=False
 rows.append(new)
certificate=deps['accepted_certificate']
for kind in ['source','object']:
 extension='.lean' if kind=='source' else '.olean'
 relative=Path(*certificate['module'].split('.')).with_suffix(extension)
 member='new-module/'+str(relative)+('.txt' if kind=='source' else '')
 rows.append({'destination':str(GATE/'overlay'/relative),'module':certificate['module'],'role':kind,
  'expected_bytes':certificate[kind]['bytes'],'expected_sha256':certificate[kind+'_sha256'],
  'locator':repo_locator(ACCEPTED_COMMIT,OLD_CARRIER,member,OLD_CARRIER_SHA),
  'prior_acceptance_commit':ACCEPTED_COMMIT,'current_destination_files_verified':False})
assert len(rows)==312 and len({r['destination'] for r in rows})==312
expected_imports={(x['module'],kind):(x[kind],x[kind+'_sha256']) for x in input_manifest['imports'] for kind in ['source','object']}
assert {(x['module'],x['role']):(x['destination'],x['expected_sha256']) for x in rows}==expected_imports
save(OUT/'input_byte_locators.json',{'schema':'p196-successor-six-exact156-import-locators-v1',
 'pair_count':156,'file_count':312,'required_overlay_files':rows,
 'allowed_repository_commits':sorted({r['locator']['commit'] for r in rows if r['locator']['provider']=='github_repository'}),
 'current_destination_files_verified':False,'accepted_old_pairs':155,'actual_v2_accepted_pair':1,
 'prior_acceptance_commit':ACCEPTED_COMMIT,'new_dependency_archives_created':0,
 'old_rebuilds':0,'old_replays':0})
extra=[]
for row in deps['acceptance_files']:
 path=Path(row['path']);assert sha(path)==row['sha256'] and path.stat().st_size==row['bytes']
 if path.is_relative_to(PRIOR/'snapshot'):
  locator=repo_locator(ACCEPTED_COMMIT,OLD_CARRIER,str(path.relative_to(PRIOR/'snapshot')),OLD_CARRIER_SHA)
 elif str(path) in catalog_by_local:
  provider=catalog_by_local[str(path)]
  locator=repo_locator(args.gate_commit,provider['remote_path'])
 else:
  locator=repo_locator(ACCEPTED_COMMIT,PREFIX+'hosted-v2-31/runs/51672746052/'+str(path.relative_to(PRIOR)))
 extra.append({'destination':str(path),'expected_bytes':row['bytes'],'expected_sha256':row['sha256'],
  'locator':locator,'role':'ALREADY_ACCEPTED_V2_EVIDENCE_NO_NATIVE_REPLAY'})
for row in catalog['files']:
 path=Path(row['local_path'])
 if not path.is_relative_to(GATE):continue
 assert sha(path)==row['sha256'] and path.stat().st_size==row['bytes']
 extra.append({'destination':str(path),'expected_bytes':row['bytes'],'expected_sha256':row['sha256'],
  'locator':repo_locator(args.gate_commit,row['remote_path']),'role':'FROZEN_SUCCESSOR_GATE_SOURCE_OR_REVIEW'})
source=Path(input_manifest['target']['source']);provider=catalog_by_local[str(source)]
extra.append({'destination':input_manifest['target']['compile_source'],'expected_bytes':source.stat().st_size,
 'expected_sha256':identities['source_sha256'],'locator':repo_locator(args.gate_commit,provider['remote_path']),
 'role':'NEW_TARGET_COMPILE_SNAPSHOT'})
unique={}
for row in rows+extra:
 if row['destination'] in unique:assert unique[row['destination']]['expected_sha256']==row['expected_sha256']
 unique[row['destination']]=row
assert input_manifest['target']['object'] not in unique
allowed=sorted({r['locator']['commit'] for r in rows+extra if r['locator']['provider']=='github_repository'})
restore_map={'schema':'p196-successor-six-exact-checkpoint-restore-v1','commit':args.gate_commit,
 'allowed_repository_commits':allowed,'files':extra,'file_count':len(extra),'unique_destination_count':len(unique),
 'source_sha256':identities['source_sha256'],'controller_sha256':identities['controller_sha256'],
 'accepted_dependency_commit':ACCEPTED_COMMIT,'restored_old_accepted_proofs_rerun':0,
 'current_destination_files_verified':False,'target_object_must_remain_absent_until_new_compile':True}
save(OUT/'checkpoint_restore_map.json',restore_map)
put(OUT/'artifact_inventory.json',(OLD/'artifact_inventory.json').read_bytes())

old_host=(OLD/'host_runner.py').read_text();hf=functions(old_host);changed={}
changed['check_manifest']=hf['check_manifest'].replace('p196-isolated-hosted-v2-v1','p196-isolated-hosted-successor-six-v1').replace('(31,155,13)','(6,156,4)')
changed['authorization']=hf['authorization'].replace('AUTHORIZED_ISOLATED_HOSTED_V2','AUTHORIZED_ISOLATED_HOSTED_SUCCESSOR6')
changed['authorization']=changed['authorization'].replace("value.get('prior_local_request_withdrawn') is True",
 "value.get('local_native_route_authorized') is False").replace('Exclusivity or withdrawal pending','Exclusive hosted-only route not confirmed')
changed['authorization']=changed['authorization'].replace("'local_request_withdrawal_reference'","'exclusive_route_reference'")
changed['prepared']=hf['prepared'].replace('range(11)','range(2)').replace('[31,0]+[3]*10+[1]','[6,0,3,3]')
changed['execute_stage']=hf['execute_stage'].replace('0<=index<13','0<=index<4')
changed['assert_complete']=hf['assert_complete'].replace('p196-isolated-hosted-v2-acceptance-v1','p196-isolated-hosted-successor-six-acceptance-v1')
changed['assert_complete']=changed['assert_complete'].replace("'accepted_stage_count':13","'accepted_stage_count':4").replace("'accepted_audit_groups':11","'accepted_audit_groups':2")
changed['assert_complete']=changed['assert_complete'].replace("'separate_six_included':False","'successor_six_only':True, 'accepted_v2_rebuilt_or_replayed':False")
changed['collect']=hf['collect'].replace('p196-isolated-hosted-v2-artifact-v1','p196-isolated-hosted-successor-six-artifact-v1')
host=replace_functions(old_host,changed)
host=assign(host,{'OUT':'ROOT / '+repr('evidence/successor6_gate'),'MODULE':repr(module),
 'SOURCE_SHA':repr(identities['source_sha256']),'CONTROLLER_SHA':repr(identities['controller_sha256']),
 'INPUT_SHA':repr(identities['input_manifest_sha256']),'TARGET':'Path('+repr(str(Path(*module.split('.'))))+')'})
host_functions=functions(host)
for name in set(hf)-set(changed):assert host_functions[name]==hf[name]
assert host_functions['execute_stage'].replace('0<=index<4','0<=index<13')==hf['execute_stage']
put(OUT/'host_runner.py',host.encode())

old_restore=(OLD/'restore.py').read_text();rf=functions(old_restore)
restore_file=rf['restore_file']
old_archive="            host.need(host.sha(source)=='8456a4ea1d25188486bf78c7edf996099586d6c64074fe6c2b3d8e8cfdda6db3','Four-object ZIP differs')"
new_archive="            expected_archive=locator.get('archive_sha256','8456a4ea1d25188486bf78c7edf996099586d6c64074fe6c2b3d8e8cfdda6db3')\n            host.need(expected_archive in {'8456a4ea1d25188486bf78c7edf996099586d6c64074fe6c2b3d8e8cfdda6db3',"+repr(OLD_CARRIER_SHA)+"},'Unreviewed repository archive')\n            host.need(host.sha(source)==expected_archive,'Pinned repository archive differs')"
assert old_archive in restore_file;restore_file=restore_file.replace(old_archive,new_archive)
main=rf['main'].replace("==310 and locators['pair_count']==155","==312 and locators['pair_count']==156")
main=main.replace("len(extra['files'])==107 and len(unique)==417",
 "len(extra['files'])=="+str(len(extra))+" and len(unique)=="+str(len(unique)))
old_exclusion="    host.need(not any(Path(dest).name=='EightBulkAcceptedSuccessorCounterexample.lean' for dest in unique),'Excluded six source included')"
new_exclusion="    host.need(not any(Path(dest).name in {'EightBulkWidthTwoPhysicalReturnExclusion.lean','EightBulkForcedPrefixInletMismatch.lean','EightBulkThirdCoefficientMismatch.lean'} for dest in unique),'Unrelated new consumer included')"
assert old_exclusion in main;main=main.replace(old_exclusion,new_exclusion)
main=main.replace('p196-isolated-hosted-v2-restore-v1','p196-isolated-hosted-successor-six-restore-v1').replace("'input_pair_count':155","'input_pair_count':156")
restore=replace_functions(old_restore,{'restore_file':restore_file,'main':main})
restore=assign(restore,{'CHECKPOINTS':'frozenset('+repr(allowed)+')'})
new_rf=functions(restore)
for name in ['download_artifact','member','restore_runtime']:assert new_rf[name]==rf[name]
put(OUT/'restore.py',restore.encode())

workflow=(OLD/'workflow.yml.txt').read_text()
header,body=workflow.split('    steps:\n',1)
steps=re.split(r'(?=^      - name: )',body,flags=re.M)
kept=[]
for step in steps:
 if not step:continue
 match=re.search(r'^        id: (?:stage|collect_stage|upload_stage)([0-9]{2})$',step,re.M)
 if match and int(match.group(1))>=4:continue
 kept.append(step)
workflow=header+'    steps:\n'+''.join(kept)
workflow=workflow.replace('Serotine24 frozen V2 hosted 31','Serotine24 frozen successor six')
workflow=workflow.replace('research/serotine24-continuation-v2-hosted-31-20261224',BRANCH)
workflow=workflow.replace(PREFIX+'hosted-v2-31/repair002/hosted',PACKET)
workflow=workflow.replace('serotine24-frozen-v2-hosted-31','serotine24-frozen-successor-six')
workflow=workflow.replace('frozen-v2:','successor-six:').replace('Execute frozen V2','Execute frozen successor six')
workflow=workflow.replace('Require all 13 exact accepted stages','Require all 4 exact accepted stages')
workflow=workflow.replace('p196-r24-v2-','p196-r24-successor6-').replace('serotine24-v2-','serotine24-successor6-')
assert workflow.count('uses: actions/upload-artifact@')==6
assert re.findall(r'host_runner.py" stage --index ([0-9]+)',workflow)==['0','1','2','3']
put(OUT/'workflow.yml.txt',workflow.encode())

host_files=[]
for name in ['host_runner.py','restore.py','workflow.yml.txt','artifact_inventory.json','input_byte_locators.json','checkpoint_restore_map.json']:
 path=OUT/name;host_files.append({'path':name,'sha256':sha(path),'bytes':path.stat().st_size})
manifest={'schema':'p196-isolated-hosted-successor-six-v1','module':module,
 'source_sha256':identities['source_sha256'],'controller_sha256':identities['controller_sha256'],
 'input_manifest_sha256':identities['input_manifest_sha256'],'endpoint_count':6,'input_pair_count':156,
 'stage_count':4,'strict_compile_count':1,'new_module_same_object_replay_count':1,
 'new_module_imported_audit_groups':2,'limits':identities['limits'],'host_files':host_files,
 'checkpoint_source_commit':args.gate_commit,'accepted_dependency_commit':ACCEPTED_COMMIT,
 'runtime_artifact_id':17786433755,'accepted_import_artifact_ids':[17787307302,17787243031],
 'workflow_filename':'serotine24-successor6.yml','workflow_trigger_ref':'refs/heads/'+BRANCH,
 'restored_file_count':len(unique),'new_dependency_archive_created':False,
 'accepted_proof_rebuilds':0,'accepted_proof_replays':0,'unrelated_consumers_included':False,
 'native_execution_functions_changed':False,'status_at_freeze':'PREPARED_NOT_EXECUTED',
 'proof_credit_at_freeze':0,'independent_controller_review_sha256':sha(GATE/'delta_review.json'),
 'source_type_review_sha256':'05dfc657ea48380b2da8bb6e7b258d294b7e35a27255992cd478f8aca6caa854'}
manifest_path=save(OUT/'host_manifest.json',manifest)
for name,old_text,new_text in [('host_runner',old_host,host),('restore',old_restore,restore),('workflow',(OLD/'workflow.yml.txt').read_text(),workflow)]:
 delta=''.join(difflib.unified_diff(old_text.splitlines(keepends=True),new_text.splitlines(keepends=True),
  fromfile='accepted-v2/'+name,tofile='successor6/'+name))
 put(OUT/(name+'_delta.diff'),delta.encode())
report={'status':'EXACT_SOURCE_AND_INPUT_TRANSPORT_PREPARED_INDEPENDENT_HOST_REVIEW_PENDING',
 'manifest':pin(manifest_path),'controller':pin(GATE/'gate.py'),'restored_destinations':len(unique),
 'accepted_import_files':312,'accepted_import_pairs':156,'prior_actual_evidence_files':len(deps['acceptance_files']),
 'new_native_stages':4,'typed_endpoints':6,'new_native_processes_launched':0,
 'all_native_engine_functions_preserved':True,'runtime_extract_and_artifact_download_functions_unchanged':True,
 'host_stage_execution_only_changed_index_bound':True,'all_sources_read_currently':True,
 'current_runtime_or_full_library_verification':False,'independent_host_review':'PENDING',
 'hosted_activation_authorized':False,'ref_mutations':0,'P196':'UNRESOLVED'}
save(OUT/'transport_preparation.json',report)
print(json.dumps({'manifest_sha256':sha(manifest_path),'host_runner_sha256':sha(OUT/'host_runner.py'),
 'restore_sha256':sha(OUT/'restore.py'),'restored_files':len(unique),'native_processes':0},sort_keys=True))
