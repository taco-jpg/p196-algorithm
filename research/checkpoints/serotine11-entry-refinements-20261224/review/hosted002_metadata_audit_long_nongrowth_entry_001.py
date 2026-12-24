from pathlib import Path
from datetime import datetime
import hashlib,json,copy,shutil
r=Path('/workspace/scratch/5c34843965bc/p196-r11/research/checkpoints/serotine11-first-hit');b=r/'verification/hosted002-run51654967675';a=b/'artifact';errors=[];count=0
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();J=lambda p:json.loads(Path(p).read_text());D=lambda s:datetime.fromisoformat(s.replace('Z','+00:00'))
def ck(ok,label):
 global count
 count+=1
 if not ok:errors.append(label)
pins={'original/run_short_bundle_002.py':'8d87bd1a0b5b80c41729ba4a77de5ec5fc0b7490c707b4f814a71a14a3c328fc','original/short-bundle-002-manifest.json.txt':'e81e17dc7e1c79363549fce7cfaa22edd48af9de6798e97b1c7e9c7c80d613d5','original/short-bundle-002-seal.json.txt':'fa5e094ae27661d2501de8d723521b41b88c096b6fb3fd3a1df0048c63da7913','original/short-bundle-002-imported-audit.lean.txt':'146a9e0637f6ff34c4d4aac02da9d0923a6c092bd10514975372afcc138c58ff','hosted-config.json':'2613e3fde0c0b60893e51abf3fff732a30ac7cd779e4dff79ec706a9e216429c','hosted_short_bundle_002.py':'34e0a05ee0e30c8649aab1cfafa3ffd3555ed1c0f71e42ab7cc1cbc6e11d3e2f','workflow-controls/hosted-config.json.txt':'2613e3fde0c0b60893e51abf3fff732a30ac7cd779e4dff79ec706a9e216429c','workflow-controls/hosted_short_bundle_002.py':'34e0a05ee0e30c8649aab1cfafa3ffd3555ed1c0f71e42ab7cc1cbc6e11d3e2f','workflow-controls/research-serotine11-short-bundle-002.yml.txt':'852778d786ce0514fa7b0273a10ca03c8696f159615c563f53b31508c1d17866'}
for p,h in pins.items():ck(H(a/p)==h,'frozen '+p)
zipsha='bbbc265b3ead3432129acda802f797d858e53bf2e35c1a6bfe55d1e23f270ba1';commit='13d960517e90bd99a5a082084a7a17caba280d4c';ck(H(b/'original-ci-artifact.zip')==zipsha and (b/'original-ci-artifact.zip').stat().st_size==791004,'ZIP')
run=J(b/'original-run-metadata.json');jobs=[x for x in J(b/'original-job-metadata.json')['jobs'] if x['id']==159669968039];arts=[x for x in J(b/'original-artifact-metadata.json')['artifacts'] if x['id']==17795178464];ck(len(jobs)==len(arts)==1,'one exact job/artifact');job=jobs[0];art=arts[0]
ck(run['id']==job['run_id']==art['workflow_run']['id']==51654967675 and run['head_sha']==art['workflow_run']['head_sha']==commit and run['run_attempt']==1,'run/job/source')
ck(run['status']==job['status']=='completed' and run['conclusion']==job['conclusion']=='success' and all(x['status']=='completed' and x['conclusion']=='success' for x in job['steps']),'run/job/steps success')
ck(art['size_in_bytes']==791004 and art['digest']=='sha256:'+zipsha and art['expired'] is False,'artifact metadata')
ck(H(b/'original-job.log')=='7268d0de78bd0d05148a26621b4b96e77d551da24eaa0ca45af945bb1d9ed933' and (b/'original-job.log').stat().st_size==24678,'exact job log')
o=J(a/'original/short-bundle-002-manifest.json.txt');n=J(a/'relocated/short-bundle-002-manifest.json');s=J(a/'original/short-bundle-002-seal.json.txt');ns=J(a/'relocated/short-bundle-002-seal.json');m=J(a/'relocation-map.json');c=J(a/'hosted-config.json');pre=J(a/'preflight-complete.json');h=J(a/'hosted-result.json');br=J(a/'attempt/bundle-result.json');bs=J(a/'attempt/bundle-start.json');v=J(a/'attempt/06-endpoint-inventory-validation.json');w=J(a/'workflow-outcomes.json')
es=copy.deepcopy(s);es.update({'manifest_path':n['checkpoint_root']+'/verification/short-bundle-002-manifest.json','manifest_sha256':H(a/'relocated/short-bundle-002-manifest.json'),'runner_path':n['checkpoint_root']+'/verification/run_short_bundle_002.py','prepared_at_utc':ns['prepared_at_utc'],'relocated_from_seal_sha256':H(a/'original/short-bundle-002-seal.json.txt'),'relocation_map_sha256':H(a/'relocation-map.json'),'status':'RELOCATED_FOR_ONE_AUTHORIZED_HOSTED_ATTEMPT'});ck(ns==es,'exact seal relocation')
ck(m['original_manifest_sha256']==H(a/'original/short-bundle-002-manifest.json.txt') and m['relocated_manifest_sha256']==H(a/'relocated/short-bundle-002-manifest.json') and m['unchanged_controller_sha256']==H(a/'original/run_short_bundle_002.py') and m['native_commands_run_during_preparation']==[],'relocation bindings')
deps={x['module']:x for x in o['dependencies']};targets={x['module']:x for x in o['targets']};std={x['module'] for x in o['standard_imports']};order={m:i for i,m in enumerate(targets)}
ck(len(deps)==176 and len(targets)==5 and len(o['endpoint_inventory'])==14 and set(c['dependencies'])==set(deps) and set(c['targets'])==set(targets) and m['dependencies']==c['dependencies'] and m['targets']==c['targets'],'scope/providers')
for name,x in {**deps,**targets}.items():
 for q in x['imports']:
  ck(q in deps or q in targets or q in std,'bound import '+name+' '+q)
  if q in targets:ck(name in targets and order[q]<order[name],'target order '+name)
ck(h['status']=='PASSED_FIVE_TARGETS_AND_EXACT_IMPORTED_AUDIT' and h['controller_exit_code']==0 and h['native_result']==br and h['new_dependency_builds']==h['new_tool_builds']==0,'hosted success exact')
ck(h['carrier_commit']==commit and h['config_sha256']==H(a/'hosted-config.json') and h['downloads']==pre['downloads'],'hosted input records')
ck(pre['accepted_dependencies']==176 and pre['targets']==5 and pre['endpoints']==14 and pre['native_commands_run']==[] and pre['relocated_seal_sha256']==H(a/'relocated/short-bundle-002-seal.json'),'preflight')
ck(br['status']=='PASSED_ALL_TARGETS' and br['failure'] is None and br['within_aggregate_native_budget'] is True,'native success')
ck(bs['address_space_limit_bytes']==o['policy']['address_space_limit_bytes']==2147483648 and bs['aggregate_native_wall_limit_seconds']==o['policy']['aggregate_native_wall_seconds']==60.0 and bs['runner_sha256']==H(a/'original/run_short_bundle_002.py'),'limits/controller')
for x in [bs,br]:ck(x['manifest_sha256']==H(a/'relocated/short-bundle-002-manifest.json') and x['seal_sha256']==H(a/'relocated/short-bundle-002-seal.json') and x['allocation_reference']=='github-actions:51654967675:1','native frozen bindings')
ck(w['run_id']=='51654967675' and w['run_attempt']=='1' and w['carrier_commit']==commit and w['controls_outcome']==w['gate_outcome']=='success' and w['dependency_rebuilds_permitted'] is False and w['automatic_native_retry_permitted'] is False,'workflow outcome')
ck({x['sha256'] for x in w['controls']}=={value for p,value in pins.items() if p.startswith('workflow-controls/')},'workflow pins')
ck(D(run['run_started_at'])<=D(h['started_at_utc'])<=D(ns['prepared_at_utc'])<=D(bs['started_at_utc']),'start chronology');ck(D(v['recorded_at_utc'])<=D(br['finished_at_utc'])<=D(h['finished_at_utc'])<=D(art['created_at'])<=D(run['updated_at']),'completion chronology')
files=['original-run-metadata.json','original-job-metadata.json','original-artifact-metadata.json','original-job.log','artifact/export-index.json','artifact/hosted-result.json','artifact/attempt/bundle-result.json','artifact/relocation-map.json','artifact/relocated/short-bundle-002-manifest.json','artifact/relocated/short-bundle-002-seal.json']
print(json.dumps({'checks':count,'errors':errors,'control_pins':pins,'run_id':run['id'],'job_id':job['id'],'artifact_id':art['id'],'carrier_commit':commit,'evidence_files':{p:H(b/p) for p in files},'disk_free':shutil.disk_usage(r).free}))

