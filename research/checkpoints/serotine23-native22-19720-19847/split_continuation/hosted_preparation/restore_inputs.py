#!/usr/bin/env python3
"""Future hosted restore. Never rebuild or replay inherited dependencies."""
import argparse,time,base64,gzip,hashlib,json,os,shutil,stat,subprocess,sys,tarfile,urllib.error,urllib.parse,urllib.request,zipfile
from common import *
from bounded_transport import bounded_download,deadline_guard,failure_identity,DeadlineExpired,ARTIFACT_TOTAL_SECONDS,RESTORATION_TOTAL_SECONDS
ARTIFACT_DEADLINE=None
RESTORE_DEADLINE=None
FAILURE_RESULTS=None

class NoRedirect(urllib.request.HTTPRedirectHandler):
 def redirect_request(self,req,fp,code,msg,headers,newurl):return None

def request(url,authenticated=True,timeout=30,deadline=None,redirects=0):
 assert redirects<=4,'Finite redirect limit exceeded'
 if deadline is not None:
  remaining=deadline-time.monotonic()
  if remaining<=0:raise DeadlineExpired('Request deadline exhausted')
  timeout=min(timeout,remaining)
 parsed=urllib.parse.urlparse(url);assert parsed.scheme=='https'
 headers={'Accept':'application/vnd.github+json','User-Agent':'p196-root23-pinned-hosted-restore','X-GitHub-Api-Version':'2022-11-28'}
 if authenticated:
  assert parsed.hostname=='api.github.com' and parsed.path.startswith('/repos/'+REPOSITORY+'/')
  headers['Authorization']='Bearer '+os.environ['GH_TOKEN']
 try:return urllib.request.build_opener(NoRedirect()).open(urllib.request.Request(url,headers=headers),timeout=timeout)
 except urllib.error.HTTPError as e:
  if e.code not in (301,302,303,307,308):raise
  redirect=urllib.parse.urljoin(url,e.headers['Location']);assert urllib.parse.urlparse(redirect).scheme=='https'
  return request(redirect,False,timeout,deadline,redirects+1) # No GitHub token is forwarded to artifact storage.

def fetch_json(url,deadline=None):
 with request(url,deadline=deadline) as response:return json.load(response)

def download(url,path,pin,evidence):
 assert ARTIFACT_DEADLINE is not None and RESTORE_DEADLINE is not None
 return bounded_download(url,path,pin,request,evidence,min(ARTIFACT_DEADLINE,RESTORE_DEADLINE))

def fetch_checkpoint(spec,path,evidence):
 assert len(spec['commit'])==40 and all(c in '0123456789abcdef' for c in spec['commit'])
 api='https://api.github.com/repos/'+REPOSITORY
 metadata=fetch_json(api+'/contents/'+urllib.parse.quote(spec['path'],safe='/')+'?ref='+spec['commit'])
 assert metadata['type']=='file' and metadata['size']==spec['bytes'] and metadata['sha']==spec['git_blob_sha']
 blob=fetch_json(api+'/git/blobs/'+spec['git_blob_sha'])
 assert blob['encoding']=='base64' and blob['size']==spec['bytes']
 raw=base64.b64decode(blob['content'])
 assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==spec['git_blob_sha']
 path.write_bytes(raw);checked({'path':str(path),'sha256':spec['sha256'],'bytes':spec['bytes']})
 save(evidence,{'specification':spec,'observed_git_blob':metadata['sha'],'observed_sha256':sha(path)})
 return path

def fetch_artifact(spec,path,evidence):
 api='https://api.github.com/repos/'+REPOSITORY
 metadata=fetch_json(api+'/actions/artifacts/'+str(spec['id']),deadline=ARTIFACT_DEADLINE)
 assert metadata['id']==spec['id'] and not metadata['expired'] and metadata['name']==spec['name']
 assert metadata['size_in_bytes']==spec['bytes'] and metadata['digest']=='sha256:'+spec['sha256']
 assert metadata['workflow_run']['id']==spec['run_id'] and metadata['workflow_run']['head_sha']==spec['head_sha']
 save(evidence,metadata)
 return download(api+'/actions/artifacts/'+str(spec['id'])+'/zip',path,spec,evidence.parent/(evidence.stem+'_transfer'))

def verify_artifact_index(path,spec):
 with zipfile.ZipFile(path) as z:
  assert len(z.namelist())==len(set(z.namelist()))
  for member in z.infolist():
   safe_rel(member.filename.rstrip('/'));assert not stat.S_ISLNK(member.external_attr>>16)
  indexraw=z.read(spec['index_member']);reportraw=z.read(spec['report_member'])
  assert hashlib.sha256(indexraw).hexdigest()==spec['index_sha256']
  assert hashlib.sha256(reportraw).hexdigest()==spec['report_sha256']
  index,report=json.loads(indexraw),json.loads(reportraw)
  assert index['source_commit']==spec['source_commit'] and index['report_sha256']==spec['report_sha256']
  assert all(report['phases'][phase]['status']=='passed' for phase in ['build','kernel_replay','axioms','rules'])
  return index,report

def tar_member(path,name):
 safe_rel(name)
 with tarfile.open(path) as t:
  matches=[m for m in t.getmembers() if m.name==name]
  assert len(matches)==1 and matches[0].isfile()
  return t.extractfile(matches[0]).read()

def resolve(row,archives,artifacts,verified_indexes,supplemental):
 where=row['origin'];kind=where['kind']
 if kind=='artifact_archive':return artifacts[where['artifact']].read_bytes()
 if kind=='pending_supplemental_publication':
  match=supplemental['files_by_path'][row['path']]
  assert match['sha256']==row['sha256'] and match['bytes']==row['bytes']
  return tar_member(supplemental['archive'],match['member'])
 if kind=='zip_member':
  spec,report=verified_indexes[where['artifact']]
  matches=[r for r in spec['modules'] if r['module']==where['module']]
  assert len(matches)==1;entry=matches[0]
  assert entry['accepted_key']==where['accepted_key']==report['phases']['kernel_replay']['accepted_module_keys'][where['module']]
  member_name='source.lean' if where['role']=='source' else 'module.olean'
  assert entry['files'][member_name]['sha256']==row['sha256'] and entry['files'][member_name]['bytes']==row['bytes']
  with zipfile.ZipFile(artifacts[where['artifact']]) as z:return z.read(where['member'])
 if kind=='gzip_base64_json_parts':
  parts=[json.loads(tar_member(archives[where['archive']],name)) for name in where['members']]
  assert [r['part'] for r in parts]==list(range(parts[0]['parts']))
  for r in parts:
   assert r['schema']=='p196-accepted-object-part-v1' and r['saved_id']==where['saved_id']
   assert r['source_sha256']==where['source_sha256'] and r['object_sha256']==row['sha256']
  compressed=base64.b64decode(''.join(r['payload'] for r in parts),validate=True)
  assert hashlib.sha256(compressed).hexdigest()==parts[0]['compressed_sha256']
  return gzip.decompress(compressed)
 raw=tar_member(archives[where['archive']],where['member'])
 if kind=='tar_member':return raw
 if kind=='gzip_tar_member':return gzip.decompress(raw)
 if kind=='json_utf8':return json.loads(raw)['files'][where['entry']]['content_utf8'].encode()
 raise RuntimeError('Unrecognized exact-byte origin: '+kind)


def record_actions_context(results):
 assert os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('RUNNER_ENVIRONMENT')=='github-hosted'
 assert os.environ['GITHUB_REPOSITORY']==REPOSITORY
 api='https://api.github.com/repos/'+REPOSITORY
 runid=int(os.environ['GITHUB_RUN_ID']);attempt=int(os.environ['GITHUB_RUN_ATTEMPT'])
 run=fetch_json(api+'/actions/runs/'+str(runid))
 assert run['run_attempt']==attempt and run['head_sha']==os.environ['GITHUB_SHA'] and run['status']=='in_progress'
 jobs=fetch_json(api+'/actions/runs/'+str(runid)+'/attempts/'+str(attempt)+'/jobs?per_page=100')['jobs']
 matches=[j for j in jobs if j['name']=='root23-ordered-hosted-proof' and j['runner_name']==os.environ['RUNNER_NAME'] and j['status']=='in_progress']
 assert len(matches)==1,'Cannot identify this exact actual Actions job'
 job=matches[0]
 activation=read_json(CONTROL/'activation.json')
 assert run['path'].split('@')[0]==activation['expected_workflow_path']
 assert os.environ['GITHUB_REF'] in activation['allowed_refs']
 workflow=fetch_json(api+'/contents/'+activation['expected_workflow_path']+'?ref='+os.environ['GITHUB_WORKFLOW_SHA'])
 assert workflow['encoding']=='base64'
 workflow_raw=base64.b64decode(workflow['content'])
 workflow_sha=hashlib.sha256(workflow_raw).hexdigest()
 assert workflow_sha==sha(CONTROL/'workflow.yml.disabled'),'Actual workflow differs from reviewed draft'
 context={'schema':'p196-root23-actual-actions-execution-v1','workflow_run':{k:run[k] for k in ['id','run_attempt','head_sha','status','html_url','path','event']},'job':{k:job[k] for k in ['id','run_id','name','runner_name','status','html_url']},'control_commit':os.environ['P196_CONTROL_COMMIT'],'control_manifest_sha256':sha(CONTROL/'controls_manifest.json'),'environment':{k:os.environ[k] for k in ['GITHUB_WORKFLOW_REF','GITHUB_WORKFLOW_SHA','GITHUB_REF','GITHUB_SHA']},'restoration_status':'ALL_INPUTS_HASH_VERIFIED'}
 context['workflow_run']['repository']={'full_name':run['repository']['full_name']}
 context['actual_workflow_sha256']=workflow_sha
 context['actual_workflow_git_blob']=workflow['sha']
 save(results/'execution.json',context)


def install_split_inputs(plan,artifacts,inputs,evidence,results):
 # Preserve the exact original outcome before using its accepted first target.
 spec=plan['accepted_group_artifact']
 original=fetch_artifact(spec,inputs/'prior51659608759.zip',evidence/'prior51659608759_artifact.json')
 prior=SPLIT/'prior';prior.mkdir(parents=True,exist_ok=False)
 archive=prior/'original_actions_artifact_17799340135.zip'
 exact_install(original.read_bytes(),{'path':str(archive),'bytes':spec['bytes'],'sha256':spec['sha256']})
 original_members={}
 with zipfile.ZipFile(archive) as z:
  assert len(z.namelist())==len(set(z.namelist()))
  for member in z.infolist():
   rel=safe_rel(member.filename.rstrip('/'));assert not stat.S_ISLNK(member.external_attr>>16)
   if member.is_dir():continue
   raw=z.read(member.filename);pin={'path':str(prior/rel),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
   exact_install(raw,pin);original_members[member.filename]=pin
 group=prior/'targets/SavedRupGroup19735_19847';gp=plan['prior_group']
 accepted=read_json(group/'ACCEPTED.json')
 assert sha(group/'ACCEPTED.json')==gp['acceptance_sha256']
 assert sha(group/'retention.json')==gp['retention_sha256']
 assert accepted['status']=='LEAN_KERNEL_CHECKED' and accepted['module']==LOCAL
 assert accepted['source_sha256']==LOCAL_SHA and accepted['object_sha256']==gp['object_sha256']
 assert accepted['endpoints']==gp['endpoints'] and accepted['endpoint_count']==336
 assert set(accepted['allowed_axioms'])<={'propext','Quot.sound','Classical.choice'}
 for name,pin in read_json(group/'retention.json')['files'].items():checked({'path':str(group/safe_rel(name)),**pin})
 restored=[]
 def install(source,destination):
  pin={**info(source),'path':str(destination)};exact_install(source.read_bytes(),pin);restored.append(pin)
 short=LOCAL.rsplit('.',1)[1];module_path=Path(LOCAL.replace('.','/'))
 install(group/(short+'.lean.txt'),(BASE/'grouped/lean'/module_path).with_suffix('.lean'))
 install(group/(short+'.olean'),(BASE/'grouped/lean'/module_path).with_suffix('.olean'))
 assert sha(group/(short+'.olean'))==gp['object_sha256']
 assert (group/(short+'.olean')).stat().st_size==gp['object_bytes']
 for stage in ['compile','replay','audit']:
  receipt=read_json(group/(stage+'.json'))
  assert sha(group/(stage+'.json'))==gp['stage_receipts'][stage]==accepted['stage_receipts'][stage]
  assert receipt['status']=='PASSED' and receipt['returncode']==0
  assert receipt['source_sha256']==LOCAL_SHA and receipt['object_sha256']==gp['object_sha256']
  assert receipt['log_sha256']==sha(group/(stage+'.log'))
  for suffix in ['.json','.log']:install(group/(stage+suffix),BASE/'grouped/logs'/short/(stage+suffix))
 install(group/'ACCEPTED.json',BASE/'grouped/logs'/short/'ACCEPTED.json')
 install(group/'dependency_manifest.json',BASE/'grouped/dependencies'/(short+'.json'))
 install(group/'Audit.lean.txt',BASE/'grouped/audits'/('Hosted'+short+'.lean'))
 assert sha(group/'dependency_manifest.json')==gp['dependency_manifest_sha256']
 full=prior/'targets/SavedRup19720_19847CompleteInterface'
 assert sha(full/'dependency_manifest.json')==gp['original_full_dependency_manifest_sha256']
 failed=read_json(full/'compile.json')
 assert failed['status']=='FAILED' and failed['returncode']==1
 assert failed['dependency_manifest_sha256']==sha(full/'dependency_manifest.json')
 assert failed['log_sha256']==sha(full/'compile.log')
 assert b'INTERNAL PANIC: out of memory' in (full/'compile.log').read_bytes()
 # Two evidence members were generated by the original provider, not by the312-file restore.
 core=plan['artifacts']['coredata']
 with zipfile.ZipFile(artifacts['coredata']) as z:
  for name,key in [('accepted_objects.json','index'),('original_verification.json','report')]:
   raw=z.read(core[key+'_member']);assert hashlib.sha256(raw).hexdigest()==core[key+'_sha256']
   pin={'path':str(BASE/'grouped/dependencies/CoreData'/name),'sha256':core[key+'_sha256'],'bytes':len(raw)}
   exact_install(raw,pin);restored.append(pin)
 for name in ['accepted_prefix.json','upstream_reuse.json']:install(BASE/'grouped'/name,SPLIT/name)
 install(CONTROL/'generation.json',SPLIT/'generation.json')
 for row in plan['modules']:
  source=CONTROL/'sources'/(row['module'].rsplit('.',1)[1]+'.lean.txt')
  assert sha(source)==row['source_sha256'] and source.stat().st_size==row['source_bytes']
  install(source,SPLIT/safe_rel(row['path']))
 save(SPLIT/'prior_file_manifest.json',{'schema':'p196-root23-original-outcome-restoration-v1','original_artifact':info(archive),'original_members':original_members,'materialized_files':restored,'prior_group_acceptance':info(group/'ACCEPTED.json'),'failed_interface_compile':info(full/'compile.json'),'native_invocations':0})
 save(results/'prior_group_reuse.json',{'status':'REUSED_ACTUAL_STRICT_COMPILE_REPLAY_IMPORTED_AUDIT','original_run_id':51659608759,'original_job_id':159685333703,'source_sha256':LOCAL_SHA,'object_sha256':gp['object_sha256'],'endpoint_count':336,'new_compile_calls':0,'new_replay_calls':0,'new_audit_calls':0,'prior_file_manifest':info(SPLIT/'prior_file_manifest.json')})


def main():
 global ARTIFACT_DEADLINE,FAILURE_RESULTS
 parser=argparse.ArgumentParser();parser.add_argument('--work',type=Path,required=True);parser.add_argument('--results',type=Path,required=True);args=parser.parse_args()
 FAILURE_RESULTS=args.results
 plan=verify_controls();activation=read_json(CONTROL/'activation.json')
 assert activation['enabled'] is True,'Preparation is disabled; publication and independent review required'
 assert activation['native_targets']==plan['native_targets'] and activation['sole_route'] is True
 assert activation['prior_group_never_reexecuted'] is True and LOCAL not in plan['native_targets']
 assert os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('RUNNER_ENVIRONMENT')=='github-hosted'
 assert os.environ.get('GITHUB_REPOSITORY')==REPOSITORY
 assert not COMPLETE.exists() and not (BASE/'grouped').exists() and not SPLIT.exists(),'Fresh isolated original-path tree required'
 assert not args.work.exists();args.work.mkdir(parents=True);args.results.mkdir(parents=True,exist_ok=True)
 evidence=args.results/'input_evidence';evidence.mkdir(exist_ok=True)
 inputs=args.work/'downloads';inputs.mkdir()
 archives={}
 for key,spec in plan['checkpoints'].items():archives[key]=fetch_checkpoint(spec,inputs/(key+'.tar.gz'),evidence/(key+'_git_identity.json'))
 supplement_spec=plan['supplemental_input'];assert supplement_spec,'Exact supplemental accepted bytes are not published'
 supplement=fetch_checkpoint(supplement_spec,inputs/'supplemental.tar.gz',evidence/'supplemental_git_identity.json')
 manifest_raw=tar_member(supplement,'INPUTS.json');assert hashlib.sha256(manifest_raw).hexdigest()==supplement_spec['manifest_sha256']
 manifest=json.loads(manifest_raw);assert manifest['schema']=='p196-root23-hosted-supplemental-inputs-v1'
 supplemental={'archive':supplement,'files_by_path':{r['path']:r for r in manifest['files']}}
 assert len(supplemental['files_by_path'])==18
 ARTIFACT_DEADLINE=min(RESTORE_DEADLINE,time.monotonic()+ARTIFACT_TOTAL_SECONDS)
 artifacts={};indexes={}
 for key,spec in plan['artifacts'].items():
  if key=='runtime':continue
  artifacts[key]=fetch_artifact(spec,inputs/(key+'.zip'),evidence/(key+'_artifact.json'))
  indexes[key]=verify_artifact_index(artifacts[key],spec)
 inventory=read_json(CONTROL/'input_inventory.json');assert sha(CONTROL/'input_inventory.json')==plan['input_inventory_sha256']
 assert len(inventory['imports'])==51 and len(inventory['group113_imports'])==3
 for row in inventory['required_files']:exact_install(resolve(row,archives,artifacts,indexes,supplemental),row)
 # Materialize controls at fixed paths without rewriting any original source, receipt, or freeze.
 control_manifest=read_json(CONTROL/'controls_manifest.json')
 for rel,pin in control_manifest['files'].items():
  raw=(CONTROL/safe_rel(rel)).read_bytes()
  exact_install(raw,{'path':str(SPLIT/'hosted_preparation'/safe_rel(rel)),**pin})
 exact_install((CONTROL/'controls_manifest.json').read_bytes(),{**info(CONTROL/'controls_manifest.json'),'path':str(SPLIT/'hosted_preparation/controls_manifest.json')})
 install_split_inputs(plan,artifacts,inputs,evidence,args.results)
 for row in inventory['required_files']:checked(row)
 # Runtime export is unchanged; the portable helper probes versions only on this isolated host.
 spec=plan['artifacts']['runtime'];runtime=fetch_artifact(spec,inputs/'runtime.zip',evidence/'runtime_artifact.json')
 helper=CONTROL/'restore_runtime_portable.py';assert sha(helper)==plan['runtime_restore_helper_sha256']
 destination=Path('/workspace/scratch/ffba608bf883/native_runtime')
 assert not destination.exists();destination.parent.mkdir(parents=True,exist_ok=True)
 environment={k:v for k,v in os.environ.items() if k not in ['GH_TOKEN','GITHUB_TOKEN']}
 runtime_seconds=min(900,RESTORE_DEADLINE-time.monotonic()-15)
 assert runtime_seconds>0,'No restoration time remains for runtime materialization'
 with (evidence/'runtime_restore.log').open('w') as log:
  subprocess.run([sys.executable,'-B',str(helper),'--artifact',str(runtime),'--artifact-sha256',spec['sha256'],'--destination',str(destination)],env=environment,stdout=log,stderr=subprocess.STDOUT,check=True,timeout=runtime_seconds)
 shutil.copyfile(destination/'NATIVE_RUNTIME_READY.json',evidence/'NATIVE_RUNTIME_READY.json')
 record_actions_context(args.results)
 save(args.results/'restore_receipt.json',{'status':'ALL_INPUTS_HASH_VERIFIED','required_files':len(inventory['required_files']),'accepted_import_pairs':51,'new_targets':plan['native_targets'],'reused_group_module':LOCAL,'runtime_artifact':spec,'dependency_compilations':0,'dependency_replays':0,'new_target_compilations':0,'new_target_replays':0,'controls_commit':os.environ['P196_CONTROL_COMMIT'],'control_manifest_sha256':sha(CONTROL/'controls_manifest.json')})
 print(json.dumps({'status':'ALL_INPUTS_HASH_VERIFIED','accepted_imports':51,'new_target_native_calls':0}))

def guarded_main():
 global RESTORE_DEADLINE
 RESTORE_DEADLINE=time.monotonic()+RESTORATION_TOTAL_SECONDS
 try:
  with deadline_guard(RESTORE_DEADLINE):main()
 except BaseException as error:
  if FAILURE_RESULTS is not None:
   save(FAILURE_RESULTS/'input_evidence/restoration_failure.json',{'status':'RESTORATION_FAILED_BEFORE_PROOF','failure':failure_identity(error),'overall_deadline_seconds':RESTORATION_TOTAL_SECONDS,'artifact_transfer_total_seconds':ARTIFACT_TOTAL_SECONDS,'new_target_compilations':0,'new_target_replays':0,'new_target_audits':0,'finished_at_unix':time.time()})
  raise
if __name__=='__main__':guarded_main()
