"""First owner artifact intake on an isolated runner; never invokes Lean or a query."""
from pathlib import Path, PurePosixPath
import hashlib,json,os,resource,shutil,stat,subprocess,sys,time,urllib.request,urllib.error,urllib.parse,zipfile,zlib
HERE=Path(__file__).resolve().parent
REPO=HERE.parents[2]
MANIFEST_SHA='a0a39d1e5cb95a65277e938272676a940d48ebc2a5d98fa0426cc270781358a6'
M=json.loads((HERE/'transport_manifest.json').read_text())
def raw(p):return Path(p).read_bytes()
def sha(p):return hashlib.sha256(raw(p)).hexdigest()
def gh(raw_bytes):return hashlib.sha1(b'blob '+str(len(raw_bytes)).encode()+b'\0'+raw_bytes).hexdigest()
def binding(p):
 p=Path(p);b=raw(p);return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':gh(b)}
def put(p,value):
 p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
 b=(json.dumps(value,indent=2,sort_keys=True)+'\n').encode() if not isinstance(value,bytes) else value
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
def git(*args):return subprocess.check_output(['git','-C',str(REPO),*args],text=True).strip()
def copy(src,dst):
 dst=Path(dst);dst.parent.mkdir(parents=True,exist_ok=True)
 with Path(src).open('rb') as s,dst.open('xb') as t:shutil.copyfileobj(s,t,1024*1024);t.flush();os.fsync(t.fileno())
class NoRedirect(urllib.request.HTTPRedirectHandler):
 def redirect_request(self,req,fp,code,msg,headers,newurl):return None
NOREDIRECT=urllib.request.build_opener(NoRedirect)
API='https://api.github.com/repos/taco-jpg/p196-algorithm/'
def api_request(path):
 return urllib.request.Request(API+path,headers={'Authorization':'Bearer '+os.environ['GITHUB_TOKEN'],'Accept':'application/vnd.github+json','X-GitHub-Api-Version':'2022-11-28'})
def api_json(path):
 with NOREDIRECT.open(api_request(path),timeout=60) as r:
  b=r.read(2*1024*1024+1);assert len(b)<=2*1024*1024
 return json.loads(b)
def archive_stream(path):
 try:return NOREDIRECT.open(api_request(path),timeout=60)
 except urllib.error.HTTPError as error:
  assert error.code in (301,302,303,307,308),'Archive endpoint failed.'
  destination=error.headers.get('Location','');p=urllib.parse.urlparse(destination)
  assert p.scheme=='https' and p.hostname and not p.username and not p.password
  assert p.hostname.endswith(('.blob.core.windows.net','.githubusercontent.com','.amazonaws.com','.github.com')),'Unexpected artifact host.'
  return urllib.request.urlopen(urllib.request.Request(destination),timeout=60)
def emit(label,p):
 if not Path(p).is_file():return
 b=raw(p);text=b.decode('utf-8')
 print('D64B_'+label+'_BEGIN',flush=True)
 print(text,end='' if text.endswith('\n') else '\n',flush=True)
 print('D64B_'+label+'_END',flush=True)
 print('D64B_'+label+'_SHA256 '+hashlib.sha256(b).hexdigest(),flush=True)

H=Path(os.environ['RUNNER_TEMP'])/'d64b_flat_valuation_first_intake'
assert not H.exists(),'Existing remote transport attempt must be inspected, never restarted.'
H.mkdir();RET=H/'retention';RET.mkdir()
START=time.monotonic()
record={'schema':'p196-first-artifact-validator-remote-recovery-execution-v1',
 'status':'STARTED','execution_authority':'GitHub Actions runner, exact unchanged local Python launcher',
 'owner':'/root/carry_invariant','source_commit':M['source_commit'],
 'canonical_run_id':M['canonical_run_id'],'canonical_job_id':M['canonical_job_id'],'canonical_artifact_id':M['artifact_id'],
 'remote_commit':os.environ.get('GITHUB_SHA'),'remote_run_id':os.environ.get('GITHUB_RUN_ID'),
 'remote_run_attempt':os.environ.get('GITHUB_RUN_ATTEMPT'),'remote_job_name':os.environ.get('GITHUB_JOB'),
 'transport':binding(Path(__file__)),'transport_manifest':binding(HERE/'transport_manifest.json'),
 'historical_local_materialization_count':0,'historical_local_extraction_count':0,
 'historical_remote_readonly_diagnostic_transports':0,'historical_remote_readonly_diagnostic_archive_inventories':0,
 'historical_owner_validator_dispatches':0,'additional_remote_archive_transport_attempts':0,'additional_remote_archive_transports':0,
 'remote_extraction_attempts':0,'remote_extractions':0,'owner_launcher_dispatched':False,'owner_validator_runs':0,
 'local_launcher_disabled_on_reconnect':True,'Lean_launches':0,'official_checker_launches':0,
 'predicate_evaluations':0,'original_queries':0,'P196_status':'UNRESOLVED','failure':None}
def retain():
 for name in ['remote_transport_intent.json','fresh_delivery_metadata.json','transport_execution.json',
              'owner_launch_intent.json','original_artifact.zip','original_artifact_inventory.json','delivery.json','run_local_validation_once.py',
              'launcher.log','local_validation_intent.json','local_validation.log','validation_execution.json','validated_gate.json']:
  p=H/name
  if p.is_file() and not (RET/name).exists():copy(p,RET/name)
 if (H/'exact_artifact').exists() and not (RET/'exact_artifact').exists():shutil.copytree(H/'exact_artifact',RET/'exact_artifact')
 if record.get('checkout_verified'):
  cm=json.loads((REPO/M['canonical_control_path']/'manifest.json').read_text())
  for row in cm['modules'].values():
   dst=RET/'payload'/row['path']
   if not dst.exists():copy(REPO/row['path'],dst)
  for path in cm['registry_fragments']:
   dst=RET/'payload'/path
   if not dst.exists():copy(REPO/path,dst)
  for path in [M['canonical_control_path'],M['validation_control_path']]:
   dst=RET/'payload'/path
   if not dst.exists():shutil.copytree(REPO/path,dst)
  wf=REPO/M['canonical_workflow_path']
  if wf.is_file() and not (RET/'payload'/wf.relative_to(REPO)).exists():copy(wf,RET/'payload'/wf.relative_to(REPO))
def main():
 assert sha(HERE/'transport_manifest.json')==MANIFEST_SHA
 assert os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_REPOSITORY')==M['repository']
 assert os.environ.get('GITHUB_EVENT_NAME')=='push' and os.environ.get('GITHUB_REF')=='refs/heads/'+M['validation_branch']
 assert os.environ.get('GITHUB_RUN_ATTEMPT')=='1','Reruns are forbidden.'
 assert git('rev-parse','HEAD')==os.environ['GITHUB_SHA']
 assert git('rev-list','--parents','-n','1','HEAD').split()==[os.environ['GITHUB_SHA'],M['source_commit']]
 assert git('rev-parse',M['source_commit']+'^{tree}')==M['source_tree']
 changes=git('diff','--name-status',M['source_commit'],'HEAD').splitlines()
 assert sorted(changes)==sorted('A\t'+p for p in M['added_paths'])
 assert not git('status','--porcelain','--untracked-files=no')
 for path,pin in M['pinned_files'].items():
  p=REPO/path;b=raw(p);assert len(b)==pin['bytes'] and hashlib.sha256(b).hexdigest()==pin['sha256'] and gh(b)==pin['git_blob'],path
 ownership=json.loads((HERE/'owner_reservation.json').read_text())
 assert ownership['source_commit']==M['source_commit'] and ownership['prior_owner_validator_dispatches']==0
 assert ownership['local_intake_launcher_must_not_be_dispatched_on_reconnect'] is True
 review=json.loads((HERE/'independent_local_controls_review.json').read_text())
 assert review['status']=='PASS' and review['validator_sha256']==M['validator_sha256'] and review['launcher_sha256']==M['launcher_sha256']
 cm=json.loads((REPO/M['canonical_control_path']/'manifest.json').read_text())
 assert sha(REPO/M['canonical_control_path']/'manifest.json')==M['canonical_manifest_sha256']
 assert len(cm['modules'])==78 and len(cm['new_modules'])==1 and cm['endpoint_audits']==10
 for n,row in cm['modules'].items():
  p=REPO/row['path'];b=raw(p)
  assert len(b)==row['bytes'] and hashlib.sha256(b).hexdigest()==row['sha256'] and gh(b)==row['git_blob'],n
  assert git('rev-parse',M['source_commit']+':'+row['path'])==row['git_blob'],n
 for path,pin in M['canonical_input_git_blobs'].items():assert git('rev-parse',M['source_commit']+':'+path)==pin and gh(raw(REPO/path))==pin,path
 for path,row in cm['retained_evidence'].items():
  b=raw(REPO/path);assert len(b)==row['bytes'] and hashlib.sha256(b).hexdigest()==row['sha256'] and gh(b)==row['git_blob'],path
 record['checkout_verified']=True;record['raw_source_identities_checked']=78
 put(H/'remote_transport_intent.json',record)
 run=api_json('actions/runs/'+str(M['canonical_run_id']))
 jobs=api_json('actions/runs/'+str(M['canonical_run_id'])+'/jobs?filter=latest&per_page=100')
 artifact=api_json('actions/artifacts/'+str(M['artifact_id']))
 job=next(x for x in jobs['jobs'] if x['id']==M['canonical_job_id'])
 assert run['head_sha']==M['source_commit'] and run['status']=='completed' and run['conclusion']=='success' and run['run_attempt']==1
 assert run['head_branch']==M['canonical_branch'] and run['event']=='push'
 assert job['run_id']==M['canonical_run_id'] and job['status']=='completed' and job['conclusion']=='success'
 assert artifact['id']==M['artifact_id'] and not artifact['expired']
 assert artifact['size_in_bytes']==M['archive_bytes'] and artifact['digest']=='sha256:'+M['archive_sha256']
 assert artifact['workflow_run']['id']==M['canonical_run_id'] and artifact['workflow_run']['head_sha']==M['source_commit']
 put(H/'fresh_delivery_metadata.json',{'run':run,'jobs':jobs,'artifact':artifact,'retained_delivery_sha256':sha(HERE/'delivery.json')})
 record['additional_remote_archive_transport_attempts']=1
 with archive_stream('actions/artifacts/'+str(M['artifact_id'])+'/zip') as response,(H/'original_artifact.zip').open('xb') as out:
  digest=hashlib.sha256();size=0
  while True:
   block=response.read(1024*1024)
   if not block:break
   size+=len(block);assert size<=M['archive_bytes'];digest.update(block);out.write(block)
  out.flush();os.fsync(out.fileno())
 assert size==M['archive_bytes'] and digest.hexdigest()==M['archive_sha256']
 record['additional_remote_archive_transports']=1
 record['remote_extraction_attempts']=1
 ART=H/'exact_artifact';ART.mkdir()
 layout=json.loads((HERE/'expected_archive_layout.json').read_text())
 assert layout['status']=='DERIVED_EXPECTATION_NOT_AN_OBSERVED_ARCHIVE_INVENTORY'
 assert layout['source_commit']==M['source_commit'] and layout['canonical_run_id']==M['canonical_run_id']
 assert layout['source_bound_receipt']['sha256']==M['canonical_receipt_sha256']
 expected_names=layout['expected_member_names']
 assert len(expected_names)==len(set(expected_names))==M['archive_members_expected']==int('74')
 assert expected_names==sorted([x['path'] for x in layout['receipt_files']]+layout['ancillary_names'])
 assert len(layout['receipt_files'])==int('64') and len(layout['ancillary_names'])==10
 assert layout['maximum_uncompressed_bytes']==M['maximum_uncompressed_archive_bytes']
 assert layout['uncompressed_bytes_prior_observation'] is None
 inventory=[];observed_total=0
 with zipfile.ZipFile(H/'original_artifact.zip') as archive:
  members=archive.infolist();names=[x.filename for x in members]
  assert len(members)==len(set(names))==int('74') and sorted(names)==expected_names
  declared_total=sum(x.file_size for x in members)
  assert 0<=declared_total<=M['maximum_uncompressed_archive_bytes']
  for info in members:
   p=PurePosixPath(info.filename)
   assert info.filename and not p.is_absolute() and '..' not in p.parts and '\\' not in info.filename
   assert p.as_posix()==info.filename and not info.is_dir() and not (info.flag_bits&1)
   assert not stat.S_ISLNK(info.external_attr>>16) and stat.S_IFMT(info.external_attr>>16) in (0,stat.S_IFREG)
   assert 0<=info.file_size<=M['maximum_uncompressed_archive_bytes'] and 0<=info.compress_size<=M['archive_bytes']
   target=ART.joinpath(*p.parts);target.parent.mkdir(parents=True,exist_ok=True)
   digest=hashlib.sha256();git_digest=hashlib.sha1(b'blob '+str(info.file_size).encode()+b'\0')
   crc=0;member_bytes=0
   with archive.open(info) as src,target.open('xb') as out:
    while True:
     block=src.read(1024*1024)
     if not block:break
     member_bytes+=len(block);observed_total+=len(block)
     assert member_bytes<=info.file_size and observed_total<=M['maximum_uncompressed_archive_bytes']
     digest.update(block);git_digest.update(block);crc=zlib.crc32(block,crc);out.write(block)
    out.flush();os.fsync(out.fileno())
   assert member_bytes==info.file_size and (crc&0xffffffff)==info.CRC
   inventory.append({'path':info.filename,'bytes':member_bytes,'sha256':digest.hexdigest(),
    'git_blob':git_digest.hexdigest(),'crc32':format(info.CRC,'08x'),'crc_verified':True,
    'compressed_bytes':info.compress_size,'compression_type':info.compress_type})
 assert observed_total==declared_total
 assert sorted(p.relative_to(ART).as_posix() for p in ART.rglob('*') if p.is_file())==expected_names
 by_name={row['path']:row for row in inventory}
 for expected in layout['receipt_files']:
  actual=by_name[expected['path']]
  assert actual['sha256']==expected['sha256'] and actual['bytes']==expected['bytes']
 observed={'schema':'p196-first-owner-observed-artifact-inventory-v1','status':'PASS_EXACT_DERIVED_MEMBERS_AND_OBSERVED_BYTES',
  'source_commit':M['source_commit'],'canonical_run_id':M['canonical_run_id'],'canonical_job_id':M['canonical_job_id'],
  'artifact_id':M['artifact_id'],'archive':binding(H/'original_artifact.zip'),
  'expected_layout':binding(HERE/'expected_archive_layout.json'),'prior_archive_inventory_count':0,
  'member_count':len(inventory),'receipted_members_checked':int('64'),'ancillary_members':10,
  'observed_uncompressed_bytes':observed_total,'maximum_uncompressed_bytes':M['maximum_uncompressed_archive_bytes'],
  'all_names_exact':True,'duplicate_names':False,'traversal_paths':False,'symlinks':False,
  'all_members_crc_verified':True,'extracted_file_bijection_exact':True,
  'files':sorted(inventory,key=lambda row:row['path']),'Lean_launches':0,'original_queries':0}
 put(H/'original_artifact_inventory.json',observed)
 record['original_artifact_inventory']=binding(H/'original_artifact_inventory.json')
 record['archive_members_observed']=len(inventory);record['archive_uncompressed_bytes_observed']=observed_total
 record['archive_crc_verified_members']=len(inventory);record['archive_names_bijection_checked']=True
 record['remote_extractions']=1
 copy(HERE/'delivery.json',H/'delivery.json')
 copy(HERE/'run_local_validation_once.py',H/'run_local_validation_once.py')
 (H/'payload').symlink_to(REPO,target_is_directory=True)
 assert sha(ART/'verification.json')==M['canonical_report_sha256']
 assert sha(ART/'source_bound_receipt.json')==M['canonical_receipt_sha256']
 assert sha(H/'run_local_validation_once.py')==M['launcher_sha256']
 assert sha(HERE/'validate_artifact.py')==M['validator_sha256']
 assert not any((H/n).exists() for n in ['local_validation_intent.json','local_validation.log','validation_execution.json','validated_gate.json'])
 put(H/'owner_launch_intent.json',{'status':'FIRST_OWNER_LAUNCH_RESERVED','remote_commit':os.environ['GITHUB_SHA'],
  'remote_run_id':os.environ['GITHUB_RUN_ID'],'source_commit':M['source_commit'],'launcher_sha256':M['launcher_sha256'],
  'validator_sha256':M['validator_sha256'],'prior_owner_validator_dispatches':0,'local_launcher_disabled':True})
 record['owner_launcher_dispatched']=True
 record['owner_validator_runs']=None;record['owner_execution_status']='UNKNOWN_UNTIL_ACTUAL_EXECUTION_RECEIPT'
 with (H/'launcher.log').open('xb') as stream:
  result=subprocess.run([sys.executable,str(H/'run_local_validation_once.py')],cwd=H,stdout=stream,stderr=subprocess.STDOUT,timeout=360)
  stream.flush();os.fsync(stream.fileno())
 record['owner_launcher_returncode']=result.returncode
 if (H/'validation_execution.json').exists():
  execution=json.loads((H/'validation_execution.json').read_text());record['owner_validator_runs']=execution['validator_runs']
  record['owner_execution_status']=execution['status']
  record['owner_validator_returncode']=execution['validator_returncode']
  assert execution['source_commit']==M['source_commit'] and execution['validator_runs']==1
  assert execution['validator']['sha256']==M['validator_sha256'] and execution['producer']['sha256']==M['launcher_sha256']
  assert execution['status']=='PASS' and execution['validator_returncode']==0
 assert result.returncode==0
 gate=json.loads((H/'validated_gate.json').read_text())
 assert gate['source_commit']==M['source_commit'] and gate['status']=='PASS_EXACT_REMOTE_CANONICAL_BUILD_REPLAY_AND_AXIOMS'
 assert (gate['fresh_official_replays'],gate['accepted_unchanged_official_replays'],gate['endpoints_audited'],gate['closure_source_byte_bindings_checked'])==(1,0,10,78)
 assert len(gate['required_final_endpoints'])==10
 record['status']='PASS_FIRST_OWNER_ARTIFACT_VALIDATION_REMOTE_RECOVERY'
 record['validated_gate']=binding(H/'validated_gate.json');record['validation_execution']=binding(H/'validation_execution.json')
 record['original_archive']=binding(H/'original_artifact.zip')
 return 0
if __name__=='__main__':
 resource.setrlimit(resource.RLIMIT_AS,(1024*1024*1024,1024*1024*1024))
 resource.setrlimit(resource.RLIMIT_CPU,(360,360))
 resource.setrlimit(resource.RLIMIT_FSIZE,(256*1024*1024,256*1024*1024))
 result=1
 try:result=main()
 except BaseException as error:
  record['status']='FAILED_REMOTE_RECOVERY_REQUIRES_INSPECTION'
  record['failure']={'type':type(error).__name__,'message':str(error)}
  print('D64B_REMOTE_RECOVERY_ERROR '+json.dumps(record['failure']),flush=True)
 finally:
  record['elapsed_seconds']=time.monotonic()-START
  put(H/'transport_execution.json',record)
  retain()
  emit('ORIGINAL_ARTIFACT_INVENTORY',H/'original_artifact_inventory.json')
  emit('INTAKE_GATE',H/'validated_gate.json')
  emit('INTAKE_EXECUTION',H/'validation_execution.json')
  emit('REMOTE_RECOVERY',H/'transport_execution.json')
 sys.exit(result)
