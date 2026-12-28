from pathlib import Path
import hashlib,json,shutil,re
B=Path(__file__).resolve().parent;P=B/'closed_failure';P.mkdir(exist_ok=False)
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
r=json.loads((B/'target_01/RUN.json').read_text());assert r['status']=='FAILED_COMPILE' and len(r['stages'])==1
s=r['stages'][0];assert s['returncode']==-9 and not s['timed_out'] and r['processes_started']==1 and 'object' not in r
assert fp(B/'target_01/compile.log')==s['log'] and fp(B/'target_01/compile.resource.json')==s['resource']
assert s['postcheck']==r['input_scope']
module=r['module'];source=B/'target_01'/(module.replace('.','/')+'.lean')
assert fp(source)==r['source'] and fp(B/'target_01/FullTypeAudit.lean')==r['audit']
assert not (B/'objects'/(module.replace('.','/')+'.olean')).exists()
for src,dest in [(B/'target_01/RUN.json','RUN.json'),(B/'target_01/compile.log','ORIGINAL_STDOUT_STDERR.log'),(B/'target_01/compile.resource.json','RESOURCE.json'),(source,'FULL_SOURCE_FAILED.lean.txt'),(B/'target_01/FullTypeAudit.lean','FULL_AUDIT_UNCHANGED.lean.txt'),(B/'FIVE_LOCAL_AUTHORITY.json','FIVE_LOCAL_AUTHORITY.json'),(B/'SEAL_FAILURE.py','SEAL_FAILURE.py')]:shutil.copyfile(src,P/dest)
scope={'schema':1,'status':'CLOSED_FAILED_COMPILE_SIGKILL_WITH_PROOF_DIAGNOSTICS','candidate':r['candidate'],'prelaunch':'ca63860287b117812bad5ad0975095ce5a63891d','source':r['source'],'audit':r['audit'],'stage':s,'processes_started':1,'official_replay_started':False,'literal_audit_started':False,'output_object_created':False,'kill_cause_established':False,'diagnostic_log_truncated_at_process_death':True,'error_headers':re.findall(r'^.*error:.*$',(P/'ORIGINAL_STDOUT_STDERR.log').read_text(),re.M),'source_modified':False,'predecessor_stage_reruns':0,'future_repair_ownership':{'middle_predecessor_scalar':'audit_existing exact checked supplier reuse','eleven_twelve_future22_exclusions':'cap_continuation private source normalization','integration_and_remaining_public_proof':'Root64'},'native_admission':False,'P196':'UNDECIDED'}
(P/'FAILURE_SCOPE.json').write_text(json.dumps(scope,indent=2)+'\n')
manifest={str(p.relative_to(P)):fp(p) for p in sorted(P.iterdir()) if p.is_file()}
(B/'CLOSED_FAILURE_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'status':scope['status'],'files':len(manifest),'seconds':s['seconds'],'errors':len(scope['error_headers']),'native_processes':1}))
