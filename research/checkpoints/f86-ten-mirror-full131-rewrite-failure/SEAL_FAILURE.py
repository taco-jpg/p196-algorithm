from pathlib import Path
import hashlib,json,shutil,re
B=Path(__file__).resolve().parent;P=B/'closed_failure';P.mkdir(exist_ok=False)
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
r=json.loads((B/'target_02/RUN.json').read_text());assert r['status']=='FAILED_COMPILE' and len(r['stages'])==1
s=r['stages'][0];assert s['returncode']==1 and not s['timed_out'] and r['processes_started']==1 and 'object' not in r
assert fp(B/'target_02/compile.log')==s['log'] and fp(B/'target_02/compile.resource.json')==s['resource']
assert s['postcheck']==r['input_scope']
assert len(re.findall(r'^.*error:.*$',(B/'target_02/compile.log').read_text(),re.M))==1
assert "tactic 'rewrite' failed" in (B/'target_02/compile.log').read_text()
module=r['module'];source=B/'target_02'/(module.replace('.','/')+'.lean')
assert fp(source)==r['source'] and fp(B/'target_02/FullTypeAudit.lean')==r['audit']
assert not (B/'objects'/(module.replace('.','/')+'.olean')).exists()
for src,dest in [(B/'target_02/RUN.json','RUN.json'),(B/'target_02/compile.log','ORIGINAL_STDOUT_STDERR.log'),(B/'target_02/compile.resource.json','RESOURCE.json'),(source,'FULL_SOURCE_FAILED.lean.txt'),(B/'target_02/FullTypeAudit.lean','FULL_AUDIT_UNCHANGED.lean.txt'),(B/'FIVE_LOCAL_AUTHORITY.json','FIVE_LOCAL_AUTHORITY.json'),(B/'SEAL_FAILURE.py','SEAL_FAILURE.py')]:shutil.copyfile(src,P/dest)
scope={'schema':1,'status':'CLOSED_FAILED_COMPILE_REWRITE_ZERO','candidate':r['candidate'],'prelaunch':'da28782c56c1365b54bb68a36a96a69d7621de74','source':r['source'],'audit':r['audit'],'stage':s,'processes_started':1,'official_replay_started':False,'literal_audit_started':False,'output_object_created':False,'kill_cause_established':False,'diagnostic_log_truncated_at_process_death':False,'error_headers':re.findall(r'^.*error:.*$',(P/'ORIGINAL_STDOUT_STDERR.log').read_text(),re.M),'source_modified':False,'predecessor_stage_reruns':0,'future_repair_ownership':{'one_zero_normalization_repair_and_actual_full_integration':'Root64'},'all69_input_objects_unchanged':True,'one_concrete_rewrite_error_identified':True,'failed_elaboration_sorryAx_not_admitted':True,'native_admission':False,'P196':'UNDECIDED'}
(P/'FAILURE_SCOPE.json').write_text(json.dumps(scope,indent=2)+'\n')
manifest={str(p.relative_to(P)):fp(p) for p in sorted(P.iterdir()) if p.is_file()}
(B/'CLOSED_FAILURE_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'status':scope['status'],'files':len(manifest),'seconds':s['seconds'],'errors':len(scope['error_headers']),'native_processes':1}))
