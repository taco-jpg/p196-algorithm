from pathlib import Path
import json,hashlib,shutil,re

r=Path(__file__).resolve().parent
def fp(path):
    path=Path(path);b=path.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(n,x):(r/n).write_text(json.dumps(x,indent=2)+'\n')
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());assert v['status']=='FAILED' and v['native_processes_started']==1 and len(v['stages'])==1
s=v['stages'][0];assert s['stage']=='compile' and s['timed_out'] and s['returncode']==-9
assert (r/'compile.log').read_bytes()==b''
assert not (r/'UpperTenLowerNineSuccessor.olean').exists()
assert not Path(v['execution_workdir'],'UpperTenLowerNineSuccessor.olean').exists()
h=r/'history/first_compile_timeout';h.mkdir(parents=True,exist_ok=True)
names=['UpperTenLowerNineSuccessor.lean','UpperTenLowerNineSuccessorAudit.lean','verify_three_stages_streaming.py','LEAN_VERIFICATION.json','compile.log','ROOT_FIRST_RUN_AUTHORIZATION.json','ROOT_SCOPE_AUTHORITY.json','CURRENT_CPU3_EXECUTION_DELTA.json','FIRST_RUN_PREPARATION.json','STREAMING_RUNNER_DELTA.json']
for n in names:
    assert not(h/n).exists();shutil.copyfile(r/n,h/n)
timing=s['timing']
def elapsed(a,b):return (timing[b]['monotonic_ns']-timing[a]['monotonic_ns'])/1e9
ledger={'schema':1,'status':'CLOSED_FIRST_COMPILE_WALL_TIMEOUT','component':'UpperTenLowerNineSuccessor','native_wrapper_attempts':1,'native_processes':1,'source_compile_attempts':1,'official_replay_attempts':0,'literal_audit_attempts':0,'attempts':[{'attempt':1,'source':v['source'],'audit':v['audit'],'runner':fp(h/'verify_three_stages_streaming.py'),'stage':s,'launch_seconds':elapsed('launch_start','launch_return'),'wait_seconds':elapsed('wait_start','wait_return'),'timeout_cleanup_seconds':elapsed('timeout_cleanup_start','timeout_cleanup_end'),'observation':'Empty compile log; no compiled object. No proof-error location is established.'}],'cumulative_native_stage_seconds':s['seconds'],'child_user_seconds':s['child_cpu']['user_seconds_delta'],'child_system_seconds':s['child_cpu']['system_seconds_delta'],'effective_limits':v['limits'],'effective_affinity':[3],'accepted_parent_stage_reruns':0,'no_object':True,'failure_cause':'UNESTABLISHED','parent_history_is_separate':True,'new_original_provider_calls':0,'native_slot_released':True,'P196':'UNDECIDED'}
save('CUMULATIVE_EXECUTION_LEDGER.json',ledger)
save('FIRST_ATTEMPT_ASSESSMENT.json',{'schema':1,'status':'UNCOMPILED_FIRST_ATTEMPT_TIMEOUT','source_publication':'b06c992312ba606c7a91611d08afa89a05fa65a5','source_readback':'73ef5d2c888a1db08a2b40bc8175ed17376f142d','source':v['source'],'audit':v['audit'],'receipt':fp(r/'LEAN_VERIFICATION.json'),'log':fp(r/'compile.log'),'new_object':None,'replay_skipped':True,'audit_skipped':True,'all_original_and_overlay_inputs_unchanged':s['dependency_objects_unchanged']and s['exact_overlay_objects_unchanged'],'source_audit_unchanged':s['exact_execution_source_audit_unchanged'],'foundation_sha256_after':s['foundation_sha256_after'],'source_claim':json.loads((r/'ROOT_SCOPE_AUTHORITY.json').read_text())['claim'],'original_authorization_consumed':True,'source_proof_correction_requested':False,'qualification':'The empty log gives no declaration or proof-error location. Child CPU, affinity and wall timings are observations only; no cause is inferred. The generic terminal alternative and all original51 hypotheses/conclusion guards remain unchanged.','native_slot':'RELEASED','additional_native_authorized':False,'P196':'UNDECIDED'})
source=(r/'UpperTenLowerNineSuccessor.lean').read_text();lines=source.splitlines(keepends=True);ops=[];diagnostic=[]
for number,line in enumerate(lines,1):
    label=None
    if number==2:label='after import'
    if re.match(r'^(private theorem|theorem|#print axioms)\b',line):label='before original line '+str(number)+' '+line.splitlines()[0][:180]
    if label:
        marker='#eval IO.FS.writeFile "FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt" '+json.dumps(label)+'\n'
        diagnostic.append(marker);ops.append({'before_original_line':number,'text':marker,'label':label})
    diagnostic.append(line)
marker='#eval IO.FS.writeFile "FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt" "complete"\n';diagnostic.append(marker);ops.append({'before_original_line':len(lines)+1,'text':marker,'label':'complete'})
effective=''.join(diagnostic);inverse=effective
for op in ops:
    assert inverse.count(op['text'])==1;inverse=inverse.replace(op['text'],'',1)
assert inverse==source
(r/'UpperTenLowerNineSuccessorCompileDiagnostic.lean').write_text(effective)
save('COMPILE_FILE_DIAGNOSTIC_PREPARATION.json',{'schema':1,'status':'SOURCE_ONLY_UNEXECUTED_MARKER_PREPARATION','canonical_source':fp(r/'UpperTenLowerNineSuccessor.lean'),'effective_source':fp(r/'UpperTenLowerNineSuccessorCompileDiagnostic.lean'),'marker_path_relative_to_future_owned_workdir':'FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt','insertions':ops,'exact_stripping_inverse':True,'all_original_declarations_and_axiom_queries_unchanged':True,'resource_limits_if_later_authorized':v['limits'],'requested_cpu':3,'native_processes':0,'prior_cumulative_seconds':s['seconds'],'no_retry_authority':True})
save('NATIVE_SLOT_STATUS.json',{'schema':1,'status':'CLOSED_RELEASED_FIRST_COMPILE_TIMEOUT','native_processes':1,'native_active':False,'session_closed':35518,'receipt':'LEAN_VERIFICATION.json','cumulative_seconds':s['seconds'],'new_object':None,'next_diagnostic_source_only':True,'additional_native_authorized':False})
print(json.dumps({'status':ledger['status'],'seconds':s['seconds'],'marker_insertions':len(ops),'diagnostic':fp(r/'UpperTenLowerNineSuccessorCompileDiagnostic.lean'),'new_native':0}))
