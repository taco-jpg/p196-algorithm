from pathlib import Path
import ast,hashlib,json
R=Path('/workspace/scratch/audit-six-fifteen-restored-runtime-recovery-0001')
B=Path('/workspace/scratch/audit-return40-six-port-first-native-0001')
old=(B/'verify_three_stages_fence2.py').read_text();text=old;ops=[]
def pin(p):
 b=Path(p).read_bytes();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def rep(before,after,label):
 global text
 assert text.count(before)==1,(label,text.count(before));text=text.replace(before,after);ops.append(dict(label=label,before=before,after=after))
rep("assert len(inputs['objects'])==0 and len(inputs['runtime_and_standard'])==1476","assert len(inputs['objects'])==2 and len(inputs['runtime_and_standard'])==1476",'two immutable object inputs')
rep("return {'input_objects':0,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True}","return {'input_objects':2,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True}",'postcheck count')
rep("assert authority['source_commit']==inputs['source_commit']=='7709ce9af159009b52ab7f67f0d35e13f492ced0'","assert authority['source_commit']==inputs['source_commit']=='846c55ed5319ac770ba9af1511fedeb3539d58fa'",'saved partial packet')
rep("assert authority['new_processes_allowed']==3 and authority['limits']==limits","assert authority['new_processes_allowed']==2 and authority['limits']==limits\nassert authority['compile_allowed'] is False and authority['root_review_complete'] is True",'remaining stages only')
rep("('runner','verify_three_stages_fence2.py')","('runner','verify_saved_replay_and_audit.py')",'self binding')
start=text.index("module=inputs['module'];");end=text.index("prior=Decimal(",start)
rep(text[start:end],"module=inputs['module'];assert module=='SixFifteenFutureReturn'\nassert inputs['explicit_imports']==['P196.Foundations.LychrelDigitSums']\nassert inputs['explicit_project_imports']==['P196.Foundations.LychrelDigitSums']\nassert pin(objects/(module+'.olean'))==inputs['saved_object']\nassert history['reused_compile']['stage']['returncode']==0\nassert history['reused_compile']['stage']['object']==inputs['saved_object']\n",'saved object and successful compile')
rep("assert prior==Decimal('522.2489548869926') and history['cost_reset'] is False","assert prior==Decimal('546.8372374849926') and history['cost_reset'] is False",'complete historical charge')
rep("'generated_objects':{},'stages':[],'native_processes_started':0,'accepted_parent_stages_rerun':0,","'generated_objects':{module:inputs['saved_object']},'stages':[],'native_processes_started':0,'accepted_parent_stages_rerun':0,\n    'reused_compile':history['reused_compile'],'new_compile_processes':0,",'exact saved object seed')
rep("'explicit_project_imports':[],'whole5145_runtime_equivalence_claimed':False,","'explicit_project_imports':inputs['explicit_project_imports'],'whole5145_runtime_equivalence_claimed':False,",'Foundation import')
start=text.index("names=['incoming_two_eleven'");end=text.index('current_charge=Decimal(0)',start)
rep(text[start:end],"audit_names=['P196.Research.SixFifteenFutureReturnAudit.literal_future_six_fifteen_returns_three_twelve']\nstages=[\n ('01_official_replay',module,'official_replay',[str(checker),module],[]),\n ('02_literal_audit',module,'literal_audit',[str(lean),*flags,inputs['sources']['audit']['relative_path']],audit_names)]\nassert len(stages)==2 and all(x[2]!='compile' for x in stages)\n",'one replay then unchanged literal audit')
rep("            if kind=='compile':assert object_binding is not None;report['generated_objects'][name]=object_binding\n            else:assert object_binding==report['generated_objects'][name]","            assert kind in {'official_replay','literal_audit'}\n            assert object_binding==inputs['saved_object']==report['generated_objects'][name]",'no compile or object mutation')
rep("if kind=='literal_audit':report['components'][name]={'status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','object':object_binding}","if kind=='literal_audit':report['components'][name]={'status':'PASS_REUSED_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','object':object_binding,'compile_reused':True}",'component scope')
rep("report['status']='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT';save()","report['status']='PASS_REUSED_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT';save()",'success scope')
rep("raise SystemExit(0 if report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' else 1)","raise SystemExit(0 if report['status']=='PASS_REUSED_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' else 1)",'exit status')
ast.parse(text);inverse=text
for x in reversed(ops):
 assert inverse.count(x['after'])==1,x['label'];inverse=inverse.replace(x['after'],x['before'])
assert inverse==old
assert not (R/'verify_saved_replay_and_audit.py').exists()
(R/'verify_saved_replay_and_audit.py').write_text(text)
(R/'reference/CHECKED_SIXPORT_RUNNER.py.txt').write_text(old)
(R/'RUNNER_ADAPTATION.json').write_text(json.dumps(dict(schema=1,baseline=pin(B/'verify_three_stages_fence2.py'),current=pin(R/'verify_saved_replay_and_audit.py'),operations=ops,exact_forward_and_reverse=True,python_ast_parse_only=True,runner_executed=False),indent=2)+'\n')
limits=dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,stack_bytes=67108864,log_bytes=67108864,cpus=1,cpu=3)
template=dict(schema=1,native_enabled=False,agent=468,fence=2,task=None,source_commit='846c55ed5319ac770ba9af1511fedeb3539d58fa',runner_file='verify_saved_replay_and_audit.py',runner=pin(R/'verify_saved_replay_and_audit.py'),new_processes_allowed=2,compile_allowed=False,root_review_complete=False,limits=limits,prior_column50_charge_seconds='546.8372374849926',one_attempt_only=True,stop_on_first_failure=True,P196='UNDECIDED')
(R/'PROPOSED_AUTHORITY_TEMPLATE.json').write_text(json.dumps(template,indent=2)+'\n')
scope=dict(schema=1,status='DISABLED_PENDING_ROOT_CURRENT_AUTHORITY_AND_CONTROL_REVIEW',new_native_processes=0,compile_allowed=False,remaining_processes_proposed=2,saved_compile_status='PASS_REUSED_NO_RERUN',all_prior_failures_preserved=True,prior_column50_charge_seconds='546.8372374849926',proposed_limits=limits,wall_limit_change='Proposed 60 seconds per new process versus historical failed recovery wall limit 180 seconds. CPU stays 60 seconds; current authorization is absent.',current_std_runtime_map='Exact current 1471 standard plus 5 runtime entries reused from successful SixPort stages; no historical checker execution.',layout_change='Accepted Foundation read-only hardlink plus exact saved-result read-only copy in isolated object directory.',historical_environment_equality_claimed=False,cause_of_old_timeouts='UNESTABLISHED',current_scope='Isolated SixFifteen component only; no full original196 verification or canonical admission.',separate_original153_remaining_at_latest_Root_checkpoint='407.757359456002404',separate_original153_budget_not_consumed_by_this_plan=True,P196='UNDECIDED')
(R/'RECOVERY_PREPARATION_SCOPE.json').write_text(json.dumps(scope,indent=2)+'\n')
print(json.dumps(dict(status='DISABLED_RUNNER_PREPARED',runner=pin(R/'verify_saved_replay_and_audit.py'),inverse_groups=len(ops),native_processes=0)))
