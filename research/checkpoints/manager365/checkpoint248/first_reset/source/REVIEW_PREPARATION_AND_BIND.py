import json,hashlib,os,time,re
from pathlib import Path
Q=Path(__file__).resolve().parent;R=Q.parent/'first_reset_split';B=R/'native'
def ident(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def same(a,b):return all(a[k]==b[k] for k in ('bytes','sha256','git_blob'))
def save(p,v):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('x') as f:json.dump(v,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
 return ident(p)
I=json.loads((B/'INPUT.json').read_text());P=json.loads((B/'NATIVE_PLAN.json').read_text());D=json.loads((B/'PREPARE_RESULT.json').read_text());T=json.loads((Q/'CURRENT_NATIVE_CLAIM.json').read_text())['task']
assert D['status']=='PASS' and D['native_calls']==D['provider_proof_calls']==0
assert T['agentNumber']==949 and T['status']=='active' and time.time()*1000<T['expiresAt']
assert I['claim']['task']==T==P['task'] and P['owner']==949
assert not (B/'attempts').exists()
checks=[]
for rec in P['support']:
 for role in ['origin','destination']:
  got=ident(rec[role]['path']);assert same(got,rec[role]);checks.append({'role':'support_'+role,'path':rec[role]['path'],'identity':got})
for rec in P['runtime']:
 got=ident(rec['path']);assert same(got,rec);checks.append({'role':'runtime','path':rec['path'],'identity':got})
for role,expected in [('source','7c65f5c23f7c88b0f950d6777a1a1ba5ef4cd5ba'),('audit','a00d319c14446ac829c329309fb228e37b19584c')]:
 got=ident(P[role]['path']);assert same(got,P[role]) and got['git_blob']==expected;checks.append({'role':role,'path':P[role]['path'],'identity':got})
assert len(P['support'])==13 and P['source_nodes']==6 and P['source_edges']==6
assert P['primary_arities']==[8,16,28] and I['audit_example_arities']==[8,16,28]
assert P['charged_active_before']==I['charged_active_before']==56.64138061899939
assert P['charged_cleanup_before']==I['charged_cleanup_before']==0.04197725299945887
assert P['jobs'][1]['argv']==[str(R/'runtime36/checker/.lake/build/bin/lean4checker'),I['module']]
for j in [P['jobs'][0],P['jobs'][2]]:
 assert j['argv'][1:5]==['-j1','-DautoImplicit=false','-DwarningAsError=true','-DElab.async=false']
assert P['bounds']=={'module_active_seconds':450,'module_cleanup_seconds':5,'replay_seconds':180,'sampled_group_rss_bytes':3*1024**3,'address_space_bytes':8*1024**3}
assert Path(R/'runtime36').resolve()==Path('/workspace/shared/p196-d13-recovery644/runtime')
pr={'schema':'P196_ROOT949_CURRENT_FIRST_RESET_SPLIT_PREPARATION_REVIEW_248','status':'PASS_DATA_ONLY_NO_NATIVE','task':T,'physical_records':checks,'physical_count':len(checks),'input':ident(B/'INPUT.json'),'plan':ident(B/'NATIVE_PLAN.json'),'actual_PREPARE':ident(B/'PREPARE_RESULT.json'),'source_API_review':ident(Q/'ROOT_SOURCE_REVIEW.json'),'source_and_audit_identity_unchanged':True,'full_audit':{'examples':3,'arguments':52,'arities':[8,16,28]},'source_nodes':6,'source_edges':6,'accepted_support_files':13,'runtime_files':3,'native_calls':0,'provider_proof_calls':0,'old_failure_costs_preserved':True,'runner_identity_only_rebinding':ident(R/'RUNNER_IDENTITY_REBINDING.json'),'old_failed_outputs_reused':False,'bound_limits':P['bounds'],'P196':'UNDECIDED'}
prid=save(R/'PREPARATION_REVIEW.json',pr)
G={'schema':'P196_ROOT949_FIRST_RESET_SPLIT_NATIVE_GRANT_248','authorized':True,'draft_for':949,'owner':'bowen','task':T,'module':I['module'],'input':ident(B/'INPUT.json'),'plan':ident(B/'NATIVE_PLAN.json'),'runner':ident(B/'RUN_NATIVE.py'),'capture':ident(B/'STANDALONE_STAGE_CAPTURE.py'),'source':P['source'],'audit':P['audit'],'source_peer':ident(Q/'ROOT_SOURCE_REVIEW.json')['git_blob'],'current_preparation_review':prid,'actual_DATA':ident(B/'PREPARE_RESULT.json'),'admitted_parent':'65dc77dd036f1329da52c09974763d93e97a0f1c','bounds':P['bounds'],'native_jobs':[{'id':j['id'],'kind':j['kind']} for j in P['jobs']],'charged_active_before':I['charged_active_before'],'charged_cleanup_before':I['charged_cleanup_before'],'native_call_limit':3,'provider_native_calls':0,'prior_native_history':I['prior_native_history'],'qualification':'Private proof split with original public statement, options and full3/52 audit unchanged; strict compile, official default SAME-object replay, full audit; one exact measured attempt and publication before each successor.'}
gid=save(B/'ROOT_GRANT.json',G)
E={'schema':'P196_ROOT949_FIRST_RESET_SPLIT_RECOVERY_ENVELOPE_248','authorized':True,'root_grant':gid,'task':T,'input':ident(B/'INPUT.json'),'plan':ident(B/'NATIVE_PLAN.json'),'current_binding':{'durable_root':str(R),'stable_execution_carrier':{'kind':'isolated local filesystem with Git-acknowledged stage capsules','root':str(R),'local_persistence_guaranteed':False},'filesystem_device':os.stat(B).st_dev,'old_executor_disposition':'CONFIRMED_ISOLATED_NEW_CARRIER','remote_checkpoint_index':{'repository':'taco-jpg/p196-algorithm','commit':'77b3e1a32477291a0bcf290a3ab54c15e8806542','path':'research/checkpoints/manager365/checkpoint247/INDEX.json','identity':{'bytes':19378,'sha256':'315d70f8cea4452463a2d955ca2f9085f87fbf6e5ea155b8b1a675bd3dcf1697','git_blob':'dc8c8830a6475e4f453ddeea472b492ca446f1a4'},'whole_readback':True},'physical_observation':prid,'current_preparation':prid},'accounting':{'conservative_charged_active_before':I['charged_active_before'],'conservative_charged_cleanup_before':I['charged_cleanup_before'],'scope':'Original first-reset failed compile remains charged; only repaired exact selected source gets this new three-stage attempt. Separate admitted ancestry history preserved without recharge.'},'bounds':P['bounds']}
eid=save(B/'RECOVERY_ENVELOPE.json',E)
A={'schema':'P196_ROOT949_FIRST_RESET_SPLIT_ACT_248','authorized':True,'execution_protocol':'DURABLE_ACKNOWLEDGED_STAGE_V1','root_grant':gid,'task':T,'input_git_blob':ident(B/'INPUT.json')['git_blob'],'plan_git_blob':ident(B/'NATIVE_PLAN.json')['git_blob'],'runner_git_blob':ident(B/'RUN_NATIVE.py')['git_blob'],'recovery_envelope':eid,'stage_capture_script':ident(B/'STANDALONE_STAGE_CAPTURE.py'),'per_target_bounds':P['bounds'],'qualification':G['qualification']}
aid=save(B/'ACTIVATION.json',A)
S={'schema':'P196_ROOT949_FIRST_RESET_SPLIT_STAGE_AUTHORIZATION_248','authorized':True,'execution_protocol':'DURABLE_ACKNOWLEDGED_STAGE_V1','root_grant':gid,'global_ACT':aid,'recovery_envelope':eid,'plan_git_blob':ident(B/'NATIVE_PLAN.json')['git_blob'],'runner_git_blob':ident(B/'RUN_NATIVE.py')['git_blob'],'stage_id':'01','ordinal':0,'job':P['jobs'][0],'previous_ack':None,'charged_before_active':I['charged_active_before'],'charged_before_cleanup':I['charged_cleanup_before'],'per_target_bounds':P['bounds'],'task':T}
sid=save(B/'stage_authorizations/01.json',S)
print(json.dumps({'status':'PHYSICAL_REVIEW_PASS_CONTROLS_DRAFTED_NOT_ENTERED','review':prid,'G':gid,'E':eid,'ACT':aid,'A01':sid,'source_records':len(checks),'native_calls':0}))
