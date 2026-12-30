import hashlib,json,os,shutil,ast
from pathlib import Path
B=Path(__file__).resolve().parent
O=B.parent.parent/'recovery247/first_reset/native'
R=B.parent/'first_reset_split';N=R/'native'
def ident(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(p,x):
 p.parent.mkdir(parents=True,exist_ok=True)
 raw=x if isinstance(x,str) else json.dumps(x,indent=2,ensure_ascii=False)+'\n'
 with p.open('x') as f:f.write(raw);f.flush();os.fsync(f.fileno())
 return ident(p)
assert not N.exists()
N.mkdir(parents=True)
claim=json.loads((B/'CURRENT_NATIVE_CLAIM.json').read_text())
assert claim['task']['agentNumber']==949 and claim['task']['status']=='active'
oldrunner=(O/'RUN_NATIVE.py').read_text()
assert ident(O/'RUN_NATIVE.py')['git_blob']=='d8adc633f1c3d0b9f40d5f4d3a77509dd41a512a'
changes=[('owner=832,','owner=949,'),("A['task']['agentNumber']==G['task']['agentNumber']==832","A['task']['agentNumber']==G['task']['agentNumber']==949")]
runner=oldrunner
for old,new in changes:
 assert runner.count(old)==1
 runner=runner.replace(old,new)
rev=runner
for old,new in reversed(changes):rev=rev.replace(new,old)
assert rev==oldrunner
before=ast.parse(oldrunner);after=ast.parse(runner)
for tree in [before,after]:
 for node in ast.walk(tree):
  if isinstance(node,ast.Constant) and node.value in (832,949):node.value=0
assert ast.dump(before)==ast.dump(after)
rid=save(N/'RUN_NATIVE.py',runner)
save(R/'RUNNER_IDENTITY_REBINDING.json',{'schema':'P196_ROOT949_RUNNER_IDENTITY_REBINDING_248','prior':ident(O/'RUN_NATIVE.py'),'selected':rid,'spans':[{'old':o,'new':n} for o,n in changes],'inverse_equal':True,'AST_equal_except_exact_identity_constants':True,'resource_limits_stage_protocol_commands_and_accounting_unchanged':True,'reason':'Root832 session lost after Functions runtime replacement; explicit recovery manager949 owns current task. No mathematical or runtime-limit change.'})
assert ident(O/'STANDALONE_STAGE_CAPTURE.py')['git_blob']=='9272cdf646fbea257a3fc087d69cda17bfc14ba6'
shutil.copyfile(O/'STANDALONE_STAGE_CAPTURE.py',N/'STANDALONE_STAGE_CAPTURE.py')
runtime=Path('/workspace/shared/p196-d13-recovery644/runtime');assert runtime.is_dir()
os.symlink(runtime,R/'runtime36',target_is_directory=True)
(R/'mle6-native').mkdir()
shutil.copyfile(O.parent/'mle6-native/RUNTIME_RECEIPT.json',R/'mle6-native/RUNTIME_RECEIPT.json')
i=json.loads((O/'INPUT.json').read_text());prior=json.loads((O/'NATIVE_RESULT.json').read_text())
assert prior['status']=='FAILED_OR_INCOMPLETE' and prior['native_calls']==1
assert prior['active_seconds']==56.64138061899939 and prior['cleanup_seconds']==0.04197725299945887
assert prior['retained_products']==[]
review=json.loads((B/'ROOT_SOURCE_REVIEW.json').read_text());assert review['status']=='PASS_SOURCE_API_ONLY_UNCOMPILED' and review['passed']==26
g={'schema':'P196_ROOT949_FIRST_RESET_SPLIT_DATA_GRANT_248','authorized':True,'owner':949,'task':claim['task'],'target':str(N),'source':ident(B/'selected_source.lean'),'audit':ident(B/'unchanged_audit.lean'),'source_review':ident(B/'ROOT_SOURCE_REVIEW.json'),'complete_source_custody':'ca53697be6631858f83b5218bf111eb00e711dbb','runner':rid,'capture':ident(N/'STANDALONE_STAGE_CAPTURE.py'),'allowed_action':'EXACT_SETUP_AND_ONE_DATA_ONLY_PREPARE','native_authorized':False,'native_calls':0,'provider_proof_calls':0,'prior_failure':ident(O/'NATIVE_RESULT.json'),'charged_active_before':prior['active_seconds'],'charged_cleanup_before':prior['cleanup_seconds'],'original29':'UNCHANGED_UNBOUND','P196':'UNDECIDED'}
gid=save(R/'DATA_GRANT.json',g)
i.update(schema='P196_ROOT949_FIRST_RESET_PRIVATE_SPLIT_INPUT_248',status='INDEPENDENT_SOURCE_REVIEW26_DATA_ONLY',claim=claim,source=(B/'selected_source.lean').read_text(),audit=(B/'unchanged_audit.lean').read_text(),selected={'source':ident(B/'selected_source.lean')['git_blob'],'audit':ident(B/'unchanged_audit.lean')['git_blob']},peer_review_blob=ident(B/'ROOT_SOURCE_REVIEW.json')['git_blob'],peer_receipt_blob=ident(B/'ROOT_SOURCE_REVIEW.json')['git_blob'],handoff_blob='ca53697be6631858f83b5218bf111eb00e711dbb',charged_active_before=prior['active_seconds'],charged_cleanup_before=prior['cleanup_seconds'],correction={'kind':'THREE_PRIVATE_PHASE_DECLARATIONS','inverse':'1d194898d3862d4165e5d33065f30b66bd9c63a2','public_types_audit_and_options_unchanged':True,'original_failed_aggregate':ident(O/'NATIVE_RESULT.json')},current_binding={'target':str(N),'work_root':str(R),'task':claim['task'],'runtime_alias':str(R/'runtime36'),'runtime_origin':str(runtime),'PREPARE_authorized':True,'native_authorized':False,'Root_DATA_authority':gid},authority={'native':False},proposed_stage_runner=rid)
i['prior_native_history']={'schema':'P196_FIRST_RESET_EXACT_FAILED_PREFIX_AND_REPAIR_248','original_INPUT':ident(O/'INPUT.json'),'original_source':ident(B/'original_source.lean'),'original_result':ident(O/'NATIVE_RESULT.json'),'original_FAILED_01':prior['results'][0],'failed_prefix_peer':'40b3d4b92da730e01fef4d5fb9e11669afd77154','known_family_native_calls':1,'selected_repair_native_calls_before':0,'foreign_history':'UNKNOWN_NOT_INFERRED_ABSENT','prior_provider_history':i['prior_native_history']}
i['source_graph_binding']['source_peer']=ident(B/'ROOT_SOURCE_REVIEW.json')
i['source_graph_binding']['parent_interface']='Exact accepted ancestry442f8c2c and EarlierHighea464280 reused; selected private-split public types unchanged by independent26 checks.'
i['accepted_provider_catalog']['ancestry_current'].update(status='ROOT_SCOPED_ADMITTED',admission='65dc77dd036f1329da52c09974763d93e97a0f1c')
iid=save(N/'INPUT.json',i)
print(json.dumps({'status':'PREPARED_INPUT_ONLY_NO_NATIVE','input':iid,'DATA':gid,'runner':rid,'runner_rebinding':ident(R/'RUNNER_IDENTITY_REBINDING.json'),'claim':claim['task'],'root':str(R)}))
