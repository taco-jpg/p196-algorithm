from pathlib import Path
from decimal import Decimal
import hashlib,json,os,shutil
R=Path(__file__).resolve().parent
OLD=Path('/workspace/scratch/audit-six-high100-same-history-first-native-0001')
SRC=Path('/workspace/scratch/audit-six-high100-mod-normalization-source-0001')
def pin(p):
    p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def dump(n,x):
    p=R/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2)+'\n')
def copy(a,n):
    p=R/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(a,p)
assert not (R/'INPUT_BINDINGS.json').exists()
done=json.loads((SRC/'PUBLICATION_COMPLETE.json').read_text())
inputs=json.loads((OLD/'INPUT_BINDINGS.json').read_text())
oldinputs=json.loads((OLD/'INPUT_BINDINGS.json').read_text())
for x in inputs['objects']:
    original=Path(x['path']);p=R/'objects'/(x['module'].replace('.','/')+'.olean');p.parent.mkdir(parents=True,exist_ok=True)
    assert pin(original)==x['binding']
    try:os.link(original,p);method='exact prior read-only hardlink'
    except OSError:shutil.copyfile(original,p);p.chmod(x['permissions']);method='exact prior read-only copy'
    assert pin(p)==x['binding'] and p.stat().st_mode&0o777==x['permissions']
    x['original_path']=str(original);x['path']=str(p);x['restoration']=method
for role,x in inputs['sources'].items():
    q=SRC/'packet'/x['relative_path'];p=R/'source'/x['relative_path'];p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(q,p);p.chmod(0o444)
    x['path']=str(p);x['binding']=pin(p);x['permissions']=0o444
inputs['source_commit']=done['candidate']['commit'];inputs['source_readback']=done['readback']['commit']
inputs['search_path']=dict(oldinputs['search_path']);inputs['search_path']['LEAN_PATH']=str(R/'objects')+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'
dump('INPUT_BINDINGS.json',inputs)
oldrunner=(OLD/'verify_three_stages.py').read_text()
ops=[{'label':'current single-site corrected source','before':"c277dc47aabe2b88641616a0232b010e6f098c0d",'after':done['candidate']['commit'],'count':1},
     {'label':'retain first source42 failed compile charge','before':"assert prior==Decimal('558.6059059059926')",'after':"assert prior==Decimal('565.6134037749926')",'count':1}]
new=oldrunner
for d in ops:
    assert new.count(d['before'])==d['count'];new=new.replace(d['before'],d['after'])
(R/'verify_three_stages.py').write_text(new)
back=new
for d in reversed(ops):assert back.count(d['after'])==d['count'];back=back.replace(d['after'],d['before'])
assert back==oldrunner
copy(OLD/'verify_three_stages.py','reference/PreviouslyExecutedRunner.py.txt')
dump('RUNNER_ADAPTATION.json',{'schema':1,'baseline':pin(OLD/'verify_three_stages.py'),'current':pin(R/'verify_three_stages.py'),'operations':ops,'whole_forward_and_inverse_exact':True,'source_control_scope':'Only corrected source identity and retained accumulated charge change. Current task fence2, module, imports, resources and both source/audit query sets remain exact.','native_executions':0})
hist=json.loads((OLD/'PRIOR_ATTEMPT_HISTORY.json').read_text());run=json.loads((OLD/'LEAN_VERIFICATION.json').read_text());failure=json.loads((OLD/'FAILURE_PUBLICATION_COMPLETE.json').read_text())
assert run['status']=='FAILED' and len(run['stages'])==1 and run['stages'][0]['returncode']==1 and run['stages'][0]['object'] is None
assert Decimal(hist['prior_consumed_seconds'])+Decimal(run['current_charge_seconds'])==Decimal('565.6134037749926')
history={'schema':1,'prior_consumed_seconds':'565.6134037749926','cost_reset':False,'complete_prior_history':hist,'first_source42_failure':{'publication':failure,'receipt':pin(OLD/'LEAN_VERIFICATION.json'),'compile_log':pin(OLD/'01_compile.log'),'current_charge_seconds':run['current_charge_seconds'],'native_processes':1,'successful_stages':0,'object':None},'current_corrected_source_prior_native_attempts':0,'accepted_supplier_reruns':0,'old_failure_cause':'Concrete failed rw invocation of Nat.reduceMod at source line203; other earlier timeout causes remain unestablished.'}
dump('PRIOR_ATTEMPT_HISTORY.json',history)
for a,b in [('LEAN_VERIFICATION.json','reference/FIRST_SOURCE42_FAILED_RUN.json'),('01_compile.log','reference/FIRST_SOURCE42_COMPILE.log'),('FAILURE_PUBLICATION_COMPLETE.json','reference/FIRST_SOURCE42_FAILURE_PUBLICATION.json'),('PUBLICATION_COMPLETE.json','reference/FIRST_SOURCE42_PREPARATION.json')]:copy(OLD/a,b)
for name in ['SOURCE_DELTA.json','PUBLIC_INTERFACE_BINDINGS.json','AUTHOR_DATA_REPORT.json']:copy(SRC/'packet'/name,'source_repair/'+name)
copy(SRC/'PUBLICATION_COMPLETE.json','source_repair/PUBLICATION_COMPLETE.json');copy(SRC/'readback/SOURCE_READBACK.json','source_repair/SOURCE_READBACK.json')
dep=json.loads((OLD/'CURRENT_DEPENDENCY_RESOLUTION.json').read_text())
dep['target_source_unchanged']=False;dep['target_source']=inputs['sources']['source']['binding'];dep['target_status']='SOURCE_ONLY_CORRECTED_RETRY_PENDING';dep['source_repair']=done
dump('CURRENT_DEPENDENCY_RESOLUTION.json',dep)
copy(OLD/'CURRENT_DEPENDENCY_RESOLUTION.json','reference/PRIOR_DEPENDENCY_RESOLUTION.json')
copy(OLD/'PRELAUNCH_ROOT_REVIEW.json','reference/PRIOR_ROOT_SOURCE_CONTROL_REVIEW.json')
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3}
dump('PROPOSED_AUTHORITY_TEMPLATE.json',{'schema':1,'native_enabled':False,'agent':468,'fence':2,'task':None,'task_id_required':'p196-f86-u26-one-sevenrows49-column50-continuation','source_commit':done['candidate']['commit'],'source_readback':done['readback']['commit'],'runner_file':'verify_three_stages.py','runner':pin(R/'verify_three_stages.py'),'new_processes_allowed':3,'root_review_complete':False,'limits':limits,'prior_column50_charge_seconds':'565.6134037749926','one_attempt_only':True,'stop_on_first_failure':True,'P196':'UNDECIDED'})
checks=[]
def ck(n,v):checks.append({'check':n,'pass':bool(v)});assert v,n
ck('five_exact_objects',len(inputs['objects'])==5 and {x['module']:x['binding'] for x in inputs['objects']}=={x['module']:x['binding'] for x in oldinputs['objects']})
ck('runtime_and_standard_exact',inputs['runtime_and_standard']==oldinputs['runtime_and_standard'] and len(inputs['runtime_and_standard'])==1476)
ck('source_exact_correction',inputs['sources']['source']['binding']==done['source'])
ck('audit_whole_unchanged',inputs['sources']['audit']['binding']==done['audit']==oldinputs['sources']['audit']['binding'])
ck('module_imports_exact',inputs['module']==oldinputs['module'] and inputs['explicit_imports']==oldinputs['explicit_imports'] and inputs['explicit_project_imports']==oldinputs['explicit_project_imports'])
ck('two_control_inverse_groups',len(ops)==2 and back==oldrunner)
ck('all_supplier_bindings_exact',dep['four_direct_suppliers']==json.loads((OLD/'CURRENT_DEPENDENCY_RESOLUTION.json').read_text())['four_direct_suppliers'])
ck('all_old_costs_preserved',history['complete_prior_history']==hist)
ck('failed_cost_added_once',Decimal(hist['prior_consumed_seconds'])+Decimal(run['current_charge_seconds'])==Decimal(history['prior_consumed_seconds']))
ck('first_failed_object_absent',not (OLD/'objects'/(inputs['module']+'.olean')).exists())
ck('current_result_absent',not (R/'objects'/(inputs['module']+'.olean')).exists())
ck('disabled_authority',not any((R/n).exists() for n in ['PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ACTIVATION_CONSUMED.json','LEAN_VERIFICATION.json']))
ck('cpu3_available',3 in os.sched_getaffinity(0))
dump('PREPARATION_REVIEW.json',{'schema':1,'status':'PASS_DISABLED_BOUNDED_SOURCE42_RETRY_PREPARATION','records':checks,'passed':len(checks),'failed':0,'controller_execution':0,'native_executions':0,'historical_suite_reruns':0})
dump('PREPARATION_SCOPE.json',{'schema':1,'status':'DISABLED_PENDING_CURRENT_ROOT_REVIEW_AUTHORITY_AND_PRELAUNCH','source':done,'runner':pin(R/'verify_three_stages.py'),'inputs':pin(R/'INPUT_BINDINGS.json'),'prior_first_native':failure,'input_objects':5,'standard_objects':1471,'runtime_components':5,'saved_successful_supplier_stages_reused':12,'accepted_supplier_reruns':0,'limits':limits,'native_executions':0,'current_root_review':None,'current_root_authority':None,'prior_column50_seconds':'565.6134037749926','P196':'UNDECIDED'})
print(json.dumps({'status':'PASS_DISABLED','source':done['candidate']['commit'],'runner':pin(R/'verify_three_stages.py'),'inputs':pin(R/'INPUT_BINDINGS.json'),'checks':len(checks),'native':0},indent=2))
