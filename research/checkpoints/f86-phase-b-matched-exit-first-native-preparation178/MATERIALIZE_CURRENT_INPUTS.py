from pathlib import Path
from decimal import Decimal
import copy, errno, hashlib, json, os, re, shutil

root=Path(__file__).resolve().parent
spec=json.loads((root/'INPUT_BUILD_SPEC.json').read_text())
baseline=Path(spec['baseline'])
records=[]
def check(label,ok,detail=None):
    row={'id':label,'pass':bool(ok)}
    if detail is not None:row['detail']=detail
    records.append(row)
    if not ok:raise AssertionError(label)
def pin(path):
    path=Path(path);n=path.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with path.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def exact_write(path,data):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():check('existing-exact:'+str(path.relative_to(root)),path.read_bytes()==data)
    else:path.write_bytes(data)
def write_json(name,value):
    exact_write(root/name,(json.dumps(value,indent=2,ensure_ascii=False)+'\n').encode())
check('baseline-input-whole',pin(baseline/'INPUT_BINDINGS.json')==spec['baseline_input'])
check('baseline-runner-whole',pin(baseline/'verify_six_stages.py')==spec['baseline_runner'])
check('current-runner-whole',pin(root/'verify_six_stages.py')==spec['runner'])
old=json.loads((baseline/'INPUT_BINDINGS.json').read_text())
run_bytes=(baseline/'checked_packet178/LEAN_VERIFICATION.json').read_bytes()
run=json.loads(run_bytes)
check('parent-native-whole',pin(baseline/'checked_packet178/LEAN_VERIFICATION.json')==spec['parent_native'])
check('parent-native-status',run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and len(run['stages'])==6)
check('parent-zero-replays',run['accepted_parent_stages_rerun']==0)
check('parent-current-charge',sum(Decimal(s['seconds']) for s in run['stages'])==Decimal(run['current_charge_seconds']))
check('parent-column-total',Decimal(run['prior_consumed_seconds'])+Decimal(run['current_charge_seconds'])==Decimal(spec['current_column_seconds']))
check('parent-new-objects',run['generated_objects']==spec['new_outputs'])
check('baseline-121',len(old['objects'])==121 and len({x['module'] for x in old['objects']})==121)
check('baseline-runtime1476',len(old['runtime_and_standard'])==1476)
for name in ['verify_six_stages.py','INPUT_BINDINGS.json','PRIOR_ATTEMPT_HISTORY.json','CURRENT_CLAIMS_177.json','BASELINE_BINDINGS.json','PREPARATION_PUBLICATION_COMPLETE.json']:
    exact_write(root/'baseline'/name,(baseline/name).read_bytes())
parent_readback=json.loads((root/'provenance/PARENT_CHECKED_READBACK.json').read_text())
parent_files=parent_readback['files']
copied_parent=[]
for name,binding in parent_files.items():
    if name.startswith('objects/'):continue
    p=baseline/'checked_packet178'/name
    check('parent-body:'+name,pin(p)==binding)
    exact_write(root/'reference/CheckedParent'/name,p.read_bytes());copied_parent.append(name)
for s in run['stages']:
    check('saved-stage:'+s['label'],s['returncode']==0 and s['timed_out'] is False)
    check('saved-log:'+s['label'],pin(root/'reference/CheckedParent'/s['log'])==s['log_binding'])
    check('saved-resource:'+s['label'],pin(root/'reference/CheckedParent'/s['resource_file'])==s['resource_binding'])
    check('saved-resource-values:'+s['label'],s['resources']=={'memory':[8589934592]*2,'cpu':[60]*2,'stack':[67108864]*2,'file_bytes':[67108864]*2,'affinity':[3]})
    check('saved-object:'+s['label'],s['object']==run['generated_objects'][s['module']])
inputs=copy.deepcopy(old)
inputs.update(source_commit=spec['source_candidate']['commit'],source_readback=spec['source_readback']['commit'],
    source_root=spec['source_candidate']['root'],module=spec['component_order'][-1],component_order=spec['component_order'],
    sources=spec['sources'],explicit_imports=spec['explicit_imports'],explicit_project_imports=spec['explicit_imports'],
    component_imports=spec['component_imports'],new_native_processes=0,accepted_supplier_reruns=0)
inputs['search_path']=copy.deepcopy(old['search_path'])
inputs['search_path']['LEAN_PATH']=str(root/'objects')+':'+str(Path(inputs['runtime_root'])/'lean4/lib/lean')
overlay=[];physical=[]
for index,row in enumerate(inputs['objects']):
    prior=old['objects'][index];source=Path(prior['path'])
    target=root/'objects'/(row['module'].replace('.','/')+'.olean')
    row['path']=str(target)
    unchanged=copy.deepcopy(row);unchanged['path']=prior['path']
    check('exact-inherited-row:'+row['module'],unchanged==prior)
    overlay.append({'module':row['module'],'before':prior['path'],'after':str(target),'all_other_fields_exact':True})
for name,binding in spec['new_outputs'].items():
    source=baseline/'objects'/(name+'.olean');target=root/'objects'/(name+'.olean')
    group=[s for s in run['stages'] if s['module']==name]
    check('new-parent-three-stages:'+name,[s['stage'] for s in group]==['compile','official_replay','literal_audit'])
    inputs['objects'].append({'module':name,'path':str(target),'binding':binding,'permissions':source.stat().st_mode&0o777,
        'original_path':str(source),'baseline_path':str(source),'restoration':'hardlink_to_exact_checked_parent_result',
        'receipt_origins':[{'commit':spec['checked_parent']['commit'],'readback':spec['checked_parent']['readback'],
        'root':spec['checked_parent']['root'],'report_file':'LEAN_VERIFICATION.json','report_binding':spec['parent_native'],
        'source_file':'source/'+run['sources']['generic_source' if name==list(spec['new_outputs'])[0] else 'source']['relative_path'],
        'source_binding':run['sources']['generic_source' if name==list(spec['new_outputs'])[0] else 'source']['binding'],
        'audit_file':'source/'+run['sources']['generic_audit' if name==list(spec['new_outputs'])[0] else 'audit']['relative_path'],
        'audit_binding':run['sources']['generic_audit' if name==list(spec['new_outputs'])[0] else 'audit']['binding'],
        'saved_stages':[s['label'] for s in group],'status':'PASS_SIX_STAGE_PARENT_WITHOUT_REEXECUTION'}]})
check('exact123-inputs',len(inputs['objects'])==123 and len({x['module'] for x in inputs['objects']})==123)
check('runtime-map-unchanged',inputs['runtime_and_standard']==old['runtime_and_standard'])
check('source-files-four',len(inputs['sources'])==4)
for index,row in enumerate(inputs['objects']):
    source=Path(old['objects'][index]['path']) if index<121 else Path(row['original_path'])
    target=Path(row['path']);target.parent.mkdir(parents=True,exist_ok=True)
    if target.exists():method='existing_exact'
    else:
        try:os.link(source,target);method='hardlink'
        except OSError as exc:
            if exc.errno!=errno.EXDEV:raise
            shutil.copy2(source,target);method='EXDEV_copy'
    actual=pin(target);permissions=target.stat().st_mode&0o777
    check('physical-object:'+row['module'],actual==row['binding'] and permissions==row['permissions'])
    physical.append({'module':row['module'],'source_path':str(source),'path':str(target),'binding':actual,
        'permissions':permissions,'method':method,'same_inode':os.path.samestat(source.stat(),target.stat())})
runtime_ok=True
for row in inputs['runtime_and_standard']:
    actual=pin(row['path']);expected={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
    if actual!=expected or Path(row['path']).stat().st_mode&0o777!=row['permissions']:runtime_ok=False;raise AssertionError('runtime:'+row['path'])
check('all1476-current-runtime-bytes-permissions',runtime_ok)
for role,row in inputs['sources'].items():
    p=Path(row['path']);check('source-binding:'+role,pin(p)==row['binding'])
    p.chmod(row['permissions']);check('source-permission:'+role,p.stat().st_mode&0o777==row['permissions'])
    actual_imports=re.findall(r'^import ([^\n]+)$',p.read_text(),re.M)
    check('source-imports:'+role,actual_imports==spec['component_imports'][row['relative_path']])
available={x['module'] for x in inputs['objects']}
for name in inputs['component_order']:
    imports=spec['component_imports'][name+'.lean']
    check('exact-import-closure:'+name,all(x in available for x in imports))
    check('fresh-target-absent:'+name,not (root/'objects'/(name+'.olean')).exists())
    available.add(name)
check('no-prior-activation',not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists())
check('disabled-authority',json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text())['native_enabled'] is False)
check('cpu3-available',3 in os.sched_getaffinity(0))
delta=json.loads((root/'CURRENT_RUNNER_DELTA.json').read_text());inverse=(root/'verify_six_stages.py').read_text()
for group in reversed(delta['groups']):
    check('inverse-unique:'+group['id'],inverse.count(group['after'])==1)
    inverse=inverse.replace(group['after'],group['before'])
check('whole-runner-inverse',inverse==(baseline/'verify_six_stages.py').read_text())
old_history=json.loads((baseline/'PRIOR_ATTEMPT_HISTORY.json').read_text())
history={'schema':1,'status':'COMPLETE_HISTORY_THROUGH_CHECKED_FULL_PHASE_B_ATTACHMENT','prior_consumed_seconds':spec['current_column_seconds'],
    'cost_reset':False,'previous_history':old_history,'closed_parent':{'candidate':spec['checked_parent'],
    'report_file':'reference/CheckedParent/LEAN_VERIFICATION.json','report_binding':spec['parent_native'],
    'prior_consumed_seconds':run['prior_consumed_seconds'],'current_charge_seconds':run['current_charge_seconds'],
    'all_column50_seconds':run['all_column50_seconds'],'saved_stage_count':6},
    'separate_phase_b_history':old_history['separate_phase_b_history'],'separate_phase_b_seconds':spec['separate_phase_b_seconds'],
    'ledgers_not_silently_combined':True,'new_component_prior_seconds':'0','new_native_processes':0,'accepted_parent_replays':0}
check('separate-phaseB-ledger',history['separate_phase_b_history']['full_component_seconds']==spec['separate_phase_b_seconds'])
write_json('INPUT_BINDINGS.json',inputs);write_json('PRIOR_ATTEMPT_HISTORY.json',history)
write_json('EXACT_INPUT_OVERLAY_DELTA.json',{'schema':1,'baseline':spec['baseline_input'],'current':pin(root/'INPUT_BINDINGS.json'),
    'inherited_rows':121,'new_outputs':2,'path_only_inherited_changes':overlay,'all_other_inherited_fields_exact':True,
    'runtime_and_standard_exact':True,'integer_serialization':'Python integer parsing preserves all inherited integer values; no JavaScript JSON reserialization.',
    'source_pair_changed_only_to_f184':True,'native_runs':0})
unsafe=[]
def visit(x,path=''):
    if isinstance(x,dict):
        for k,v in x.items():visit(v,path+'/'+k)
    elif isinstance(x,list):
        for i,v in enumerate(x):visit(v,path+'/'+str(i))
    elif isinstance(x,int) and not isinstance(x,bool) and abs(x)>9007199254740991:unsafe.append({'path':path,'value_decimal':str(x)})
visit(old)
write_json('EXACT_INTEGER_PRESERVATION.json',{'schema':1,'old_large_integer_count':len(unsafe),'preserved_values':unsafe,
    'method':'Exact Python deep copy; inherited row equality is checked after reversing only each path substitution.',
    'all_inherited_values_preserved':True,'native_runs':0})
report={'schema':1,'status':'PASS_BOUNDED_CURRENT_CONTROL_DATA_ONLY','checks':len(records),'passed':sum(r['pass'] for r in records),
    'failed':sum(not r['pass'] for r in records),'records':records,'native_runs':0,'accepted_parent_replays':0,'historical_suites_rerun':0}
write_json('PHYSICAL_MATERIALIZATION.json',{'schema':1,'status':'PASS_CURRENT_PHYSICAL_IDENTITIES','objects':physical,
    'runtime_and_standard_count':1476,'runtime_and_standard_bytes_permissions_exact':True,'source_count':4,
    'native_runs':0,'parent_objects_edited':False,'new_object_outputs':[]})
write_json('CURRENT_CONTROL_DATA_REPORT.json',report)
print(json.dumps({'status':report['status'],'checks':report['checks'],'objects':len(inputs['objects']),
    'runtime':len(inputs['runtime_and_standard']),'copied_parent_texts':len(copied_parent),'old_large_integers_preserved':len(unsafe),
    'input':pin(root/'INPUT_BINDINGS.json'),'history':pin(root/'PRIOR_ATTEMPT_HISTORY.json'),'native_runs':0}))
