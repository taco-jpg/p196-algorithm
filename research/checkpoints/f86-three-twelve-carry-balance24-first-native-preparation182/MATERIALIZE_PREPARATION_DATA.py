from pathlib import Path
from decimal import Decimal
import ast, copy, hashlib, json, os, re, stat, time

build=Path(__file__).resolve().parent
bundle=json.loads((build/'BODY_INPUT.json').read_text())
spec=bundle['spec']; root=Path(spec['directory'])
checks=[]
def check(name,condition,details=None):
    row={'name':name,'pass':bool(condition)}
    if details is not None:row['details']=details
    checks.append(row)
    if not condition:
        root.mkdir(parents=True,exist_ok=True)
        (root/'DATA_FAILURE.json').write_text(json.dumps({'checks':checks},indent=2)+'\n')
        raise AssertionError(name)
def fpbytes(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
        'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def pin(p):
    p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def save(name,value):
    p=root/name;p.parent.mkdir(parents=True,exist_ok=True)
    text=value if isinstance(value,str) else json.dumps(value,indent=2,ensure_ascii=False)+'\n'
    if p.exists():check('existing_exact:'+name,p.read_text()==text)
    else:p.write_text(text)
    return pin(p)
def pure_inverse(before,after):
    ops=[]
    def walk(a,b,path):
        if type(a) is type(b) and isinstance(a,dict) and a.keys()==b.keys():
            for k in a:walk(a[k],b[k],path+[k])
        elif type(a) is type(b) and isinstance(a,list) and len(a)==len(b):
            for k in range(len(a)):walk(a[k],b[k],path+[k])
        elif a!=b or type(a) is not type(b):
            ops.append({'path':path,'before':a,'after':b})
    walk(before,after,[])
    def apply(obj,operations,forward):
        out=copy.deepcopy(obj)
        for op in operations if forward else reversed(operations):
            x=out
            for key in op['path'][:-1]:x=x[key]
            key=op['path'][-1]
            expect=op['before'] if forward else op['after']
            replacement=op['after'] if forward else op['before']
            assert x[key]==expect
            x[key]=copy.deepcopy(replacement)
        return out
    assert apply(before,ops,True)==after and apply(after,ops,False)==before
    return ops

root.mkdir(parents=True,exist_ok=True)
check('fresh_no_native_files',not any((root/x).exists() for x in ['LEAN_VERIFICATION.json','ACTIVATION_CONSUMED.json','01_compile.log']))
for name,text in bundle['files'].items():
    check('complete_body:'+name,fpbytes(text.encode())==bundle['manifest'][name])
    save(name,text)
baseline=json.loads((root/'baseline/INPUT_BINDINGS.json').read_text())
old_history=json.loads((root/'baseline/PRIOR_ATTEMPT_HISTORY.json').read_text())
review=json.loads((root/'SOURCE_REVIEW.json').read_text())
source_scope=json.loads((root/'SOURCE_SCOPE.json').read_text())
claim_recovery=json.loads((root/'CLAIM_RECOVERY.json').read_text())
claim=json.loads((root/'CURRENT_TASK_SNAPSHOT.json').read_text())
check('exact_current_claim',claim==claim_recovery['after']['root_column50_claim_latest'])
check('current_fence6',claim['task']['fence']==6 and claim['task']['agentNumber']==468 and claim['task']['owner']=='bowen')
check('recovery_zero_execution',claim_recovery['native_runs']==0 and claim_recovery['cost_reset'] is False)
check('baseline126_rows',len(baseline['objects'])==126)
check('baseline1476_runtime',len(baseline['runtime_and_standard'])==1476)
check('baseline_whole_pin',pin(root/'baseline/INPUT_BINDINGS.json')==spec['baseline']['inputs'])
check('baseline_history_pin',pin(root/'baseline/PRIOR_ATTEMPT_HISTORY.json')==spec['baseline']['history'])
check('baseline_runner_pin',pin(root/'baseline/verify_three_stages.py')==spec['baseline']['runner'])
oldfoundation=baseline['objects'][spec['foundation_index']]
check('sole_foundation_selected',oldfoundation['module']=='P196.Foundations.LychrelDigitSums')
check('accepted_foundation_size_hash',oldfoundation['binding']['bytes']==13922984 and oldfoundation['binding']['sha256']=='a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4')
check('actual_foundation_before',pin(oldfoundation['path'])==oldfoundation['binding'])
check('foundation_permissions_before',Path(oldfoundation['path']).stat().st_mode&0o777==oldfoundation['permissions'])
target=root/'objects/P196/Foundations/LychrelDigitSums.olean';target.parent.mkdir(parents=True,exist_ok=True)
if not target.exists():os.link(oldfoundation['path'],target)
check('exact_owned_foundation_link',pin(target)==oldfoundation['binding'] and os.path.samefile(oldfoundation['path'],target))
foundation=copy.deepcopy(oldfoundation);foundation['path']=str(target)
foundation['restoration']='hardlink_to_exact_published_baseline_foundation'
foundation['current_baseline_record_path']=oldfoundation['path']
check('no_extra_project_input',list((root/'objects').rglob('*.olean'))==[target])

sources={}
for key,name in spec['source_names'].items():
    path=root/'source'/name;os.chmod(path,0o444)
    sources[key]={'relative_path':name,'path':str(path),'binding':pin(path),'permissions':stat.S_IMODE(path.stat().st_mode)}
check('current_source_exact',sources['source']['binding']==source_scope['new_source']==review['source'])
check('current_audit_exact',sources['audit']['binding']==source_scope['new_audit']==review['audit'])
source_text=Path(sources['source']['path']).read_text();audit_text=Path(sources['audit']['path']).read_text()
check('sole_source_import',re.findall(r'^import\s+(\S+)\s*$',source_text,re.M)==['P196.Foundations.LychrelDigitSums'])
check('audit_import_exact',re.findall(r'^import\s+(\S+)\s*$',audit_text,re.M)==[spec['component']])
public=json.loads((root/'reference/Peer/PUBLIC_INTERFACE.json').read_text())
check('full_public_source_header',public['new_complete_source_header']==review['public_interface']['complete_source_header'] and public['new_complete_source_header'] in source_text)
check('full_literal_audit',public['new_complete_literal_audit']==audit_text)
check('actual24_arguments',len(public['current_telescope']['args'])==24 and public['current_telescope']['args']==[x for x in public['old_telescope']['args'] if x!='hPl'])
check('current_peer_status',review['status']=='PASS_INDEPENDENT_SOURCE_ONLY_CURRENT_NATIVE_PENDING')
check('current_peer87',review['data']['passed']==87 and review['data']['failed']==0 and review['native_runs']==0)
check('current_peer_source_locator',review['candidate']['commit']==spec['candidate']['commit'] and review['candidate']['root']==spec['candidate']['root'] and review['readback']['commit']==spec['candidate']['readback'])
check('whole_conclusion_retained',public['same_conclusion'] is True and public['old_telescope']['result']==public['current_telescope']['result'])
check('source_query',re.findall(r'^#print axioms (.+)$',source_text,re.M)==['same_three_twelve_low011_high000_return'])
check('audit_query',re.findall(r'^#print axioms (.+)$',audit_text,re.M)==['literal_same_three_twelve_low011_high000_return'])
check('no_current_object',not (root/'objects'/(spec['component']+'.olean')).exists())

runtime=Path(baseline['runtime_root'])
search={'LEAN_PATH':str(root/'objects')+':'+str(runtime/'lean4/lib/lean'),
    'LD_LIBRARY_PATH':str(runtime/'lean4/lib/lean'),'PATH':str(runtime/'lean4/bin')+':/usr/bin:/bin'}
inputs={'schema':1,'status':'DISABLED_FIRST_THREE_STAGE_CURRENT_SOURCE',
    'source_commit':spec['candidate']['commit'],'source_readback':spec['candidate']['readback'],'source_root':spec['candidate']['root'],
    'module':spec['component'],'component_order':[spec['component']],'runtime_root':str(runtime),
    'sources':sources,'objects':[foundation],'runtime_and_standard':copy.deepcopy(baseline['runtime_and_standard']),
    'runtime_map_reused_from':{'commit':spec['baseline']['commit'],'root':spec['baseline']['root'],'file':'INPUT_BINDINGS.json','binding':spec['baseline']['inputs']},
    'explicit_imports':['P196.Foundations.LychrelDigitSums'],'explicit_project_imports':['P196.Foundations.LychrelDigitSums'],
    'component_imports':{spec['component']:['P196.Foundations.LychrelDigitSums']},
    'transitive_foundation':foundation['binding'],'search_path':search,
    'other_environment':baseline['other_environment'],'new_native_processes':0,'accepted_supplier_reruns':0,
    'global_pool_change':False,'P196':'UNDECIDED',
    'input_object_custody':'Exact sole accepted Foundation hardlinked into owned module path; no provider transfer or accepted recompilation.',
    'accepted_generic_component':None}
save('INPUT_BINDINGS.json',inputs)
custody={'schema':1,'status':'EXACT_ACCEPTED_FOUNDATION_ONLY','baseline_input_binding':spec['baseline']['inputs'],
    'original_record':oldfoundation,'current_record':foundation,'physical_hardlink':True,
    'source_import_unchanged':True,'new_provider_requests':0,'accepted_native_repeats':0}
save('INPUT_CUSTODY.json',custody)
input_delta={'schema':1,'baseline':spec['baseline']['inputs'],'current':pin(root/'INPUT_BINDINGS.json'),
    'operations':pure_inverse(baseline,inputs),'whole_forward':True,'whole_inverse':True,
    'runtime_records_byte_equivalent':inputs['runtime_and_standard']==baseline['runtime_and_standard'],
    'selected_prior_object_index':spec['foundation_index'],'selected_prior_record':oldfoundation,
    'dropped_unimported_objects':125,'new_input_objects':0,'source_imports_unchanged':True}
save('INPUT_EXACT_DELTA.json',input_delta)
closed=json.loads((root/'reference/ClosedColumn/LEAN_VERIFICATION.json').read_text())
closed_binding=json.loads((root/'CLOSED_COLUMN_BINDING.json').read_text())
check('closed_column_report_pin',pin(root/'reference/ClosedColumn/LEAN_VERIFICATION.json')==closed_binding['report_binding'])
check('closed_terminal_pin',pin(root/'reference/ClosedColumn/EXEC_TERMINAL_RECEIPT.json')==closed_binding['terminal_binding'])
check('closed_column_four_stages',closed['status']=='FAILED' and len(closed['stages'])==4 and closed['native_processes_started']==4)
check('closed_cost_arithmetic',sum((Decimal(x['seconds']) for x in closed['stages']),Decimal(0))==Decimal(closed['current_charge_seconds']) and Decimal(closed['prior_consumed_seconds'])+Decimal(closed['current_charge_seconds'])==Decimal(closed['all_column50_seconds']))
check('preserved_column_prior',spec['prior_consumed_seconds']==old_history['prior_consumed_seconds']==closed['all_column50_seconds'])
history={'schema':1,'status':'COMPLETE_COLUMN_HISTORY_PRESERVED_FIRST_THREETWELVE_PREPARATION_DISABLED',
    'prior_consumed_seconds':spec['prior_consumed_seconds'],'cost_reset':False,
    'previous_column_history_binding':spec['baseline']['history'],'previous_column_history':old_history,
    'separate_phase_b_history':copy.deepcopy(old_history['separate_phase_b_history']),
    'separate_phase_b_seconds':spec['separate_phase_b_seconds'],'ledgers_not_silently_combined':True,
    'new_component_prior_seconds':'0','new_native_processes':0,'accepted_parent_replays':0,
    'accounting_scope':old_history['accounting_scope'],'lower_history_included':False,'original153_history_included':False,
    'column_serialization':{'closed_session':13958,'closed_report_binding':closed_binding['report_binding'],
        'Root_serializes_next_launches':True,'fresh_ledger_review_required_for_activation':True,
        'prepared_snapshot_only':True,'qualification':'The exact closed ledger through 13958 is preserved. Root must bind the latest serialized column result before this first new source launch; this disabled snapshot grants no execution and does not forecast another pending attempt.'},
    'ancestor_source_native_costs':'The checked older 25-argument supplier and all previous column costs remain in the complete inherited ledger; it is neither a current input nor re-executed.',
    'current_scope':'One generalized 24-argument module: compile, default official replay, complete literal audit.'}
save('PRIOR_ATTEMPT_HISTORY.json',history)
history_delta={'schema':1,'baseline':spec['baseline']['history'],'current':pin(root/'PRIOR_ATTEMPT_HISTORY.json'),
    'old_complete_history_retained_at':['previous_column_history'],'whole_old_body':(root/'baseline/PRIOR_ATTEMPT_HISTORY.json').read_text(),
    'exact_inverse':'Select previous_column_history and compare to the saved complete baseline object; the original raw baseline body is separately retained.',
    'prior_decimal_equal':True,'new_component_prior_seconds':'0','cost_reset':False,'new_native_runs':0,
    'separate_phase_b_seconds':spec['separate_phase_b_seconds'],'root_serialization_required':True}
save('HISTORY_EXACT_DELTA.json',history_delta)
authority={'schema':1,'status':'DISABLED_FIRST_THREETWELVE24_THREE_STAGE_PREPARATION','native_enabled':False,
    'agent':468,'fence':6,'task':claim['task'],'task_snapshot_qualification':'Exact recovered same-identity fence6 snapshot; Root must provide a fresh current active grant.',
    'claim_recovery_binding':pin(root/'CLAIM_RECOVERY.json'),'source_commit':spec['candidate']['commit'],
    'source_readback':spec['candidate']['readback'],'root_source_review':spec['peer']['commit'],
    'root_source_review_readback':spec['peer']['readback'],'root_control_review_source':None,
    'new_processes_allowed':0,'intended_maximum_stages':3,'root_review_complete':False,
    'column_ledger_serialization_review_complete':False,'column_ledger_binding':pin(root/'PRIOR_ATTEMPT_HISTORY.json'),
    'limits':spec['limits'],'prior_consumed_seconds':spec['prior_consumed_seconds'],
    'separate_phase_b_seconds':spec['separate_phase_b_seconds'],'accepted_parent_stage_repeats':0,
    'canonical_pool_admission':False,'P196':'UNDECIDED'}
save('PRELAUNCH_AUTHORITY.json',authority)

runner=(root/'verify_three_stages.py').read_text();before_runner=(root/'baseline/verify_three_stages.py').read_text()
ast.parse(runner)
delta=json.loads((root/'RUNNER_EXACT_DELTA.json').read_text());f=before_runner
for index,op in enumerate(delta['operations']):
    check('runner_forward_count:'+str(index),f.count(op['before'])==op['count'])
    f=f.replace(op['before'],op['after'])
check('whole_runner_forward',f==runner)
for index,op in enumerate(reversed(delta['operations'])):
    check('runner_inverse_count:'+str(index),f.count(op['after'])==op['count'])
    f=f.replace(op['after'],op['before'])
check('whole_runner_inverse',f==before_runner)
marker='current_charge=Decimal(0)\n'
check('whole_stage_engine_exact',runner[runner.index(marker):]==before_runner[before_runner.index(marker):])
check('four_runner_groups',len(delta['operations'])==4)
check('disabled_authority',authority['native_enabled'] is False and authority['new_processes_allowed']==0 and authority['root_review_complete'] is False)
check('current_f6_guards',runner.count("authority['fence']==6")==1 and runner.count("authority['task']['fence']==6")==1 and "authority['fence']==5" not in runner)
check('same_resource_limits',str(spec['limits']['memory_bytes']) in runner and "'wall_seconds':60" in runner and "'cpu':3" in runner and "os.sched_setaffinity(0,{3})" in runner)
check('one_component_plan',"component_specs=[['ThreeTwelveCarryBalanceReturn','source','audit',['same_three_twelve_low011_high000_return'],['literal_same_three_twelve_low011_high000_return']]]" in runner)
check('official_default_replay',"[str(checker),name],[]" in runner)
check('whole_replay_log_empty',"if kind=='official_replay':assert log.read_bytes()==b''" in runner)
check('whole_axiom_log_parser',"assert position==len(text)" in runner and "'sorryAx' not in text" in runner)
check('acyclic_authority',"authority['root_control_review_source']==publication['approved_preparation_commit']" in runner and "'prelaunch':publication['commit']" in runner)
check('serialize_ledger_guard',"authority['column_ledger_serialization_review_complete'] is True" in runner and "authority['column_ledger_binding']==pin(root/'PRIOR_ATTEMPT_HISTORY.json')" in runner)
check('complete_history_unchanged',history['previous_column_history']==old_history)
check('not_crosscharged',history['lower_history_included'] is False and history['original153_history_included'] is False)
check('component_prior_not_reset_of_column',history['new_component_prior_seconds']=='0' and Decimal(history['prior_consumed_seconds'])==Decimal('1434.1115850089926') and history['cost_reset'] is False)
check('three_source_guards',review['source']==sources['source']['binding'] and review['audit']==sources['audit']['binding'] and public['new_complete_literal_audit']==audit_text)
check('full_input_forward_inverse',input_delta['whole_forward'] and input_delta['whole_inverse'])

start=time.time_ns();physical=[]
for row in inputs['objects']:
    actual=pin(row['path']);mode=stat.S_IMODE(Path(row['path']).stat().st_mode)
    check('physical_project:'+row['module'],actual==row['binding'] and mode==row['permissions'])
    physical.append({'kind':'project','path':row['path'],'binding':actual,'permissions':mode})
for row in inputs['runtime_and_standard']:
    actual=pin(row['path']);mode=stat.S_IMODE(Path(row['path']).stat().st_mode)
    if actual!={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']} or mode!=row['permissions']:
        check('physical_runtime:'+row['path'],False,{'actual':actual,'permissions':mode})
    physical.append({'kind':row['kind'],'path':row['path'],'binding':actual,'permissions':mode})
check('all1476_runtime_physical',len(physical)==1477 and sum(x['kind']=='standard' for x in physical)==1471 and sum(x['kind']=='runtime' for x in physical)==5)
for key,row in sources.items():
    actual=pin(row['path']);mode=stat.S_IMODE(Path(row['path']).stat().st_mode)
    check('physical_source:'+key,actual==row['binding'] and mode==row['permissions'])
    physical.append({'kind':'source','path':row['path'],'binding':actual,'permissions':mode})
check('first_foundation_resolution',(Path(search['LEAN_PATH'].split(':')[0])/'P196/Foundations/LychrelDigitSums.olean').resolve()==target.resolve())
check('no_new_output_after_data',not (root/'objects'/(spec['component']+'.olean')).exists())
save('CURRENT_PHYSICAL_BINDINGS.json',{'schema':1,'status':'PASS_EXACT_CURRENT_PHYSICAL_INPUTS','begin_unix_ns':start,'end_unix_ns':time.time_ns(),'rows':physical,'project_inputs':1,'standard_objects':1471,'runtime_components':5,'sources':2,'native_processes_started':0})
saved_raw={}
for name in ['reference/ClosedColumn/LEAN_VERIFICATION.json','reference/CHECKED_PARENT_NATIVE_REPORT.json','CLAIM_RECOVERY.json']:
    original=bundle['files'][name].encode();check('raw_integer_body_unchanged:'+name,(root/name).read_bytes()==original)
    def ints(x):
        if isinstance(x,dict):return sum(ints(y) for y in x.values())
        if isinstance(x,list):return sum(ints(y) for y in x)
        return int(isinstance(x,int) and not isinstance(x,bool) and abs(x)>2**53)
    saved_raw[name]={'binding':pin(root/name),'integers_above_2pow53':ints(json.loads(original))}
save('EXACT_INTEGER_PRESERVATION.json',{'schema':1,'status':'PASS_ORIGINAL_RAW_JSON_BODIES_PRESERVED','files':saved_raw,'python_integer_parser':True,'native_runs':0})
report={'schema':1,'status':'PASS_CURRENT_DISABLED_PREPARATION_DATA','total':len(checks),'passed':len(checks),'failed':0,
    'checks':checks,'native_processes_started':0,'source_checker_runs':0,'historical_suite_runs':0,
    'old_scalar_enumerations':0,'controller_executions':0,'source_changes':0,'P196':'UNDECIDED'}
save('CURRENT_DATA_REPORT.json',report)
generated=['INPUT_BINDINGS.json','INPUT_CUSTODY.json','INPUT_EXACT_DELTA.json','PRIOR_ATTEMPT_HISTORY.json',
    'HISTORY_EXACT_DELTA.json','PRELAUNCH_AUTHORITY.json','CURRENT_PHYSICAL_BINDINGS.json',
    'EXACT_INTEGER_PRESERVATION.json','CURRENT_DATA_REPORT.json']
out={name:(root/name).read_text() for name in generated}
(build/'GENERATED_FILES.json').write_text(json.dumps(out,ensure_ascii=False)+'\n')
print(json.dumps({'status':report['status'],'checks':report['passed'],'runner':pin(root/'verify_three_stages.py'),
    'inputs':pin(root/'INPUT_BINDINGS.json'),'history':pin(root/'PRIOR_ATTEMPT_HISTORY.json'),
    'input_inverse_groups':len(input_delta['operations']),'source':sources['source']['binding'],
    'audit':sources['audit']['binding'],'project_inputs':1,'runtime':1476,'new_native_processes':0},ensure_ascii=False))
