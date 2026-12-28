from pathlib import Path
from decimal import Decimal
import ast, copy, hashlib, json, os

BASE=Path(__file__).resolve().parent
OLD=Path('/workspace/scratch/uniform-original17-high100-first-native-preparation-0001')
FACTOR=Path('/workspace/scratch/uniform-high100-literal-factoring-proposal-0001')
PACKET=BASE/'packet'
FILES={}
OPERATIONS=[]

def fp(data):
    if isinstance(data,str): data=data.encode()
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),'mode':'100644'}

def pin(path):
    path=Path(path);size=path.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(size).encode()+b'\0')
    with path.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':size,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}

def put(path,body):
    p=BASE/path;p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists() and p.read_text()!=body: raise ValueError('Existing preparation text differs: '+path)
    p.write_text(body);FILES[path]=body

def putj(path,value):put(path,json.dumps(value,indent=2)+'\n')

closure=json.loads((BASE/'FIRST_ATTEMPT_AUTHENTICATED_BODIES.json').read_text())
oldinputs=json.loads((OLD/'INPUT_BINDINGS.json').read_text())
prior=json.loads(closure['files']['LEAN_VERIFICATION.json'])
rootclosed=json.loads(closure['files']['ROOT_CLOSED_REVIEW.json'])
assert closure['commit']=='664b0e85c030da3ab7753b12b7e76967f3d847e4'
assert (OLD/'LEAN_VERIFICATION.json').read_text()==closure['files']['LEAN_VERIFICATION.json']
assert rootclosed['closed_exec_session']==62968 and rootclosed['terminal_exit_code']==1
assert rootclosed['all_attempts_seconds']==prior['all_attempts_seconds']=='1105.710400911997596'
assert prior['remaining_seconds']=='94.289599088002404'
assert Decimal(prior['all_attempts_seconds'])+Decimal(prior['remaining_seconds'])==1200
assert [s['returncode'] for s in prior['stages']]==[0,0,-9]
assert prior['stages'][2]['timed_out'] and prior['stages'][2]['log_binding']['bytes']==0

inputs=copy.deepcopy(oldinputs)
transfers=[]
for row in inputs['objects']:
    before=row['path'];src=Path(before);dst=BASE/'objects'/row['relative_path']
    assert pin(src)==row['binding']
    dst.parent.mkdir(parents=True,exist_ok=True)
    if not dst.exists():os.link(src,dst)
    assert pin(dst)==row['binding'] and dst.stat().st_mode&0o777==row['permissions']
    assert src.stat().st_dev==dst.stat().st_dev and src.stat().st_ino==dst.stat().st_ino
    row['path']=str(dst)
    transfers.append({'module':row['module'],'relative_path':row['relative_path'],'before':before,'after':str(dst),'binding':row['binding'],'hardlink_exact':True})
assert len(transfers)==235
for row in inputs['runtime_and_standard']:
    assert pin(row['path'])=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
    assert Path(row['path']).stat().st_mode&0o777==row['permissions']
assert len(inputs['runtime_and_standard'])==1476
assert sum(r['kind']=='standard' for r in inputs['runtime_and_standard'])==1471
assert sum(r['kind']=='runtime' for r in inputs['runtime_and_standard'])==5

for key,row in inputs['sources'].items():
    body=Path(row['path']).read_text();assert fp(body)==row['binding']
    path='source/'+row['relative_path'];put(path,body);row['path']=str(BASE/path)
factor_descriptor=json.loads((FACTOR/'PUBLICATION_COMPLETE.json').read_text())
assert factor_descriptor['commit']=='5d6f67619c485bb8d7b81d54f7937c8b09c8f3d3'
assert factor_descriptor['readback']['commit']=='08fa2142e67b5cdbe3b346aa6ef40aa8f10c485b'
factored=(FACTOR/'packet/FullTypeAuditFactored.lean').read_text()
assert fp(factored)=={k:factor_descriptor['audit'][k] for k in ['bytes','sha256','git_blob_sha1','mode']}
put('source/FullTypeAuditFactored.lean',factored)
inputs['selected_audit']={'path':str(BASE/'source/FullTypeAuditFactored.lean'),'relative_path':'FullTypeAuditFactored.lean','candidate_path':'FullTypeAuditFactored.lean','binding':fp(factored),'commit':factor_descriptor['commit'],'root':factor_descriptor['root'],'readback':factor_descriptor['readback']['commit'],'readback_root':factor_descriptor['readback']['root']}
module=inputs['module'];binding=prior['generated_objects'][module]
assert binding==rootclosed['generated_object'] and binding['bytes']==555352
oldobject=OLD/'objects'/(module.replace('.','/')+'.olean')
newobject=BASE/'objects'/(module.replace('.','/')+'.olean')
assert pin(oldobject)==binding
newobject.parent.mkdir(parents=True,exist_ok=True)
if not newobject.exists():os.link(oldobject,newobject)
assert pin(newobject)==binding
assert oldobject.stat().st_ino==newobject.stat().st_ino and oldobject.stat().st_dev==newobject.stat().st_dev
inputs['preexisting_objects']={module:{'path':str(newobject),'relative_path':module.replace('.','/')+'.olean','binding':binding,'permissions':newobject.stat().st_mode&0o777,'first_attempt_commit':closure['commit'],'first_attempt_root':closure['root'],'role':'Passed compile/replay object; original literal audit timed out'}}
inputs['first_attempt_commit']=closure['commit'];inputs['first_attempt_root']=closure['root']
inputs['search_path']['LEAN_PATH']=str(BASE/'objects')+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'
inputs['planned_new_native_processes']=1;inputs['planned_stage']='literal_audit'
putj('INPUT_BINDINGS.json',inputs)
putj('INPUT_MATERIALIZATION.json',{'schema':1,'accepted_inputs':235,'preexisting_passed_target_objects':1,'runtime_standard':1471,'runtime_components':5,'hardlinks':transfers,'preexisting_target':inputs['preexisting_objects'],'new_binary_copies':0,'all_pins_and_modes_checked':True,'native_processes_started':0})
for path in ['SOURCE_PUBLICATION_BINDINGS.json','SOURCE_READBACK.json']:put(path,(OLD/path).read_text())
put('SOURCE_GENUINE_REVIEW.json',closure['files']['CURRENT_GENUINE_REVIEW.json'])
for path,body in closure['files'].items():put('history/first_attempt/'+path,body)
for path in ['ORIGINAL153_CLOSED_LEDGER.json','PRIOR_ATTEMPT_HISTORY_BEFORE_SHARED_SUCCESS.json','ROOT_CLOSED_RESULT_REVIEW.json','SHARED_TYPES_SIX_STAGE_REPORT.json']:
    put('history/original153/'+path,(OLD/'history'/path).read_text())
put('history/PREVIOUS_RUNNER.py',(OLD/'verify_three_stages.py').read_text())
put('history/PREVIOUS_INPUT_BINDINGS.json',(OLD/'INPUT_BINDINGS.json').read_text())
put('AUDIT_FACTORING_DELTA.json',(FACTOR/'packet/AUDIT_FACTORING_DELTA.json').read_text())
put('AUDIT_PROPOSAL_READBACK.json',(FACTOR/'readback/SOURCE_READBACK.json').read_text())
putj('AUDIT_PROPOSAL_BINDINGS.json',{'schema':1,'candidate':{k:factor_descriptor[k] for k in ['commit','tree','packet_tree','root']},'readback':factor_descriptor['readback'],'file':inputs['selected_audit'],'delta':fp(FILES['AUDIT_FACTORING_DELTA.json']),'first_attempt':{'commit':closure['commit'],'root':closure['root'],'report':fp(closure['files']['LEAN_VERIFICATION.json']),'root_closed_review':fp(closure['files']['ROOT_CLOSED_REVIEW.json'])}})
history={'schema':1,'ceiling_seconds':'1200','prior_consumed_seconds':prior['all_attempts_seconds'],'remaining_seconds':prior['remaining_seconds'],'reset':False,'prior_status':'Closed62968 compile/replay passed; original audit timeout','first_attempt_commit':closure['commit'],'first_attempt_root':closure['root'],'first_attempt_report':fp(closure['files']['LEAN_VERIFICATION.json']),'first_attempt_root_review':fp(closure['files']['ROOT_CLOSED_REVIEW.json']),'prior_closed_shared_history':json.loads(closure['files']['PRIOR_ATTEMPT_HISTORY.json']),'current_charge_scope':'The audit-only wrapper records entry through its final canonical charge snapshot, including setup, validation, all input checks, child wait, cleanup and postchecks. Final receipt serialization and console output after that snapshot remain outside the timestamp. No cost reset.','following_lower_history':'Separate task; no costs or authority imported.'}
putj('PRIOR_ATTEMPT_HISTORY.json',history)
putj('FIRST_ATTEMPT_PUBLICATION_BINDINGS.json',{'schema':1,'commit':closure['commit'],'root':closure['root'],'raw_commit':closure['raw_commit'],'whole_rows':[{**{k:r[k] for k in ['name','size','sha','type']}} for r in closure['directory_rows']],'selected_whole_files':{p:fp(b) for p,b in closure['files'].items()},'closed_session':62968})
runner=FILES['history/PREVIOUS_RUNNER.py']
assert fp(runner)['sha256']=='72da83fc8d399d61209b61a826c55fdc370d0a852e8feb55a476ed1cc71dc7f3'
def replace(label,before,after,count=1):
    global runner
    assert runner.count(before)==count,(label,runner.count(before),count)
    runner=runner.replace(before,after)
    OPERATIONS.append({'label':label,'before':before,'after':after,'occurrences':count})

entry='''root=Path(__file__).resolve().parent
runner_entry={'unix_ns':time.time_ns(),'monotonic_ns':time.monotonic_ns()}
def load_control(name):
    try:return json.loads((root/name).read_text())
    except BaseException as exc:
        charge=Decimal(time.monotonic_ns()-runner_entry['monotonic_ns'])/Decimal(1000000000)
        prior_setup=Decimal('1105.710400911997596')
        failure={'schema':1,'status':'CONTROL_LOAD_FAILED_NO_NATIVE','file':name,
            'exception':{'type':type(exc).__name__,'message':str(exc)},'native_processes_started':0,
            'attempt_begin':runner_entry,'current_charge_seconds':str(charge),
            'all_attempts_seconds':str(prior_setup+charge),'remaining_seconds':str(Decimal(1200)-prior_setup-charge),
            'charge_scope':'Wrapper entry through failure charge snapshot; final failure serialization excluded.'}
        (root/'CONTROL_LOAD_FAILURE.json').write_text(json.dumps(failure,indent=2)+'\\n')
        raise
'''
replace('charge_setup_and_preserve_control_load_failure','root=Path(__file__).resolve().parent\n',entry)
replace('audit_and_closed_result_constants',"TASK_ID='p196-f86-original17-same-witness-six-high100-attachment'\n", "TASK_ID='p196-f86-original17-same-witness-six-high100-attachment'\nAUDIT_COMMIT='5d6f67619c485bb8d7b81d54f7937c8b09c8f3d3'\nAUDIT_ROOT='research/checkpoints/f86-original17-high100-literal-five-factor-audit-proposal165'\nAUDIT_READBACK='08fa2142e67b5cdbe3b346aa6ef40aa8f10c485b'\nAUDIT_READBACK_ROOT=AUDIT_ROOT+'-readback'\nFIRST_ATTEMPT_COMMIT='664b0e85c030da3ab7753b12b7e76967f3d847e4'\nFIRST_ATTEMPT_ROOT='research/checkpoints/f86-original-seventeen-high100-first-audit-timeout165'\n")
for var,path in [('inputs','INPUT_BINDINGS.json'),('history','PRIOR_ATTEMPT_HISTORY.json'),('authority','PRELAUNCH_AUTHORITY.json'),('publication','PRELAUNCH_PUBLICATION.json'),('source_publication','SOURCE_PUBLICATION_BINDINGS.json'),('source_readback','SOURCE_READBACK.json')]:
    replace('durable_load_'+var,var+"=json.loads((root/'"+path+"').read_text())",var+"=load_control('"+path+"')")
replace('current_audit_and_prior_receipt_loads',"source_readback=load_control('SOURCE_READBACK.json')\n", "source_readback=load_control('SOURCE_READBACK.json')\naudit_publication=load_control('AUDIT_PROPOSAL_BINDINGS.json')\naudit_readback=load_control('AUDIT_PROPOSAL_READBACK.json')\nprior_report=load_control('history/first_attempt/LEAN_VERIFICATION.json')\nprior_root_review=load_control('history/first_attempt/ROOT_CLOSED_REVIEW.json')\n")
replace('retain_wrapper_entry_cost','attempt_begin=None;current_charge=Decimal(0);report=None;process=None;active=None','attempt_begin=runner_entry;current_charge=Decimal(0);report=None;process=None;active=None')
a=runner.index('def check_static(');b=runner.index('def axiom_reports(',a)
static='''def check_preexisting():
    assert set(inputs['preexisting_objects'])=={inputs['module']}
    for name,row in inputs['preexisting_objects'].items():
        assert row['relative_path']==name.replace('.','/')+'.olean'
        assert Path(row['path'])==objects/row['relative_path']
        assert pin(row['path'])==row['binding'],name
        assert Path(row['path']).stat().st_mode&0o777==row['permissions']
        assert row['binding']==prior_report['generated_objects'][name]==prior_root_review['generated_object']
        assert row['first_attempt_commit']==FIRST_ATTEMPT_COMMIT and row['first_attempt_root']==FIRST_ATTEMPT_ROOT

def check_static():
    assert len(inputs['objects'])==235 and len(inputs['runtime_and_standard'])==1476
    assert sum(x['kind']=='standard' for x in inputs['runtime_and_standard'])==1471
    assert sum(x['kind']=='runtime' for x in inputs['runtime_and_standard'])==5
    for x in inputs['objects']:
        budget_guard()
        assert Path(x['path'])==objects/x['relative_path'],x['path']
        assert pin(x['path'])==x['binding'],x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    for x in inputs['runtime_and_standard']:
        budget_guard()
        assert pin(x['path'])=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']},x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    assert set(inputs['sources'])=={'source','audit'}
    for key,x in inputs['sources'].items():
        budget_guard()
        expected=source_publication['files'][key]
        assert Path(x['path'])==source/x['relative_path']
        assert x['relative_path']==expected['native_path'] and x['candidate_path']==expected['candidate_path']
        assert x['binding']==expected['binding'] and pin(x['path'])==x['binding'],x['path']
        assert x['source_commit']==SOURCE_COMMIT and x['source_root']==SOURCE_ROOT and x['source_readback']==SOURCE_READBACK
    x=inputs['selected_audit']
    assert x==audit_publication['file']
    assert Path(x['path'])==source/x['relative_path']
    assert x['relative_path']==x['candidate_path']=='FullTypeAuditFactored.lean'
    assert x['commit']==AUDIT_COMMIT and x['root']==AUDIT_ROOT
    assert x['readback']==AUDIT_READBACK and x['readback_root']==AUDIT_READBACK_ROOT
    assert pin(x['path'])==x['binding']
    check_preexisting()
    expected={x['relative_path'] for x in inputs['objects']}|{x['relative_path'] for x in inputs['preexisting_objects'].values()}
    actual={str(p.relative_to(objects)) for p in objects.rglob('*.olean')}
    assert actual==expected and len(actual)==236
    expected_sources={x['relative_path'] for x in inputs['sources'].values()}|{inputs['selected_audit']['relative_path']}
    assert {str(p.relative_to(source)) for p in source.rglob('*.lean')}==expected_sources
    return {'input_objects':235,'preexisting_target_objects':1,'standard_objects':1471,'runtime_components':5,'source_files':3,'exact':True,'actual_object_paths':236}

'''
replace('exact_preexisting_object_and_selected_audit_guard',runner[a:b],static)
a=runner.index("\nassert authority['native_enabled']")+1;b=runner.index("report={'schema':1",a)
oldguard=runner[a:b]
guard=oldguard.replace("module=inputs['module'];endpoint=inputs['endpoint']\n",'').replace('attempt_begin=stamp()\n','')
guard=guard.replace("assert authority['new_processes_allowed']==3", "assert authority['new_processes_allowed']==1")
guard=guard.replace("Decimal('987.701066582997596')","Decimal('1105.710400911997596')").replace("Decimal('212.298933417002404')","Decimal('94.289599088002404')")
guard=guard.replace("assert not (objects/(module.replace('.','/')+'.olean')).exists()", "assert (objects/(module.replace('.','/')+'.olean')).exists()\nassert set(inputs['preexisting_objects'])=={module}\nassert authority['prior_result_commit']==FIRST_ATTEMPT_COMMIT\nassert authority['preexisting_object']==inputs['preexisting_objects'][module]['binding']")
newguard="module=inputs['module'];endpoint=inputs['endpoint']\ndef validate_initial_authority():\n"+''.join('    '+line+'\n' for line in guard.strip().splitlines())+'\n'
replace('durable_current_one_process_authority_and_shared_budget',oldguard,newguard)
replace('record_selected_audit_identity',"'sources':inputs['sources'],'prelaunch_publication':publication", "'sources':inputs['sources'],'selected_audit':inputs['selected_audit'],'audit_proposal_commit':AUDIT_COMMIT,'audit_proposal_root':AUDIT_ROOT,'audit_proposal_readback':AUDIT_READBACK,'prelaunch_publication':publication")
replace('separate_preexisting_from_current_generated',"'generated_objects':{},'stages':[]", "'preexisting_objects':{n:x['binding'] for n,x in inputs['preexisting_objects'].items()},'generated_objects':{},'stages':[]")
replace('explicit_zero_compile_replay_repeats',"'accepted_parent_stages_rerun':0,", "'accepted_parent_stages_rerun':0,'source_compile_repeats':0,'official_replay_repeats':0,'prior_result_commit':FIRST_ATTEMPT_COMMIT,")
selection="""    assert authority['audit_selection']['source_commit']==SOURCE_COMMIT and authority['audit_selection']['source_root']==SOURCE_ROOT
    assert authority['audit_selection']['source_readback']==SOURCE_READBACK
    assert authority['audit_selection']['files']=={k:inputs['sources'][k]['binding'] for k in ['audit']}
"""
newselection="""    assert authority['audit_selection']['audit_commit']==AUDIT_COMMIT and authority['audit_selection']['audit_root']==AUDIT_ROOT
    assert authority['audit_selection']['audit_readback']==AUDIT_READBACK and authority['audit_selection']['audit_readback_root']==AUDIT_READBACK_ROOT
    assert authority['audit_selection']['files']=={'audit':inputs['selected_audit']['binding']}
    assert authority['audit_selection']['original_audit']==inputs['sources']['audit']['binding']
    assert authority['review']['audit_commit']==AUDIT_COMMIT and authority['review']['audit_readback']==AUDIT_READBACK
"""
replace('select_separate_factored_literal_audit',selection,newselection)
replace('pin_current_audit_only_runner',"('runner','verify_three_stages.py')", "('runner','verify_audit_only.py')")
replace('pin_added_current_control_documents',"('source_readback_body','SOURCE_READBACK.json'),('genuine_review','CURRENT_GENUINE_REVIEW.json')", "('source_readback_body','SOURCE_READBACK.json'),('genuine_review','CURRENT_GENUINE_REVIEW.json'),\n                       ('audit_publication','AUDIT_PROPOSAL_BINDINGS.json'),('audit_readback_body','AUDIT_PROPOSAL_READBACK.json'),\n                       ('factoring_delta','AUDIT_FACTORING_DELTA.json'),('prior_result','history/first_attempt/LEAN_VERIFICATION.json'),\n                       ('prior_root_review','history/first_attempt/ROOT_CLOSED_REVIEW.json'),('first_attempt_publication','FIRST_ATTEMPT_PUBLICATION_BINDINGS.json')")
extra="""    assert audit_publication['candidate']=={'commit':AUDIT_COMMIT,'tree':'f68b524a3329a43a0c6a5c4e5f4fca448ec43183','packet_tree':'b5840fa6b4eef1fb5592392cc62abcaa29bcd05b','root':AUDIT_ROOT}
    assert audit_publication['readback']['commit']==AUDIT_READBACK and audit_publication['readback']['root']==AUDIT_READBACK_ROOT
    assert audit_readback['status']=='PASS_COMPLETE_WHOLE_READBACK'
    assert {k:audit_readback['candidate'][k] for k in ['commit','tree','packet_tree','root']}==audit_publication['candidate']
    assert pin(root/'AUDIT_PROPOSAL_READBACK.json')=={k:audit_publication['readback']['source_readback'][k] for k in ['bytes','sha256','git_blob_sha1','mode']}
    assert pin(root/'AUDIT_FACTORING_DELTA.json')==audit_publication['delta']
    actual_audit_rows={x['path']:x for x in audit_readback['validation']['actual_packet_tree']['tree'] if x['type']=='blob'}
    row=actual_audit_rows['FullTypeAuditFactored.lean']
    assert inputs['selected_audit']['binding']['git_blob_sha1']==row['sha'] and inputs['selected_audit']['binding']['bytes']==row['size'] and row['mode']=='100644'
    assert publication['audit_commit']==AUDIT_COMMIT and publication['audit_root']==AUDIT_ROOT
    assert publication['audit_readback']==AUDIT_READBACK and publication['audit_readback_root']==AUDIT_READBACK_ROOT
    assert publication['prior_result_commit']==FIRST_ATTEMPT_COMMIT
    assert inputs['first_attempt_commit']==FIRST_ATTEMPT_COMMIT and inputs['first_attempt_root']==FIRST_ATTEMPT_ROOT
    assert audit_publication['first_attempt']['commit']==FIRST_ATTEMPT_COMMIT and audit_publication['first_attempt']['root']==FIRST_ATTEMPT_ROOT
    assert pin(root/'history/first_attempt/LEAN_VERIFICATION.json')==audit_publication['first_attempt']['report']==history['first_attempt_report']
    assert pin(root/'history/first_attempt/ROOT_CLOSED_REVIEW.json')==audit_publication['first_attempt']['root_closed_review']==history['first_attempt_root_review']
    assert prior_root_review['closed_exec_session']==62968 and prior_root_review['terminal_exit_code']==1
    assert prior_report['source_commit']==SOURCE_COMMIT and prior_report['source_readback']==SOURCE_READBACK
    assert prior_report['all_attempts_seconds']==history['prior_consumed_seconds']==prior_root_review['all_attempts_seconds']
    assert prior_report['remaining_seconds']==history['remaining_seconds']==prior_root_review['remaining_seconds']
    assert [s['stage'] for s in prior_report['stages']]==['compile','official_replay','literal_audit']
    assert [s['returncode'] for s in prior_report['stages']]==[0,0,-9]
    assert not any(s['timed_out'] for s in prior_report['stages'][:2]) and prior_report['stages'][2]['timed_out']
    assert prior_report['stages'][2]['log_binding']['bytes']==0
    assert prior_report['stages'][0]['object']==prior_report['stages'][1]['object']==inputs['preexisting_objects'][module]['binding']
    assert prior_report['sources']['source']['binding']==inputs['sources']['source']['binding']
    assert prior_report['sources']['audit']['binding']==inputs['sources']['audit']['binding']
    assert inputs['original_binders']==17 and inputs['original_premises']==14 and inputs['conclusion_implications']==5 and inputs['new_premises']==0
    check_preexisting()
"""
anchor="    expected_search={'LEAN_PATH':str(objects)+':'+str(runtime/'lean4/lib/lean'),"
replace('exact_audit_prior_result_and_complete_boundary_joins',anchor,extra+anchor)
a=runner.index('stages=[\n');b=runner.index('def cleanup_process():',a)
stage="""stages=[
 ('04_factored_literal_audit',module,'literal_audit',[str(lean),*flags,inputs['selected_audit']['relative_path']],['P196.Research.Original17SameWitnessHigh100LiteralAudit.full_quantified_high100_exact_iff',endpoint])]
assert len(stages)==1 and stages[0][2]=='literal_audit' and '-o' not in stages[0][3]

"""
replace('one_audit_command_only',runner[a:b],stage)
replace('validate_authority_inside_durable_exception_scope',"try:\n    with (root/'ACTIVATION_CONSUMED.json').open('x')", "try:\n    validate_initial_authority()\n    with (root/'ACTIVATION_CONSUMED.json').open('x')")
replace('activation_names_selected_audit_and_prior_result',"json.dump({'source_commit':SOURCE_COMMIT,'source_readback':SOURCE_READBACK,'task':authority['task'],", "json.dump({'source_commit':SOURCE_COMMIT,'source_readback':SOURCE_READBACK,'audit_commit':AUDIT_COMMIT,'audit_readback':AUDIT_READBACK,'prior_result_commit':FIRST_ATTEMPT_COMMIT,'task':authority['task'],")
replace('precheck_has_no_new_object_allowance',"pre=check_static(report['generated_objects']);check_generated();static_pre_end=stamp()", "pre=check_static();check_preexisting();static_pre_end=stamp()")
replace('postcheck_preserves_only_preexisting_objects',"        allowed=set(report['generated_objects'])|({name} if kind=='compile' else set())\n        post=check_static(allowed);check_generated();query_results=[]", "        post=check_static();check_preexisting();query_results=[]")
oldsuccess="""        if code==0 and not timed_out:
            if kind=='compile':assert object_binding is not None
            else:assert object_binding==report['generated_objects'][name]
            if kind=='official_replay':assert log.read_bytes()==b''
            else:query_results=axiom_reports(log,queries)
            if kind=='compile':report['generated_objects'][name]=object_binding
"""
newsuccess="""        assert kind=='literal_audit' and object_binding==report['preexisting_objects'][name]
        assert report['generated_objects']=={}
        if code==0 and not timed_out:
            query_results=axiom_reports(log,queries)
"""
replace('one_audit_success_and_immutable_passed_object',oldsuccess,newsuccess)
replace('audit_only_component_credit',"report['components'][name]={'status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','object':object_binding}", "report['components'][name]={'status':'PASS_AUDIT_ONLY_WITH_SAVED_COMPILE_REPLAY','object':object_binding,'prior_result_commit':FIRST_ATTEMPT_COMMIT,'compile_replay_repeated':False}")
replace('audit_only_terminal_status','PASS_ORIGINAL17_HIGH100_COMPILE_REPLAY_LITERAL_AUDIT','PASS_ORIGINAL17_HIGH100_FACTORED_LITERAL_AUDIT_ONLY',3)
replace('no_new_compile_inference',";report['full_original196_endpoint_compiled']=True", ";report['current_literal_audit_complete']=True")
replace('exception_object_is_preexisting',"partial['object_exists']", "partial['preexisting_object_exists']")
replace('exception_object_binding_is_preexisting',"partial['partial_object_binding']", "partial['preexisting_object_binding']")
tree=ast.parse(runner)
inverse=runner
for op in reversed(OPERATIONS):
    assert inverse.count(op['after'])==op['occurrences'],op['label']
    inverse=inverse.replace(op['after'],op['before'])
assert inverse==FILES['history/PREVIOUS_RUNNER.py']
assert not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in ['exec','eval'] for n in ast.walk(tree))
put('verify_audit_only.py',runner)
putj('RUNNER_EXACT_DELTA.json',{'schema':1,'baseline':{'commit':'f8dd72e53cf634225c440765b76933e4d3b5d5bc','root':'research/checkpoints/f86-original-seventeen-same-witness-six-high100-native-preparation','path':'verify_three_stages.py','binding':fp(FILES['history/PREVIOUS_RUNNER.py'])},'current':fp(runner),'operations':OPERATIONS,'operation_count':len(OPERATIONS),'whole_inverse':True,'AST_parsed_only':True,'runner_executed':False,'unchanged_guards':['235 original inputs','1471 Std and5 runtime entries','source identities','current actual task agent468/fence1','60 wall andCPU /8GiB /CPU1 /64MiB','strict complete axiom logs','first failure stops','process-group cleanup','shared1200 ceiling and2-second reserve','phase/childCPU metrics','acyclic preparation/publication authority'],'changed_scope':'One audit-only stage, exact existing target object, separate factored audit authority, complete current shared history, setup-load failure receipt and entry timestamp.'})
back=copy.deepcopy(inputs)
for key in ['selected_audit','preexisting_objects','first_attempt_commit','first_attempt_root','planned_new_native_processes','planned_stage']:back.pop(key)
for row,oldrow in zip(back['objects'],oldinputs['objects']):row['path']=oldrow['path']
for key,row in back['sources'].items():row['path']=oldinputs['sources'][key]['path']
back['search_path']=oldinputs['search_path']
assert back==oldinputs
putj('INPUT_EXACT_DELTA.json',{'schema':1,'previous':fp(FILES['history/PREVIOUS_INPUT_BINDINGS.json']),'current':fp(FILES['INPUT_BINDINGS.json']),'whole_JSON_inverse':True,'accepted_input_paths_rebased':235,'accepted_input_bindings_modes_modules_unchanged':True,'original_source_paths_rebased':2,'original_source_bindings_unchanged':True,'runtime_rows_byte_value_unchanged':True,'added_keys':['selected_audit','preexisting_objects','first_attempt_commit','first_attempt_root','planned_new_native_processes','planned_stage'],'new_target_import_is_preexisting_compiled_replayed_only':True,'no_global_pool_change':True})
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':1}
disabled={'schema':1,'native_enabled':False,'agent':468,'fence':1,'task':{'taskId':'p196-f86-original17-same-witness-six-high100-attachment','agentNumber':468,'owner':'bowen','fence':1,'expiresAt':None,'updatedAt':None,'status':None,'resultEventId':None},'source_commit':inputs['source_commit'],'source_root':inputs['source_root'],'source_readback':inputs['source_readback'],'source_readback_root':inputs['source_readback_root'],'approved_preparation_commit':None,'preparation_readback':None,'new_processes_allowed':1,'one_attempt_only':True,'stop_on_first_failure':True,'limits':limits,'prior_result_commit':closure['commit'],'preexisting_object':binding,'review':{'commit':None,'readback':None,'artifact_kind':None,'binding':None,'source_commit':inputs['source_commit'],'source_readback':inputs['source_readback'],'audit_commit':factor_descriptor['commit'],'audit_readback':factor_descriptor['readback']['commit'],'complete_current_source_and_controls':False},'audit_selection':{'selected':False,'audit_commit':factor_descriptor['commit'],'audit_root':factor_descriptor['root'],'audit_readback':factor_descriptor['readback']['commit'],'audit_readback_root':factor_descriptor['readback']['root'],'files':{'audit':inputs['selected_audit']['binding']},'original_audit':inputs['sources']['audit']['binding']},'prior_original153_seconds':history['prior_consumed_seconds'],'remaining_original153_seconds':history['remaining_seconds'],'ceiling_seconds':'1200','source_compile_stages_allowed':0,'official_replay_stages_allowed':0,'P196':'UNDECIDED'}
putj('DISABLED_PRELAUNCH_AUTHORITY.json',disabled)
putj('ROOT_PROMOTION_REQUIREMENTS.json',{'schema':1,'actual_authority_created':False,'required_current_agent':468,'required_fence':1,'required_task':disabled['task']['taskId'],'required_actions':['Independently bind exact factored audit and controls','Refresh actual task snapshot','Freeze current genuine Root review at a prior immutable identity','Bind enabled authority to this already-published disabled preparation','Publish and whole-read the enabled prelaunch','Write external publication descriptor with actual enabled commit','Invoke the one audit-only runner once'],'required_actual_files':['PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','CURRENT_GENUINE_REVIEW.json'],'actual_fields_pending':True,'selected_new_audit':inputs['selected_audit'],'source_and_preexisting_object_unchanged':True,'source_compile_and_replay_allowed':False,'prior_shared_seconds':history['prior_consumed_seconds'],'remaining_shared_seconds':history['remaining_seconds'],'no_reset':True})
CHECKS=[]
def ck(name,ok):
    CHECKS.append({'name':name,'pass':bool(ok)})
    assert ok,name
ck('whole_runner_inverse',inverse==FILES['history/PREVIOUS_RUNNER.py'])
for i,op in enumerate(OPERATIONS):
    ck('exact_recorded_operation.'+str(i+1)+'.'+op['label'],bool(op['before']) and bool(op['after']) and op['occurrences']>=1)
ck('whole_input_inverse',back==oldinputs)
ck('all235_input_bindings_unchanged',[{k:v for k,v in x.items() if k!='path'} for x in inputs['objects']]==[{k:v for k,v in x.items() if k!='path'} for x in oldinputs['objects']])
ck('all_runtime_rows_unchanged',inputs['runtime_and_standard']==oldinputs['runtime_and_standard'])
ck('one_saved_target_object',len(inputs['preexisting_objects'])==1 and binding==rootclosed['generated_object'])
ck('native_stages_one_literal_only',len([n for n in ast.walk(tree) if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='stages' for t in n.targets)])==1)
stage_node=next(n for n in ast.walk(tree) if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='stages' for t in n.targets))
ck('native_stage_literal_list_one',isinstance(stage_node.value,ast.List) and len(stage_node.value.elts)==1)
stage_tuple=stage_node.value.elts[0]
ck('native_stage_kind_literal_audit',isinstance(stage_tuple,ast.Tuple) and isinstance(stage_tuple.elts[2],ast.Constant) and stage_tuple.elts[2].value=='literal_audit')
stage_literals=[n.value for n in ast.walk(stage_tuple.elts[3]) if isinstance(n,ast.Constant)]
ck('native_no_source_compile_output_flag','-o' not in stage_literals)
ck('native_no_checker_command',not any(isinstance(n,ast.Name) and n.id=='checker' for n in ast.walk(stage_tuple.elts[3])))
ck('native_no_runner_execution',not (BASE/'ACTIVATION_CONSUMED.json').exists() and not (BASE/'LEAN_VERIFICATION.json').exists())
for path in ['PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','CURRENT_GENUINE_REVIEW.json']:
    ck('activation_pending.'+path,not (BASE/path).exists())
ck('single_Popen_site',runner.count('subprocess.Popen(')==1)
ck('native_count_one_guard',"assert authority['new_processes_allowed']==1" in runner)
ck('current_fence1',"assert authority['agent']==468 and authority['fence']==1" in runner and "authority['task']['fence']==1" in runner)
ck('active_fresh_lease_before_launch',"assert authority['task']['expiresAt']>time.time_ns()//1000000,'Task lease expired before next launch'" in runner)
ck('unchanged_resource_limits',"limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':1}" in runner)
ck('unchanged_native_flags',"flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']" in runner)
ck('shared_prior_exact',"prior==Decimal('1105.710400911997596')" in runner)
ck('shared_residual_exact',"Decimal('94.289599088002404')==Decimal(history['remaining_seconds'])" in runner)
ck('shared_shutdown_reserve',"ceiling-prior-elapsed()<=Decimal(2)" in runner)
ck('entry_cost_includes_control_loads',runner.index('runner_entry=')<runner.index("inputs=load_control('INPUT_BINDINGS.json')"))
ck('setup_failure_durable_no_native',"'status':'CONTROL_LOAD_FAILED_NO_NATIVE'" in runner and "root/'CONTROL_LOAD_FAILURE.json'" in runner)
ck('initial_authority_inside_try',"try:\n    validate_initial_authority()\n    with (root/'ACTIVATION_CONSUMED.json').open('x')" in runner)
ck('acyclic_authority',"authority['approved_preparation_commit']==publication['approved_preparation_commit']" in runner and "authority['review']['commit']!=publication['commit']" in runner)
ck('consumed_actual_publication',"'prelaunch_commit':publication['commit']" in runner)
old_runner=FILES['history/PREVIOUS_RUNNER.py']
ck('cleanup_function_exact',runner[runner.index('def cleanup_process():'):runner.index('\ntry:\n',runner.index('def cleanup_process():'))]==old_runner[old_runner.index('def cleanup_process():'):old_runner.index('\ntry:\n',old_runner.index('def cleanup_process():'))])
ck('strict_whole_axiom_log_guard',"assert position==len(text)" in runner and "'sorryAx' not in text" in runner)
ck('no_current_object_generation',"assert report['generated_objects']=={}" in runner and "if kind=='compile'" not in runner)
ck('saved_compile_replay_bound',"assert [s['returncode'] for s in prior_report['stages']]==[0,0,-9]" in runner)
ck('full_boundary_retained',inputs['original_binders']==17 and inputs['original_premises']==14 and inputs['conclusion_implications']==5 and inputs['new_premises']==0)
ck('first_failure_stops',"if code!=0 or timed_out:\n            report['status']='FAILED';save();print(json.dumps(record),flush=True);break" in runner)
ck('phase_and_child_cpu_retained',"'phase_timestamps'" in runner and "'child_cpu_delta'" in runner and "'exception_cleanup'" in runner)
ck('source_canonical_audit_still_exact',pin(OLD/'source/FullTypeAudit.lean')==oldinputs['sources']['audit']['binding'])
ck('source_object_still_exact',pin(oldobject)==binding)
putj('CURRENT_PREPARATION_DATA.json',{'schema':1,'passed':len(CHECKS),'failed':0,'checks':CHECKS,'restoration':{'accepted_inputs_stream_verified':235,'preexisting_target_stream_verified':1,'standard_stream_verified':1471,'runtime_stream_verified':5,'binary_copies':0},'native_executions':0,'historical_checker_executions':0,'author_source_suite_repeats':0})
putj('CURRENT_PREPARATION_DATA_RECIPE.json',{'schema':1,'entrypoint':'python3 PREPARE_DISABLED.py','scope':'Current disabled preparation, byte materialization, exact inverses and Python AST only','external_inputs':{'prior_directory':str(OLD),'proposal_directory':str(FACTOR),'saved_first_attempt_body_file':'FIRST_ATTEMPT_AUTHENTICATED_BODIES.json'},'runner_imported_or_executed':False,'Lean_executed':False,'repeat_policy':'Completed current checks are preserved; no source or historical checker needs rerunning.'})
putj('PREPARATION_STATUS.json',{'schema':1,'status':'DISABLED_AUDIT_ONLY_PREPARATION','source':inputs['source_commit'],'source_root':inputs['source_root'],'source_readback':inputs['source_readback'],'selected_audit_commit':factor_descriptor['commit'],'selected_audit_root':factor_descriptor['root'],'selected_audit_readback':factor_descriptor['readback']['commit'],'first_attempt':closure['commit'],'closed_session':62968,'current_task':disabled['task']['taskId'],'agent':468,'fence':1,'current_review_pending':True,'actual_authority_pending':True,'native_launches':0,'new_processes':1,'compile_replay_reruns':0,'source_and_original_audit_unchanged':True,'preexisting_object':binding,'remaining_shared_seconds':history['remaining_seconds'],'cost_reset':False,'P196':'UNDECIDED'})
putj('COST_ACCOUNTING_SCOPE.json',{'schema':1,'prior_consumed_seconds':history['prior_consumed_seconds'],'remaining_seconds':history['remaining_seconds'],'ceiling_seconds':'1200','stage_limit_seconds':60,'shutdown_reserve_seconds':2,'canonical_new_charge':'Earliest recorded wrapper entry after imports through final canonical charge update; includes initial JSON loads, authority and source guards, streaming pre/post checks, native launch/wait/cleanup, log validation and failure handling. Final report serialization/console output after that timestamp remain explicitly outside the measured interval.','historical_measurements_unchanged':True,'process_cpu_wall_caps_unchanged':True,'timeout_cause':'UNESTABLISHED','following_lower_ledger':'Separate, not substituted','execution_authority':False})
put('README.md','# Disabled High100 factored literal-audit continuation\n\nOne audit-only stage is prepared against the passed555352-byte object. All235 original inputs,1471 Std entries 和5 runtime entries remain pinned. The original source 和 failed literal audit are preserved separately from the selected exact factoring proposal.\n\nShared consumed time is1105.710400911997596 seconds; remaining time is94.289599088002404 of1200. The stage retains60s wall/CPU,CPU1,8GiB 和64MiB limits, with complete current wrapper charging through its documented final snapshot.\n\nNo actual authority, enabled publication or current genuine-control receipt is created here. Root must independently review, refresh authority, publish/read back the acyclic prelaunch, 和 invoke at most one audit command. Compile 和 official replay cannot be repeated. No global admission or P196 closure is asserted.\n')
put('PREPARE_DISABLED.py',Path(__file__).read_text())
put('FIRST_ATTEMPT_AUTHENTICATED_BODIES.json',(BASE/'FIRST_ATTEMPT_AUTHENTICATED_BODIES.json').read_text())
PACKET.mkdir(exist_ok=True)
for path,body in FILES.items():
    p=PACKET/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(body)
rows=[{'path':path,**fp(body)} for path,body in sorted(FILES.items())]
(BASE/'PUBLICATION_BUNDLE.json').write_text(json.dumps({'files':FILES,'rows':rows},indent=2)+'\n')
print(json.dumps({'status':'DISABLED_AUDIT_ONLY_PREPARATION','files':len(rows),'DATA':len(CHECKS),'runner':fp(runner),'inputs':fp(FILES['INPUT_BINDINGS.json']),'runner_operations':len(OPERATIONS),'remaining':history['remaining_seconds'],'native_executions':0}))
