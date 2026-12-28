from pathlib import Path
from decimal import Decimal
import hashlib, json, math, os, re, resource, signal, subprocess, time

root=Path(__file__).resolve().parent
runtime=Path('/dev/shm/p196-root468-runtime184')
standard_runtime=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
lean=runtime/'lean4/bin/lean';checker=runtime/'checker/.lake/build/bin/lean4checker'
inputs=json.loads((root/'INPUT_BINDINGS.json').read_text())
history=json.loads((root/'PRIOR_ATTEMPT_HISTORY.json').read_text())
authority=json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text())
publication=json.loads((root/'PRELAUNCH_PUBLICATION.json').read_text())
objects=root/'objects';source=root/'source';flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':120,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3}

def pin(p):
    p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def stamp():return {'unix_ns':time.time_ns(),'monotonic_ns':time.monotonic_ns()}
def save():
    temp=root/'LEAN_VERIFICATION.json.tmp';temp.write_text(json.dumps(report,indent=2)+'\n');os.replace(temp,root/'LEAN_VERIFICATION.json')
def check_static():
    assert len(inputs['objects'])==1 and len(inputs['runtime_and_standard'])==1476
    assert set(inputs['sources'])=={'source','audit'}
    for x in inputs['objects']:
        assert pin(x['path'])==x['binding'],x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    for x in inputs['runtime_and_standard']:
        if x['kind']=='runtime':assert Path(x['path']).is_file() and not Path(x['path']).is_symlink() and Path(x['path']).resolve()==Path(x['path'])
        assert pin(x['path'])=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']},x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    for x in inputs['sources'].values():
        assert pin(x['path'])==x['binding'],x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    return {'input_objects':1,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True}
def check_generated():
    for name,binding in report['generated_objects'].items():assert pin(objects/(name.replace('.','/')+'.olean'))==binding,name
def axiom_reports(path,names):
    text=path.read_text();position=0;out=[]
    for name in names:
        match=re.compile("'"+re.escape(name)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*").match(text,position)
        assert match is not None,{'log':str(path),'expected':name,'position':position}
        axioms={x.strip() for x in (match.group(1) or '').split(',') if x.strip()}
        assert axioms<={'propext','Classical.choice','Quot.sound'} and 'sorryAx' not in text
        out.append({'name':name,'axioms':sorted(axioms)});position=match.end()
    assert position==len(text),{'log':str(path),'unexpected_tail':text[position:position+200]}
    return out

assert authority['native_enabled'] is True and authority['agent']==516 and authority['fence']==7
assert authority['task']['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation'
assert authority['task']['status']=='active' and authority['task']['agentNumber']==516 and authority['task']['fence']==7
assert authority['task']['owner']=='bowen' and authority['task']['expiresAt']>time.time_ns()//1000000
assert authority['source_commit']==inputs['source_commit']=='a614020f259c6de2f2fc9740f4ddca77d26cf3ef'
assert authority['source_readback']==inputs['source_readback']=='d1d4b8a4f2b54e2b3a5bcfb6c020091b8c0c6f8a'
assert inputs['source_root']=='research/checkpoints/f86-three-twelve-incoming-carry-generalization-source182'
assert authority['root_source_review']=='495920b2375fe6274493fdd2c453bfa91de48210'
assert authority['root_source_review_readback']=='8dcd158edb45636b217f6f210f4c1c86418d042e'
assert authority['root_control_review_source']==publication['approved_preparation_commit']
assert re.fullmatch(r'[0-9a-f]{40}',authority['root_control_review_source'])
control_review=json.loads((root/'ROOT_CURRENT_CONTROL_REVIEW.json').read_text())
assert control_review['status']=='PASS_ROOT_CURRENT_CONTROL_REVIEW'
assert control_review['approved_preparation_commit']==publication['approved_preparation_commit']
assert authority['new_processes_allowed']==3 and authority['limits']==limits
assert authority['root_review_complete'] is True and authority['column_ledger_serialization_review_complete'] is True
assert authority['runtime_hosting_review_complete'] is True and authority['wall120_cpu60_review_complete'] is True
assert authority['runtime_cache_manifest_binding']==pin(root/'CACHE_MANIFEST.json')
assert authority['column_ledger_binding']==pin(root/'PRIOR_ATTEMPT_HISTORY.json')
assert publication['status']=='PASS_COMPLETE_PRELAUNCH_READBACK'
for field,name in [["runner","verify_three_stages.py"],["inputs","INPUT_BINDINGS.json"],["authority","PRELAUNCH_AUTHORITY.json"],["history","PRIOR_ATTEMPT_HISTORY.json"],["source_review","SOURCE_REVIEW.json"],["source_review_binding","SOURCE_REVIEW_BINDING.json"],["root_control_review","ROOT_CURRENT_CONTROL_REVIEW.json"],["source_scope","SOURCE_SCOPE.json"],["source_readback","reference/Source/SOURCE_READBACK.json"],["source_review_readback","reference/Peer/SOURCE_READBACK.json"],["source_review_time_qualification","SOURCE_REVIEW_TIME_QUALIFICATION.json"],["claim_recovery","CLAIM_RECOVERY.json"],["task_snapshot","CURRENT_TASK_SNAPSHOT.json"],["input_custody","INPUT_CUSTODY.json"],["baseline_inputs","baseline/INPUT_BINDINGS.json"],["baseline_history","baseline/PRIOR_ATTEMPT_HISTORY.json"],["baseline_runner","baseline/verify_three_stages.py"],["peer_public_interface","reference/Peer/PUBLIC_INTERFACE.json"],["closed_column_binding","CLOSED_COLUMN_BINDING.json"],["closed_column_report","reference/Closed68369/LEAN_VERIFICATION.json"],["closed_column_terminal","reference/Closed68369/EXEC_TERMINAL_RECEIPT.json"],["closed_column_launch","reference/Closed68369/EXEC_LAUNCH_RECEIPT.json"],["closed_column_log","reference/Closed68369/01_compile.log"],["closed_column_resource","reference/Closed68369/01_compile.resource.json"],["closed_column_actual_review","reference/Closed68369/ACTUAL_REVIEW.json"],["closed_column_readback","reference/Closed68369/SOURCE_READBACK.json"],["closed_column_stderr","reference/Closed68369/NATIVE_STDERR.txt"],["cache_manifest","CACHE_MANIFEST.json"],["cache_profile","ENVIRONMENT_PROFILE.json"],["cache_map","NATIVE_RUNTIME_MAP.json"],["cache_binding","RUNTIME_CACHE_BINDING.json"],["cache_readback","reference/RuntimeCache/SOURCE_READBACK.json"],["hosting_scope","CURRENT_HOSTING_SCOPE.json"],["root_cache_review","ROOT_CACHE_REVIEW.json"]]:
    assert pin(root/name)==publication[field]
assert not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists()
assert 3 in os.sched_getaffinity(0)
claim_recovery=json.loads((root/'CLAIM_RECOVERY.json').read_text())
snapshot=json.loads((root/'CURRENT_TASK_SNAPSHOT.json').read_text())
assert claim_recovery['status']=='EXACT_SUCCESSOR_EXPIRED_LEASE_RECOVERY_COMPLETE'
assert claim_recovery['native_runs']==0 and claim_recovery['accepted_objects_replayed']==0 and claim_recovery['cost_reset'] is False
assert snapshot==claim_recovery['after']['root_column50_claim_latest']
assert claim_recovery['before']['root_column50_claim_latest']['task']['fence']==6 and claim_recovery['before']['root_column50_claim_latest']['task']['agentNumber']==468
assert snapshot['task']['fence']==7 and snapshot['task']['agentNumber']==516
for key in ['taskId','agentNumber','owner','fence']:
    assert authority['task'][key]==snapshot['task'][key]
assert authority['claim_recovery_binding']==pin(root/'CLAIM_RECOVERY.json')
assert claim_recovery['historical_recovery_binding']==pin(root/'reference/Custody468/CLAIM_RECOVERY.json')
assert claim_recovery['historical_snapshot_binding']==pin(root/'reference/Custody468/CURRENT_TASK_SNAPSHOT.json')
source_review=json.loads((root/'SOURCE_REVIEW.json').read_text())
review_binding=json.loads((root/'SOURCE_REVIEW_BINDING.json').read_text())
assert review_binding['review_commit']==authority['root_source_review']
assert review_binding['review_readback']==authority['root_source_review_readback']
assert review_binding['review_binding']==pin(root/'SOURCE_REVIEW.json')
assert source_review['status']=='PASS_INDEPENDENT_SOURCE_ONLY_CURRENT_NATIVE_PENDING'
assert source_review['candidate']['commit']==inputs['source_commit'] and source_review['candidate']['root']==inputs['source_root']
assert source_review['readback']['commit']==inputs['source_readback']
assert source_review['source']==inputs['sources']['source']['binding'] and source_review['audit']==inputs['sources']['audit']['binding']
assert source_review['data']['passed']==87 and source_review['data']['failed']==0
assert source_review['data']['old_suite_runs']==source_review['data']['author_suite_runs']==source_review['native_runs']==0
assert source_review['native_acceptance'] is False and source_review['control_approval'] is False and source_review['new_object'] is None
assert source_review['public_interface']['current_arity']==24 and source_review['public_interface']['replacement_premises']==0
source_text=Path(inputs['sources']['source']['path']).read_text()
audit_text=Path(inputs['sources']['audit']['path']).read_text()
assert source_review['public_interface']['complete_source_header'] in source_text
assert source_review['public_interface']['full_literal_audit']=='PUBLIC_INTERFACE.json'
public_interface=json.loads((root/'reference/Peer/PUBLIC_INTERFACE.json').read_text())
assert public_interface['new_complete_source_header']==source_review['public_interface']['complete_source_header']
assert public_interface['new_complete_literal_audit']==audit_text
assert len(public_interface['current_telescope']['args'])==24 and public_interface['same_conclusion'] is True
scope=json.loads((root/'SOURCE_SCOPE.json').read_text())
assert scope['new_source']==inputs['sources']['source']['binding'] and scope['new_audit']==inputs['sources']['audit']['binding']
assert scope['new_arity']==24 and scope['old_arity']==25 and scope['replacement_premise'] is None
assert scope['source_delta']==source_review['exact_operations'] and scope['native_runs']==0
assert scope['all_private_proofs_inherited_unchanged'] and scope['all_other_public_proof_steps_inherited_unchanged'] and scope['conclusion_exact']
module=inputs['module'];assert module=='ThreeTwelveCarryBalanceReturn'
assert inputs['explicit_imports']==inputs['explicit_project_imports']==['P196.Foundations.LychrelDigitSums']
assert re.findall(r'^import\s+(\S+)\s*$',source_text,re.M)==inputs['explicit_imports']
assert re.findall(r'^import\s+(\S+)\s*$',audit_text,re.M)==[module]
assert not (objects/(module+'.olean')).exists()
baseline_inputs=json.loads((root/'baseline/INPUT_BINDINGS.json').read_text())
cache_manifest=json.loads((root/'CACHE_MANIFEST.json').read_text())
cache_profile=json.loads((root/'ENVIRONMENT_PROFILE.json').read_text())
cache_binding=json.loads((root/'RUNTIME_CACHE_BINDING.json').read_text())
native_map=json.loads((root/'NATIVE_RUNTIME_MAP.json').read_text())
assert cache_binding['commit']=='ee2612722d1bd6db9ce1f3f369cf4fc388dc10c2'
assert cache_binding['readback']=='5a5aa8a81f26e9604884e5ddd0b345050f7cdb8e'
assert cache_binding['manifest_binding']==pin(root/'CACHE_MANIFEST.json')
assert cache_binding['profile_binding']==pin(root/'ENVIRONMENT_PROFILE.json')
assert cache_binding['root_review_binding']==pin(root/'ROOT_CACHE_REVIEW.json')
root_cache_review=json.loads((root/'ROOT_CACHE_REVIEW.json').read_text())
assert root_cache_review['status']=='PASS_INDEPENDENT_CURRENT_FIVE_FILE_HOSTING_REVIEW'
assert len(root_cache_review['checks'])==60 and all(x['pass'] for x in root_cache_review['checks'])
assert root_cache_review['native_processes']==root_cache_review['native_probes']==0 and root_cache_review['native_grant'] is False
assert cache_binding['readback_binding']==pin(root/'reference/RuntimeCache/SOURCE_READBACK.json')
assert cache_manifest['status']=='PASS_FIVE_NATIVE_FILES_EXACT_CACHE'
assert cache_manifest['cache_root']==str(runtime) and cache_manifest['original_runtime_root']==str(standard_runtime)
assert cache_manifest['native_file_count']==5 and cache_manifest['native_file_bytes']==308780128
assert cache_manifest['standard_object_count']==1471 and cache_manifest['standard_paths_changed']==0
assert cache_manifest['source_or_project_object_changes']==cache_manifest['native_processes_started']==cache_manifest['native_probes']==0
assert cache_manifest['symlinks']==0 and cache_manifest['cache_contains_only_declared_five_regular_files'] is True
assert cache_manifest['baseline_input_binding']==pin(root/'baseline/INPUT_BINDINGS.json')
assert cache_profile['cache_manifest_binding']==pin(root/'CACHE_MANIFEST.json')
assert cache_profile['cache_root']==str(runtime) and cache_profile['original_runtime_root']==str(standard_runtime)
assert cache_profile['compiler']==str(lean) and cache_profile['checker']==str(checker)
assert cache_profile['original_standard_library']==str(standard_runtime/'lean4/lib/lean')
assert cache_profile['native_enabled'] is False and cache_profile['native_processes_started']==0
assert len(cache_manifest['files'])==5 and native_map['exact_path_replacements']==5 and native_map['all_other_fields_equal']
old_runtime=baseline_inputs['runtime_and_standard']
assert native_map['original']==[x for x in old_runtime if x['kind']=='runtime']
assert native_map['current']==cache_profile['cache_native_records']
mapping={x['source_path']:x['cache_path'] for x in cache_manifest['files']}
assert len(mapping)==5
expected_runtime=[]
for record in old_runtime:
    current=dict(record)
    if record['kind']=='runtime':current['path']=mapping[record['path']]
    expected_runtime.append(current)
assert inputs['runtime_and_standard']==expected_runtime
assert [x for x in inputs['runtime_and_standard'] if x['kind']=='runtime']==native_map['current']
assert len([x for x in inputs['runtime_and_standard'] if x['kind']!='runtime'])==1471
assert sorted(str(x) for x in runtime.rglob('*') if x.is_file())==sorted(mapping.values())
assert not any(x.is_symlink() for x in runtime.rglob('*'))
assert inputs['runtime_root']==str(runtime) and inputs['standard_runtime_root']==str(standard_runtime)
for x in cache_manifest['files']:
    assert x['binding']==x['source_binding_at_copy']==x['destination_binding_after_copy']
    assert x['source_stat_unchanged'] is True and x['source_stat_before']==x['source_stat_after']
custody=json.loads((root/'INPUT_CUSTODY.json').read_text())
old_rows=[x for x in baseline_inputs['objects'] if x['module']=='P196.Foundations.LychrelDigitSums']
assert len(old_rows)==1 and custody['original_record']==old_rows[0]
assert custody['baseline_input_binding']==pin(root/'baseline/INPUT_BINDINGS.json')
assert len(inputs['objects'])==1 and inputs['objects'][0]==custody['current_record']
foundation=inputs['objects'][0]
assert foundation['module']=='P196.Foundations.LychrelDigitSums' and foundation['binding']==old_rows[0]['binding']
assert foundation['permissions']==old_rows[0]['permissions'] and foundation['binding']['bytes']==13922984
assert foundation['binding']['sha256']=='a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
assert foundation['path']==str(objects/'P196/Foundations/LychrelDigitSums.olean')
assert cache_profile['environment']=={'LEAN_PATH':'<OWNER_EXACT_PROJECT_OBJECT_ROOT>:'+str(standard_runtime/'lean4/lib/lean'),
    'LD_LIBRARY_PATH':str(runtime/'lean4/lib/lean'),'PATH':str(runtime/'lean4/bin')+':/usr/bin:/bin','LEAN_SYSROOT':str(standard_runtime/'lean4')}
assert inputs['search_path']=={'LEAN_PATH':str(objects)+':'+str(standard_runtime/'lean4/lib/lean'),
    'LD_LIBRARY_PATH':str(runtime/'lean4/lib/lean'),'PATH':str(runtime/'lean4/bin')+':/usr/bin:/bin','LEAN_SYSROOT':str(standard_runtime/'lean4')}
found=[str(Path(p)/'P196/Foundations/LychrelDigitSums.olean') for p in inputs['search_path']['LEAN_PATH'].split(':') if (Path(p)/'P196/Foundations/LychrelDigitSums.olean').is_file()]
assert found and found[0]==foundation['path']
prior=Decimal(history['prior_consumed_seconds'])
assert authority['prior_consumed_seconds']==str(prior) and history['cost_reset'] is False
assert authority['separate_phase_b_seconds']==history['separate_phase_b_seconds']=='191.541972642'
assert history['ledgers_not_silently_combined'] is True and history['lower_history_included'] is False and history['original153_history_included'] is False
assert history['new_component_prior_seconds']=='119.071192418' and history['accepted_parent_replays']==0
assert history['previous_column_history_binding']==pin(root/'baseline/PRIOR_ATTEMPT_HISTORY.json')
assert history['previous_column_history']==json.loads((root/'baseline/PRIOR_ATTEMPT_HISTORY.json').read_text())
closed=json.loads((root/'reference/Closed68369/LEAN_VERIFICATION.json').read_text())
closed_binding=json.loads((root/'CLOSED_COLUMN_BINDING.json').read_text())
closed_terminal=json.loads((root/'reference/Closed68369/EXEC_TERMINAL_RECEIPT.json').read_text())
closed_launch=json.loads((root/'reference/Closed68369/EXEC_LAUNCH_RECEIPT.json').read_text())
closed_actual=json.loads((root/'reference/Closed68369/ACTUAL_REVIEW.json').read_text())
assert closed_binding['candidate']['commit']=='f0e5ef6e6f927ab4133bef2faa16da7fc0b7ad63'
assert closed_binding['candidate']['readback']=='f516300b7897285774ddcc4adfd8248edf1150a2'
assert closed_binding['session']==closed_launch['session_id']==closed_actual['session']==68369 and closed_terminal['exit_code']==1
for field,name in [('report_binding','LEAN_VERIFICATION.json'),('terminal_binding','EXEC_TERMINAL_RECEIPT.json'),('launch_binding','EXEC_LAUNCH_RECEIPT.json'),('log_binding','01_compile.log'),('resource_binding','01_compile.resource.json'),('actual_review_binding','ACTUAL_REVIEW.json'),('readback_binding','SOURCE_READBACK.json')]:
    assert closed_binding[field]==pin(root/'reference/Closed68369'/name)
assert closed['status']=='FAILED' and closed['native_processes_started']==1 and len(closed['stages'])==1
assert closed['generated_objects']=={} and closed['components']=={} and closed['accepted_parent_stages_rerun']==0
assert closed['prelaunch_publication']['commit']==closed_actual['enabled']=='d68005f7044473808a9cf6a009db051526dea3b3'
assert closed['prelaunch_publication']['readback']==closed_actual['enabled_readback']=='4fb5837526eea6a5e584091abdc46896ab9bd3b0'
assert closed['input_bindings']==pin(root/'baseline/INPUT_BINDINGS.json')
assert closed['history']==history['previous_column_history']
for key in ['source','audit']:assert closed['sources'][key]['binding']==inputs['sources'][key]['binding']
failed=closed['stages'][0]
assert failed['stage']=='compile' and failed['module']==module=='ThreeTwelveCarryBalanceReturn'
assert failed['returncode']==-9 and failed['timed_out'] is True and failed['object'] is None and failed['query_reports']==[]
assert failed['log_binding']==closed_binding['log_binding'] and (root/'reference/Closed68369/01_compile.log').read_bytes()==b''
assert failed['resource_binding']==closed_binding['resource_binding']
assert failed['resources']=={'memory':[8589934592]*2,'cpu':[60]*2,'stack':[67108864]*2,'file_bytes':[67108864]*2,'affinity':[3]}
assert failed['input_postcheck']=={'input_objects':1,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True}
assert closed['prior_consumed_seconds']==history['previous_column_history']['prior_consumed_seconds']=='1509.3516461689926'
assert sum((Decimal(x['seconds']) for x in closed['stages']),Decimal(0))==Decimal(closed['current_charge_seconds'])
assert Decimal(closed['prior_consumed_seconds'])+Decimal(closed['current_charge_seconds'])==Decimal(closed['all_column50_seconds'])
assert closed['current_charge_seconds']==closed_actual['current_charge_seconds']=='119.071192418'
assert closed['all_column50_seconds']==closed_actual['column_seconds']==closed_binding['new_column_seconds']=='1628.4228385869926'
assert closed_actual['cause']=='UNESTABLISHED'
assert history['closed_supplier_first_attempt']==closed_binding
assert history['previous_disabled_retry_binding']==pin(root/'reference/DisabledRetry00c10/PRIOR_ATTEMPT_HISTORY.json')
assert len(history['additional_column_events'])==1
current_event=history['additional_column_events'][0]
assert history['latest_closed_column_attempt']==current_event
assert current_event['session']==1354 and current_event['repeated'] is False and current_event['ledger']=='column50'
assert current_event['candidate']['commit']=='01d67a533924dd02db02ca66ebe4ce993910696d'
assert current_event['candidate']['readback']=='1cafaf5ab9cb9d3cee684c9614f2cf35cd3f14fa'
assert current_event['report_file']=='reference/ActualFourteen1354/LEAN_VERIFICATION.json'
assert current_event['report_binding']==pin(root/current_event['report_file'])
assert current_event['root_review_binding']==pin(root/'reference/ActualFourteen1354/ROOT_NATIVE_REVIEW.json')
current_report=json.loads((root/current_event['report_file']).read_text())
assert current_report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
assert current_report['source_commit']=='b18ad3a9ccf7c0708169ab38b389fd5ddeca5689'
assert current_report['native_processes_started']==3 and current_report['accepted_parent_stages_rerun']==0
assert [x['stage'] for x in current_report['stages']]==['compile','official_replay','literal_audit']
assert all(x['returncode']==0 and x['timed_out'] is False for x in current_report['stages'])
assert current_report['prior_consumed_seconds']==current_event['prior_column_seconds']==closed['all_column50_seconds']
assert current_report['current_charge_seconds']==current_event['current_seconds']=='45.232407095'
assert sum((Decimal(x['seconds']) for x in current_report['stages']),Decimal(0))==Decimal(current_event['current_seconds'])
assert current_report['all_column50_seconds']==current_event['new_column_seconds']=='1673.6552456819926'
assert history['column_serialization']['closed_report_binding']==current_event['report_binding']
assert history['column_serialization']['closed_session']==1354 and history['column_serialization']['native_started_after_that_report']==0
assert prior==Decimal(closed['all_column50_seconds'])+Decimal(current_event['current_seconds'])==Decimal(current_event['new_column_seconds'])
hosting=json.loads((root/'CURRENT_HOSTING_SCOPE.json').read_text())
assert hosting['source_changes']==hosting['audit_changes']==hosting['accepted_parent_stage_repeats']==0
assert hosting['previous_wall_seconds']==60 and hosting['current_wall_seconds']==limits['wall_seconds']==120
assert hosting['cpu_seconds']==limits['cpu_seconds']==60 and hosting['native_path_changes']==5 and hosting['standard_path_changes']==0
assert hosting['native_cache_manifest_binding']==pin(root/'CACHE_MANIFEST.json')
assert hosting['prior_closed_report_binding']==closed_binding['report_binding'] and hosting['cause']=='UNESTABLISHED'
precheck=check_static()
report={'schema':1,'status':'RUNNING','source_commit':inputs['source_commit'],'source_readback':inputs['source_readback'],
    'input_bindings':pin(root/'INPUT_BINDINGS.json'),'sources':inputs['sources'],'prelaunch_publication':publication,
    'prelaunch_authority':pin(root/'PRELAUNCH_AUTHORITY.json'),'history':history,'search_path':inputs['search_path'],
    'limits':limits,'allowed_cpu_list_before':sorted(os.sched_getaffinity(0)),'input_precheck':precheck,
    'generated_objects':{},'stages':[],'native_processes_started':0,'accepted_parent_stages_rerun':0,
    'prior_consumed_seconds':str(prior),'current_charge_seconds':'0','all_column50_seconds':str(prior),
    'components':{},'canonical_pool_admission':False,'explicit_imports':inputs['explicit_imports'],
    'explicit_project_imports':inputs['explicit_project_imports'],'whole5145_runtime_equivalence_claimed':False,
    'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'}
save()
with (root/'ACTIVATION_CONSUMED.json').open('x') as f:json.dump({'authority':pin(root/'PRELAUNCH_AUTHORITY.json'),'prelaunch':publication['commit']},f)
env=dict(os.environ);env.update(inputs['search_path'])
component_specs=[['ThreeTwelveCarryBalanceReturn','source','audit',['same_three_twelve_low011_high000_return'],['literal_same_three_twelve_low011_high000_return']]]
assert inputs['component_order']==[x[0] for x in component_specs]
stages=[]
for index,(name,source_key,audit_key,endpoints,audit_queries) in enumerate(component_specs):
    first=index*3+1
    stages.extend([
      (f'{first:02d}_compile',name,'compile',[str(lean),*flags,'-o',str(objects/(name+'.olean')),inputs['sources'][source_key]['relative_path']],['P196.Research.'+name+'.'+endpoint for endpoint in endpoints]),
      (f'{first+1:02d}_official_replay',name,'official_replay',[str(checker),name],[]),
      (f'{first+2:02d}_literal_audit',name,'literal_audit',[str(lean),*flags,inputs['sources'][audit_key]['relative_path']],audit_queries)])
current_charge=Decimal(0)
active=None
process=None
try:
    for label,name,kind,command,queries in stages:
        assert authority['task']['expiresAt']>time.time_ns()//1000000, 'Task lease expired before next launch'
        stage_begin=stamp();process=None;code=None
        active={'label':label,'module':name,'stage':kind,'command':command,'stage_begin':stage_begin,
                'charge_applied':False,'launch_started':False,'process_returned':False}
        report['inflight']=active;save()
        check_static();check_generated();static_pre_end=stamp()
        elapsed_pre=Decimal(static_pre_end['monotonic_ns']-stage_begin['monotonic_ns'])/Decimal(1000000000)
        wall=Decimal(120)
        resource_file=root/(label+'.resource.json')
        def setup():
            os.setsid();os.sched_setaffinity(0,{3})
            resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],)*2)
            resource.setrlimit(resource.RLIMIT_CPU,(60,60))
            resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],)*2)
            resource.setrlimit(resource.RLIMIT_FSIZE,(limits['log_bytes'],)*2)
            measured={'memory':list(resource.getrlimit(resource.RLIMIT_AS)),'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),
                'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'file_bytes':list(resource.getrlimit(resource.RLIMIT_FSIZE)),
                'affinity':sorted(os.sched_getaffinity(0))}
            assert measured=={'memory':[8589934592]*2,'cpu':[60]*2,'stack':[67108864]*2,'file_bytes':[67108864]*2,'affinity':[3]}
            with resource_file.open('x') as f:json.dump(measured,f,sort_keys=True)
        log=root/(label+'.log');before=resource.getrusage(resource.RUSAGE_CHILDREN);timed_out=False;cleanup_start=None;cleanup_end=None
        launch_start=stamp()
        active['launch_start']=launch_start;active['launch_started']=True;save()
        with log.open('xb') as out:
            process=subprocess.Popen(command,cwd=source,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=setup)
            report['native_processes_started']+=1;launch_end=stamp();wait_start=stamp()
            active['launch_end']=launch_end;active['pid']=process.pid;save()
            try:code=process.wait(timeout=float(wall));wait_end=stamp()
            except subprocess.TimeoutExpired:
                wait_end=stamp();timed_out=True;cleanup_start=stamp();os.killpg(process.pid,signal.SIGKILL);code=process.wait();cleanup_end=stamp()
        active['process_returned']=True;active['returncode']=code;active['timed_out']=timed_out;active['wait_end']=wait_end;save()
        after=resource.getrusage(resource.RUSAGE_CHILDREN);post_start=stamp();post=check_static();check_generated();query_results=[]
        object_path=objects/(name.replace('.','/')+'.olean');object_binding=pin(object_path) if object_path.exists() else None
        if code==0 and not timed_out:
            if kind=='compile':assert object_binding is not None;report['generated_objects'][name]=object_binding
            else:assert object_binding==report['generated_objects'][name]
            if kind=='official_replay':assert log.read_bytes()==b''
            else:query_results=axiom_reports(log,queries)
        finish=stamp();charge=Decimal(finish['monotonic_ns']-stage_begin['monotonic_ns'])/Decimal(1000000000);current_charge+=charge;active['charge_applied']=True
        record={'label':label,'module':name,'stage':kind,'command':command,'cwd':str(source),'returncode':code,'timed_out':timed_out,
            'wall_wait_limit_seconds':str(wall),'seconds':str(charge),'log':log.name,'log_binding':pin(log),
            'object':object_binding,'resource_file':resource_file.name,'resources':json.loads(resource_file.read_text()),
            'resource_binding':pin(resource_file),'input_postcheck':post,'query_reports':query_results,
            'phase_timestamps':{'stage_begin':stage_begin,'static_precheck_end':static_pre_end,'launch_start':launch_start,'launch_end':launch_end,
                'wait_start':wait_start,'wait_end':wait_end,'timeout_cleanup_start':cleanup_start,'timeout_cleanup_end':cleanup_end,
                'postcheck_start':post_start,'stage_end':finish},
            'wait_seconds':(wait_end['monotonic_ns']-wait_start['monotonic_ns'])/1e9,
            'launch_seconds':(launch_end['monotonic_ns']-launch_start['monotonic_ns'])/1e9,
            'timeout_cleanup_seconds':None if cleanup_start is None else (cleanup_end['monotonic_ns']-cleanup_start['monotonic_ns'])/1e9,
            'child_cpu_delta':{'user_seconds':after.ru_utime-before.ru_utime,'system_seconds':after.ru_stime-before.ru_stime},
            'child_maxrss_cumulative_kib':after.ru_maxrss}
        report['stages'].append(record);report['current_charge_seconds']=str(current_charge)
        report['all_column50_seconds']=str(prior+current_charge)
        report.pop('inflight',None);active=None
        if code!=0 or timed_out:report['status']='FAILED';save();print(json.dumps(record),flush=True);break
        if kind=='literal_audit':report['components'][name]={'status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','object':object_binding}
        save();print(json.dumps(record),flush=True)
    else:
        report['status']='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT';save()
except BaseException as exc:
    if process is not None and process.poll() is None:
        try:os.killpg(process.pid,signal.SIGKILL)
        except ProcessLookupError:pass
        process.wait()
    if active is not None:
        end=stamp();partial=dict(active);partial['stage_end']=end
        if not active['charge_applied']:
            charge=Decimal(end['monotonic_ns']-active['stage_begin']['monotonic_ns'])/Decimal(1000000000);current_charge+=charge
            partial['seconds']=str(charge)
        partial['wrapper_exception']=True
        if process is not None:partial['returncode']=process.returncode
        log_path=root/(active['label']+'.log')
        if log_path.exists():partial['log']=log_path.name;partial['log_binding']=pin(log_path)
        partial['object_exists']=(objects/(active['module'].replace('.','/')+'.olean')).exists()
        report['stages'].append(partial);report.pop('inflight',None)
    report['current_charge_seconds']=str(current_charge);report['all_column50_seconds']=str(prior+current_charge)
    report['status']='WRAPPER_FAILED';report['wrapper_error']={'type':type(exc).__name__,'message':str(exc)};save();raise
print(json.dumps({'status':report['status'],'stage_count':len(report['stages']),'current_charge_seconds':report['current_charge_seconds'],
                  'all_column50_seconds':report['all_column50_seconds'],'P196':'UNDECIDED'}),flush=True)
raise SystemExit(0 if report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' else 1)
