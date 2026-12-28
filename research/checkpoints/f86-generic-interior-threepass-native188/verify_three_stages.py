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
    assert len(inputs['objects'])==41 and len(inputs['runtime_and_standard'])==1476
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
    return {'input_objects':41,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True}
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
snapshot=json.loads((root/'CURRENT_TASK_SNAPSHOT.json').read_text())
assert snapshot['status']=='PASS_CURRENT_ROOT_OFFICIAL_CLAIM'
assert snapshot['task']['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation'
assert snapshot['task']['agentNumber']==516 and snapshot['task']['fence']==7
assert snapshot['task']['status']=='active' and snapshot['task']['owner']=='bowen'
assert authority['task']['status']=='active' and authority['task']['expiresAt']>time.time_ns()//1000000
for key in ['taskId','agentNumber','owner','fence']:assert authority['task'][key]==snapshot['task'][key]
assert authority['task_snapshot_binding']==pin(root/'CURRENT_TASK_SNAPSHOT.json')
assert authority['source_commit']==inputs['source_commit']=='836ce2da35ebc88122910534d07ffbf16e58f54d'
assert authority['source_readback']==inputs['source_readback']=='72fef70f248326d9ee786addb90eaf255a62f8f4'
assert inputs['source_root']=='research/checkpoints/f86-phase-b-fourteen-interior-source178'
assert authority['root_source_review']=='9910c5c4f198de13acf59a3220452782ebe5e04c'
assert authority['root_source_review_readback']=='7601204204235a5c68fedecfc92ff5f5ea1307f8'
assert authority['root_control_review_source']==publication['approved_preparation_commit']
assert re.fullmatch(r'[0-9a-f]{40}',authority['root_control_review_source'])
control_review=json.loads((root/'ROOT_CURRENT_CONTROL_REVIEW.json').read_text())
assert control_review['status']=='PASS_ROOT_CURRENT_CONTROL_REVIEW'
assert control_review['approved_preparation_commit']==publication['approved_preparation_commit']
assert control_review['task_snapshot_binding']==pin(root/'CURRENT_TASK_SNAPSHOT.json')
assert authority['new_processes_allowed']==3 and authority['limits']==limits
assert authority['root_review_complete'] is True and authority['column_ledger_serialization_review_complete'] is True
assert authority['runtime_hosting_review_complete'] is True and authority['wall120_cpu60_review_complete'] is True
assert authority['runtime_cache_manifest_binding']==pin(root/'CACHE_MANIFEST.json')
assert authority['column_ledger_binding']==pin(root/'PRIOR_ATTEMPT_HISTORY.json')
assert publication['status']=='PASS_COMPLETE_PRELAUNCH_READBACK'
for field,name in [["runner","verify_three_stages.py"],["inputs","INPUT_BINDINGS.json"],["authority","PRELAUNCH_AUTHORITY.json"],["history","PRIOR_ATTEMPT_HISTORY.json"],["root_control_review","ROOT_CURRENT_CONTROL_REVIEW.json"],["task_snapshot","CURRENT_TASK_SNAPSHOT.json"],["materialization","PHYSICAL_MATERIALIZATION.json"],["source_scope","SOURCE_SCOPE.json"],["source_review","SOURCE_REVIEW.json"],["source_review_binding","SOURCE_REVIEW_BINDING.json"],["source_review_readback","reference/Peer/SOURCE_READBACK.json"],["generic_interfaces","GENERIC_INTERFACES.json"],["complete_source_types","reference/Source/PUBLIC_TYPES.json"],["closure","reference/Closure/FINAL_DEPENDENCY_INTAKE.json"],["closure_body_bundle","reference/Closure/FINAL_COMPLETE_BODY_INPUT.json"],["selected_inputs","ACCEPTED_OBJECT_SELECTION.json"],["accepted_baseline","reference/Accepted126/INPUT_BINDINGS.json"],["baseline_runtime_inputs","baseline/INPUT_BINDINGS.json"],["runtime_baseline","reference/RuntimeBaseline/INPUT_BINDINGS.json"],["cache_manifest","CACHE_MANIFEST.json"],["cache_profile","ENVIRONMENT_PROFILE.json"],["cache_binding","RUNTIME_CACHE_BINDING.json"],["cache_map","NATIVE_RUNTIME_MAP.json"],["cache_readback","reference/RuntimeCache/SOURCE_READBACK.json"],["root_cache_review","ROOT_CACHE_REVIEW.json"],["base_column_history","reference/SharedColumn/PRIOR_ATTEMPT_HISTORY.json"],["closed_column_report","reference/Closed68369/LEAN_VERIFICATION.json"],["closed_column_binding","CLOSED_COLUMN_BINDING.json"],["closed_column_readback","reference/Closed68369/SOURCE_READBACK.json"],["closure_review","ROOT_CLOSURE_REVIEW.json"],["closure_review_binding","ROOT_CLOSURE_REVIEW_BINDING.json"],["closure_review_readback","reference/ClosurePeer/SOURCE_READBACK.json"]]:
    assert pin(root/name)==publication[field]
assert not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists()
assert 3 in os.sched_getaffinity(0)
materialization=json.loads((root/'PHYSICAL_MATERIALIZATION.json').read_text())
assert materialization['status']=='PASS_COMPLETE_GENERIC41_PHYSICAL_MATERIALIZATION'
assert materialization['object_count']==41 and materialization['source_count']==2 and materialization['native_cache_count']==5
assert materialization['input_binding']==pin(root/'INPUT_BINDINGS.json')
assert materialization['runtime_map_binding']==pin(root/'reference/RuntimeBaseline/INPUT_BINDINGS.json')
assert materialization['cache_survival_verified_after_offline'] is True
assert materialization['native_runs']==materialization['accepted_stage_repeats']==0
source_review=json.loads((root/'SOURCE_REVIEW.json').read_text())
review_binding=json.loads((root/'SOURCE_REVIEW_BINDING.json').read_text())
assert review_binding['review_commit']==authority['root_source_review'] and review_binding['review_readback']==authority['root_source_review_readback']
assert review_binding['review_binding']==pin(root/'SOURCE_REVIEW.json')
assert source_review['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_NATIVE_PENDING'
assert source_review['source']['commit']==inputs['source_commit'] and source_review['source']['root']==inputs['source_root']
assert source_review['readback']['commit']==inputs['source_readback']
assert source_review['public_arities']==[7,25,31,50]
assert source_review['old_suite_runs']==source_review['finite_enumerations']==source_review['native_runs']==0
assert all(x['telescope_exact'] and x['guards_exact'] and x['whole_parent_tail_retained'] for x in source_review['literal_checks'])
module=inputs['module'];assert module=='EightSeventeenFourteenInterior'
assert inputs['component_order']==[module]
assert inputs['explicit_imports']==inputs['explicit_project_imports']==['EightSeventeenFourteenMatchedReturn']
source_text=Path(inputs['sources']['source']['path']).read_text()
audit_text=Path(inputs['sources']['audit']['path']).read_text()
assert re.findall(r'^import\s+(\S+)\s*$',source_text,re.M)==inputs['explicit_imports']
assert re.findall(r'^import\s+(\S+)\s*$',audit_text,re.M)==[module]
interface=json.loads((root/'GENERIC_INTERFACES.json').read_text())
all_types=json.loads((root/'reference/Source/PUBLIC_TYPES.json').read_text())
assert interface['interfaces']==all_types['interfaces'][:3]
assert [x['arity'] for x in interface['interfaces']]==[7,25,31]
assert interface['source']==inputs['sources']['source']['binding'] and interface['audit']==inputs['sources']['audit']['binding']
for item in interface['interfaces']:
    assert item['complete_source_header'] in source_text and item['complete_literal_header'] in audit_text
assert re.findall(r'^#print axioms (\S+)\s*$',source_text,re.M)==[x['name'] for x in interface['interfaces']]
assert re.findall(r'^#print axioms (\S+)\s*$',audit_text,re.M)==['literal_'+x['name'] for x in interface['interfaces']]
assert not (objects/(module+'.olean')).exists()
assert not any(x['module'] in {'SeventeenOneU26OneFourteenMatchedReturn','SeventeenOneU26OneFourteenInterior',module} for x in inputs['objects'])
selection=json.loads((root/'ACCEPTED_OBJECT_SELECTION.json').read_text())
accepted_baseline=json.loads((root/'reference/Accepted126/INPUT_BINDINGS.json').read_text())
assert selection['baseline_binding']==pin(root/'reference/Accepted126/INPUT_BINDINGS.json')
assert selection['object_count']==41 and selection['object_bytes']==84101048
assert len(selection['operations'])==len(inputs['objects'])==41
for current,operation in zip(inputs['objects'],selection['operations']):
    previous=next(x for x in accepted_baseline['objects'] if x['module']==current['module'])
    restored=dict(current);restored['path']=operation['before']
    assert restored==previous and current['path']==operation['after']
    assert current['path']==str(objects/(current['module'].replace('.','/')+'.olean'))
    assert current['binding']==previous['binding'] and current['permissions']==previous['permissions']
closure=json.loads((root/'reference/Closure/FINAL_DEPENDENCY_INTAKE.json').read_text())
assert pin(root/'reference/Closure/FINAL_DEPENDENCY_INTAKE.json')==selection['closure_binding']
assert pin(root/'reference/Closure/FINAL_COMPLETE_BODY_INPUT.json')==selection['complete_saved_body_binding']
assert closure['target_module']==module and closure['target_source_imports']==inputs['explicit_project_imports']
assert closure['project_object_count']==41 and closure['total_project_object_bytes']==84101048
assert set(closure['closed_project_modules'])=={x['module'] for x in inputs['objects']}
assert not closure['unresolved'] and not closure['unresolved_edges'] and not closure['actual_companion_modules_in_closure']
assert closure['source_edits']==closure['native_runs']==closure['author_suites']==closure['historical_source_suites']==0
root_closure=json.loads((root/'ROOT_CLOSURE_REVIEW.json').read_text())
root_closure_binding=json.loads((root/'ROOT_CLOSURE_REVIEW_BINDING.json').read_text())
assert root_closure_binding['commit']=='754c703b33f634f14540da9fc00eb5d3ebff35fa'
assert root_closure_binding['readback']=='906d9c487303df61d194db75daecdf74d78bc4bb'
assert root_closure_binding['review_binding']==pin(root/'ROOT_CLOSURE_REVIEW.json')
assert root_closure_binding['readback_binding']==pin(root/'reference/ClosurePeer/SOURCE_READBACK.json')
assert root_closure['status']=='PASS_CURRENT_GENERIC41_SOURCE_IMPORT_CLOSURE'
assert root_closure['manifest_binding']==pin(root/'reference/Closure/FINAL_DEPENDENCY_INTAKE.json')
assert root_closure['project_object_count']==41 and root_closure['object_bytes']==84101048
assert root_closure['current_passed']+root_closure['inherited_prefix_passed']==210
assert all(x['pass'] for x in root_closure['checks'])
assert root_closure['native_runs']==root_closure['source_changes']==root_closure['accepted_stage_replays']==0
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
runtime_baseline=json.loads((root/'reference/RuntimeBaseline/INPUT_BINDINGS.json').read_text())
assert inputs['runtime_and_standard']==runtime_baseline['runtime_and_standard']
assert inputs['search_path']=={'LEAN_PATH':str(objects)+':'+str(standard_runtime/'lean4/lib/lean'),
    'LD_LIBRARY_PATH':str(runtime/'lean4/lib/lean'),'PATH':str(runtime/'lean4/bin')+':/usr/bin:/bin','LEAN_SYSROOT':str(standard_runtime/'lean4')}
for row in inputs['objects']:
    relative=row['module'].replace('.','/')+'.olean'
    found=[str(Path(p)/relative) for p in inputs['search_path']['LEAN_PATH'].split(':') if (Path(p)/relative).is_file()]
    assert found and found[0]==row['path']
assert history['ledger']=='column50' and history['new_component_prior_seconds']=='0'
assert history['cost_reset'] is False and history['accepted_parent_replays']==0
assert history['lower_history_included'] is False and history['original153_history_included'] is False
assert history['separate_phase_b_seconds']==authority['separate_phase_b_seconds']=='191.541972642'
assert history['base_history_binding']==pin(root/'reference/SharedColumn/PRIOR_ATTEMPT_HISTORY.json')
base_history=json.loads((root/'reference/SharedColumn/PRIOR_ATTEMPT_HISTORY.json').read_text())
assert base_history['prior_consumed_seconds']=='1628.4228385869926'
closed=json.loads((root/'reference/Closed68369/LEAN_VERIFICATION.json').read_text())
closed_binding=json.loads((root/'CLOSED_COLUMN_BINDING.json').read_text())
assert closed_binding['report_binding']==pin(root/'reference/Closed68369/LEAN_VERIFICATION.json')
assert closed['status']=='FAILED' and closed['generated_objects']=={} and closed['native_processes_started']==1
assert closed['all_column50_seconds']==base_history['prior_consumed_seconds']
assert closed['current_charge_seconds']=='119.071192418'
assert base_history['latest_closed_column_attempt']==closed_binding
prior=Decimal(base_history['prior_consumed_seconds'])
for event in history['additional_closed_column_events']:
    event_path=root/event['report_file']
    assert event['report_file'].startswith('reference/SerializedColumn/') and event['report_file'].endswith('.json')
    assert event_path.resolve().is_relative_to((root/'reference/SerializedColumn').resolve())
    assert event['repeated'] is False and event['ledger']=='column50'
    assert pin(event_path)==event['report_binding']
    saved=json.loads(event_path.read_text())
    assert saved['status']!='RUNNING'
    assert Decimal(saved['prior_consumed_seconds'])==prior
    assert saved['current_charge_seconds']==event['current_charge_seconds']
    prior+=Decimal(saved['current_charge_seconds'])
    assert Decimal(saved['all_column50_seconds'])==prior
assert Decimal(history['prior_consumed_seconds'])==prior and Decimal(authority['prior_consumed_seconds'])==prior
assert authority['target_component_first_attempt'] is True and authority['accepted_parent_stage_repeats']==0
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
component_specs=[['EightSeventeenFourteenInterior','source','audit',['same_growing_future_head_ne_fifteen','same_low111_width_extension','same_complete_phase_b_fourteen_interior'],['literal_same_growing_future_head_ne_fifteen','literal_same_low111_width_extension','literal_same_complete_phase_b_fourteen_interior']]]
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
