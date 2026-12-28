from pathlib import Path
from decimal import Decimal
import ast, base64, gzip, hashlib, json, os, re, stat, time
root=Path('/workspace/scratch/audit-phase-b-matched-exit-first-native178-0001')
work=Path('/workspace/scratch/cap-phase-b-matched-exit-checked179')
seed=work/'seed';packet=work/'packet'
packet.mkdir(exist_ok=False)
records=[]
def check(name,ok,detail=None):
    records.append({'name':name,'pass':bool(ok),'detail':detail})
    assert ok,name
def pin_bytes(data):
    return dict(bytes=len(data),sha256=hashlib.sha256(data).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),mode='100644')
def pin_file(path):
    path=Path(path);n=path.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with path.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return dict(bytes=n,sha256=s.hexdigest(),git_blob_sha1=g.hexdigest(),mode='100644')
def emit(name,data):
    p=packet/name;p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('xb') as f:f.write(data)
def emit_json(name,value):emit(name,(json.dumps(value,indent=2,ensure_ascii=False)+'\n').encode())
try:
    if 4 in os.sched_getaffinity(0):os.sched_setaffinity(0,{4})
    immutable=json.loads((seed/'IMMUTABLE_BINDINGS.json').read_text())
    report=json.loads((root/'LEAN_VERIFICATION.json').read_text())
    inputs=json.loads((root/'INPUT_BINDINGS.json').read_text())
    authority=json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text())
    publication=json.loads((root/'PRELAUNCH_PUBLICATION.json').read_text())
    history=json.loads((root/'PRIOR_ATTEMPT_HISTORY.json').read_text())
    activation=json.loads((root/'ACTIVATION_CONSUMED.json').read_text())
    terminal_path=Path('/workspace/scratch/root468-matched-native-controls179/EXEC_TERMINAL_RECEIPT.json')
    terminal=json.loads(terminal_path.read_text())
    peer=json.loads((seed/'ROOT_SOURCE_REVIEW.json').read_text())
    interface=json.loads((seed/'PUBLIC_NATIVE_INTERFACES.json').read_text())
    expected_limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3}
    expected_resources={'memory':[8589934592]*2,'cpu':[60]*2,'stack':[67108864]*2,'file_bytes':[67108864]*2,'affinity':[3]}
    expected_post={'input_objects':123,'standard_objects':1471,'runtime_components':5,'source_files':4,'exact':True}
    check('closed_actual_session',terminal['closed'] is True and terminal['session_id']==11019 and terminal['launch']['session_id']==11019 and terminal['terminal']['exit_code']==0 and terminal['terminal_whole_tool_response'] is True)
    check('actual_redirected_command',terminal['command']=='python '+str(root/'verify_six_stages.py')+' > '+str(root/'EXEC_STDOUT.txt')+' 2> '+str(root/'EXEC_STDERR.txt'))
    check('terminal_six_pass',report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and report['native_processes_started']==6 and len(report['stages'])==6)
    check('two_outputs_zero_parent_reruns',len(report['generated_objects'])==2 and report['accepted_parent_stages_rerun']==0)
    check('no_inflight',not report.get('inflight') and 'wrapper_error' not in report)
    check('correct_source_candidate',report['source_commit']==inputs['source_commit']==authority['source_commit']==immutable['source_commit']=='f184b76f9ed796b56773452606522f5068ad0f80' and report['source_readback']==immutable['source_readback'])
    check('exact_enabled_pair',publication['status']=='PASS_COMPLETE_PRELAUNCH_READBACK' and publication['commit']==immutable['enabled_commit'] and publication['readback_commit']==immutable['enabled_readback'])
    check('sole_publication_parent',immutable['sole_parent_raw']['sha']==immutable['enabled_readback'] and [x['sha'] for x in immutable['sole_parent_raw']['parents']]==[immutable['enabled_commit']])
    check('current_root_tuple',authority['agent']==468 and authority['fence']==5 and authority['task']['agentNumber']==468 and authority['task']['owner']=='bowen' and authority['task']['fence']==5 and authority['task']['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation' and authority['task']['status']=='active')
    check('actual_six_stage_grant',authority['native_enabled'] is True and authority['root_review_complete'] is True and authority['new_processes_allowed']==6 and authority['accepted_parent_stages_allowed']==0)
    check('limits_bound',report['limits']==authority['limits']==expected_limits)
    check('activation_consumed_once',activation['authority']==pin_file(root/'PRELAUNCH_AUTHORITY.json') and activation['prelaunch']==publication['commit'])
    check('whole_peer_main',pin_file(seed/'ROOT_SOURCE_REVIEW.json')==immutable['peer'])
    check('whole_peer_readback',pin_file(seed/'ROOT_SOURCE_REVIEW_READBACK.json')==immutable['peer_readback'])
    check('genuine_peer_current_source',peer['candidate']==report['source_commit'] and peer['readback']==report['source_readback'] and peer['status']=='PASS_SOURCE_ONLY_INTEGRATION_REVIEW')
    check('actual_peer_identity',authority['root_source_review']=='8a7dda8189ce16fc2104a1cb7affa7a9e96dd1e8' and authority['root_source_review_readback']=='3d1fb9ce77294e76dc090eef6bbd2f88355b7306')
    for key,name in [('runner','verify_six_stages.py'),('inputs','INPUT_BINDINGS.json'),('authority','PRELAUNCH_AUTHORITY.json'),('history','PRIOR_ATTEMPT_HISTORY.json')]:
        binding=pin_file(root/name)
        check('whole_enabled_'+key,binding==publication[key]==immutable['enabled_files'][name])
    check('report_complete_input_binding',report['input_bindings']==pin_file(root/'INPUT_BINDINGS.json'))
    check('report_actual_authority',report['prelaunch_authority']==pin_file(root/'PRELAUNCH_AUTHORITY.json'))
    check('report_original_history',report['history']==history and history['cost_reset'] is False)
    check('root_review_whole_binding',pin_file(seed/'ROOT_CURRENT_CONTROL_REVIEW.json')==authority['root_control_review']==immutable['enabled_files']['ROOT_CURRENT_CONTROL_REVIEW.json'])
    check('enabled_sidecar_whole_binding',pin_file(seed/'ENABLED_SOURCE_READBACK.json')==immutable['enabled_files']['ENABLED_SOURCE_READBACK.json'])
    runner_text=(root/'verify_six_stages.py').read_text()
    syntax=ast.parse(runner_text)
    specs=ast.literal_eval(next(n.value for n in syntax.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='component_specs' for t in n.targets)))
    check('exact_component_order',inputs['component_order']==[x[0] for x in specs]==['EightSeventeenMatchedExitConnection','SeventeenOneU26OneMatchedExitConnection'])
    check('three_public_endpoints',sum(len(x[3]) for x in specs)==3 and sum(len(x[4]) for x in specs)==3)
    check('current_source_map',report['sources']==inputs['sources'])
    for key,item in inputs['sources'].items():
        data=Path(item['path']).read_bytes();binding=pin_bytes(data)
        check('whole_frozen_'+key,binding==item['binding']==immutable['source_files'][item['relative_path']])
        check('source_mode_'+key,Path(item['path']).stat().st_mode&0o777==item['permissions'])
        emit('source/'+item['relative_path'],data)
    for current in interface:
        if current['name'].startswith('literal_'):continue
        old=next(x for x in peer['interfaces'] if x['name']==current['name'])
        check('source_public_arity_'+current['name'],current['arity']==old['arity'])
        check('source_public_trimmed_telescope_'+current['name'],current['trimmed_telescope']==old['telescope_binding'])
        check('source_public_conclusion_'+current['name'],current['conclusion']==old['conclusion_binding'])
    check('source_and_literal_arities',[x['arity'] for x in interface]==[19,31,19,31,50,50])
    physical_begin=time.monotonic_ns()
    for group,rows in [('objects',inputs['objects']),('runtime',inputs['runtime_and_standard'])]:
        for item in rows:
            path=Path(item['path']);assert stat.S_ISREG(path.lstat().st_mode),str(path)
            binding=item['binding'] if group=='objects' else {k:item[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
            assert pin_file(path)==binding and path.stat().st_mode&0o777==item['permissions'],str(path)
        check('current_physical_'+group,len(rows)==(123 if group=='objects' else 1476),{'count':len(rows),'all_bytes_and_modes_exact':True})
    physical_seconds=Decimal(time.monotonic_ns()-physical_begin)/Decimal(1000000000)
    check('precheck_complete',report['input_precheck']==expected_post)
    expected_stages=[]
    flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
    lean='/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean'
    checker='/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker'
    for index,(module,source_key,audit_key,endpoints,queries) in enumerate(specs):
        first=index*3+1
        expected_stages.extend([
            (f'{first:02d}_compile',module,'compile',[lean,*flags,'-o',str(root/'objects'/(module+'.olean')),inputs['sources'][source_key]['relative_path']],['P196.Research.'+module+'.'+x for x in endpoints]),
            (f'{first+1:02d}_official_replay',module,'official_replay',[checker,module],[]),
            (f'{first+2:02d}_literal_audit',module,'literal_audit',[lean,*flags,inputs['sources'][audit_key]['relative_path']],queries)])
    query_count=0;lease_expiry=authority['task']['expiresAt']*1000000
    for n,(stage,wanted) in enumerate(zip(report['stages'],expected_stages),1):
        label,module,kind,command,queries=wanted
        check(f'stage{n}_identity',stage['label']==label and stage['module']==module and stage['stage']==kind)
        check(f'stage{n}_frozen_command',stage['command']==command and stage['cwd']==str(root/'source'))
        check(f'stage{n}_pass',stage['returncode']==0 and stage['timed_out'] is False)
        check(f'stage{n}_one_object',stage['object']==report['generated_objects'][module])
        check(f'stage{n}_postcheck',stage['input_postcheck']==expected_post)
        log=(root/stage['log']).read_bytes();resource=(root/stage['resource_file']).read_bytes()
        check(f'stage{n}_whole_log',pin_bytes(log)==stage['log_binding'])
        check(f'stage{n}_whole_resources',pin_bytes(resource)==stage['resource_binding'] and json.loads(resource)==stage['resources']==expected_resources)
        check(f'stage{n}_wall_limit',stage['wall_wait_limit_seconds']=='60' and stage['wait_seconds']<=60)
        stamps=stage['phase_timestamps'];order=['stage_begin','static_precheck_end','launch_start','launch_end','wait_start','wait_end','postcheck_start','stage_end']
        ns=[stamps[x]['monotonic_ns'] for x in order]
        check(f'stage{n}_ordered_timestamps',ns==sorted(ns) and stamps['timeout_cleanup_start'] is None and stamps['timeout_cleanup_end'] is None)
        check(f'stage{n}_exact_charge',Decimal(stamps['stage_end']['monotonic_ns']-stamps['stage_begin']['monotonic_ns'])/Decimal(1000000000)==Decimal(stage['seconds']))
        check(f'stage{n}_live_f5',stamps['launch_start']['unix_ns']<lease_expiry and stamps['stage_end']['unix_ns']<lease_expiry)
        check(f'stage{n}_cpu_metrics',stage['child_cpu_delta']['user_seconds']>=0 and stage['child_cpu_delta']['system_seconds']>=0)
        parsed=[]
        if kind=='official_replay':
            check(f'stage{n}_empty_official_replay',log==b'' and stage['query_reports']==[])
        else:
            body=log.decode();position=0
            for query in queries:
                match=re.compile("'"+re.escape(query)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*").match(body,position)
                check(f'stage{n}_complete_query_{query}',match is not None)
                axioms={x.strip() for x in (match.group(1) or '').split(',') if x.strip()}
                check(f'stage{n}_standard_axioms_{query}',axioms<={'propext','Classical.choice','Quot.sound'} and 'sorryAx' not in body)
                parsed.append({'name':query,'axioms':sorted(axioms)});position=match.end();query_count+=1
            check(f'stage{n}_whole_parser_consumption',position==len(body) and parsed==stage['query_reports'])
        emit(stage['log'],log);emit(stage['resource_file'],resource)
    check('six_exact_axiom_reports',query_count==6)
    check('exact_current_cost',sum(Decimal(s['seconds']) for s in report['stages'])==Decimal(report['current_charge_seconds'])==Decimal('117.242050947'))
    check('exact_column_history',Decimal(history['prior_consumed_seconds'])==Decimal(report['prior_consumed_seconds'])==Decimal('1167.6966750469926') and Decimal(report['prior_consumed_seconds'])+Decimal(report['current_charge_seconds'])==Decimal(report['all_column50_seconds'])==Decimal('1284.9387259939926'))
    check('separate_phase_b_ledger',history['separate_phase_b_seconds']=='191.541972642' and history['ledgers_not_silently_combined'] is True)
    stdout=(root/'EXEC_STDOUT.txt').read_bytes();stderr=(root/'EXEC_STDERR.txt').read_bytes();outrows=[json.loads(x) for x in stdout.decode().splitlines()]
    check('whole_stdout_stage_records',len(outrows)==7 and outrows[:6]==report['stages'])
    check('whole_stdout_terminal_summary',outrows[-1]=={'status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','stage_count':6,'current_charge_seconds':'117.242050947','all_column50_seconds':'1284.9387259939926','P196':'UNDECIDED'} and stderr==b'')
    check('conditional_scope_only',report['canonical_pool_admission'] is False and report['full_original196_endpoint_compiled'] is False and report['P196']=='UNDECIDED')
    object_records={}
    for module,expected in report['generated_objects'].items():
        raw=(root/'objects'/(module+'.olean')).read_bytes()
        check('whole_native_object_'+module,pin_bytes(raw)==expected)
        compressed=gzip.compress(raw,compresslevel=9,mtime=0);encoded=base64.b64encode(compressed).decode('ascii');segments=[]
        for index,start in enumerate(range(0,len(encoded),60000)):
            name=f'objects/{module}/part-{index+1:04d}.txt';body=encoded[start:start+60000].encode('ascii');emit(name,body)
            segments.append({'path':name,**pin_bytes(body)})
        decoded=gzip.decompress(base64.b64decode(''.join((packet/x['path']).read_text() for x in segments),validate=True))
        check('complete_ordered_object_roundtrip_'+module,decoded==raw and pin_bytes(decoded)==expected)
        object_records[module]={'raw_object':expected,'compressed':pin_bytes(compressed),'encoding':'gzip+base64','gzip_mtime':0,'segment_characters':60000,'segments':segments,'exact_roundtrip':True}
    for name in ['LEAN_VERIFICATION.json','ACTIVATION_CONSUMED.json','PRELAUNCH_PUBLICATION.json','PRELAUNCH_AUTHORITY.json','PRIOR_ATTEMPT_HISTORY.json','INPUT_BINDINGS.json','verify_six_stages.py','EXEC_STDOUT.txt','EXEC_STDERR.txt','CURRENT_SOURCE_AUDIT_INTERFACE.json','CURRENT_DEPENDENCY_RESOLUTION.json']:
        emit(name,(root/name).read_bytes())
    emit('EXEC_TERMINAL_RECEIPT.json',terminal_path.read_bytes())
    for name in ['IMMUTABLE_BINDINGS.json','PUBLIC_NATIVE_INTERFACES.json','ROOT_SOURCE_REVIEW.json','ROOT_SOURCE_REVIEW_READBACK.json','ENABLED_SOURCE_READBACK.json','ROOT_CONTROL_SELECTOR_CORRECTION.json','ROOT_CURRENT_CONTROL_REVIEW.json','TELESCOPE_SELECTOR_QUALIFICATION.json']:
        emit('provenance/'+name,(seed/name).read_bytes())
    emit('PRESERVE_CHECKED.py',Path(__file__).read_bytes())
    emit_json('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip+base64','objects':object_records})
    scope={'schema':1,'status':'CHECKED_CONDITIONAL_SAME_J_MATCHED_EXIT_ATTACHMENT','session':11019,'source_commit':report['source_commit'],'source_readback':report['source_readback'],'genuine_source_review':'8a7dda8189ce16fc2104a1cb7affa7a9e96dd1e8','genuine_source_review_readback':'3d1fb9ce77294e76dc090eef6bbd2f88355b7306','enabled':publication['commit'],'enabled_readback':publication['readback_commit'],'public_arities':[19,31,50],'same_selected_j_and_ancestors_preserved':True,'whole_parent_retained':True,'retained_leading_guards':12,'retained_later_guards':5,'all_matched_lower_upper_successor_alternatives_retained':True,'objects':report['generated_objects'],'source_compile_official_replay_literal_audit_each_once_per_module':True,'canonical_pool_admission':False,'full_original196_endpoint_compiled':False,'original_universal_closures':0,'current_charge_seconds':'117.242050947','prior_column_seconds':'1167.6966750469926','all_column50_seconds':'1284.9387259939926','separate_phase_b_seconds':'191.541972642','accepted_parent_stages_rerun':0,'P196':'UNDECIDED'}
    emit_json('CHECKED_SCOPE.json',scope)
    review={'schema':1,'status':'PASS_INDEPENDENT_SAVED_SIX_STAGE_EVIDENCE_REVIEW','reviewer':'cap_continuation','execution_owner':'Root468','source_author':'audit_existing','independence_qualification':'Reviewer authored prior parent controls and its output/source review. This current review independently binds the actual frozen matched-exit commands, source/literal identities, live f5 grant, six saved stages/logs/resources and objects. It does not repeat the source author suite, previous peer review or native execution.','checks':records,'check_count':len(records),'failed_count':0,'current_physical_readback_seconds':str(physical_seconds),'all123_inputs_1476_runtime_4_sources_exact':True,'source_public_arities':[19,31,50],'literal_public_arities':[19,31,50],'complete_axiom_reports':6,'official_default_replay_empty_logs':2,'two_ordered_object_roundtrips':True,'complete_terminal_receipt':pin_file(terminal_path),'prior_costs_preserved':True,'new_native_processes':0,'historical_author_suites_rerun':0,'canonical_pool_admission':False,'scope':scope}
    emit_json('INDEPENDENT_ACTUAL_REVIEW.json',review)
    manifest={str(p.relative_to(packet)):pin_file(p) for p in sorted(packet.rglob('*')) if p.is_file()}
    (work/'PACKET_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps({'status':review['status'],'checks':len(records),'files':len(manifest),'objects':report['generated_objects'],'current_charge_seconds':report['current_charge_seconds'],'all_column50_seconds':report['all_column50_seconds'],'new_native_processes':0}))
except BaseException as error:
    (work/'PRESERVATION_FAILURE.json').write_text(json.dumps({'status':'DATA_PRESERVATION_FAILED','error':{'type':type(error).__name__,'message':str(error)},'checks':records,'new_native_processes':0},indent=2)+'\n')
    raise
