from pathlib import Path
from decimal import Decimal
import hashlib, json, shlex, stat

ROOT=Path(__file__).resolve().parent
OP=Path('/workspace/scratch/cap-complementary-projection-marker-diagnostic180')
CONTROL=Path('/workspace/scratch/root468-projection-marker-controls181')
MODULE='NormalSixteenHighBoundaryComplementaryEntry'
EXPECTED_OBJECT={'bytes':1081720,'sha256':'f519af1b5877c61d3c931d38b13d1b1fc28f184f3054de607601695d21c801ed','git_blob_sha1':'e6ef32585cc4d24e8722b25aa3fa03b9d0409358','mode':'100644'}
LIMITS={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':2}
RESOURCES={'memory':[8589934592]*2,'cpu':[60]*2,'stack':[67108864]*2,'file_bytes':[67108864]*2,'affinity':[2]}
records=[];files={}
def fp(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def fp_path(path):
    size=path.stat().st_size;s256=hashlib.sha256();s1=hashlib.sha1(b'blob '+str(size).encode()+b'\0')
    with path.open('rb') as stream:
        for block in iter(lambda:stream.read(1048576),b''):s256.update(block);s1.update(block)
    return {'bytes':size,'sha256':s256.hexdigest(),'git_blob_sha1':s1.hexdigest(),'mode':'100644'}
def check(name,passed):
    records.append({'name':name,'pass':bool(passed)})
    if not passed:raise AssertionError(name)
def take(name,path,binding=None):
    path=Path(path);check('regular '+name,stat.S_ISREG(path.lstat().st_mode) and not path.is_symlink())
    b=path.read_bytes();b.decode('utf-8')
    if binding is not None:check('complete binding '+name,fp(b)==binding)
    files[name]=b;return b
def load(name,path,binding=None):return json.loads(take(name,path,binding))
def emit(name,value):files[name]=(json.dumps(value,indent=2)+'\n').encode()
def delta(times,a,b):return Decimal(times[b]['monotonic_ns']-times[a]['monotonic_ns'])/Decimal(1000000000)

def main():
    launch=load('EXEC_LAUNCH_RECEIPT.json',CONTROL/'EXEC_LAUNCH_RECEIPT.json')
    terminal=load('EXEC_TERMINAL_RECEIPT.json',CONTROL/'EXEC_TERMINAL_RECEIPT.json')
    check('exact session37015 launch',launch['response']['session_id']==37015 and launch['response']['chunk_id']=='216aa1')
    check('exact closed terminal',terminal['exit_code']==1 and terminal['chunk_id']=='614e26' and 'session_id' not in terminal)
    expected_words=['python',str(OP/'verify_projection_audit_diagnostic.py'),'>',str(OP/'EXEC_STDOUT.txt'),'2>',str(OP/'EXEC_STDERR.txt')]
    check('exact redirected actual launch command',shlex.split(launch['command'])==expected_words)
    check('actual launcher environment',launch['arguments']['shell']=='/bin/bash' and launch['arguments']['workdir']=='/' and launch['arguments']['login'] is False)
    report=load('LEAN_VERIFICATION.json',OP/'LEAN_VERIFICATION.json')
    check('closed diagnostic failure no admission',report['status']=='DIAGNOSTIC_FAILED' and report['diagnostic_only'] is True and report['component_acceptance'] is False and report['components']=={} and 'inflight' not in report)
    check('sole audit process no compile replay',report['native_processes_started']==1 and len(report['stages'])==1 and report['source_compile_processes_started']==0 and report['official_replay_processes_started']==0 and report['new_objects_created']==0 and report['accepted_parent_stages_rerun']==0)
    inputs=load('INPUT_BINDINGS.json',OP/'INPUT_BINDINGS.json',report['input_bindings'])
    check('exact frozen input map',fp(files['INPUT_BINDINGS.json'])['sha256']=='c60867e868828776432b611eb0cef5c55f94ecbcd640c135b78f86e1ad7cff0d')
    check('unchanged scope counts',len(inputs['objects'])==70 and len(inputs['runtime_and_standard'])==1476 and len(inputs['sources'])==2)
    check('current source audit identities',report['sources']==inputs['sources'] and report['source_commit']==inputs['source_commit']=='c1cca49e9a479dcf31e85f6f8ced37f3ca5159aa' and report['audit_commit']==inputs['audit_commit']=='5919be1c54f4a84ef7ba7be97d54cf7e9889fca4')
    for label,row in inputs['sources'].items():
        take('source/'+row['relative_path'],row['path'],row['binding'])
        check('exact permission '+label,Path(row['path']).stat().st_mode&0o777==row['permissions'])
    effective=inputs['diagnostic_audit']
    take('source/'+effective['relative_path'],effective['path'],effective['binding'])
    check('exact effective audit',effective['binding']['sha256']=='edc8e49464a542ff7b55f47a6a8244de9243929804f7e9ac10c4845bd98b9f67')
    plan=load('MARKER_PLAN.json',OP/'MARKER_PLAN.json',inputs['marker_plan_binding'])
    runtime=load('DIAGNOSTIC_TACTIC_RUNTIME.json',OP/'DIAGNOSTIC_TACTIC_RUNTIME.json',inputs['diagnostic_tactic_runtime']['binding'])
    check('exact canonical and effective plan pins',plan['canonical']==inputs['sources']['audit']['binding'] and plan['effective']==effective['binding'] and plan['whole_stripping_inverse_exact'] is True)
    check('135 ordered markers and no goal mutation',len(plan['markers'])==135 and plan['helper_goal_mutation_calls']==[])
    check('420 existing runtime bindings no extra object',len(runtime['existing_exact_runtime_entries'])==420 and runtime['additional_count']==0 and runtime['additional_runtime_objects']==[])
    check('exact explicit diagnostic imports',runtime['explicit_diagnostic_imports']==['Lean.Elab.Tactic.Basic','Lean.Elab.ElabRules'])
    authority=load('PRELAUNCH_AUTHORITY.json',OP/'PRELAUNCH_AUTHORITY.json',report['prelaunch_authority'])
    publication=load('PRELAUNCH_PUBLICATION.json',OP/'PRELAUNCH_PUBLICATION.json')
    restoration=load('RESTORATION_READBACK.json',OP/'RESTORATION_READBACK.json',report['restoration_readback'])
    history=load('PRIOR_ATTEMPT_HISTORY.json',OP/'PRIOR_ATTEMPT_HISTORY.json')
    activation=load('ACTIVATION_CONSUMED.json',OP/'ACTIVATION_CONSUMED.json')
    take('verify_projection_audit_diagnostic.py',OP/'verify_projection_audit_diagnostic.py')
    check('exact reviewed runner',fp(files['verify_projection_audit_diagnostic.py'])['sha256']=='3c865ca065a090e9b2f23dd99e0b721ab2a38c4ffe1f08389f120a01a9e6f163')
    check('actual enabled pair',publication==report['prelaunch_publication'] and publication['commit']=='87097f9eeadd194947abf4fa9cfbadd327701903' and publication['readback']=='72a621fcab044dd434c11751f2310f2fd9f910cd')
    check('precise Root468 fence2 grant',authority['native_enabled'] is True and authority['agent']==468 and authority['fence']==2 and authority['task']['taskId']=='p196-f86-normal-sixteen-complementary-entry-native' and authority['task']['agentNumber']==468 and authority['task']['owner']=='bowen' and authority['task']['fence']==2 and authority['task']['status']=='active')
    check('one diagnostic only',authority['new_processes_allowed']==1 and authority['source_compile_processes_allowed']==0 and authority['official_replay_processes_allowed']==0 and authority['diagnostic_only'] is True and authority['component_acceptance_allowed'] is False)
    check('exact consumed grant',activation=={'authority':fp(files['PRELAUNCH_AUTHORITY.json']),'prelaunch':publication['commit']})
    for field,name in [('runner','verify_projection_audit_diagnostic.py'),('inputs','INPUT_BINDINGS.json'),('authority','PRELAUNCH_AUTHORITY.json'),('history','PRIOR_ATTEMPT_HISTORY.json'),('restoration','RESTORATION_READBACK.json'),('marker_plan','MARKER_PLAN.json'),('effective_audit','source/'+effective['relative_path']),('diagnostic_tactic_runtime','DIAGNOSTIC_TACTIC_RUNTIME.json')]:
        check('current prelaunch complete binding '+name,publication[field]==fp(files[name]))
    for path in sorted((ROOT/'collector_inputs/root_enabled').iterdir()):take('root_enabled/'+path.name,path)
    side=json.loads(files['root_enabled/SOURCE_READBACK.json'])
    check('immutable actual enabled sidecar',side['candidate']['commit']==publication['commit'])
    for name,binding in side['files'].items():check('complete enabled body '+name,fp(files['root_enabled/'+name])==binding)
    check('current authority equals immutable authority',files['PRELAUNCH_AUTHORITY.json']==files['root_enabled/PRELAUNCH_AUTHORITY.json'])
    check('current restoration equals immutable restoration',files['RESTORATION_READBACK.json']==files['root_enabled/RESTORATION_READBACK.json'])
    review=json.loads(files['root_enabled/ROOT_CURRENT_CONTROL_REVIEW.json'])
    check('Root2175 current review retained',len(review['checks'])==2175 and all(r['pass'] for r in review['checks']))
    stage=report['stages'][0]
    check('current diagnostic timeout only',stage['stage']=='diagnostic_literal_audit' and stage['returncode']==-9 and stage['timed_out'] is True and stage['query_reports']==[])
    command=['/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean','-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false',effective['relative_path']]
    check('exact effective audit command cwd',stage['command']==command and stage['cwd']==str(OP/'source'))
    take(stage['log'],OP/stage['log'],stage['log_binding'])
    take(stage['resource_file'],OP/stage['resource_file'],stage['resource_binding'])
    check('current log empty',files[stage['log']]==b'')
    check('unchanged measured limits',authority['limits']==report['limits']==LIMITS and stage['resources']==json.loads(files[stage['resource_file']])==RESOURCES)
    check('whole current pre post receipts agree',report['input_precheck']==stage['input_postcheck'] and stage['input_postcheck']['exact'] is True and stage['input_postcheck']['input_objects']==70 and stage['input_postcheck']['standard_objects']==1471 and stage['input_postcheck']['runtime_components']==5 and stage['input_postcheck']['diagnostic_import_objects_already_pinned']==420)
    times=stage['phase_timestamps'];launch_ms=times['launch_start']['unix_ns']//1000000
    check('actual launch within current lease',authority['task']['updatedAt']<=launch_ms<authority['task']['expiresAt'])
    order=['stage_begin','static_precheck_end','launch_start','launch_end','wait_start','wait_end','timeout_cleanup_start','timeout_cleanup_end','postcheck_start','stage_end']
    check('complete exact integer phase order',all(times[a]['monotonic_ns']<=times[b]['monotonic_ns'] for a,b in zip(order,order[1:])))
    check('retained exact accounting',report['prior_consumed_seconds']==history['prior_consumed_seconds']=='309.776730902' and stage['seconds']==report['current_charge_seconds']=='95.972662974' and report['all_component_seconds']=='405.749393876' and history['cost_reset'] is False)
    check('exact Decimal component total',Decimal(report['all_component_seconds'])==Decimal(report['prior_consumed_seconds'])+Decimal(report['current_charge_seconds']))
    check('exact complete stage charge',Decimal(stage['seconds'])==delta(times,'stage_begin','stage_end'))
    check('parent cost remains separate',history['parent_high_boundary_seconds_separate']=='155.096689046')
    marker=report['marker_observation']
    check('same complete marker receipt in current stage',marker==stage['marker_observation'])
    check('only wrapper marker observed',marker['complete_labels']==['000_BEFORE_PROCESS'] and marker['last_complete_label']=='000_BEFORE_PROCESS' and len(marker['present_files'])==1 and marker['incomplete_files']==[] and marker['all_complete'] is False)
    check('full expected marker list retained',marker['expected_labels']==[x['label'] for x in plan['markers']])
    marker_dir=OP/'source/projection180_markers'
    check('exact physical marker inventory',[p.name for p in marker_dir.iterdir()]==['000_BEFORE_PROCESS.txt'])
    for item in marker['present_files']:
        path=OP/'source'/item['file'];take('markers/'+Path(item['file']).name,path,item['binding'])
        measured=path.stat()
        check('exact physical marker integer times',measured.st_mtime_ns==item['mtime_ns'] and measured.st_ctime_ns==item['ctime_ns'])
        check('exact marker text mode',files['markers/'+Path(item['file']).name]==(item['label']+'\n').encode() and measured.st_mode&0o777==item['permissions'])
        check('wrapper marker recorded within launch phase',times['launch_start']['unix_ns']<=item['mtime_ns']<=times['launch_end']['unix_ns'])
    object_path=Path(inputs['reused_compiled_object']['path'])
    check('saved object regular',stat.S_ISREG(object_path.lstat().st_mode) and not object_path.is_symlink())
    check('same saved compiled replayed object',fp_path(object_path)==inputs['reused_compiled_object']['binding']==stage['object']==EXPECTED_OBJECT)
    check('saved object unchanged mode',object_path.stat().st_mode&0o777==restoration['reused_object_permissions'])
    check('generated object is only retained old output',report['generated_objects']=={MODULE:EXPECTED_OBJECT} and report['generated_objects_are_reused_prior_outputs'] is True)
    old=load('reference/ORIGINAL_COMPILE_REPLAY_REPORT.json',OP/'reference/FAILED_LEAN_VERIFICATION.json',inputs['saved_report_binding'])
    check('actual original compile replay retained once',len(old['stages'])==3 and [s['returncode'] for s in old['stages']]==[0,0,-9] and old['generated_objects']==report['generated_objects'])
    check('unchanged compiled source',old['sources']['source']['binding']==inputs['sources']['source']['binding'])
    for row in inputs['saved_stage_evidence']:take('original_stages/'+Path(row['path']).name,row['path'],row['binding'])
    for name in ['PROJECTION_AUDIT_FAILURE_REPORT.json','PREVIOUS_DIRECT_AUDIT_REPORT.json','LATEST_MARKER_FAILURE_REPORT.json','LATEST_MARKER_FAILURE_READBACK.json','ROOT_SOURCE_REVIEW.json','ROOT_SOURCE_REVIEW_READBACK.json','LITERAL51_SOURCE_READBACK.json','PROJECTION_FAILURE_TERMINAL.json','PROJECTION_FAILURE_READBACK.json']:
        take('reference/'+name,OP/'reference'/name)
    for field,name in [('latest_audit_failure_report','LATEST_MARKER_FAILURE_REPORT.json'),('previous_direct_audit_report','PREVIOUS_DIRECT_AUDIT_REPORT.json'),('genuine_audit_source_review','ROOT_SOURCE_REVIEW.json'),('projection_failure_report','PROJECTION_AUDIT_FAILURE_REPORT.json')]:
        check('exact immutable prior report '+name,fp(files['reference/'+name])==inputs[field]['binding'])
    check('current canonical failure and original compile separated',report['failed_attempt_commit']==inputs['failed_attempt_commit']=='02b5f08bac832982adb757a1e95fd52607049d35' and report['saved_compile_replay_commit']==inputs['saved_compile_replay_commit']=='436f56062df68f07a19de819b8e057ce29a24ae5')
    for name in ['EXEC_STDOUT.txt','EXEC_STDERR.txt']:take(name,OP/name)
    check('exact empty stderr',files['EXEC_STDERR.txt']==b'')
    stdout=[json.loads(line) for line in files['EXEC_STDOUT.txt'].decode().splitlines()]
    check('whole stdout matches closed stage',len(stdout)==2 and stdout[0]==stage and stdout[1]['status']=='DIAGNOSTIC_FAILED' and stdout[1]['stage_count']==1 and stdout[1]['all_component_seconds']=='405.749393876')
    phases={name:str(delta(times,a,b)) for name,a,b in [('precheck','stage_begin','static_precheck_end'),('launch','launch_start','launch_end'),('wait','wait_start','wait_end'),('timeout_cleanup','timeout_cleanup_start','timeout_cleanup_end'),('postcheck','postcheck_start','stage_end')]}
    phases['unallocated_interphase']=str(Decimal(stage['seconds'])-sum(Decimal(v) for v in phases.values()))
    effective_text=files['source/'+effective['relative_path']].decode()
    first_marker=effective_text.index('#eval IO.FS.writeFile "projection180_markers/001_AFTER_DIAGNOSTIC_IMPORTS.txt"')
    helper_start=effective_text.index('namespace CapProjectionDiagnostic180')
    check('first Lean marker follows all three imports and precedes helper',effective_text[:first_marker].splitlines()==['import NormalSixteenHighBoundaryComplementaryEntry','import Lean.Elab.Tactic.Basic','import Lean.Elab.ElabRules'] and first_marker<helper_start)
    scope={'schema':1,'status':'CLOSED_PROJECTION_MARKER_DIAGNOSTIC_TIMEOUT','session':37015,'wrapper_exit_code':1,'child_returncode':-9,'timed_out':True,'observed_markers':['000_BEFORE_PROCESS'],'queries_completed':0,'source_compile_processes':0,'official_replay_processes':0,'new_objects':0,'component_acceptance':False,'canonical_pool_admission':False,'prior_component_seconds':'309.776730902','current_charge_seconds':'95.972662974','all_component_seconds':'405.749393876','separate_parent_seconds':'155.096689046','proof_location':'UNESTABLISHED','internal_cause':'UNESTABLISHED','P196':'UNDECIDED'}
    emit('FAILURE_SCOPE.json',scope)
    emit('PHASE_AND_OBSERVABILITY.json',{'schema':1,'source':'Exact saved phase timestamps, child resource deltas, effective audit and marker plan only. No additional experiment.','phase_seconds':phases,'complete_stage_seconds':stage['seconds'],'child_cpu_delta_as_recorded':stage['child_cpu_delta'],'child_maxrss_cumulative_kib':stage['child_maxrss_cumulative_kib'],'first_Lean_marker_position':'After the original project import and the two added Lean imports, before marker helper registration.','observed_completion':'Only the wrapper pre-process file marker completed. No Lean command or proof completion is established.','instrumentation_qualification':'The effective audit adds two imports and executes an IO #eval before reaching the helper or literal declarations. This run cannot separate import loading, initial command elaboration/evaluation or earlier frontend work. No causal attribution to those operations is made.','runtime_qualification':'All 420 instrumentation import objects were already in the pinned 1476 map; they are not asserted newly loaded or additional runtime files.','resource_interpretation':'Recorded child CPU is substantially less than the 60-second wait and mostly system time. These observations do not identify an IO, scheduling, memory, import or proof cause. The wrapper timeout and its cleanup are recorded; no textual OOM diagnostic exists.','previous_audits':'The older direct-audit literal51 marker and the canonical projection timeout are distinct executions; neither establishes the current internal location.','canonical_audit_and_source_unchanged':True,'new_native_calls':0})
    emit('SAVED_OBJECT_CUSTODY.json',{'schema':1,'module':MODULE,'object':EXPECTED_OBJECT,'fresh_streaming_hash_exact':True,'original_carrier':{'commit':'436f56062df68f07a19de819b8e057ce29a24ae5','readback':'9d9c33fd645b40711ed5d37b1275bac4b2919e3a','root':'research/checkpoints/f86-complementary-entry-literal-audit-timeout178'},'source_compile_and_official_replay_repeated':False,'component_admitted':False,'new_object':False})
    take('TRANSPORT_OBSERVATIONS.json',ROOT/'collector_inputs/TRANSPORT_OBSERVATIONS.json')
    emit('SAVED_DATA_REVIEW.json',{'schema':1,'status':'PASS_COMPLETE_CLOSED_DIAGNOSTIC_CUSTODY','checks':len(records),'failures':0,'records':records,'native_calls':0,'author_and_historical_suites_replayed':0,'old_physical_runtime_suite_repeated':False,'scope':scope})
    emit('PROVENANCE.json',{'schema':1,'sole_parent':'72a621fcab044dd434c11751f2310f2fd9f910cd','enabled':{'commit':'87097f9eeadd194947abf4fa9cfbadd327701903','readback':'72a621fcab044dd434c11751f2310f2fd9f910cd'},'disabled':{'commit':'405aaf1369ad9e878acfe4412f27a0ca15ca70de','readback':'f4611d6618bfc4a14743ef589f94ffba996ac5b1'},'latest_canonical_failure':{'commit':'02b5f08bac832982adb757a1e95fd52607049d35','readback':'de7d6cd138615547dc1ecc38fa2fde5af782deeb'},'all_original_json_copied_verbatim':True,'operational_directory_unmodified':True,'collector_native_calls':0})
    files['COLLECT_CLOSED_DIAGNOSTIC.py']=Path(__file__).read_bytes()
    emit('FILE_BINDINGS.json',{'schema':1,'files':[{'file':name,**fp(b)} for name,b in sorted(files.items())],'own_file_excluded':True})
    packet=ROOT/'packet';assert not packet.exists();packet.mkdir()
    for name,b in files.items():
        path=packet/name;path.parent.mkdir(parents=True,exist_ok=True)
        with path.open('xb') as out:out.write(b)
        assert fp_path(path)==fp(b),name
    manifest={'schema':1,'status':'PASS_COMPLETE_LOCAL_DIAGNOSTIC_CUSTODY','directory':str(packet),'files':[{'file':name,**fp(b)} for name,b in sorted(files.items())],'checks':len(records),'failures':0,'native_calls':0}
    (ROOT/'PACKET_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps({'status':manifest['status'],'checks':len(records),'files':len(files),'native_calls':0,'all_component_seconds':'405.749393876'}),flush=True)

if __name__=='__main__':
    try:main()
    except BaseException as exc:
        (ROOT/'COLLECTOR_FAILURE.json').write_text(json.dumps({'schema':1,'error':str(exc),'type':type(exc).__name__,'records':records,'native_calls':0},indent=2)+'\n')
        raise
