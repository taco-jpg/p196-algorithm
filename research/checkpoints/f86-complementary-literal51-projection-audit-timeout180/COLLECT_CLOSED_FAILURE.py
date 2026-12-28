from pathlib import Path
from decimal import Decimal
import hashlib, json, shlex, stat

ROOT=Path(__file__).resolve().parent
OP=Path('/workspace/scratch/cap-complementary-literal51-projection-audit-only180')
TERMINAL=Path('/workspace/scratch/root468-projection-controls180/EXEC_TERMINAL_RECEIPT.json')
MODULE='NormalSixteenHighBoundaryComplementaryEntry'
EXPECTED_OBJECT={'bytes':1081720,'sha256':'f519af1b5877c61d3c931d38b13d1b1fc28f184f3054de607601695d21c801ed','git_blob_sha1':'e6ef32585cc4d24e8722b25aa3fa03b9d0409358','mode':'100644'}
EXPECTED_RESOURCES={'memory':[8589934592]*2,'cpu':[60]*2,'stack':[67108864]*2,'file_bytes':[67108864]*2,'affinity':[2]}
records=[]
files={}
def fp(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def check(name,passed):
    records.append({'name':name,'pass':bool(passed)})
    if not passed: raise AssertionError(name)
def take(name,path,binding=None):
    path=Path(path)
    check('regular '+name,stat.S_ISREG(path.lstat().st_mode))
    b=path.read_bytes();b.decode('utf-8')
    if binding is not None:check('complete binding '+name,fp(b)==binding)
    files[name]=b
    return b
def load(name,path,binding=None):return json.loads(take(name,path,binding))
def emit(name,value):files[name]=(json.dumps(value,indent=2)+'\n').encode()

def main():
    terminal=load('EXEC_TERMINAL_RECEIPT.json',TERMINAL)
    check('actual launch session90361',terminal['launch']['session_id']==90361)
    check('actual closed wrapper exit1',terminal['terminal']['exit_code']==1 and 'session_id' not in terminal['terminal'])
    check('no native repeat',terminal['native_repeated'] is False)
    words=shlex.split(terminal['command'])
    check('exact redirected closed runner',words==['python',str(OP/'verify_literal_audit_only.py'),'>',str(OP/'EXEC_STDOUT.txt'),'2>',str(OP/'EXEC_STDERR.txt')])
    report=load('LEAN_VERIFICATION.json',OP/'LEAN_VERIFICATION.json',terminal['report_binding'])
    check('failed terminal report',report['status']=='FAILED' and 'inflight' not in report and report['components']=={})
    check('one actual audit',report['native_processes_started']==1 and len(report['stages'])==1)
    check('source replay and new objects zero',report['source_compile_processes_started']==0 and report['official_replay_processes_started']==0 and report['new_objects_created']==0 and report['accepted_parent_stages_rerun']==0)
    inputs=load('INPUT_BINDINGS.json',OP/'INPUT_BINDINGS.json',report['input_bindings'])
    check('exact reviewed input map',fp(files['INPUT_BINDINGS.json'])['sha256']=='df090cf261ca17f02dc751d3c3308df872663a91344e12dde913ea1153297458')
    check('whole current map counts',len(inputs['objects'])==70 and len(inputs['runtime_and_standard'])==1476 and len(inputs['sources'])==2)
    check('source pair exact',report['sources']==inputs['sources'] and report['source_commit']==inputs['source_commit']=='c1cca49e9a479dcf31e85f6f8ced37f3ca5159aa' and report['audit_commit']==inputs['audit_commit']=='5919be1c54f4a84ef7ba7be97d54cf7e9889fca4')
    for label,row in inputs['sources'].items():
        take('source/'+row['relative_path'],row['path'],row['binding'])
        check('source permission '+label,Path(row['path']).stat().st_mode&0o777==row['permissions'])
    check('source mathematically unchanged',inputs['sources']['source']['binding']['sha256']=='2c87641a552a43334f43aecc0e41ade4ec5e75c3dc7c690fd97737dd699f5923')
    check('current projection audit exact',inputs['sources']['audit']['binding']['sha256']=='e429b14686d3cde7327265e761d1d269771c3cb9094cb387aad0afe671309c46')
    authority=load('PRELAUNCH_AUTHORITY.json',OP/'PRELAUNCH_AUTHORITY.json',report['prelaunch_authority'])
    publication=load('PRELAUNCH_PUBLICATION.json',OP/'PRELAUNCH_PUBLICATION.json')
    restoration=load('RESTORATION_READBACK.json',OP/'RESTORATION_READBACK.json',report['restoration_readback'])
    history=load('PRIOR_ATTEMPT_HISTORY.json',OP/'PRIOR_ATTEMPT_HISTORY.json')
    activation=load('ACTIVATION_CONSUMED.json',OP/'ACTIVATION_CONSUMED.json')
    take('verify_literal_audit_only.py',OP/'verify_literal_audit_only.py')
    check('exact reviewed runner',fp(files['verify_literal_audit_only.py'])['sha256']=='97452102bc8fd47a7e16ec8fb0d0ffe0a893d2874be27406456bea2136f8bf18')
    check('exact actual publication',publication==report['prelaunch_publication'] and publication['commit']=='045dff1d9617d9cd1bd8e3923289095fd40ac358' and publication['readback']=='f7037b9ca6b133e440716b0b468ac591564340bc')
    check('precise active Root task',authority['native_enabled'] is True and authority['agent']==468 and authority['fence']==2 and authority['task']['taskId']=='p196-f86-normal-sixteen-complementary-entry-native' and authority['task']['agentNumber']==468 and authority['task']['owner']=='bowen' and authority['task']['fence']==2 and authority['task']['status']=='active')
    check('one audit authority only',authority['new_processes_allowed']==1 and authority['source_compile_processes_allowed']==0 and authority['official_replay_processes_allowed']==0 and authority['root_review_complete'] is True)
    check('consumed exact grant',activation=={'authority':fp(files['PRELAUNCH_AUTHORITY.json']),'prelaunch':publication['commit']})
    for field,name in [('runner','verify_literal_audit_only.py'),('inputs','INPUT_BINDINGS.json'),('authority','PRELAUNCH_AUTHORITY.json'),('history','PRIOR_ATTEMPT_HISTORY.json'),('restoration','RESTORATION_READBACK.json')]:
        check('prelaunch whole binding '+name,publication[field]==fp(files[name]))
    for path in sorted((ROOT/'collector_inputs/root_enabled').iterdir()):take('root_enabled/'+path.name,path)
    side=json.loads(files['root_enabled/SOURCE_READBACK.json'])
    check('immutable enabled sidecar',side['candidate']['commit']==publication['commit'])
    for name,binding in side['files'].items():check('whole enabled body '+name,fp(files['root_enabled/'+name])==binding)
    check('actual immutable authority unchanged',files['PRELAUNCH_AUTHORITY.json']==files['root_enabled/PRELAUNCH_AUTHORITY.json'])
    check('actual immutable restoration unchanged',files['RESTORATION_READBACK.json']==files['root_enabled/RESTORATION_READBACK.json'])
    root_review=json.loads(files['root_enabled/ROOT_CURRENT_CONTROL_REVIEW.json'])
    check('Root1595 review retained',root_review['status']=='PASS_ROOT_CURRENT_CONTROL_REVIEW' and len(root_review['checks'])==1595 and all(x['pass'] for x in root_review['checks']))
    check('exact authority measured limits',authority['limits']==report['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':2})
    stage=report['stages'][0]
    check('current actual failure only',stage['stage']=='literal_audit' and stage['returncode']==-9 and stage['timed_out'] is True and stage['query_reports']==[])
    expected_command=['/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean','-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false',MODULE+'Audit.lean']
    check('actual canonical audit command',stage['command']==expected_command and stage['cwd']==str(OP/'source'))
    take('01_literal_audit_continuation.log',OP/stage['log'],stage['log_binding'])
    take('01_literal_audit_continuation.resource.json',OP/stage['resource_file'],stage['resource_binding'])
    check('empty exact current log',files['01_literal_audit_continuation.log']==b'')
    check('actual measured child limits',json.loads(files['01_literal_audit_continuation.resource.json'])==stage['resources']==EXPECTED_RESOURCES)
    check('saved current complete pre/post checks',report['input_precheck']==stage['input_postcheck'] and stage['input_postcheck']['exact'] is True and stage['input_postcheck']['input_objects']==70 and stage['input_postcheck']['standard_objects']==1471 and stage['input_postcheck']['runtime_components']==5 and stage['input_postcheck']['source_files']==2)
    times=stage['phase_timestamps']; launch_ms=times['launch_start']['unix_ns']//1000000
    check('actual launch within task lease',authority['task']['updatedAt']<=launch_ms<authority['task']['expiresAt'])
    order=['stage_begin','static_precheck_end','launch_start','launch_end','wait_start','wait_end','timeout_cleanup_start','timeout_cleanup_end','postcheck_start','stage_end']
    check('full exact integer timestamp ordering',all(times[a]['monotonic_ns']<=times[b]['monotonic_ns'] for a,b in zip(order,order[1:])))
    check('all failure accounting retained',report['prior_consumed_seconds']==history['prior_consumed_seconds']=='237.226625980' and stage['seconds']==report['current_charge_seconds']=='72.550104922' and report['all_component_seconds']=='309.776730902' and history['cost_reset'] is False)
    check('exact Decimal total',Decimal(report['all_component_seconds'])==Decimal(report['prior_consumed_seconds'])+Decimal(report['current_charge_seconds']))
    check('exact stage time charge',Decimal(stage['seconds'])==Decimal(times['stage_end']['monotonic_ns']-times['stage_begin']['monotonic_ns'])/Decimal(1000000000))
    check('parent history separate',history['parent_high_boundary_seconds_separate']=='155.096689046')
    object_path=Path(inputs['reused_compiled_object']['path'])
    check('saved object regular',stat.S_ISREG(object_path.lstat().st_mode))
    check('same complete original object',fp(object_path.read_bytes())==inputs['reused_compiled_object']['binding']==stage['object']==EXPECTED_OBJECT)
    check('same object permission',object_path.stat().st_mode&0o777==restoration['reused_object_permissions'])
    check('no new output object',report['generated_objects']=={MODULE:EXPECTED_OBJECT} and report['generated_objects_are_reused_prior_outputs'] is True)
    old=load('reference/ORIGINAL_COMPILE_REPLAY_REPORT.json',OP/'reference/FAILED_LEAN_VERIFICATION.json',inputs['saved_report_binding'])
    check('original compiled replayed output retained',old['status']=='FAILED' and len(old['stages'])==3 and old['generated_objects']==report['generated_objects'] and [s['returncode'] for s in old['stages']]==[0,0,-9])
    check('original source same',old['sources']['source']['binding']==inputs['sources']['source']['binding'])
    for row in inputs['saved_stage_evidence']:take('original_stages/'+Path(row['path']).name,row['path'],row['binding'])
    for name in ['PREVIOUS_DIRECT_AUDIT_REPORT.json','LATEST_MARKER_FAILURE_REPORT.json','LATEST_MARKER_FAILURE_READBACK.json','ROOT_SOURCE_REVIEW.json','ROOT_SOURCE_REVIEW_READBACK.json','LITERAL51_SOURCE_READBACK.json']:take('reference/'+name,OP/'reference'/name)
    for field,name in [('latest_audit_failure_report','LATEST_MARKER_FAILURE_REPORT.json'),('previous_direct_audit_report','PREVIOUS_DIRECT_AUDIT_REPORT.json'),('genuine_audit_source_review','ROOT_SOURCE_REVIEW.json')]:check('current frozen prior receipt '+name,fp(files['reference/'+name])==inputs[field]['binding'])
    check('separate saved compile replay identity',report['saved_compile_replay_commit']==inputs['saved_compile_replay_commit']=='436f56062df68f07a19de819b8e057ce29a24ae5' and report['failed_attempt_commit']==inputs['failed_attempt_commit']=='beb74de5675d3db4c9a0562853e589d3b7964741')
    for name in ['EXEC_STDOUT.txt','EXEC_STDERR.txt']:take(name,OP/name)
    check('stderr exact empty',files['EXEC_STDERR.txt']==b'')
    stdout=[json.loads(line) for line in files['EXEC_STDOUT.txt'].decode().splitlines()]
    check('whole stdout agrees with report',len(stdout)==2 and stdout[0]==stage and stdout[1]['status']=='FAILED' and stdout[1]['stage_count']==1 and stdout[1]['all_component_seconds']=='309.776730902')
    scope={'schema':1,'status':'CLOSED_CANONICAL_PROJECTION_AUDIT_TIMEOUT','session':90361,'wrapper_exit_code':1,'audit_returncode':-9,'audit_timed_out':True,'queries_completed':0,'log_empty':True,'source_compile_processes':0,'official_replay_processes':0,'new_objects':0,'component_acceptance':False,'canonical_pool_admission':False,'full_original196_endpoint_compiled':False,'prior_component_seconds':'237.226625980','current_charge_seconds':'72.550104922','all_component_seconds':'309.776730902','separate_parent_seconds':'155.096689046','cause':'UNESTABLISHED','unfinished_declaration_or_tactic_for_this_projection_audit':'UNESTABLISHED','older_marker_does_not_localize_this_new_audit':True,'P196':'UNDECIDED'}
    emit('FAILURE_SCOPE.json',scope)
    emit('SAVED_OBJECT_CUSTODY.json',{'schema':1,'module':MODULE,'object':EXPECTED_OBJECT,'current_whole_read_exact':True,'native_replays':0,'original_carrier':{'commit':'436f56062df68f07a19de819b8e057ce29a24ae5','readback':'9d9c33fd645b40711ed5d37b1275bac4b2919e3a','root':'research/checkpoints/f86-complementary-entry-literal-audit-timeout178'},'component_admitted':False,'new_object':False})
    emit('SAVED_DATA_REVIEW.json',{'schema':1,'status':'PASS_EXACT_CLOSED_FAILURE_BINDINGS','checks':len(records),'failures':0,'records':records,'native_calls':0,'author_or_historical_suites_replayed':0,'physical_1476_suite_repeated':False,'source_and_object_whole_reads':True,'scope':scope})
    emit('PROVENANCE.json',{'schema':1,'parent':'f7037b9ca6b133e440716b0b468ac591564340bc','enabled':{'commit':'045dff1d9617d9cd1bd8e3923289095fd40ac358','readback':'f7037b9ca6b133e440716b0b468ac591564340bc'},'disabled_preparation':{'commit':'1609047924d2e6ef3ce736a4685f952fc8a78ed3','readback':'821285be9e62c3b9b1320bb5933d0a1aa3002ad9'},'audit_source':{'commit':'5919be1c54f4a84ef7ba7be97d54cf7e9889fca4','readback':'03d1affe8fe6a8e57d0a6fa100c8f2787d09ce98'},'genuine_source_review':{'commit':'dce9bac7b200f6dbdb4bc943147b20d712ad0fca','readback':'80c33373b0981973a1030a8305ce11385fd1894a'},'all_original_json_copied_verbatim':True,'operational_directory_unmodified':True,'collector_native_calls':0})
    files['COLLECT_CLOSED_FAILURE.py']=Path(__file__).read_bytes()
    emit('FILE_BINDINGS.json',{'schema':1,'files':[{'file':name,**fp(b)} for name,b in sorted(files.items())],'own_file_excluded':True})
    packet=ROOT/'packet';assert not packet.exists();packet.mkdir()
    for name,b in files.items():
        path=packet/name;path.parent.mkdir(parents=True,exist_ok=True)
        with path.open('xb') as out:out.write(b)
        assert path.read_bytes()==b,name
    manifest={'schema':1,'status':'PASS_COMPLETE_LOCAL_FAILURE_CUSTODY','directory':str(packet),'files':[{'file':name,**fp(b)} for name,b in sorted(files.items())],'checks':len(records),'failures':0,'native_calls':0}
    (ROOT/'PACKET_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps({'status':manifest['status'],'checks':len(records),'files':len(files),'native_calls':0,'all_component_seconds':'309.776730902'}),flush=True)

if __name__=='__main__':
    try:main()
    except BaseException as exc:
        (ROOT/'COLLECTOR_FAILURE.json').write_text(json.dumps({'schema':1,'error':str(exc),'type':type(exc).__name__,'records':records,'native_calls':0},indent=2)+'\n')
        raise
