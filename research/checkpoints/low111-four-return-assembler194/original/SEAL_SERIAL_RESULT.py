#!/usr/bin/env python3
"""Seal one already-closed serial Lean session as DATA. Never launch a native process."""
from pathlib import Path
from decimal import Decimal
import argparse, ast, gzip, hashlib, json, os, re, stat, sys, tarfile, time

PURE_QUERY_FUNCTIONS={'strip_lean_comments_and_strings','extract_query_commands',
                      'validate_check_signature','query_reports_text'}
BINDING_KEYS=('bytes','sha256','git_blob_sha1','mode')
class SealError(Exception):pass
def load_json_bytes(raw):
    return json.loads(raw.decode('utf-8'),parse_int=int,parse_float=Decimal)
def encode(value):
    # Original JSON is never passed here. Decimal values in derived metadata retain their exact spelling.
    return (json.dumps(value,indent=2,ensure_ascii=False,
                       default=lambda x:str(x) if isinstance(x,Decimal) else (_ for _ in ()).throw(TypeError(type(x).__name__)))+'\n').encode()
def blob_pin(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob_sha1':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'mode':'100644'}
def file_pin(path):
    path=Path(path);n=path.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with path.open('rb') as f:
        for block in iter(lambda:f.read(1048576),b''):s.update(block);g.update(block)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def decimal(value):
    if isinstance(value,bool) or not isinstance(value,(str,int,Decimal)):raise SealError('Nonexact decimal input')
    n=Decimal(value)
    if not n.is_finite():raise SealError('Nonfinite decimal')
    return n
def projected(row):return {k:row[k] for k in BINDING_KEYS}
def safe_child(root,relative):
    p=Path(relative)
    if p.is_absolute() or '..' in p.parts:raise SealError('Unsafe artifact-relative path')
    path=root/p
    if not path.resolve().is_relative_to(root.resolve()):raise SealError('Artifact escaped operative root')
    return path
def three_pass_prefix(order,stage_results):
    prefix=[]
    for index,name in enumerate(order):
        triple=stage_results[index*3:index*3+3]
        if len(triple)!=3 or not all(x['eligible_stage'] for x in triple):break
        prefix.append(name)
    return prefix

def build_args():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--run-root',required=True,type=Path)
    a.add_argument('--output-root',required=True,type=Path)
    a.add_argument('--config',type=Path,default=Path(__file__).with_name('ASSEMBLER_CONFIG.json'))
    a.add_argument('--expected-session',required=True,type=int)
    a.add_argument('--root-stdout',required=True,type=Path)
    a.add_argument('--root-stderr',required=True,type=Path)
    a.add_argument('--launch-receipt',required=True,type=Path)
    a.add_argument('--terminal-receipt',required=True,type=Path)
    a.add_argument('--extra-provenance',action='append',default=[],type=Path)
    return a.parse_args()

def main(args):
    began_ns=time.monotonic_ns();root=args.run_root.resolve();out=args.output_root.resolve()
    if root==out or root in out.parents or out in root.parents:raise SealError('Use a separate fresh result directory')
    if out.exists():raise SealError('Result directory already exists; no overwriting or automatic retry')
    config_raw=args.config.read_bytes();config=load_json_bytes(config_raw)
    if str(root)!=config['operative_root']:raise SealError('Operative directory differs from reviewed configuration')
    report_path=root/'LEAN_VERIFICATION.json'
    raw_report=report_path.read_bytes();report=load_json_bytes(raw_report)
    if report.get('status') not in {'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','FAILED','WRAPPER_FAILED'}:
        raise SealError('No closed terminal report; nothing was sealed')
    if report.get('inflight') is not None:raise SealError('Report retains an inflight stage')
    out.mkdir();artifacts=[];checks=[];issues=[]
    def check(label,condition,details=None):
        ok=bool(condition);row={'name':label,'pass':ok}
        if details is not None:row['details']=details
        checks.append(row)
        if not ok:issues.append(row)
        return ok
    def write_derived(rel,value):
        path=out/rel;path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(encode(value))
        return file_pin(path)
    def capture(src,relative,expected=None):
        src=Path(src)
        if src.is_symlink() or not src.is_file():raise SealError('Expected a regular artifact: '+str(src))
        dst=out/relative
        if dst.exists():raise SealError('Duplicate archive destination: '+relative)
        dst.parent.mkdir(parents=True,exist_ok=True)
        before=src.stat();n=before.st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
        with src.open('rb') as fi,dst.open('xb') as fo:
            for block in iter(lambda:fi.read(1048576),b''):
                fo.write(block);s.update(block);g.update(block)
        after=src.stat()
        identity={'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
        stable=(before.st_ino,before.st_size,before.st_mtime_ns,before.st_ctime_ns)==(after.st_ino,after.st_size,after.st_mtime_ns,after.st_ctime_ns)
        check('Stable raw capture '+relative,stable)
        if expected is not None:check('Exact binding '+relative,identity==projected(expected))
        artifacts.append({'file':relative,'source_path':str(src),'binding':identity,
                          'physical_permissions':stat.S_IMODE(before.st_mode),'raw_bytes_preserved':True})
        return identity

    # This is a raw byte copy, not a JSON reserialization.
    report_pin=capture(report_path,'raw/LEAN_VERIFICATION.json',blob_pin(raw_report))
    capture(args.config,'assembler/ASSEMBLER_CONFIG.json')
    capture(Path(__file__),'assembler/SEAL_SERIAL_RESULT.py')
    controls=['verify_serial_stages.py','INPUT_BINDINGS.json','QUERY_PLAN.json',
              'PRIOR_JOIN_VALIDATOR.py','REQUIRED_HEADTEN_ADMISSION.json','RESOURCE_LIMIT_DELTA.json','QUEUE_SOURCE_SCOPE.json','ACTIVATION_REQUIREMENTS.json',
              'PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ROOT_CURRENT_CONTROL_REVIEW.json',
              'CURRENT_TASK_SNAPSHOT.json','PRIOR_ATTEMPT_HISTORY.json','LATE_COLUMN_LEDGER.json',
              'ACTIVATION_CONSUMED.json','CACHE_MANIFEST.json','ENVIRONMENT_PROFILE.json',
              'NATIVE_RUNTIME_MAP.json','RUNTIME_CACHE_BINDING.json','ACCEPTED_PROMOTIONS.json',
              'LIBRARY_PUBLICATION_VALIDATOR.py','LIBRARY_PREPARATION_READBACK.json','LIBRARY_PRELAUNCH_READBACK.json',
              'ROOT_GRANT_DATA.json','INDEPENDENT_SERIAL_CONTROL_REVIEW.json','INDEPENDENT_LIBRARY_TRANSPORT_REVIEW.json','TRANSPORT_DELTA.json']
    control_pins={}
    for name in controls:control_pins[name]=capture(root/name,'controls/'+name)
    control_pins['QUERY_PROTOCOL.py']=capture(Path(config['query_protocol_path']),'controls/QUERY_PROTOCOL.py',config['query_protocol'])
    check('Exact selected full runner',control_pins['verify_serial_stages.py']==config['reviewed_runner'])
    check('Exact selected saved-admission validator',control_pins['PRIOR_JOIN_VALIDATOR.py']==config['reviewed_prior_join_validator'])
    check('Exact required prior admission',control_pins['REQUIRED_HEADTEN_ADMISSION.json']==config['required_headten_admission'])
    def cj(name):return load_json_bytes((out/'controls'/name).read_bytes())
    inputs=cj('INPUT_BINDINGS.json');plan=cj('QUERY_PLAN.json');authority=cj('PRELAUNCH_AUTHORITY.json')
    publication=cj('PRELAUNCH_PUBLICATION.json');history=cj('PRIOR_ATTEMPT_HISTORY.json')
    ledger=cj('LATE_COLUMN_LEDGER.json');snapshot=cj('CURRENT_TASK_SNAPSHOT.json')
    check('Exact reviewed47-input map',control_pins['INPUT_BINDINGS.json']==config['reviewed_inputs'])
    check('Exact reviewed query plan and protocol',control_pins['QUERY_PLAN.json']==config['query_plan'] and control_pins['QUERY_PROTOCOL.py']==config['query_protocol'])
    check('Raw report input map binding',report.get('input_bindings')==control_pins['INPUT_BINDINGS.json'])
    check('Raw report complete source map',report.get('sources')==inputs['sources']==config['sources'])
    check('Raw report authority binding',report.get('prelaunch_authority')==control_pins['PRELAUNCH_AUTHORITY.json'])
    check('Raw report complete publication',report.get('prelaunch_publication')==publication)
    check('Explicit pinned Library transport',publication.get('transport')=='CHATGPT_LIBRARY_PINNED_VERSION' and publication.get('status')=='PASS_COMPLETE_PRELAUNCH_READBACK' and publication.get('commit') is None and publication.get('readback') is None)
    for field,name in [('runner','verify_serial_stages.py'),('inputs','INPUT_BINDINGS.json'),('authority','PRELAUNCH_AUTHORITY.json'),
                       ('root_control_review','ROOT_CURRENT_CONTROL_REVIEW.json'),('task_snapshot','CURRENT_TASK_SNAPSHOT.json'),
                       ('query_plan','QUERY_PLAN.json'),('promotions','ACCEPTED_PROMOTIONS.json')]:
        check('Current publication file binding '+field,publication.get(field)==control_pins[name])
    current_review=cj('ROOT_CURRENT_CONTROL_REVIEW.json')
    check('Current Root review pins exact runner and transport validator',current_review.get('status')=='PASS_ROOT_CURRENT_CONTROL_REVIEW' and current_review.get('approved_runner')==control_pins['verify_serial_stages.py'] and current_review.get('approved_validator')==control_pins['LIBRARY_PUBLICATION_VALIDATOR.py'])
    check('Exact serial and transport peer identities',current_review.get('independent_serial_control_review_binding')==control_pins['INDEPENDENT_SERIAL_CONTROL_REVIEW.json'] and current_review.get('independent_library_transport_review_binding')==control_pins['INDEPENDENT_LIBRARY_TRANSPORT_REVIEW.json'])
    check('Grant data bound by actual authority',authority.get('root_grant_data_binding')==control_pins['ROOT_GRANT_DATA.json'])
    for kind,field,receipt_name,receipt_pin_field in [('preparation','approved_preparation','LIBRARY_PREPARATION_READBACK.json','preparation_readback_binding'),('grant','library_publication','LIBRARY_PRELAUNCH_READBACK.json','library_readback_binding')]:
        saved=cj(receipt_name);version=publication.get(field)
        check('Exact Root-supplied Library '+kind+' version tuple',isinstance(version,dict) and set(version)=={'library_file_id','file_id','file_name','version','archive_binding'} and type(version['version']) is int and version['version']>=0 and saved.get('library_publication')==version)
        check('Library preparation selected by current Root review',current_review.get('approved_preparation')==publication.get('approved_preparation'))
        check('Exact complete saved Library '+kind+' readback',publication.get(receipt_pin_field)==control_pins[receipt_name] and saved.get('status')=='PASS_EXACT_LIBRARY_VERSION_READBACK' and saved.get('whole_archive_bytes_exact') is True and saved.get('complete_payload_readback') is True)
        capture(Path(saved['download_path']),'library_archives/'+kind+'/'+Path(saved['download_path']).name,version['archive_binding'])
    check('Raw report complete history and environment',report.get('history')==history and report.get('search_path')==inputs['search_path'])
    check('Raw report query-plan binding',report.get('query_plan_binding')==control_pins['QUERY_PLAN.json'])
    check('Runtime map declaration count',len(inputs['objects'])==47 and len(inputs['runtime_and_standard'])==1476)
    check('Limits match reviewed240wall120CPU8GiB64MiBCPU3',report.get('limits')==authority.get('limits')==config['limits'])
    check('Saved authority was enabled',authority.get('native_enabled') is True and authority.get('root_review_complete') is True)
    check('Saved task matches exact authority',snapshot.get('task')==authority.get('task'))
    check('Exact current516/fence7 four-target grant',authority.get('agent')==516 and authority.get('fence')==7 and authority.get('attempt_kind')=='FOUR_UNRUN_GENERIC_CONTINUATION')
    check('Required admitted HeadTen evidence retained in raw result',report.get('required_headten_admission')==cj('REQUIRED_HEADTEN_ADMISSION.json'))
    check('No accepted-parent stages or pool admission',report.get('accepted_parent_stages_rerun')==0 and report.get('canonical_pool_admission') is False)
    check('Original result remains conditional',report.get('P196')=='UNDECIDED' and report.get('full_original196_endpoint_compiled') is False)
    # The entire selected current runner is pinned. Only the reviewed authority/ledger overlay is late-bound by Root.
    runner=(out/'controls/verify_serial_stages.py').read_text()
    marker='current_charge=Decimal(0)\n'
    engine=runner[runner.index(marker):]
    check('Whole successful stage engine retained',all(blob_pin(engine.encode())[k]==v for k,v in config['whole_stage_engine'].items()))
    runner_tree=ast.parse(runner);protocol=(out/'controls/QUERY_PROTOCOL.py').read_text();protocol_tree=ast.parse(protocol)
    pure=[n for n in protocol_tree.body if isinstance(n,ast.FunctionDef) and n.name in PURE_QUERY_FUNCTIONS]
    check('Only four reviewed pure query functions selected',len(pure)==4)
    check('Actual runner query functions exact reviewed protocol',
          all(ast.dump(n,include_attributes=False)==ast.dump(next(q for q in runner_tree.body if isinstance(q,ast.FunctionDef) and q.name==n.name),include_attributes=False) for n in pure))
    for n in pure:
        check('Pure query function has no IO '+n.name,not ({x.id for x in ast.walk(n) if isinstance(x,ast.Name)}&{'open','Path','os','subprocess','eval','exec','__import__'}))
    namespace={'re':re,'hashlib':hashlib}
    exec(compile(ast.Module(body=pure,type_ignores=[]),'<reviewed-pure-query-DATA>','exec'),namespace)
    parse_log=namespace['query_reports_text'];parse_queries=namespace['extract_query_commands']
    check('Current full query counts',plan['totals']==config['query_counts'])
    # Archive Root-supplied exact Library and execution provenance, without inventing live-version validation.
    provenance=[]
    for role,path in [('exec_launch',args.launch_receipt),('exec_terminal',args.terminal_receipt),
                      ('root_native_stdout',args.root_stdout),('root_native_stderr',args.root_stderr)]:
        binding=capture(path,'provenance/'+role+'/'+path.name)
        provenance.append({'role':role,'source_path':str(path),'binding':binding,'live_transport_verification':'Root supplied; not repeated by DATA assembler'})
    for idx,path in enumerate(args.extra_provenance):
        binding=capture(path,'provenance/extra_'+str(idx)+'/'+path.name)
        provenance.append({'role':'extra_'+str(idx),'source_path':str(path),'binding':binding})
    launch=load_json_bytes(args.launch_receipt.read_bytes());terminal=load_json_bytes(args.terminal_receipt.read_bytes())
    check('Exact Root-owned native session',type(args.expected_session) is int and args.expected_session>0 and launch.get('session_id')==args.expected_session)
    check('Root terminal is closed',type(terminal.get('exit_code')) is int and terminal.get('session_id') is None)
    check('Root actual terminal status agrees',terminal.get('exit_code')==0 if report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' else type(terminal.get('exit_code')) is int and terminal['exit_code']!=0)
    check('Root current grant data and review retain same preparation',authority.get('root_grant_data_binding')==control_pins['ROOT_GRANT_DATA.json'] and current_review.get('approved_preparation')==publication.get('approved_preparation'))
    # Current source/audit files are small immutable inputs. Runtime and accepted object files are not scanned.
    for key,entry in inputs['sources'].items():
        expected=config['sources'][key]
        check('Current source metadata '+key,entry==expected)
        path=safe_child(root,'source/'+entry['relative_path'])
        capture(path,'sources/'+entry['relative_path'],entry['binding'])
        text=(out/'sources'/entry['relative_path']).read_text()
        queries=parse_queries(text)
        check('Exact frozen query list '+key,queries==plan['components'][entry['module']][entry['role']])
    # Retain the complete reviewed preparation and independent control receipt by exact immutable bytes.
    bundle=Path(config['candidate_bundle']['path'])
    capture(bundle,'reference/CANDIDATE_FULL_PACKET.json',config['candidate_bundle'])
    peer=Path(config['independent_control_review']['path'])
    peer_binding=capture(peer,'reference/INDEPENDENT_CONTROL_REVIEW.json')
    check('Independent control review unchanged',peer_binding['sha256']==config['independent_control_review']['sha256'])

    order=config['module_order'];authorized=report.get('authorized_module_order',[])
    check('Actual authorized order is a nonempty reviewed prefix',bool(authorized) and authorized==order[:len(authorized)] and len(authorized)<=4)
    check('Authority and report select the same prefix',authority.get('authorized_module_order')==authorized and authority.get('new_processes_allowed')==3*len(authorized))
    check('Declared full source list unchanged',[c['module'] for c in inputs['components']]==order)
    components={c['module']:c for c in inputs['components']}
    expected=[]
    for idx,name in enumerate(authorized):
        c=components[name]
        for off,kind,queries in [(1,'compile',c['compile_queries']),(2,'official_replay',[]),(3,'literal_audit',c['audit_queries'])]:
            expected.append({'label':f'{idx*3+off:02d}_{kind}','module':name,'stage':kind,'queries':queries})
    stages=report.get('stages',[])
    check('Only the selected stage prefix is present',len(stages)<=len(expected))
    check('Raw native process count is bounded',type(report.get('native_processes_started')) is int and
          0<=report['native_processes_started']<=len(expected))
    # Archive every raw target log/resource, including a failed/partial stage, once.
    saved_logs={};saved_resources={}
    for path in sorted(root.iterdir()):
        if re.fullmatch(r'\d{2}_(compile|official_replay|literal_audit)\.log',path.name):
            saved_logs[path.name]=capture(path,'logs/'+path.name)
        elif re.fullmatch(r'\d{2}_(compile|official_replay|literal_audit)\.resource\.json',path.name):
            saved_resources[path.name]=capture(path,'resources/'+path.name)
    represented_labels={stage.get('label') for stage in stages}
    check('No unreported target logs',set(saved_logs)<={str(label)+'.log' for label in represented_labels})
    check('No unreported target resource receipts',set(saved_resources)<={str(label)+'.resource.json' for label in represented_labels})
    # Never copy accepted dependency objects. Every actual new target object is retained, even if quarantined.
    target_objects={}
    for name in order:
        path=safe_child(root,'objects/'+name.replace('.','/')+'.olean')
        if path.exists():target_objects[name]=capture(path,'objects/'+name.replace('.','/')+'.olean')
    check('Actual target objects belong to attempted authorized modules',set(target_objects)<=(set(authorized)&{stage.get('module') for stage in stages}))
    generated=report.get('generated_objects',{})
    check('Generated-object declarations stay within target prefix',set(generated)<=set(authorized))
    for name,binding in generated.items():check('Generated object exact final bytes '+name,target_objects.get(name)==binding)
    expected_resources={'memory':[8589934592]*2,'cpu':[120]*2,'stack':[67108864]*2,
                        'file_bytes':[67108864]*2,'affinity':[3]}
    expected_physical={'input_objects':47,'standard_objects':1471,'runtime_components':5,'source_files':8,'exact':True}
    check('Saved initial physical guard succeeded',report.get('input_precheck')==expected_physical)
    prior=decimal(report['prior_consumed_seconds']);running=prior;total=Decimal(0);previous_end=None
    check('Prior ledger agrees with exact Root-selected closed ledger',str(prior)==authority.get('prior_consumed_seconds')==ledger.get('prior_consumed_seconds'))
    check('Known ledger was not reset',decimal(ledger['base_seconds'])==decimal(config['known_column_seconds']) and prior>=decimal(ledger['base_seconds']) and ledger.get('cost_reset') is False)
    check('Separate phaseB retained',ledger.get('separate_phase_b_seconds')==config['separate_phase_b_seconds'])
    check('Real joined-audit event included without reset',prior>=decimal(config['minimum_current_column_seconds']) and any(e.get('report_binding')==cj('REQUIRED_HEADTEN_ADMISSION.json')['new_audit_report_binding'] for e in ledger.get('additional_closed_events',[])))
    stage_results=[];first_failed=None;actual_query_counts={'source_axioms':0,'source_checks':0,'audit_axioms':0,'audit_checks':0}
    flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
    lean=str(Path(inputs['runtime_root'])/'lean4/bin/lean')
    checker=str(Path(inputs['runtime_root'])/'checker/.lake/build/bin/lean4checker')
    for index,stage in enumerate(stages):
        start_issue_count=len(issues);layout=expected[index] if index<len(expected) else None
        result={'index':index+1,'reported_stage_fields':stage,'eligible_stage':False,'query_reports':[]}
        try:
            if layout is None:raise SealError('Unexpected extra stage')
            name=layout['module'];kind=layout['stage'];label=layout['label'];c=components[name]
            identity_ok=check('Exact stage identity '+label,all(stage.get(k)==layout[k] for k in ['label','module','stage']))
            check('No stage occurs after first failure '+label,first_failed is None)
            logname=label+'.log';resname=label+'.resource.json'
            check('Stage command and environment root '+label,stage.get('command')==
                  ([lean,*flags,'-o',str(root/'objects'/(name+'.olean')),inputs['sources'][c['source_key']]['relative_path']] if kind=='compile' else
                   [checker,name] if kind=='official_replay' else [lean,*flags,inputs['sources'][c['audit_key']]['relative_path']]) and
                  (stage.get('cwd') in (None,str(root/'source'))))
            log_binding=saved_logs.get(logname)
            complete=not stage.get('wrapper_exception',False) and 'phase_timestamps' in stage
            if log_binding is not None:
                check('Raw stage log identity '+label,stage.get('log')==logname and stage.get('log_binding')==log_binding)
            else:
                check('Missing log is explicit pre-log wrapper failure '+label,not complete and stage.get('log') is None and stage.get('log_binding') is None)
            if stage.get('object') is not None:
                check('Raw stage object binding '+label,stage['object']==target_objects.get(name))
            if 'object_exists' in stage:
                check('Partial object-existence evidence '+label,stage['object_exists']==(name in target_objects))
            if complete:
                phase=stage['phase_timestamps'];begin=phase['stage_begin'];end=phase['stage_end']
                check('Complete raw resource receipt '+label,saved_resources.get(resname)==stage.get('resource_binding') and stage.get('resource_file')==resname)
                resource_data=load_json_bytes((out/'resources'/resname).read_bytes())
                check('Exact resource limits '+label,resource_data==stage.get('resources')==expected_resources)
                check('Saved post-stage physical guards '+label,stage.get('input_postcheck')==expected_physical)
                sequence=['stage_begin','static_precheck_end','launch_start','launch_end','wait_start','wait_end','postcheck_start','stage_end']
                stamps=[phase[k]['monotonic_ns'] for k in sequence]
                check('Chronological complete stage timestamps '+label,all(type(x) is int for x in stamps) and stamps==sorted(stamps))
                check('All raw nanosecond fields preserve integers '+label,all(type(v[field]) is int for v in phase.values() if v is not None for field in ['unix_ns','monotonic_ns']))
                measured_wait=phase['wait_end']['monotonic_ns']-phase['wait_start']['monotonic_ns'];cap_ns=config['limits']['wall_seconds']*1000000000
                overrun=measured_wait>cap_ns
                check('Exact measured wall and rejection fields '+label,type(stage.get('measured_wait_nanoseconds')) is int and stage.get('measured_wait_nanoseconds')==measured_wait and stage.get('wall_limit_nanoseconds')==cap_ns and stage.get('measured_wall_overrun') is overrun and stage.get('acceptance_rejection')==('MEASURED_WALL_LIMIT_EXCEEDED' if overrun else None))
                if stage.get('timed_out'):
                    a=phase['timeout_cleanup_start'];b=phase['timeout_cleanup_end']
                    check('Timeout cleanup interval retained '+label,a is not None and b is not None and phase['wait_end']['monotonic_ns']<=a['monotonic_ns']<=b['monotonic_ns']<=phase['postcheck_start']['monotonic_ns'])
                check('Nonnegative child CPU deltas '+label,all(decimal(v)>=0 for v in stage['child_cpu_delta'].values()))
            else:
                begin=stage.get('stage_begin');end=stage.get('stage_end')
                check('Partial failed stage is explicitly labeled '+label,stage.get('wrapper_exception') is True)
            if begin is None or end is None:raise SealError('Missing exact charge boundaries')
            check('Integer exact stage charge boundaries '+label,type(begin['monotonic_ns']) is int and type(end['monotonic_ns']) is int and end['monotonic_ns']>=begin['monotonic_ns'])
            elapsed=Decimal(end['monotonic_ns']-begin['monotonic_ns'])/Decimal(1000000000)
            if 'seconds' in stage:
                charged=decimal(stage['seconds'])
                check('Exact stage elapsed charge '+label,charged==elapsed and charged>=0)
                result['charge_source']='exact_stage_interval'
            else:
                # An exception after charge application can precede serialization of that interval.
                # Retain the report's exact remainder; do not invent its missing finish timestamp.
                charged=decimal(report['recorded_stage_charge_seconds'])-total
                check('Explicit already-applied partial charge '+label,not complete and stage.get('charge_applied') is True and index==len(stages)-1 and Decimal(0)<=charged<=elapsed)
                result['charge_source']='exact_terminal_report_remainder'
                result['charge_finish_timestamp']='NOT_RECORDED_BEFORE_WRAPPER_EXCEPTION'
            check('Stages are chronologically disjoint '+label,previous_end is None or begin['monotonic_ns']>=previous_end)
            previous_end=end['monotonic_ns'];before_total=running;total+=charged;running+=charged
            result['chronological_charge']={'stage_subtotal_plus_prior_before':str(before_total),'stage_seconds':str(charged),'stage_subtotal_plus_prior_after':str(running),'scope':'Stage charges only; complete wrapper overhead is separately added at terminal accounting.'}
            success=complete and stage.get('returncode')==0 and stage.get('timed_out') is False and stage.get('measured_wall_overrun') is False and stage.get('acceptance_rejection') is None and identity_ok
            if success:
                check('Exact same object through stage '+label,stage.get('object')==target_objects.get(name)==generated.get(name) and target_objects.get(name) is not None)
                logtext=(out/'logs'/logname).read_text()
                if kind=='official_replay':
                    check('Default official replay has empty raw log '+label,(out/'logs'/logname).read_bytes()==b'' and stage.get('query_reports')==[])
                    parsed=[]
                else:
                    parsed=parse_log(logtext,layout['queries'])
                    check('All ordered native query output accounted '+label,parsed==stage.get('query_reports'))
                    for q in parsed:
                        key=('source_axioms' if kind=='compile' else 'audit_axioms') if q['kind']=='axioms' else ('source_checks' if kind=='compile' else 'audit_checks')
                        actual_query_counts[key]+=1
                result['query_reports']=parsed
                result['eligible_stage']=len(issues)==start_issue_count
            else:
                result['native_failure_or_partial']=True
        except (AssertionError,KeyError,ValueError,IndexError,TypeError,OSError,SealError) as exc:
            check('Stage validation '+str(index+1),False,{'type':type(exc).__name__,'message':str(exc)})
        if not result['eligible_stage'] and first_failed is None:first_failed=index
        stage_results.append(result)
    check('Recorded stage charge equals chronological sum',decimal(report['recorded_stage_charge_seconds'])==total)
    start_ns=report['wrapper_started_monotonic_ns'];end_ns=report['wrapper_accounting_end_monotonic_ns']
    check('Exact integer complete-wrapper boundaries',type(start_ns) is int and type(end_ns) is int and end_ns>=start_ns)
    complete_charge=Decimal(end_ns-start_ns)/Decimal(1000000000);overhead=complete_charge-total
    check('Complete-wrapper cost and separately retained overhead',overhead>=0 and decimal(report['current_charge_seconds'])==complete_charge and decimal(report['recorded_wrapper_overhead_seconds'])==overhead)
    if stages:
        first_begin=stages[0].get('phase_timestamps',{}).get('stage_begin',stages[0].get('stage_begin'))
        last_end=stages[-1].get('phase_timestamps',{}).get('stage_end',stages[-1].get('stage_end'))
        check('Wrapper contains all measured stage intervals',first_begin is not None and last_end is not None and start_ns<=first_begin['monotonic_ns']<=last_end['monotonic_ns']<=end_ns)
    running=prior+complete_charge
    check('Reported final column total equals exact prior plus complete-wrapper charge',decimal(report['all_column50_seconds'])==running)
    check('Failed stage is terminal in the saved sequence',first_failed is None or first_failed==len(stages)-1)
    if report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT':
        check('Blanket success requires every selected stage',len(stages)==len(expected) and first_failed is None and report['native_processes_started']==len(expected))
    elif report['status']=='FAILED':
        check('Native failure status has an actual failed terminal stage',bool(stages) and first_failed==len(stages)-1 and
              (stages[-1].get('returncode')!=0 or stages[-1].get('timed_out') is True or stages[-1].get('measured_wall_overrun') is True))
    else:
        check('Wrapper failure retains explicit exception',bool(report.get('wrapper_error')))
    eligible_prefix=three_pass_prefix(authorized,stage_results)
    declared_components=report.get('components',{})
    check('Reported successful component set equals proved three-stage prefix',set(declared_components)==set(eligible_prefix))
    for name in eligible_prefix:
        check('Exact component acceptance record '+name,declared_components[name]=={'status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','object':target_objects[name]})
    if len(eligible_prefix)==4:
        check('All16 checks and35 axiom commands validated on complete batch',actual_query_counts==config['query_counts'])
    # A data-integrity failure withdraws every new acceptance, but raw evidence remains sealed.
    accepted_prefix=eligible_prefix if not issues else []
    modules=[]
    for name in authorized:
        modules.append({'module':name,'status':'THREE_PASS_COMPONENT' if name in accepted_prefix else
                        'OBJECT_RETAINED_UNACCEPTED' if name in target_objects else 'NO_ACCEPTED_OBJECT',
                        'object':target_objects.get(name),'canonical_pool_admission':False})
    commands={'declared_environment':inputs['search_path'],
              'inherited_environment':'Not captured by the retained runner; no reconstruction is asserted.',
              'commands':[{'label':s.get('label'),'module':s.get('module'),'command':s.get('command'),'cwd':s.get('cwd')} for s in stages],
              'task_snapshot':snapshot,'authority_binding':control_pins['PRELAUNCH_AUTHORITY.json'],
              'publication_binding':control_pins['PRELAUNCH_PUBLICATION.json'],'root_supplied_provenance':provenance}
    write_derived('COMMANDS_ENVIRONMENT_TASK.json',commands)
    write_derived('PER_STAGE_VALIDATION.json',{'raw_report_binding':report_pin,'stages':stage_results,'checks':checks,'issues':issues})
    result={'schema':194,'status':'SEALED_COMPONENT_RESULTS' if not issues else 'SEALED_REJECTED_DATA_INTEGRITY',
            'raw_report_status':report['status'],'raw_report_binding':report_pin,
            'expected_native_session':args.expected_session,'native_session_provenance':provenance,'accepted_component_prefix':accepted_prefix,'modules':modules,
            'all_authorized_modules_three_pass':not issues and report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and accepted_prefix==authorized,
            'full_four_module_batch_three_pass':not issues and report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and accepted_prefix==config['module_order'],
            'validated_query_counts':actual_query_counts,'planned_full_batch_query_counts':config['query_counts'],
            'prior_column_seconds':str(prior),'current_reported_charge_seconds':str(complete_charge),'recorded_stage_charge_seconds':str(total),'recorded_wrapper_overhead_seconds':str(overhead),'final_column_seconds':str(running),
            'separate_phase_b_seconds':config['separate_phase_b_seconds'],'original153_unchanged':True,
            'charge_scope':report['charge_scope'],'component_admission_issued':False,
            'admission_scope':'The accepted_component_prefix is the DATA-qualified prefix for Root review only; the assembler issues no native or canonical-pool admission.',
            'raw_large_integer_policy':'Original receipt bytes preserved; parsed nanosecond integers remain arbitrary-precision Python int.',
            'derived_decimal_policy':'Any parsed fractional JSON numbers are Decimal and serialize as exact strings in derived metadata only.',
            'runtime_binding_policy':'Complete1476-row map plus saved pre/post guard receipts retained. No new physical runtime scan.',
            'objects_without_three_stages':'Archived as unaccepted; never included in accepted_component_prefix.',
            'first_failed_stage_index':None if first_failed is None else first_failed+1,
            'passed_checks':sum(c['pass'] for c in checks),'failed_checks':len(issues),
            'native_launches_by_assembler':0,'controller_executions_by_assembler':0,'accepted_stage_repeats':0,
            'canonical_pool_admission':False,'P196':'UNDECIDED',
            'library_version_verification':'Exact Root-supplied provenance archived. Root owns version/readback verification; no new remote request occurred.',
            'assembler_elapsed_ns_before_final_serialization':time.monotonic_ns()-began_ns}
    write_derived('RESULT_SEAL.json',result)
    # Read back every archived raw body, including raw JSON, logs, resources, and newly generated target objects.
    read_checks=[]
    for entry in artifacts:
        observed=file_pin(out/entry['file'])
        read_checks.append({'file':entry['file'],'pass':observed==entry['binding'],'binding':observed})
    write_derived('RAW_ARTIFACT_MANIFEST.json',{'files':artifacts,'raw_report_not_reserialized':True})
    write_derived('LOCAL_SOURCE_READBACK.json',{'status':'PASS' if all(x['pass'] for x in read_checks) else 'FAIL',
                   'whole_reads':len(read_checks),'checks':read_checks,'native_runs':0})
    if not all(x['pass'] for x in read_checks):raise SealError('Raw evidence readback failed; result remains unaccepted')
    archive=Path(str(out)+'.tar.gz')
    if archive.exists():raise SealError('Archive already exists')
    members=sorted(p for p in out.rglob('*') if p.is_file())
    with archive.open('xb') as destination:
        with gzip.GzipFile(filename='',mode='wb',fileobj=destination,mtime=0) as zipped:
            with tarfile.open(fileobj=zipped,mode='w|') as tar:
                for path in members:
                    info=tarfile.TarInfo(str(path.relative_to(out)));info.size=path.stat().st_size;info.mode=0o644;info.mtime=0
                    with path.open('rb') as body:tar.addfile(info,body)
    archive_pin=file_pin(archive)
    # Verify each final archive member once without extracting or launching anything.
    tar_checks=[]
    with tarfile.open(archive,'r:gz') as tar:
        for member in tar:
            if not member.isfile():raise SealError('Unexpected archive member')
            stream=tar.extractfile(member);n=member.size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
            for block in iter(lambda:stream.read(1048576),b''):s.update(block);g.update(block)
            observed={'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
            tar_checks.append({'file':member.name,'pass':observed==file_pin(out/member.name),'binding':observed})
    if len(tar_checks)!=len(members) or not all(x['pass'] for x in tar_checks):raise SealError('Archive whole-body verification failed')
    handoff={'status':result['status'],'result_directory':str(out),'raw_report_binding':report_pin,
             'result_seal':file_pin(out/'RESULT_SEAL.json'),'archive':{'path':str(archive),**archive_pin},
             'archive_members':len(tar_checks),'archive_whole_readback_pass':True,'archive_checks':tar_checks,
             'accepted_component_prefix':accepted_prefix,'final_column_seconds':str(running),
             'native_launches':0,'remote_publication':None,'assembler_complete_elapsed_ns':time.monotonic_ns()-began_ns}
    write_derived('ASSEMBLER_HANDOFF.json',handoff)
    print(json.dumps({'status':result['status'],'handoff':str(out/'ASSEMBLER_HANDOFF.json'),
                      'accepted_component_prefix':accepted_prefix,'final_column_seconds':str(running),
                      'archive':str(archive),'integrity_failures':len(issues)}))
    return 0 if not issues else 2

if __name__=='__main__':
    arguments=build_args()
    try:raise SystemExit(main(arguments))
    except (OSError,ValueError,KeyError,AssertionError,SealError) as exc:
        # No process has been started; partial raw evidence is left in the fresh output directory.
        if arguments.output_root.exists():
            (arguments.output_root/'ASSEMBLER_ERROR.json').write_bytes(encode({'status':'SEAL_ABORTED_NO_ACCEPTANCE',
                'type':type(exc).__name__,'message':str(exc),'native_launches':0,'raw_evidence_preserved':True}))
        print(json.dumps({'status':'SEAL_ABORTED_NO_ACCEPTANCE','type':type(exc).__name__,'message':str(exc)}),file=sys.stderr)
        raise SystemExit(2)
