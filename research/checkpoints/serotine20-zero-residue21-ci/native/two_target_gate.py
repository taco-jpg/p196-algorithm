#!/usr/bin/env python3
"""Only ZeroMass3 recovery followed by ResidueConsumers21. No target selector."""
from pathlib import Path
from types import SimpleNamespace
from datetime import datetime, timezone
import argparse, errno, hashlib, importlib.util, json, os, re
import resource, shutil, signal, subprocess, sys, time
sys.dont_write_bytecode = True
ZERO = 'P196.Agent1PeriodicZeroCycle.Agent1PeriodicZeroMass'
RESIDUE = 'P196.Direct196Nongrowth.ZeroOneZeroPairs.ResidueConsumers'
CONSUMER = 'P196.Direct196Nongrowth.ZeroOneZeroPairs.CanonicalConsumers'
MEMORY, SECONDS = 8 * 1024**3, 1200
LIMITS = {'memory_bytes':MEMORY,'cpu_seconds':SECONDS,'wall_seconds':SECONDS,'workers':1}
NATIVE_PROCESSES = 0
FATAL = re.compile(r'(?im)(?:^|\n)[^\n]*(?:\berror:|\bfatal error\b|\buncaught exception\b|\bpanic!|\bunsolved goals\b|\bsegmentation fault\b|\bstack overflow\b|\bsorryAx\b|declaration uses .sorry.)')

def sha(raw): return hashlib.sha256(raw).hexdigest()
def utc(): return datetime.now(timezone.utc).isoformat(timespec='microseconds').replace('+00:00','Z')
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    result=importlib.util.module_from_spec(spec);spec.loader.exec_module(result)
    return result
def limits(cpu):
    resource.setrlimit(resource.RLIMIT_AS,(MEMORY,MEMORY))
    resource.setrlimit(resource.RLIMIT_CPU,(SECONDS,SECONDS))
    os.sched_setaffinity(0,{cpu})

def exact_inputs(args):
    directory=Path(__file__).absolute().parent;raw=args.control.read_bytes()
    if sha(raw)!=args.expected_control: raise ValueError('Exact two-target control differs')
    control=json.loads(raw)
    for name,pin in control['files'].items():
        path=directory/name
        if Path(name).name!=name or any(p.is_symlink() for p in [path,*path.parents]):
            raise ValueError('Direct ordinary packet files required')
        data=path.read_bytes()
        if sha(data)!=pin['sha256'] or len(data)!=pin['bytes']:raise ValueError('Asset differs: '+name)
    if sha(Path(__file__).read_bytes())!=control['files']['two_target_gate.py']['sha256']:
        raise ValueError('Runner identity differs')
    h=load('continuation_helpers',directory/'successor_gate.py')
    policy=load('continuation_source_policy',directory/'lean_source.py')
    legacy=load('continuation_accepted67',directory/'canonical_consumers_gate.py')
    h.ordinary(args.control)
    h.require(control['target_order']==[ZERO,RESIDUE] and set(control['targets'])=={ZERO,RESIDUE},'Only two fixed targets permitted')
    h.require(control['limits']==LIMITS and control['hosted_only'] is True,'Limits differ')
    targets={}
    fixed=[(ZERO,3,'30475f3361b471aee4e8dd98f318137c0165c25651689f6c52031268d8331afe'),
           (RESIDUE,21,'3a1a87c6cbcc7e774c44523c7c28477fa998b7f2383ef6f28db690118df703ed')]
    for module,count,expected_source in fixed:
        t=control['targets'][module]
        h.require(t['module']==module and t['source_sha256']==expected_source
                  and len(t['endpoints'])==len(set(t['endpoints']))==count,'Frozen target differs')
        source=h.exact(directory/t['source_file'],expected_source)
        audit=h.exact(directory/t['audit_file'],t['audit_sha256'])
        h.validate_source(source,policy,t['imports']);h.validate_source(audit,policy,[module])
        h.require([x.strip() for x in audit.decode().splitlines() if x.strip()]
                  ==['import '+module]+['#print axioms '+n for n in t['endpoints']],'Exact audit differs')
        targets[module]={'target':t,'source':source,'audit':audit}
    grouping_raw=h.exact(directory/'ResidueGrouping.json',control['targets'][RESIDUE]['grouping_sha256'])
    g=json.loads(grouping_raw);source=targets[RESIDUE]['source'];position=g['header_bytes'];selected=[]
    h.require(g['module']==RESIDUE and g['source_sha256']==sha(source)
              and g['external_imports']==control['targets'][RESIDUE]['imports']
              and g['selected_endpoints']==control['targets'][RESIDUE]['endpoints']
              and g['body_order']==['ResidueSpacers','WideWordFacts','ResetPathCanonical','ResidueSharpness']
              and g['accepted_proof_body_copies']==0 and sha(source[:position])==g['header_sha256'],'Grouping differs')
    owned={b['original_module'] for b in g['bodies']}
    for b in g['bodies']:
        original=h.exact(directory/('Original_'+b['original_module'].rsplit('.',1)[-1]+'.lean.txt'),b['source_sha256'])
        start,end=b['source_body_byte_start'],b['source_body_byte_end'];tail=original[start:end]
        h.require(end==len(original)==b['source_bytes'] and sha(tail)==b['body_sha256']
                  and len(tail)==b['body_bytes'] and b['combined_body_byte_start']==position
                  and b['combined_body_byte_end']==position+len(tail) and source[position:position+len(tail)]==tail,'Body changed')
        h.require(b''.join(c['exact_line'].encode() for c in b['import_transformations'])==original[:start],'Non-import change')
        for c in b['import_transformations']:
            h.require(original[c['source_byte_start']:c['source_byte_end']]==c['exact_line'].encode()
                      and c['exact_line'].strip()=='import '+c['module'],'Import interval differs')
            h.require((c['action']=='removed_intragroup_import' and c['module'] in owned)
                      or (c['action']=='moved_to_deduplicated_header' and c['module'] in g['external_imports']),'Import change differs')
        position+=len(tail);selected.extend(b['selected_endpoints'])
    h.require(position==len(source)==g['source_bytes'] and selected==g['selected_endpoints'],'Grouping reconstruction failed')
    old=json.loads(h.exact(directory/'canonical_consumers_control.json',control['legacy_control_sha256']))
    deps=json.loads(h.exact(directory/'dependencies-67.json',old['dependencies_sha256']))
    subset=json.loads(h.exact(directory/'dependencies-17.json',control['zero_dependencies_sha256']))
    h.require(subset['parent_manifest_sha256']==old['dependencies_sha256'] and len(subset['modules'])==17,'Subset differs')
    for name,row in subset['modules'].items():
        h.require(all(row[k]==deps['modules'][name][k] for k in ['files','imports','acceptance']),'Historical dependency differs')
    h.require(closure(h,control['targets'][ZERO]['imports'],subset['modules'])==set(subset['modules']),'ZeroMass closure differs')
    rows=dict(deps['modules']);rows[CONSUMER]={'imports':old['imports']};rows[ZERO]={'imports':control['targets'][ZERO]['imports']}
    h.require(closure(h,control['targets'][RESIDUE]['imports'],rows)==set(rows) and len(rows)==69,'Residue closure differs')
    return h,policy,legacy,control,raw,targets,grouping_raw,old,subset,directory

def closure(h,roots,rows):
    seen=set();todo=list(roots)
    while todo:
        name=todo.pop()
        if name in seen:continue
        h.require(name in rows,'Missing import '+name);seen.add(name)
        todo.extend(n for n in rows[name]['imports'] if n.startswith('P196.'))
    return seen

def consumer_pin_guard(h,control):
    pin=control['canonical_consumers_required']
    h.require(pin['module']==CONSUMER and pin['trace'] is None,'Wrong upstream module or fabricated trace')
    required=['receipt_sha256','object_sha256','original_output_root','files',
              'control_sha256','source_review_sha256']
    h.require(all(pin.get(k) is not None for k in required),
              'PENDING_CANONICAL_CONSUMERS: genuine accepted source/object/receipt pins are unresolved')
    h.require(pin.get('schema')=='p196-canonical10-accepted-intake-v1','Wrong upstream intake schema')
    for key in ['controller_sha256','legacy_control_sha256','control_sha256','source_review_sha256',
                'receipt_sha256','source_sha256','object_sha256','audit_sha256','grouping_sha256','dependencies_sha256']:
        h.require(isinstance(pin.get(key),str) and re.fullmatch(r'[0-9a-f]{64}',pin[key]),
                  'PENDING_CANONICAL_CONSUMERS: invalid or unresolved '+key)
    expected={'ACCEPTED.json','control.json','tools.json','source-review.json','dependency-reuse.json',
              'compile.json','compile.log','replay.json','replay.log','audit.json','audit.log',
              'grouping-map.json','ImportedAudit.lean','source','object'}
    h.require(isinstance(pin['files'],dict) and set(pin['files'])==expected,'Exact upstream evidence set required')
    for name,entry in pin['files'].items():
        h.require(isinstance(entry.get('sha256'),str) and re.fullmatch(r'[0-9a-f]{64}',entry['sha256'])
                  and type(entry.get('bytes')) is int and entry['bytes']>=0,
                  'PENDING_CANONICAL_CONSUMERS: unresolved actual evidence '+name)
    h.require(isinstance(pin['original_output_root'],str) and Path(pin['original_output_root']).is_absolute()
              and '..' not in Path(pin['original_output_root']).parts,'Actual original output root required')

def source_review(h,args,control):
    h.require(args.review and args.expected_review and args.allocation_reference,'Independent review and allocation required')
    raw=h.exact(args.review,args.expected_review);r=json.loads(raw)
    h.require(r['status']=='PASS_SOURCE_REVIEW' and r['control_sha256']==args.expected_control
              and r['runner_sha256']==control['files']['two_target_gate.py']['sha256']
              and r['target_source_sha256']=={m:t['source_sha256'] for m,t in control['targets'].items()}
              and r['native_processes_launched']==0 and r['reviewer'],'Two-target review differs')
    return raw

def stage(h,directory,args,control_raw,item,dependencies,evidence,review_raw):
    module=item['target']['module'];work=args.output/'work';snapshots={}
    def install(path,raw):
        h.install(path,raw);snapshots[str(path)]=sha(raw)
    for name,data in dependencies.items():
        for kind,extension in [('source','.lean'),('object','.olean'),('trace','.trace')]:
            if kind not in data:continue
            path=work/(name.replace('.','/')+extension);pin=data['files'][kind]
            h.require(not any(p.is_symlink() for p in [path,*path.parents]),'Dependency symlink rejected')
            path.parent.mkdir(parents=True,exist_ok=True);linked=False
            if pin['storage']=='file':
                origin=h.ordinary(Path(pin['path']))
                try:os.link(origin,path);linked=True
                except OSError as error:
                    if error.errno!=errno.EXDEV:raise
            if not linked:h.install(path,data[kind])
            h.require(path.read_bytes()==data[kind],'Staged dependency differs');snapshots[str(path)]=sha(data[kind])
    source=work/(module.replace('.','/')+'.lean');audit=args.output/'ImportedAudit.lean'
    install(source,item['source']);install(audit,item['audit'])
    install(args.output/'evidence/control.json',control_raw)
    install(args.output/'evidence/source-review.json',review_raw)
    if module==RESIDUE:
        install(args.output/'evidence/grouping-map.json',(directory/'ResidueGrouping.json').read_bytes())
        for name in ['ResidueSpacers','WideWordFacts','ResetPathCanonical','ResidueSharpness']:
            install(args.output/'evidence/owned-originals'/(name+'.lean.txt'),(directory/('Original_'+name+'.lean.txt')).read_bytes())
    for name,raw in evidence.items():install(args.output/'evidence/imported-acceptance'/name,raw)
    for path in directory.iterdir():
        if path.is_file():snapshots[str(path)]=h.digest(path)
    reuse={'status':'EXACT_ACCEPTED_IMPORTS_REUSED','module_count':len(dependencies),
        'modules':{name:{'source_sha256':sha(d['source']),'object_sha256':sha(d['object']),
                        'trace_sha256':sha(d['trace']) if 'trace' in d else None,
                        'acceptance':d['pin']['acceptance']} for name,d in dependencies.items()},
        'ordinary_files_only':True,'project_import_closure_complete':True,
        'old_dependency_compiler_invocations':0,'old_dependency_replays':0,'old_proof_credit_reissued':0}
    h.save(args.output/'evidence/dependency-reuse.json',reuse)
    snapshots[str(args.output/'evidence/dependency-reuse.json')]=h.digest(args.output/'evidence/dependency-reuse.json')
    return source,audit,snapshots,reuse

def execute_target(h,args,control,item,staged,accepted_consumer):
    source,audit,snapshots,reuse=staged;t=item['target'];module=t['module'];before=NATIVE_PROCESSES
    h.require(module in {ZERO,RESIDUE},'Unexpected target')
    h.validate_runtime(args,control)
    compiler=str(args.compiler.absolute());checker=str(args.checker.absolute())
    sysroot=args.compiler.absolute().parent.parent;obj=source.with_suffix('.olean')
    env=dict(os.environ,PATH=str(sysroot/'bin')+os.pathsep+os.environ.get('PATH',''),
        LEAN_SYSROOT=str(sysroot),LEAN_PATH=str(args.output/'work'),LEAN_NUM_THREADS='1',
        LD_LIBRARY_PATH=str(sysroot/'lib/lean')+os.pathsep+str(sysroot/'lib'))
    cpu=min(os.sched_getaffinity(0))
    tools={'compiler':compiler,'checker':checker,'compiler_sha256':h.digest(args.compiler),
        'checker_sha256':h.digest(args.checker),'checker_commit':control['checker_commit'],
        'runtime_export_receipt_sha256':h.digest(args.runtime_receipt),
        'runtime_manifest_sha256':control['runtime']['manifest_sha256'],
        'compiler_version_reused_from_accepted_receipt':accepted_consumer['tools']['compiler_version_reused_from_exact_core_receipt'],
        'controller_sha256':h.digest(__file__),'helper_sha256':control['files']['successor_gate.py']['sha256'],
        'control_sha256':args.expected_control,'source_review_sha256':args.expected_review,
        'allocation_reference':args.allocation_reference,'runtime_version_probe_invocations':0}
    h.save(args.output/'evidence/tools.json',tools)
    snapshots[str(args.output/'evidence/tools.json')]=h.digest(args.output/'evidence/tools.json')
    for path in [args.compiler,args.checker,args.runtime_receipt,args.runtime_receipt.parent/'runtime_manifest.json']:
        snapshots[str(path)]=h.digest(path)
    records=[run_stage(h,t,'compile',[compiler,'-DwarningAsError=true','-DElab.async=false','-j1','-o',str(obj),str(source)],
                       args,env,source,obj,audit,snapshots,cpu)]
    h.ordinary(obj);frozen=records[0]['object_sha256']
    h.require(h.digest(obj)==frozen,'Object changed after compile');snapshots[str(obj)]=frozen
    records.append(run_stage(h,t,'replay',[checker,'-v',module],args,env,source,obj,audit,snapshots,cpu))
    records.append(run_stage(h,t,'audit',[compiler,'-DwarningAsError=true','-DElab.async=false','-j1',str(audit)],
                             args,env,source,obj,audit,snapshots,cpu))
    h.require(all(r['input_object_sha256']==r['object_sha256']==frozen for r in records[1:]),'Frozen object differs across phases')
    parsed=h.parse_axioms((args.output/'evidence/audit.log').read_text(),t['endpoints'])
    h.require(len(parsed)==(3 if module==ZERO else 21) and h.digest(obj)==frozen and NATIVE_PROCESSES-before==3,
              'Exact target phase/audit count differs')
    h.check_snapshots(snapshots);h.validate_runtime(args,control)
    result={'status':t['status'],'module':module,'source_sha256':h.digest(source),'object_sha256':frozen,
        'object_bytes':obj.stat().st_size,'audit_sha256':h.digest(audit),'trace':None,
        'tools':tools,'records':records,'endpoints':t['endpoints'],'endpoint_axioms':parsed,
        'allowed_axioms':sorted(h.ALLOWED),'dependency_reuse':reuse,'target_compiles':1,'target_replays':1,
        'imported_audits':1,'dependency_compiles':0,'dependency_replays':0,'native_processes_launched':3,
        'cumulative_continuation_native_processes':NATIVE_PROCESSES,'new_math_credit':t['new_math_credit'],
        'new_mathematical_endpoints':0 if module==ZERO else 21,
        'unchanged_historical_object_regeneration':module==ZERO,'completed_utc':utc(),
        'scope':'One exact target only; no P196 resolution or repository-wide acceptance.'}
    if module==ZERO:result['historical_acceptance_provenance_only']=control['historical_zero']
    else:result['grouping_sha256']=t['grouping_sha256']
    h.save(args.output/'evidence/ACCEPTED.json',result)
    return result

# Corrected bounded phase function and the fixed two-target entrypoint follow.

def run_stage(h, target, stage, command, args, env, source, obj, audit, snapshots, cpu):
    global NATIVE_PROCESSES
    h.check_snapshots(snapshots)
    h.require(shutil.disk_usage(args.output).free >= 128*1024**2, 'Insufficient output space before native launch')
    if stage == 'compile':
        h.require(not obj.exists(), 'Fresh target object must not preexist')
    else:
        h.ordinary(obj)
    log = args.output/'evidence'/(stage+'.log')
    sidecar = args.output/'evidence'/(stage+'.json')
    h.require(not log.exists() and not sidecar.exists(), 'Existing stage evidence cannot be overwritten')
    record = {'stage': stage, 'command': command, 'cwd': str(args.output/'work'),
        'source_sha256': h.digest(source), 'audit_source_sha256': h.digest(audit),
        'LEAN_PATH': env['LEAN_PATH'], 'LEAN_SYSROOT': env['LEAN_SYSROOT'], 'LEAN_NUM_THREADS': env['LEAN_NUM_THREADS'],
        'limits': LIMITS, 'cpu_affinity': [cpu], 'allocation_reference': args.allocation_reference,
        'source_review_sha256': args.expected_review,
        'dependency_reuse_sha256': h.digest(args.output/'evidence/dependency-reuse.json'),
        'status': 'STARTED', 'started_utc': utc(), 'spawn_observed_utc': None,
        'ended_utc': None, 'termination_confirmed': False, 'exit_code': None}
    if obj.exists():
        record['input_object_sha256'] = h.digest(obj)
    h.save(sidecar, record); begin = time.monotonic(); process = None
    try:
        with log.open('xb') as handle:
            process = subprocess.Popen(command, cwd=args.output/'work', env=env, stdout=handle, stderr=subprocess.STDOUT,
                preexec_fn=lambda: limits(cpu), start_new_session=True)
            NATIVE_PROCESSES += 1
            record.update(pid=process.pid, spawn_observed_utc=utc()); h.save(sidecar, record)
            try:
                record['exit_code'] = process.wait(timeout=SECONDS)
                record['status'] = 'PASS' if record['exit_code'] == 0 else 'FAIL'
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL); process.wait()
                record.update(exit_code=124, native_returncode=process.returncode, status='TIMEOUT')
            record.update(ended_utc=utc(), termination_confirmed=True)
    except BaseException as error:
        if process is not None and process.poll() is None:
            os.killpg(process.pid, signal.SIGKILL); process.wait()
        record.update(status='FAIL', exception=type(error).__name__+': '+str(error), ended_utc=utc(),
                      termination_confirmed=process is None or process.returncode is not None)
        if process is not None:
            record['native_returncode'] = process.returncode
    record['seconds'] = time.monotonic()-begin
    if log.exists():
        text = log.read_text(errors='replace'); record['log_sha256'] = h.digest(log)
        if FATAL.search(text):
            record.update(status='FAIL', fatal_log_pattern=True)
        if stage == 'replay' and record['status'] == 'PASS' and text.splitlines() != ['replaying '+target['module']]:
            record.update(status='FAIL', replay_target_error='Expected exactly the one new module')
    try:
        h.check_snapshots(snapshots)
        if obj.exists():
            h.ordinary(obj); record.update(object_sha256=h.digest(obj), object_bytes=obj.stat().st_size)
        if stage != 'compile':
            h.require(record.get('input_object_sha256') == record.get('object_sha256'), 'Object changed during '+stage)
    except Exception as error:
        record.update(status='FAIL', binding_error=str(error))
    h.save(sidecar, record)
    h.require(record['status'] == 'PASS' and record['exit_code'] == 0, stage+' failed; exact logs and receipts retained')
    return record

def continuation(args,data):
    h,policy,legacy,control,raw,targets,grouping,old,subset,directory=data
    consumer_pin_guard(h,control)
    h.require(os.environ.get('GITHUB_ACTIONS')=='true','This continuation is hosted only')
    h.require(args.canonical_intake is not None,'Actual CanonicalConsumers artifact intake is required')
    review_raw=source_review(h,args,control)
    h.require('canonical_intake.py' in control['files'],'Exact upstream intake validator must be pinned')
    intake=load('continuation_canonical10_intake',directory/'canonical_intake.py')
    h.validate_runtime(args,control)
    payload,evidence,manifest,core=legacy.dependency_inputs(h,policy,
        SimpleNamespace(dependencies=directory/'dependencies-67.json'),old)
    accepted,consumer,consumer_evidence=intake.validate_canonical10(h,policy,
        control['canonical_consumers_required'],args.canonical_intake,payload,old)
    historical=json.loads(evidence['original-full-92af-receipt.json'])
    h.require(historical['source_modules_sha256'][ZERO]==targets[ZERO]['target']['source_sha256']
              and historical['phases']['kernel_replay']['accepted_module_keys'][ZERO]
              ==control['historical_zero']['accepted_kernel_key'],'Historical ZeroMass identity differs')
    zero_dependencies={n:payload[n] for n in subset['modules']}
    zero_args=SimpleNamespace(**vars(args));zero_args.output=args.output/'ZeroMass3';zero_args.output.mkdir()
    zero_evidence={'original-full-92af-receipt.json':evidence['original-full-92af-receipt.json'],
        'dependencies-17.json':(directory/'dependencies-17.json').read_bytes(),
        'historical-recovery-contract.json':(directory/'original-recovery-contract.json').read_bytes()}
    staged=stage(h,directory,zero_args,raw,targets[ZERO],zero_dependencies,zero_evidence,review_raw)
    zero_accepted=execute_target(h,zero_args,control,targets[ZERO],staged,accepted)
    zero_source=staged[0];zero_object=zero_source.with_suffix('.olean')
    zero_receipt=zero_args.output/'evidence/ACCEPTED.json';zero_receipt_sha=h.digest(zero_receipt)
    def pin(path):return {'storage':'file','path':str(path),'sha256':h.digest(path),'bytes':path.stat().st_size}
    zero_files={'source':pin(zero_source),'object':pin(zero_object)}
    zero_entry={'source':h.exact(zero_source,zero_accepted['source_sha256']),
        'object':h.exact(zero_object,zero_accepted['object_sha256']),'files':zero_files,
        'pin':{'files':zero_files,'imports':targets[ZERO]['target']['imports'],
               'acceptance':{'kind':'regenerated_zero_mass_standalone','receipt_sha256':zero_receipt_sha,
                             'source_sha256':zero_accepted['source_sha256'],'object_sha256':zero_accepted['object_sha256'],
                             'new_math_credit':0,'trace':None}}}
    residue_dependencies=dict(payload);residue_dependencies[CONSUMER]=consumer;residue_dependencies[ZERO]=zero_entry
    h.require(len(residue_dependencies)==69 and closure(h,targets[RESIDUE]['target']['imports'],
              {n:d['pin'] for n,d in residue_dependencies.items()})==set(residue_dependencies),'Actual69 closure differs')
    residue_evidence=dict(evidence)
    residue_evidence.update({'canonical10/'+n:b for n,b in consumer_evidence.items()})
    for path in sorted((zero_args.output/'evidence').rglob('*')):
        if path.is_file():residue_evidence['zeromass3/'+path.relative_to(zero_args.output/'evidence').as_posix()]=path.read_bytes()
    residue_evidence['zeromass3/ImportedAudit.lean']=staged[1].read_bytes()
    residue_evidence['grouping-map.json']=grouping
    residue_args=SimpleNamespace(**vars(args));residue_args.output=args.output/'ResidueConsumers21';residue_args.output.mkdir()
    staged_residue=stage(h,directory,residue_args,raw,targets[RESIDUE],residue_dependencies,residue_evidence,review_raw)
    execute_target(h,residue_args,control,targets[RESIDUE],staged_residue,accepted)
    h.require(NATIVE_PROCESSES==6,'Exactly six bounded native phases are required')
    result={'status':'EXACT_ZEROMASS3_RECOVERY_AND_RESIDUE21_GATES_PASS',
        'targets':[ZERO,RESIDUE],'zeromass_receipt_sha256':zero_receipt_sha,
        'residue_receipt_sha256':h.digest(residue_args.output/'evidence/ACCEPTED.json'),
        'historical_math_credit':0,'new_mathematical_endpoints':21,'native_processes_launched':6,
        'dependency_compiler_invocations':0,'dependency_replays':0,'completed_utc':utc()}
    h.save(args.output/'ACCEPTED-CONTINUATION.json',result)
    return result

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--control',type=Path,default=Path(__file__).with_name('two_target_control.json'))
    parser.add_argument('--expected-control',required=True)
    parser.add_argument('--output',type=Path,required=True)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--check-only',action='store_true');mode.add_argument('--execute',action='store_true')
    parser.add_argument('--canonical-intake',type=Path)
    parser.add_argument('--review',type=Path);parser.add_argument('--expected-review');parser.add_argument('--allocation-reference')
    args=parser.parse_args();args.output=args.output.absolute();writable=False
    try:
        if args.output.parent!=Path('/tmp') or not args.output.name.startswith('p196-r20-zero-residue-'):
            raise ValueError('Fresh private /tmp/p196-r20-zero-residue-* output required')
        if args.output.exists() or any(p.is_symlink() for p in [args.output,*args.output.parents]):
            raise ValueError('Existing output or symlink rejected')
        args.output.mkdir(mode=0o700);writable=True
        data=exact_inputs(args);h=data[0];control=data[3]
        h.require(control['targets'][ZERO]['new_math_credit']==0 and control['targets'][RESIDUE]['new_math_credit']==21,
                  'Exact old/new mathematical credit differs')
        args.compiler=Path(control['compiler_path']);args.checker=Path(control['checker_path'])
        args.runtime_receipt=Path('/workspace/scratch/ffba608bf883/native_runtime/export_evidence/export_receipt.json')
        if args.check_only:
            try:consumer_pin_guard(h,control);ready=True;reason=None
            except ValueError as error:ready=False;reason=str(error)
            result={'status':'STATIC_SOURCE_ONLY_NO_NATIVE_ACCEPTANCE','source_hashes':{m:t['source_sha256']for m,t in control['targets'].items()},
                'control_sha256':args.expected_control,'execution_pin_guard_satisfied':ready,'blocked_reason':reason,
                'import_closure_counts':[17,69],'native_processes_launched':0,'canonical_consumers_acceptance_assumed':False}
        else:result=continuation(args,data)
        h.save(args.output/'gate-result.json',result);print(json.dumps(result,sort_keys=True));return 0
    except Exception as error:
        result={'status':'FAIL','error':type(error).__name__+': '+str(error),'native_processes_launched':NATIVE_PROCESSES,
                'recorded_utc':utc(),'scope':'No acceptance is inferred from a failed or incomplete run.'}
        if writable:(args.output/'gate-result.json').write_text(json.dumps(result,indent=2)+'\n')
        print(json.dumps(result),file=sys.stderr);return 1

if __name__=='__main__':sys.exit(main())
