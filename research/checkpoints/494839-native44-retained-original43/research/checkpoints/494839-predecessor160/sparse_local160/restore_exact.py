from pathlib import Path
import ast,datetime,hashlib,json,os,stat,subprocess,sys,time,traceback
ROOT=Path(__file__).resolve().parent
PLAN=ROOT/'RESTORATION_PLAN.json'
def pin(data):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}
def file_pin(path):
    return pin(Path(path).read_bytes())
def save(name,value):
    with (ROOT/name).open('x',encoding='utf8') as f:
        json.dump(value,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
    return file_pin(ROOT/name)
def regular(path):
    p=Path(path)
    if p.is_symlink() or not stat.S_ISREG(p.stat().st_mode):raise RuntimeError('not a regular file '+str(p))
    return p
def exact(path,expected):
    p=regular(path);data=p.read_bytes()
    if pin(data)!=expected:raise RuntimeError('exact identity mismatch '+str(p))
    return data
def candidate(entry):
    p=regular(entry['candidate']);data=p.read_bytes();added_lf=False
    if pin(data)!=entry['pin']:
        if not data.endswith(b'\n') or pin(data[:-1])!=entry['pin']:raise RuntimeError('candidate mismatch '+str(p))
        data=data[:-1];added_lf=True
    target=Path(entry['target'])
    if target.is_symlink():raise RuntimeError('target symlink '+str(target))
    reused=target.exists()
    if reused:exact(target,entry['pin'])
    else:
        target.parent.mkdir(parents=True,exist_ok=True)
        with target.open('xb') as f:f.write(data);f.flush();os.fsync(f.fileno())
        target.chmod(0o444)
        exact(target,entry['pin'])
    return {'target':str(target),'pin':entry['pin'],'candidate':str(p),'writer_added_one_terminal_lf':added_lf,'existing_exact_target_reused':reused}
def absent(output):
    p=Path(output)
    if p.exists() or p.is_symlink():raise RuntimeError('STOP_EXISTING_SPARSE_OUTPUT '+str(p))
    return {'output_directory_exists':False,'HOST_ATTEMPT_STARTED':False,'INVOCATION_LOCK':False,'QUERY_STARTED':False}
started=time.monotonic()
p=json.loads(PLAN.read_text())
before=absent(p['sparse_output'])
save('RESTORATION_STARTED.json',{'schema':'P196.sparse-fresh-host-restoration-started.v1','utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'plan':file_pin(PLAN),'utility':file_pin(__file__),'markers':before,'query_invocations':0})
try:
    restored=[candidate(e) for e in p['sources']+p['raw_inputs']]
    parts=[candidate(e) for e in p['two_parts']]
    two=p['two_expected'];target=Path(two['path'])
    assembled=bytearray()
    for i,e in enumerate(p['two_parts']):
        if e['part']!=i:raise RuntimeError('part order')
        raw=exact(e['target'],e['pin'])
        if raw.endswith(b'\n') or len(raw.split(b'\n'))!=e['returned_line_segments']:raise RuntimeError('part line boundary')
        assembled.extend(raw);assembled.extend(b'\n')
    if pin(assembled)!=two['pin']:raise RuntimeError('full twoBase assembly mismatch')
    reused=target.exists()
    if reused:exact(target,two['pin'])
    else:
        if target.is_symlink():raise RuntimeError('twoBase target symlink')
        with target.open('xb') as f:f.write(assembled);f.flush();os.fsync(f.fileno())
        target.chmod(0o444)
    exact(target,two['pin'])
    third=p['third_verify_only'];exact(third['path'],third['pin'])
    all_inputs=[{'argument':e['argument'],'path':e['path'],'pin':file_pin(e['path']),'expected':e['pin'],'exact':file_pin(e['path'])==e['pin']} for e in p['inputs']]
    if len(all_inputs)!=8 or not all(e['exact'] for e in all_inputs):raise RuntimeError('complete input closure')
    monitor=next(e for e in p['sources'] if e['kind']=='monitor')
    ast.parse(exact(monitor['target'],monitor['pin']),filename=monitor['target'])
    parse=[{'kind':'monitor','method':'ast.parse only; no import or execution','pin':monitor['pin'],'status':'PASS'}]
    node=Path(p['node_path']);regular(node.resolve(strict=True));node_pin=file_pin(node)
    for kind in ['worker','math']:
        entry=next(e for e in p['sources'] if e['kind']==kind)
        stdout=ROOT/(kind.upper()+'_PARSE_STDOUT.txt');stderr=ROOT/(kind.upper()+'_PARSE_STDERR.txt')
        command=[str(node),'--max-old-space-size=1536','--check',entry['target']]
        env=dict(os.environ);env.pop('NODE_OPTIONS',None)
        tick=time.monotonic()
        with stdout.open('xb') as out,stderr.open('xb') as err:
            result=subprocess.run(command,stdin=subprocess.DEVNULL,stdout=out,stderr=err,env=env,timeout=15,check=False)
        record={'kind':kind,'command':command,'returncode':result.returncode,'seconds':time.monotonic()-tick,'stdout':file_pin(stdout),'stderr':file_pin(stderr),'pin':entry['pin'],'function_invocations':0}
        parse.append(record)
        if result.returncode!=0:raise RuntimeError('parse failed '+kind)
    after=absent(p['sparse_output'])
    receipt={'schema':'P196.sparse-fresh-host-restoration-and-parse.v1','status':'PASS_ALL_EXACT_INPUTS_CURRENT_CONTROL_AND_PARSE_ONLY',
      'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'elapsed_seconds':time.monotonic()-started,'plan':file_pin(PLAN),'utility':file_pin(__file__),
      'restored':restored,'two_parts':parts,'twoBase':{'path':str(target),'pin':two['pin'],'join':'one LF after every exact original chunk','existing_exact_target_reused':reused},
      'thirdBase_verified_only':third,'root_third_restoration_receipt':p['third_restoration_root_receipt'],'all_eight_inputs':all_inputs,
      'node':{'path':str(node),'realpath':str(node.resolve()),'pin':node_pin},'python_version':sys.version,'parse_only':parse,
      'markers_before':before,'markers_after':after,'previous_control_review':p['previous_control_review'],'previous_host_preparation_failure':p['previous_host_preparation_failure'],
      'query_invocations':0,'model_invocations':0,'Lean_invocations':0,'monitor_invocations':0,'worker_invocations':0,'hosted_activations':0,
      'qualification':'Transport, hashing, exact newline reconstruction, and source parsing only. The exclusive sparse output directory was not created. Root retains the sole future invocation lease.'}
    rp=save('FRESH_HOST_RESTORATION.json',receipt)
    print(json.dumps({'status':receipt['status'],'receipt':rp,'sources':len(p['sources']),'restored_inputs':7,'verified_inputs':8,'two_parts':13,'parse_status':'PASS','query_invocations':0,'output_exists':False}))
except BaseException as error:
    save('RESTORATION_FAILURE.json',{'schema':'P196.sparse-fresh-host-restoration-failure.v1','type':type(error).__name__,'error':str(error),'traceback':traceback.format_exc(),'query_invocations':0,'monitor_invocations':0,'worker_invocations':0})
    raise
