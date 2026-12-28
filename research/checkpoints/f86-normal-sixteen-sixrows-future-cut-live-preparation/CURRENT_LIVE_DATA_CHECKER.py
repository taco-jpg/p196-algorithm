from pathlib import Path
import ast, hashlib, json, os, traceback

here=Path(__file__).resolve().parent
root=here.parent
checks=[]
report={'schema':1,'status':'RUNNING_DATA_ONLY','checks':checks,
        'native_processes':0,'Lean_or_checker_invocations':0,
        'historical_suites_rerun':0,'materializer_reexecuted':False}
def pin(path):
    path=Path(path)
    size=path.stat().st_size
    sha=hashlib.sha256()
    git=hashlib.sha1(b'blob '+str(size).encode()+b'\0')
    seen=0
    with path.open('rb') as f:
        for block in iter(lambda:f.read(1048576),b''):
            seen+=len(block);sha.update(block);git.update(block)
    assert seen==size
    return {'bytes':size,'sha256':sha.hexdigest(),'git_blob_sha1':git.hexdigest(),'mode':'100644'}
def need(name,value):
    checks.append({'name':name,'pass':bool(value)})
    if not value:raise AssertionError(name)
def load(name):return json.loads((root/name).read_text())
try:
    frozen=json.loads((here/'FROZEN_PREPARATION_ROWS.json').read_text())
    for row in frozen['rows']:
        need('frozen complete body '+row['path'],pin(root/row['path'])=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']})
    plan=load('PLANNED_OBJECT_OVERLAY.json')
    physical=load('PHYSICAL_OVERLAY_READBACK.json')
    runtime=load('RUNTIME_BINDINGS.json')
    authority=load('attempt_01/NATIVE_SLOT_AUTHORITY.json')
    interface=load('PUBLIC_INTERFACES.json')
    need('materializer completed with no native',physical['status']=='PASS_STREAMED_EXACT55_OVERLAY_NO_NATIVE' and physical['native_processes']==0)
    need('physical receipt exact plan',physical['plan']==pin(root/'PLANNED_OBJECT_OVERLAY.json'))
    need('all55 physical rows',len(physical['rows'])==len(plan['module_path_and_whole_byte_bindings'])==55)
    actual={r['relative_path']:r for r in physical['rows']}
    for row in plan['module_path_and_whole_byte_bindings']:
        got=actual[row['relative_path']]
        need('streamed exact object '+row['module'],got['binding']==row['expected_binding'] and got['original_path']==row['original_path'] and got['overlay_path']==row['overlay_path'])
        path=Path(got['overlay_path'])
        stat=path.stat()
        need('installed regular object identity '+row['module'],path.is_file() and not path.is_symlink() and stat.st_size==got['binding']['bytes'] and stat.st_dev==got['overlay_device'] and stat.st_ino==got['overlay_inode'])
    need('project54 Foundation1',physical['project_inputs']==54 and physical['separate_foundation']==1 and physical['total_inputs']==55)
    need('unique55 actual paths',len(actual)==55)
    for row in plan['source_and_audit_copies']:
        need('current whole source copy '+row['overlay_path'],pin(row['original_path'])==row['binding']==pin(row['overlay_path']))
    for key in ['compiler','checker']:
        need('current runtime streamed result '+key,physical['runtime'][key]=={k:runtime[key][k] for k in ['bytes','sha256','git_blob_sha1','mode']})
    need('full5145 runtime equivalence not asserted',physical['whole5145_runtime_equivalence'] is False)
    need('CPU2 currently allowed',2 in os.sched_getaffinity(0))
    wrapper=root/'attempt_01/verify_three_stages.py'
    source=wrapper.read_text()
    tree=ast.parse(source,filename=str(wrapper))
    ast.parse((root/'MATERIALIZE_EXACT_OVERLAY.py').read_text())
    need('both current Python bodies parse',True)
    def assigned(name):
        matches=[n.value for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in n.targets)]
        assert len(matches)==1,name
        return matches[0]
    def evaluate(n,values):
        if isinstance(n,ast.Constant):return n.value
        if isinstance(n,ast.Name):return values[n.id]
        if isinstance(n,ast.List):
            out=[]
            for x in n.elts:
                if isinstance(x,ast.Starred):out.extend(evaluate(x.value,values))
                else:out.append(evaluate(x,values))
            return out
        if isinstance(n,ast.Tuple):return tuple(evaluate(x,values) for x in n.elts)
        if isinstance(n,ast.BinOp) and isinstance(n.op,ast.Add):return evaluate(n.left,values)+evaluate(n.right,values)
        if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='str' and len(n.args)==1:return str(evaluate(n.args[0],values))
        raise AssertionError(ast.dump(n))
    module=ast.literal_eval(assigned('module'))
    flags=ast.literal_eval(assigned('flags'))
    limits=ast.literal_eval(assigned('limits'))
    endpoints=ast.literal_eval(assigned('endpoints'))
    need('actual module argument',module==interface['module']=='NormalSixteenSixRowsFutureCut')
    need('actual4 endpoint arguments',endpoints==[g['name'] for g in interface['generic_interfaces']]+[interface['endpoint']])
    need('actual strict limits',limits=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
    env={'lean':runtime['compiler']['path'],'checker':runtime['checker']['path'],'obj':plan['planned_output_object'],'module':module,'flags':flags}
    commands=evaluate(assigned('commands'),env)
    expected=[('compile',[env['lean'],'-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false','-o',env['obj'],module+'.lean']),('official_replay',[env['checker'],module]),('imported_audit',[env['lean'],'-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false',module+'Audit.lean'])]
    need('actual producer3 stage command binding',commands==expected)
    calls=[n for n in ast.walk(tree) if isinstance(n,ast.Call)]
    popen=[n for n in calls if isinstance(n.func,ast.Attribute) and isinstance(n.func.value,ast.Name) and n.func.value.id=='subprocess' and n.func.attr=='Popen']
    need('one structural native callsite',len(popen)==1)
    call=popen[0]
    need('actual callsite command forwarding',len(call.args)==1 and isinstance(call.args[0],ast.Name) and call.args[0].id=='command')
    kw={k.arg:k.value for k in call.keywords}
    need('actual native cwd forwarding',isinstance(kw['cwd'],ast.Name) and kw['cwd'].id=='source_root')
    need('actual environment forwarding',isinstance(kw['env'],ast.Name) and kw['env'].id=='env')
    need('actual resource preexec forwarding',isinstance(kw['preexec_fn'],ast.Name) and kw['preexec_fn'].id=='setup')
    pairs={}
    for call in calls:
        if isinstance(call.func,ast.Attribute) and isinstance(call.func.value,ast.Name) and call.func.value.id=='resource' and call.func.attr=='setrlimit':
            pairs[call.args[0].attr]=ast.literal_eval(call.args[1])
    need('actual child resource limits',pairs=={'RLIMIT_AS':(8589934592,8589934592),'RLIMIT_CPU':(60,60),'RLIMIT_STACK':(67108864,67108864)})
    waits=[n for n in calls if isinstance(n.func,ast.Attribute) and n.func.attr=='wait' and any(k.arg=='timeout' for k in n.keywords)]
    need('actual60 second stage wait',len(waits)==1 and {k.arg:ast.literal_eval(k.value) for k in waits[0].keywords}=={'timeout':60})
    need('fixed exact two-root search path',plan['planned_lean_path']==[str(root/'objects'),str(Path(runtime['runtime_root'])/'lean4/lib/lean')])
    need('new output absent',not Path(plan['planned_output_object']).exists())
    need('no current native report or logs',not (root/'attempt_01/LEAN_VERIFICATION.json').exists() and not list((root/'attempt_01').glob('*.log')) and not list((root/'attempt_01').glob('*.resource.json')))
    need('historical offline authority unchanged and disabled',authority['authorized'] is False and authority['task'] is None and authority['restoration_verified'] is False)
    report.update({'status':'PASS_LIVE_RESTORATION_AND_CURRENT_CALL_BINDINGS','check_count':len(checks),'failed_count':0,
        'wrapper':pin(wrapper),'materializer':pin(root/'MATERIALIZE_EXACT_OVERLAY.py'),
        'physical_readback':pin(root/'PHYSICAL_OVERLAY_READBACK.json'),'input_map':pin(root/'PLANNED_OBJECT_OVERLAY.json'),
        'project_inputs':54,'foundation':1,'total_inputs':55,'CPU2_allowed':True,
        'current_native_authorized':False,'current_object':None,'Root_review_pending':True,
        'commands_reviewed_as_DATA':commands,'runtime_equivalence_5145':False,
        'physical_hashes_reused_from_one_materialization':True,
        'no_Lean_or_checker_executed':True})
except Exception as error:
    report.update({'status':'FAILED_LIVE_DATA_ONLY','check_count':len(checks),
        'failed_count':sum(not x['pass'] for x in checks),'error':type(error).__name__+': '+str(error),
        'traceback':traceback.format_exc()})
finally:
    with (here/'CURRENT_LIVE_DATA_REPORT.json').open('x') as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'native_processes':0}))
assert report['status']=='PASS_LIVE_RESTORATION_AND_CURRENT_CALL_BINDINGS'
