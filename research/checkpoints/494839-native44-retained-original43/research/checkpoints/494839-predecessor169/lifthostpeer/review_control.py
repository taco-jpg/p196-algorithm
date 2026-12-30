from pathlib import Path
import ast, difflib, hashlib, json, shutil
ROOT=Path('/workspace/scratch/494839441414')
OUT=ROOT/'frontier_fourth_chosen_lift_control_review'
AUTHOR=ROOT/'root_fourth_chosen_lift'
OUT.mkdir(parents=True,exist_ok=True)
def pin(raw):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
def save(path,value):
    raw=(json.dumps(value,ensure_ascii=False,indent=2)+'\n').encode();path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(raw);return pin(raw)
checks=[]
def check(name,condition,detail=None):
    checks.append({'id':name,'pass':bool(condition),'detail':detail});assert condition,name
old=(AUTHOR/'history/before_host_failure_retention/run_once.py').read_text()
new=(AUTHOR/'run_once.py').read_text()
old_pin,new_pin=pin(old.encode()),pin(new.encode())
check('old-runner-pin',old_pin['git_blob']=='84a579498a499a30e9e72f59e66e5362dd67a642')
check('current-runner-pin',new_pin['git_blob']=='4e079b9e3baef0dad63fb9f78e03b7483aee17d4')
author_inverse=json.loads((AUTHOR/'HOST_FAILURE_RETENTION_INVERSE.json').read_text())
check('author-before-pin',author_inverse['before']==old_pin)
check('author-after-pin',author_inverse['after']==new_pin)
before,after=author_inverse['body_region']['before'],author_inverse['body_region']['after']
check('complete-changed-body-present',old.count(before)==1 and new.count(after)==1)
edits=[
 {'before':"'child_invocations':1},indent=2)", 'after':"'launch_attempts':1,'child_process_started':'NOT_YET_OBSERVED'},indent=2)"},
 {'before':before,'after':after},
 {'before':'sys.exit(rc if termination is None else 124)',
  'after':'sys.exit(rc if termination is None and rc is not None else 125 if child is None else 124)'}]
forward=old
for i,e in enumerate(edits):
    check('unique-forward-region-'+str(i),forward.count(e['before'])==1);forward=forward.replace(e['before'],e['after'])
check('whole-forward-identity',forward==new)
backward=new
for i,e in reversed(list(enumerate(edits))):
    check('unique-backward-region-'+str(i),backward.count(e['after'])==1);backward=backward.replace(e['after'],e['before'])
check('whole-backward-identity',backward==old)
nt,ot=ast.parse(new),ast.parse(old)
check('syntax-only-parse',isinstance(nt,ast.Module))
functions={}
for name in ['pin','limits']:
    ns=next(n for n in ast.walk(nt) if isinstance(n,ast.FunctionDef) and n.name==name)
    os=next(n for n in ast.walk(ot) if isinstance(n,ast.FunctionDef) and n.name==name)
    a,b=ast.get_source_segment(new,ns),ast.get_source_segment(old,os)
    check('complete-unchanged-function-'+name,a==b)
    functions[name]={'full':a,'full_pin':pin(a.encode()),'line_start':ns.lineno,'line_end':ns.end_lineno}
check('only-two-helper-functions',len([n for n in ast.walk(nt) if isinstance(n,ast.FunctionDef)])==2)
check('exact-single-Popen',sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=='Popen' for n in ast.walk(nt))==1)
check('no-loop-retry',not any(isinstance(n,(ast.For,ast.While,ast.AsyncFor)) for n in ast.walk(nt)))
check('no-shell-command','shell=True' not in new)
check('worker-pin-checked',"'git_blob':'4a31c7ee969e1f1d35c7723843e2d3d65cad38ba','bytes':9487,'sha256':'f42ec6363c10b8127930dcdb1898295b4d1747f44815c9ff07dc245ff8c120cb'" in new)
worker=(AUTHOR/'lift_saved_paths.py').read_bytes()
check('actual-worker-still-exact',pin(worker)['git_blob']=='4a31c7ee969e1f1d35c7723843e2d3d65cad38ba')
check('output-absent',not (AUTHOR/'execution01').exists() and not (AUTHOR/'execution01').is_symlink())
check('host-absent',not (AUTHOR/'host01').exists() and not (AUTHOR/'host01').is_symlink())
fragments={
 'source-regular':"assert SOURCE.is_file() and not SOURCE.is_symlink()",
 'output-preflight':"assert not (P/'execution01').exists() and not (P/'execution01').is_symlink()",
 'exclusive-host':"H.mkdir(exist_ok=False)",
 'exact-command':"command=[sys.executable,str(SOURCE)]",
 'one-gib-address-space':'resource.setrlimit(resource.RLIMIT_AS,(1073741824,1073741824))',
 '64-mib-file':'resource.setrlimit(resource.RLIMIT_FSIZE,(67108864,67108864))',
 'core-disabled':'resource.setrlimit(resource.RLIMIT_CORE,(0,0))',
 'child-group':'start_new_session=True,preexec_fn=limits',
 'stdout-exclusive':"(H/'STDOUT.txt').open('xb')",
 'stderr-exclusive':"(H/'STDERR.txt').open('xb')",
 '30-second-wait':'try:rc=child.wait(timeout=30)',
 'timeout-marker':"termination='OUTER_WALL_TIMEOUT'",
 'kill-owned-group':'os.killpg(child.pid,signal.SIGKILL)',
 'kill-race-tolerated':'except ProcessLookupError:pass',
 'bounded-reap':'rc=child.wait(timeout=5)',
 'interrupt-retained':'except BaseException as e:',
 'launch-failure-class':"termination='LAUNCH_FAILED' if child is None else 'HOST_WAIT_FAILED'",
 'unknown-reap-status':'except subprocess.TimeoutExpired:rc=None',
 'postwait-observation':"if elapsed>30 and termination is None:termination='POST_WAIT_DEADLINE_OVERRUN'",
 'actual-rc':"'returncode':rc",
 'observed-start-only':"'launch_attempts':1,'child_process_started':child is not None",
 'error-retention':"'error':launch_error",
 'receipt-write':"(H/'PROCESS.json').write_text",
 'exact-result-pin':"if result.is_file():receipt['result']=pin(result.read_bytes())",
 'failed-launch-exit':'else 125 if child is None else 124'}
for label,fragment in fragments.items():check('control-'+label,fragment in new,fragment)
check('receipt-after-finally',new.index('finally:')<new.index("receipt={'source'")<new.index("(H/'PROCESS.json').write_text"))
check('source-pin-before-latch',new.index('assert pin(raw)==')<new.index('H.mkdir(exist_ok=False)'))
check('latch-before-launch',new.index('H.mkdir(exist_ok=False)')<new.index('subprocess.Popen'))
check('started-before-launch',new.index("(H/'STARTED.json').write_text")<new.index('subprocess.Popen'))
manual=[
 {'topic':'exact input route','verdict':'PASS','evidence':'The outer runner invokes only the exact reviewed4a31 worker through the current Python executable. The worker authenticates all four complete inputs and keeps all189 original positive paths fixed.'},
 {'topic':'one-call boundary','verdict':'PASS','evidence':'The original execution directory must be absent. Exclusive host01 creation occurs before the sole Popen. Neither failure path retries or clears either latch.'},
 {'topic':'resource boundary','verdict':'PASS','evidence':'Child address space is capped at1GiB, each child-written regular file at64MiB, core output at0. The child has a30s wait deadline. Deadline/exit races are classified after wait. Bounded5s cleanup waits are failure-path cleanup, not ordinary successful work.'},
 {'topic':'launch and termination failures','verdict':'PASS','evidence':'No Popen handle is assumed before assignment. Launch failures retain type/message and exit125. Timeout or wait failure sends SIGKILL to the owned process group, tolerates ProcessLookupError, and preserves unknown final returncode if reaping times out.'},
 {'topic':'recording qualification','verdict':'PASS_WITH_EXPLICIT_SCOPE','evidence':'child_process_started means that Popen returned an owned handle. On a launch exception, false is not evidence that no OS fork was attempted. launch_attempts=1 and the exclusive host latch forbid another invocation regardless.'},
 {'topic':'custody','verdict':'PASS','evidence':'Original stdout/stderr are separate exclusive files; PROCESS retains their complete pins, actual returncode or unknown, termination, elapsed observation and any result bytes. A retained result does not override a nonzero host outcome.'},
 {'topic':'permission and scope','verdict':'PASS','evidence':'This is source review only. No runner, worker, query, compiler or original source proof was invoked. No native cohort or active ref was modified.'}]

copies=[
 ('root_fourth_chosen_lift/run_once.py','subject/run_once.py'),
 ('root_fourth_chosen_lift/history/before_host_failure_retention/run_once.py','history/initial_runner/run_once.py'),
 ('root_fourth_chosen_lift/HOST_FAILURE_RETENTION_INVERSE.json','history/AUTHOR_INVERSE.json'),
 ('frontier_fourth_chosen_lift_review/REVIEW.json','prerequisite/WORKER_REVIEW.json'),
 ('frontier_fourth_chosen_lift_review/HANDOFF.json','prerequisite/WORKER_HANDOFF.json'),
 ('frontier_persistent_one_lift_review/REVIEW.json','prerequisite/LEAN_BRIDGE_REVIEW.json')]
for relative,target in copies:
    dst=OUT/target;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/relative,dst)
save(OUT/'history/initial_runner/FINDINGS.json',{'schema':'p196-chosen-lift-outer-control-preinvoke-findings-v1',
 'source':old_pin,'status':'RESOLVED_BY_CURRENT_EXACT_SUCCESSOR','findings':[
 'No observed post-wait elapsed>30 classification in the original.',
 'Popen failure or killpg ProcessLookupError bypassed PROCESS.json in the original.'],
 'query_invocations':0,'runner_invocations':0})
inverse_pin=save(OUT/'WHOLE_RUNNER_INVERSE.json',{'schema':'p196-chosen-lift-outer-whole-inverse-v1',
 'before':old_pin,'after':new_pin,'operations':edits,'whole_forward_matches':forward==new,'whole_backward_matches':backward==old})
comparison_pin=save(OUT/'COMPLETE_CONTROL_COMPARISON.json',{'schema':'p196-chosen-lift-outer-control-comparison-v1',
 'source':new_pin,'full_source':new,'prior_full_source':old,'functions':functions,'checks':checks,'check_count':len(checks),
 'all_pass':all(c['pass'] for c in checks),'manual':manual,'whole_inverse':inverse_pin,
 'runner_invocations':0,'worker_invocations':0,'query_invocations':0})
report_pin=save(OUT/'REVIEW.json',{'schema':'p196-chosen-lift-outer-control-independent-review-v1',
 'status':'PASS_STATIC_CONTROL_ONLY_NOT_INVOKED','source':new_pin,'worker':pin(worker),
 'worker_peer':'28fc1242dd70955a3a745a606808a2160e37e604','Lean_bridge_peer':'9704252766cf491b75a4d05c7aabcd126213826a',
 'comparison':comparison_pin,'whole_inverse':inverse_pin,'check_count':len(checks),'complete_unchanged_helpers':2,
 'verdict':'Both concrete pre-invocation control defects are resolved. No further concrete source/control blocker was found.',
 'manual':manual,'query_invocations':0,'runner_invocations':0,'compiler_invocations':0})
entries=[]
for p in sorted(OUT.rglob('*')):
    if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json','PUBLICATION.json','UPLOAD_BUNDLE.json']:
        entries.append({'path':str(p.relative_to(OUT)),**pin(p.read_bytes())})
worker_index=json.loads((ROOT/'frontier_fourth_chosen_lift_review/INDEX.json').read_text())
for e in worker_index['files']:
    entries.append({**e,'path':'history/worker-peer/'+e['path'],'retained_exact_alias':True})
for rel in ['INDEX.json','HANDOFF.json','PUBLICATION.json']:
    p=ROOT/'frontier_fourth_chosen_lift_review'/rel
    entries.append({'path':'history/worker-peer/'+rel,**pin(p.read_bytes()),'retained_exact_alias':True})
index_pin=save(OUT/'INDEX.json',{'schema':'p196-chosen-lift-outer-control-index-v1','files':entries,'review':report_pin,
 'worker_peer_history_complete':True,'subject_status':'NOT_INVOKED'})
handoff_pin=save(OUT/'HANDOFF.json',{'schema':'p196-chosen-lift-outer-control-handoff-v1',
 'status':'PASS_STATIC_CONTROL_ONLY_NOT_INVOKED','source':new_pin,'worker':pin(worker),
 'review':report_pin,'comparison':comparison_pin,'whole_inverse':inverse_pin,'index':index_pin,'files':len(entries),
 'check_count':len(checks),'runner_invocations':0,'worker_invocations':0,'query_invocations':0})
print(json.dumps({'review':report_pin,'comparison':comparison_pin,'inverse':inverse_pin,'index':index_pin,
 'handoff':handoff_pin,'checks':len(checks),'files':len(entries)}))
