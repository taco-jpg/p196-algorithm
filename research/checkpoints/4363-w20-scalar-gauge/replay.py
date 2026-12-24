"""Replay exact successfully built gauge modules with the unchanged checker.
Never accepts a failed/mismatched compile receipt as a valid object.
"""
import hashlib,json,os,pathlib,resource,subprocess,sys,time
root=pathlib.Path(__file__).resolve().parent
runtime=pathlib.Path('/workspace/scratch/3bf3583add39/p196_runtime/installed')
checker=runtime/'bin/lean4checker'
expected_checker='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(checker)==expected_checker
env=os.environ.copy();env['PATH']=str(runtime/'lean-4.19.0-linux/bin')+':'+env['PATH']
env['LEAN_NUM_THREADS']='1';env['LEAN_PATH']=str(root)+':'+str(root/'deps')
def limit():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
    os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
dependencies=['T240Spec','GaugeDraft','GaugeLists','GaugeFrame','GaugePhysical','GaugeCycle']
pins={}
for m in dependencies:
    p=root/(m+'.lean');o=root/(m+'.olean')
    if p.exists() and o.exists():pins[m]={'source_sha256':sha(p),'object_sha256':sha(o)}
for m in ['P196.PaperCarryCentralizer.Classification','P196.PaperCarryCentralizer.Words','P196.Drafts.Agent120NeutralBandCalibration.A120Base']:
    p=root/'deps'/pathlib.Path(*m.split('.'));pins[m]={'source_sha256':sha(p.with_suffix('.lean')),'object_sha256':sha(p.with_suffix('.olean'))}
for module in sys.argv[1:]:
    receipt=json.loads((root/(module+'-build.json')).read_text())
    assert receipt['exit_code']==0,(module,'failed compile')
    assert pins[module]['source_sha256']==receipt['source_sha256'],(module,'source mismatch')
    assert pins[module]['object_sha256']==receipt['object_sha256'],(module,'object mismatch')
    log=root/(module+'-replay.log');start=time.monotonic();r=None
    output={'module':module,'status':'RUNNING','checker_sha256':expected_checker,'limits':{'address_bytes':8*1024**3,'cpu_seconds':1200,'wall_seconds':1250,'lean_threads':1,'cpu_affinity_count':1},'pins':pins,'compile_receipt':receipt}
    target=root/(module+'-verification.json');target.write_text(json.dumps(output,indent=2)+'\n')
    try:
        with log.open('w') as out:
            r=subprocess.run([str(checker),module],cwd=root,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=limit,timeout=1250)
        output.update(exit_code=r.returncode,status='PASS' if r.returncode==0 else 'FAIL')
    except Exception as error:
        output.update(status='FAILED_EXCEPTION',error=repr(error))
        raise
    finally:
        output.update(seconds=time.monotonic()-start,log_sha256=sha(log))
        target.write_text(json.dumps(output,indent=2)+'\n');print(json.dumps(output),flush=True)
    print(log.read_text(),flush=True)
    if r.returncode:sys.exit(r.returncode)
