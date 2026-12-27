import hashlib, json, os, pathlib, re, resource, signal, subprocess, time
root = pathlib.Path(__file__).resolve().parent
runtime = pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
foundation_root = pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects')
foundation = foundation_root / 'P196/Foundations/LychrelDigitSums.olean'
lean = runtime / 'lean4/bin/lean'
checker = runtime / 'checker/.lake/build/bin/lean4checker'
module = 'SeventeenOneColumn24Scalar'
flags = ['-j1', '-s65536', '-DElab.async=false', '-DwarningAsError=true', '-DautoImplicit=false']
limits = {'memory_bytes': 8589934592, 'cpu_seconds': 60, 'wall_seconds': 60, 'cpus': 1, 'stack_bytes': 67108864}
def binding(p):
    b = pathlib.Path(p).read_bytes()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(), 'git_blob_sha1': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), 'mode': '100644'}
assert binding(lean)['sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert binding(checker)['sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert binding(foundation)['sha256'] == 'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
obj = root / (module+'.olean')
assert obj.exists() and (root/'LEAN_VERIFICATION.json').exists()
env = dict(os.environ)
env['LEAN_PATH'] = os.pathsep.join(map(str,[root,foundation_root,runtime/'lean4/lib/lean']))
env['LD_LIBRARY_PATH'] = str(runtime/'lean4/lib/lean')
cpu = min(os.sched_getaffinity(0))
def setup():
    os.setsid(); os.sched_setaffinity(0,{cpu})
    resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],limits['memory_bytes']))
    resource.setrlimit(resource.RLIMIT_CPU,(60,60))
    resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],limits['stack_bytes']))

env['PATH'] = str(runtime/'lean4/bin') + os.pathsep + env.get('PATH','')
prior=json.loads((root/'failed_replay_environment/LEAN_VERIFICATION.json').read_text())
assert prior['stages'][0]['returncode']==0 and prior['stages'][1]['returncode']==1
assert binding(obj)==prior['object']
assert binding(root/(module+'.lean'))==prior['source'] and binding(root/(module+'Audit.lean'))==prior['audit']
report=dict(prior)
report['status']='RECOVERING_REPLAY_EXECUTABLE_LOOKUP'
report['failed_prior_replay']=prior['stages'][1]
report['stages']=[prior['stages'][0]]
report['environment_repair']={'prior_PATH_lean':None,'PATH_prefix':str(runtime/'lean4/bin'),'source_changed':False,'compile_repeated':False}
def save():
    (root/'LEAN_VERIFICATION.json').write_text(json.dumps(report,indent=2)+'\n')
commands=[('official_replay',[str(checker),module],'official_replay_path_fixed.log'),('imported_audit',[str(lean),*flags,module+'Audit.lean'],'imported_audit.log')]
for stage,command,filename in commands:
    path=root/filename;assert not path.exists();start=time.monotonic();timed_out=False
    with path.open('xb') as log:
        process=subprocess.Popen(command,cwd=root,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=setup)
        try:code=process.wait(timeout=60)
        except subprocess.TimeoutExpired:
            timed_out=True;os.killpg(process.pid,signal.SIGKILL);code=process.wait()
    row={'stage':stage,'command':command,'cwd':str(root),'returncode':code,'seconds':time.monotonic()-start,'timed_out':timed_out,'log':filename,'log_sha256':binding(path)['sha256'],'foundation_sha256_after':binding(foundation)['sha256'],'object':binding(obj)}
    assert binding(obj)==prior['object'] and row['foundation_sha256_after']==prior['foundation']['sha256']
    report['stages'].append(row);save();print(json.dumps(row),flush=True)
    if code!=0 or timed_out:report['status']='FAILED';save();break
else:
    text=(root/'compile.log').read_text()+(root/'imported_audit.log').read_text();groups=re.findall(r'depends on axioms: \[([^\]]*)\]',text);assert len(groups)==6 and 'sorryAx' not in text
    axioms=sorted({a.strip() for g in groups for a in g.split(',') if a.strip()});assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
    report['axioms']=axioms;report['status']='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT';save()
print(json.dumps({'status':report['status'],'successful_stages':len(report['stages']),'compile_repeated':False}),flush=True)
