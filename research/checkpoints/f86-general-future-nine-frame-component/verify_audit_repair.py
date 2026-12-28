import hashlib, json, os, pathlib, re, resource, signal, subprocess, time
root = pathlib.Path(__file__).resolve().parent
runtime = pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
foundation_root = pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects')
foundation = foundation_root / 'P196/Foundations/LychrelDigitSums.olean'
lean = runtime / 'lean4/bin/lean'
checker = runtime / 'checker/.lake/build/bin/lean4checker'
module = 'FutureNineFrame'
flags = ['-j1', '-s65536', '-DElab.async=false', '-DwarningAsError=true', '-DautoImplicit=false']
limits = {'memory_bytes': 8589934592, 'cpu_seconds': 60, 'wall_seconds': 60, 'cpus': 1, 'stack_bytes': 67108864}
def binding(p):
    b = pathlib.Path(p).read_bytes()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(), 'git_blob_sha1': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), 'mode': '100644'}
assert binding(lean)['sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert binding(checker)['sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert binding(foundation)['sha256'] == 'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
dependency_objects = {
    '/workspace/scratch/root64-seventeen-one-nine-nine-future26/SeventeenOneNineNineFuture26.olean': '4e0ef10194c2d7e93316f032066991720538b07ab913058d297fb37f554e82bd',
    '/workspace/scratch/root64-seventeen-one-nine-nine-future25/SeventeenOneNineNineFuture25.olean': 'fea0aecc05ededb31cd34ab77b7c5605a92cbb30355d66d08f1beba3eedfd275',
    '/workspace/scratch/root64-seventeen-one-column24/SeventeenOneColumn24Scalar.olean': '0c346c569bfb5724caaffd4ddf55f5a97c1258ebdf464bc8246c451748825307',
    '/workspace/scratch/root64-seventeen-one-future24/SeventeenOneFuture24.olean': '93a70bbde021afee74370af7108b554d53aad58bc66a87a3069301c06e8e3382'
}
for path, expected in dependency_objects.items(): assert binding(path)['sha256'] == expected
env = dict(os.environ)
env['LEAN_PATH'] = os.pathsep.join(map(str,[root,pathlib.Path('/workspace/scratch/root64-seventeen-one-nine-nine-future26'),pathlib.Path('/workspace/scratch/root64-seventeen-one-nine-nine-future25'),pathlib.Path('/workspace/scratch/root64-seventeen-one-column24'),pathlib.Path('/workspace/scratch/root64-seventeen-one-future24'),foundation_root,runtime/'lean4/lib/lean']))
env['LD_LIBRARY_PATH'] = str(runtime/'lean4/lib/lean')
env['PATH'] = str(runtime/'lean4/bin') + os.pathsep + env.get('PATH','')
cpu = min(os.sched_getaffinity(0))
def setup():
    os.setsid(); os.sched_setaffinity(0,{cpu})
    resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],limits['memory_bytes']))
    resource.setrlimit(resource.RLIMIT_CPU,(60,60))
    resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],limits['stack_bytes']))
obj = root / (module+'.olean')
old = json.loads((root/'failed_attempt1/LEAN_VERIFICATION.json').read_text())
assert old['status']=='FAILED' and len(old['stages'])==3
assert [x['returncode'] for x in old['stages']]==[0,0,1]
assert binding(root/(module+'.lean')) == old['source']
assert binding(obj) == old['object']
for row in old['stages'][:2]:
    assert binding(root/row['log'])['sha256'] == row['log_sha256']
    assert row['object'] == old['object']
report = dict(old)
report['status']='RUNNING_AUDIT_ONLY_REPAIR'
report['audit']=binding(root/(module+'Audit.lean'))
report['stages']=old['stages'][:2]
report['reused_successful_stage_evidence']={'record':'failed_attempt1/LEAN_VERIFICATION.json','record_binding':binding(root/'failed_attempt1/LEAN_VERIFICATION.json'),'stages':['compile','official_replay'],'initial_audit_not_used_by_these_stages':old['audit'],'source_and_object_unchanged':True}
report['process_counters']={'prior_actual_processes':3,'current_audit_processes':1,'total_actual_processes':4,'source_recompilations':0,'official_replay_repeats':0}
def save():
    (root/'LEAN_VERIFICATION.json').write_text(json.dumps(report,indent=2)+'\n')
save()
stage='imported_audit';command=[str(lean),*flags,module+'Audit.lean'];path=root/'imported_audit_repaired.log';assert not path.exists()
start=time.monotonic();timed_out=False
with path.open('xb') as log:
    process=subprocess.Popen(command,cwd=root,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=setup)
    try:code=process.wait(timeout=60)
    except subprocess.TimeoutExpired:
        timed_out=True;os.killpg(process.pid,signal.SIGKILL);code=process.wait()
row={'stage':stage,'command':command,'cwd':str(root),'returncode':code,'seconds':time.monotonic()-start,'timed_out':timed_out,'log':path.name,'log_sha256':binding(path)['sha256'],'foundation_sha256_after':binding(foundation)['sha256'],'object':binding(obj),'dependency_objects_unchanged':all(binding(p)['sha256']==h for p,h in dependency_objects.items())}
assert row['object']==old['object'] and binding(root/(module+'.lean'))==old['source']
assert row['foundation_sha256_after']==old['foundation']['sha256'] and row['dependency_objects_unchanged']
assert binding(root/(module+'Audit.lean'))==report['audit']
report['stages'].append(row)
if code!=0 or timed_out:report['status']='FAILED_AUDIT_REPAIR'
else:
    text=(root/'compile.log').read_text()+path.read_text()
    groups=re.findall(r'depends on axioms: \[([^\]]*)\]',text);assert len(groups)==4 and 'sorryAx' not in text
    assert (root/'official_replay.log').read_bytes()==b''
    axioms=sorted({a.strip() for g in groups for a in g.split(',') if a.strip()});assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
    report['axioms']=axioms;report['status']='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
save();print(json.dumps(row),flush=True);print(json.dumps({'status':report['status'],'process_counters':report['process_counters']}),flush=True)
