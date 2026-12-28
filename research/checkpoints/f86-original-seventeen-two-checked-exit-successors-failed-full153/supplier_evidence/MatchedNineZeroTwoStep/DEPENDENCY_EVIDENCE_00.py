import hashlib, json, os, pathlib, re, resource, signal, subprocess, time
root = pathlib.Path(__file__).resolve().parent
runtime = pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
foundation_root = pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects')
foundation = foundation_root / 'P196/Foundations/LychrelDigitSums.olean'
lean = runtime / 'lean4/bin/lean'
checker = runtime / 'checker/.lake/build/bin/lean4checker'
module = 'MatchedNineZeroTwoStep'
flags = ['-j1', '-s65536', '-DElab.async=false', '-DwarningAsError=true', '-DautoImplicit=false']
limits = {'memory_bytes': 8589934592, 'cpu_seconds': 60, 'wall_seconds': 60, 'cpus': 1, 'stack_bytes': 67108864}
def binding(p):
    b = pathlib.Path(p).read_bytes()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(), 'git_blob_sha1': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), 'mode': '100644'}
assert binding(lean)['sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert binding(checker)['sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert binding(foundation)['sha256'] == 'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
dependency_objects = {'/workspace/scratch/uniform-future-nine-seven-transition-0001/FutureNineSevenTransition.olean': 'c55d360caa10f84b0b8d567be08044845f162156c376f42632bebb7784cdb80a', '/workspace/scratch/root64-seventeen-one-nine-nine-column26/SeventeenOneNineNineColumn26.olean': '7306ea85f4949ef27a29f22ba03794fcb10a954ad9f631f9a8031978b2366393', '/workspace/scratch/root64-seventeen-one-history24/SeventeenOneHistory24.olean': '60cefa2a7f625d2efde14904fcd00fd08965c5fdb3a8afe61373671a7ecf898f', '/workspace/scratch/uniform-future-nine-frame-0001/FutureNineFrame.olean': '16e06c5c0d984018fc95011e6423725f2ed16b5840f57a76ab9c860363a0452a', '/workspace/scratch/root64-seventeen-one-nine-nine-future26/SeventeenOneNineNineFuture26.olean': '4e0ef10194c2d7e93316f032066991720538b07ab913058d297fb37f554e82bd', '/workspace/scratch/root64-seventeen-one-nine-nine-future25/SeventeenOneNineNineFuture25.olean': 'fea0aecc05ededb31cd34ab77b7c5605a92cbb30355d66d08f1beba3eedfd275', '/workspace/scratch/root64-seventeen-one-column24/SeventeenOneColumn24Scalar.olean': '0c346c569bfb5724caaffd4ddf55f5a97c1258ebdf464bc8246c451748825307', '/workspace/scratch/root64-seventeen-one-future24/SeventeenOneFuture24.olean': '93a70bbde021afee74370af7108b554d53aad58bc66a87a3069301c06e8e3382', '/workspace/scratch/uniform-nine-matched-ancestor-ports-0001/NineMatchedAncestorPorts.olean': '52be3fdb9444012b1af381f6567bf4f1b57f4c1cac788cf40bcbb21afa9adf28', '/workspace/scratch/audit-complementary-nine-seven-ports-0001/ComplementaryNineSevenPorts.olean': 'a74fe6f6cc6b058f35da5f5259f2c5f38e4663252e37070c1a13e8e9e4025a58'}
for path, expected in dependency_objects.items(): assert binding(path)['sha256'] == expected
obj = root / (module+'.olean')
assert not obj.exists() and not (root/'LEAN_VERIFICATION.json').exists()
env = dict(os.environ)
env['LEAN_PATH'] = os.pathsep.join([str(root), *['/workspace/scratch/audit-complementary-nine-seven-ports-0001', '/workspace/scratch/root64-seventeen-one-column24', '/workspace/scratch/root64-seventeen-one-future24', '/workspace/scratch/root64-seventeen-one-history24', '/workspace/scratch/root64-seventeen-one-nine-nine-column26', '/workspace/scratch/root64-seventeen-one-nine-nine-future25', '/workspace/scratch/root64-seventeen-one-nine-nine-future26', '/workspace/scratch/uniform-future-nine-frame-0001', '/workspace/scratch/uniform-future-nine-seven-transition-0001', '/workspace/scratch/uniform-nine-matched-ancestor-ports-0001'], str(foundation_root), str(runtime/'lean4/lib/lean')])
env['LD_LIBRARY_PATH'] = str(runtime/'lean4/lib/lean')
env['PATH'] = str(runtime/'lean4/bin') + os.pathsep + env.get('PATH','')
cpu = min(os.sched_getaffinity(0))
def setup():
    os.setsid(); os.sched_setaffinity(0,{cpu})
    resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],limits['memory_bytes']))
    resource.setrlimit(resource.RLIMIT_CPU,(60,60))
    resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],limits['stack_bytes']))
    measured={'memory':list(resource.getrlimit(resource.RLIMIT_AS)),'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'affinity':sorted(os.sched_getaffinity(0))}
    assert measured['memory']==[8589934592,8589934592] and measured['cpu']==[60,60] and measured['stack']==[67108864,67108864] and len(measured['affinity'])==1
    with (root/(stage+'.resource.json')).open('x') as f: json.dump(measured,f,sort_keys=True)
report = {'schema':1,'status':'RUNNING','source':binding(root/(module+'.lean')),'audit':binding(root/(module+'Audit.lean')),'foundation':binding(foundation),'runtime':{'compiler':binding(lean),'checker':binding(checker)},'limits':limits,'stages':[],'full_project_endpoint_compiled':False,'accepted_global_pool_change':0,'P196':'UNDECIDED'}
def save():
    (root/'LEAN_VERIFICATION.json').write_text(json.dumps(report,indent=2)+'\n')
commands = [('compile',[str(lean),*flags,'-o',module+'.olean',module+'.lean']),('official_replay',[str(checker),module]),('imported_audit',[str(lean),*flags,module+'Audit.lean'])]
for stage,command in commands:
    path = root/(stage+'.log'); assert not path.exists()
    start = time.monotonic(); timed_out = False
    with path.open('xb') as log:
        process = subprocess.Popen(command,cwd=root,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=setup)
        try: code = process.wait(timeout=60)
        except subprocess.TimeoutExpired:
            timed_out=True; os.killpg(process.pid,signal.SIGKILL); code=process.wait()
    row={'stage':stage,'command':command,'cwd':str(root),'returncode':code,'seconds':time.monotonic()-start,'timed_out':timed_out,'log':path.name,'log_sha256':binding(path)['sha256'],'foundation_sha256_after':binding(foundation)['sha256']}
    assert binding(root/(module+'.lean'))==report['source'] and binding(root/(module+'Audit.lean'))==report['audit']
    assert row['foundation_sha256_after']==report['foundation']['sha256']
    if obj.exists(): row['object']=binding(obj)
    row['dependency_objects_unchanged'] = all(binding(path)['sha256'] == expected for path, expected in dependency_objects.items())
    assert row['dependency_objects_unchanged']
    row['resource_evidence']=json.loads((root/(stage+'.resource.json')).read_text())
    row['resource_evidence_binding']=binding(root/(stage+'.resource.json'))
    report['stages'].append(row); save(); print(json.dumps(row),flush=True)
    if code!=0 or timed_out: report['status']='FAILED'; save(); break
    if stage=='compile': report['object']=binding(obj)
    else: assert binding(obj)==report['object']
else:
    text=(root/'compile.log').read_text()+(root/'imported_audit.log').read_text()
    groups=re.findall(r'depends on axioms: \[([^\]]*)\]',text); assert len(groups)==2 and 'sorryAx' not in text
    axioms=sorted({a.strip() for g in groups for a in g.split(',') if a.strip()}); assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
    report['axioms']=axioms; report['status']='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'; save()
print(json.dumps({'status':report['status'],'stages':len(report['stages']),'P196':'UNDECIDED'}),flush=True)


