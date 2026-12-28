import hashlib, json, os, pathlib, re, resource, signal, subprocess, time
root = pathlib.Path(__file__).resolve().parent
runtime = pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
foundation_root = pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects')
foundation = foundation_root / 'P196/Foundations/LychrelDigitSums.olean'
lean = runtime / 'lean4/bin/lean'
checker = runtime / 'checker/.lake/build/bin/lean4checker'
module = 'SeventeenOneU26OneElevenThirteenElevenExclusion'
flags = ['-j1', '-s65536', '-DElab.async=false', '-DwarningAsError=true', '-DautoImplicit=false']
limits = {'memory_bytes': 8589934592, 'cpu_seconds': 60, 'wall_seconds': 60, 'cpus': 1, 'stack_bytes': 67108864}
def binding(p):
    b = pathlib.Path(p).read_bytes()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(), 'git_blob_sha1': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), 'mode': '100644'}
assert binding(lean)['sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert binding(checker)['sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert binding(foundation)['sha256'] == 'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
dependency_objects = {'/workspace/scratch/root64-seventeen-one-nine-nine-ancestor26/SeventeenOneNineNineAncestor26.olean': '2e035bbacdde1eaa16e66a3fe80bde7669b93f2764c9655d6e36d4135e898dba', '/workspace/scratch/root64-seventeen-one-history25/SeventeenOneHistory25.olean': '22fcfc2ce4431790d6258b68c4688fe7fe81602da49416c704e932e9d4f04b0b', '/workspace/scratch/root64-seventeen-one-column25/SeventeenOneColumn25.olean': '0cb0524376fe459b30a9fbcab2a25f687a200162397ec2169418a8dc9ebc5fea', '/workspace/scratch/root64-seventeen-one-history24/SeventeenOneHistory24.olean': '60cefa2a7f625d2efde14904fcd00fd08965c5fdb3a8afe61373671a7ecf898f', '/workspace/scratch/root64-seventeen-one-column24/SeventeenOneColumn24Scalar.olean': '0c346c569bfb5724caaffd4ddf55f5a97c1258ebdf464bc8246c451748825307', '/workspace/scratch/root64-seventeen-one-future24/SeventeenOneFuture24.olean': '93a70bbde021afee74370af7108b554d53aad58bc66a87a3069301c06e8e3382', '/workspace/scratch/root64-seventeen-one-nine-nine-ports26/SeventeenOneNineNinePorts26.olean': 'ae29082056cb2b8ce691a3460430ffbb3706e4e707322fce7705ba639df9a9c9', '/workspace/scratch/root64-seventeen-one-nine-nine-future26/SeventeenOneNineNineFuture26.olean': '4e0ef10194c2d7e93316f032066991720538b07ab913058d297fb37f554e82bd', '/workspace/scratch/root64-seventeen-one-nine-nine-future25/SeventeenOneNineNineFuture25.olean': 'fea0aecc05ededb31cd34ab77b7c5605a92cbb30355d66d08f1beba3eedfd275', '/workspace/scratch/root64-seventeen-one-nine-nine-column26/SeventeenOneNineNineColumn26.olean': '7306ea85f4949ef27a29f22ba03794fcb10a954ad9f631f9a8031978b2366393', '/workspace/scratch/audit-seventeen-one-nine-nine-u26-one-0001/SeventeenOneU26OneForward27.olean': 'b564e57a57d5568160dfb10d4214e06e8b9d181b89eff450af3d5e02d7a4c328', '/workspace/scratch/audit-seventeen-one-u26-one-nine27-bounds29-0001/SeventeenOneU26OneNine27Bounds29.olean': '2ea208bac449424d8c3a0a1a9a3f9db630760ea85a26f12724748a58a278a1c2', '/workspace/scratch/audit-seventeen-one-u26-one-nine27-scalar2829-0001/SeventeenOneU26OneNine27Scalar2829.olean': '0ab73442980f1f7d8a3265805ccf8ada757880a880d5ab9af022d1d57b413d0d', '/workspace/scratch/audit-seventeen-one-u26-one-nine27-future-frame28-0001/SeventeenOneU26OneNine27FutureFrame28.olean': '850bb1c30ed8cb867bdad017fe00222d1a8af07484bf3aa4ce27b337a958fcb7', '/workspace/scratch/audit-seventeen-one-u26-one-nine27-transitions-0001/SeventeenOneU26OneNine27Transitions2829.olean': 'fd2ddaf8c8988b638e31434030149b6826181b80413406222134e72b5d26a0a0', '/workspace/scratch/audit-seventeen-one-u26-one-nine27-ten-nine-exclusion-0001/SeventeenOneU26OneNine27TenNineExclusion.olean': '88475560284b32629a7f00c75191dd086184f171119feb29898b92252d856fd1', '/workspace/scratch/audit-seventeen-one-u26-one-q28-two-scalar30-0001/SeventeenOneU26OneQ28TwoScalar30.olean': '4af7cd73d4a3208dcccd8a6df03c90a6679bad33b51a177d91c28db2c58de0a7', '/workspace/scratch/audit-seventeen-one-u26-one-q28-two-future30-0001/SeventeenOneU26OneQ28TwoFuture30.olean': '38ac0a174a27deb00a7ffe7f6d8a4fc5075d2b368ad603c02f8735892c8a8a3c'}
dependency_objects['/workspace/scratch/audit-seventeen-one-u26-one-q28-two-future-upper30-0001/SeventeenOneU26OneQ28TwoFutureUpper30.olean'] = 'b825f5f15392053953ad497f6c9df2aaa959d13f042dd786bf1013995d361a0a'
dependency_objects['/workspace/scratch/audit-seventeen-one-u26-one-q28-two-exclusion-0001/SeventeenOneU26OneQ28TwoExclusion.olean'] = 'da0fc7bc0085d45cfb39901b3ba04ba0469dc628bb1da05cb3ad24fd0810f173'
dependency_objects['/workspace/scratch/audit-same-zero-double-growth-port-0001/ZeroDoubleGrowthPort.olean'] = '3cb4b64256c0e12ce3b132165590c8e9616b0cffad5e377588fbd0f25687f953'
dependency_objects['/workspace/scratch/audit-same-one-double-growth-port-0001/OneDoubleGrowthPort.olean'] = 'e819333904a1b5fd961f5a51eae403e6e6b54422e597ec85c7195a6fc56da072'
dependency_objects['/workspace/scratch/audit-seventeen-one-u26-one-eleven28-twentyone29-0001/SeventeenOneU26OneEleven28TwentyOneRows29.olean'] = 'fc610c9755347d06c0bb5fb4db56f5aed4cbf1efd8f54bd6aa2f3fd8bbbcde6a'
dependency_objects['/workspace/scratch/audit-seventeen-one-u26-one-four-future-tails30-0001/SeventeenOneU26OneFourFutureTails30.olean'] = '96919f6e75d4d93954e591081c212573dfe3989fc40fd48fa645d1a7a51ba143'
dependency_objects['/workspace/scratch/audit-same-two-double-growth-port-0001/TwoDoubleGrowthPort.olean'] = 'f97832e3fb1ff635cea5ad22cfcb907ebedcdc5f02638f3706ac2baaeda94700'
dependency_objects['/workspace/scratch/audit-seventeen-one-u26-one-nine-two-future-lower30-0001/SeventeenOneU26OneNineTwoFutureLower30.olean'] = 'b536a29df7ae85e2ff633cfe0d1ef81ca97cebc44c591ed7259000b4f84f81fc'
dependency_objects['/workspace/scratch/audit-seventeen-one-u26-one-ten28-sixteen29-0001/SeventeenOneU26OneTen28SixteenRows29.olean'] = '66d08d57285b71fcc14da3318b5c6908ce591ef133a940a1da05bca9ca6133b3'
dependency_objects['/workspace/scratch/audit-seventeen-one-u26-one-eleven28-twenty29-0001/SeventeenOneU26OneEleven28TwentyRows29.olean'] = '3c8109079a0268955d92f73329ef1fc03b4eac5dcb291bf92f6955768fd213f9'
dependency_objects['/workspace/scratch/audit-seventeen-one-u26-one-twelve28-sixteen29-0001/SeventeenOneU26OneTwelve28SixteenRows29.olean'] = 'ddf2430d51eb34236aa6fe8dc44ddb6eaa5ddf0211650e930b0a81901e54d8f3'
dependency_objects['/workspace/scratch/audit-seventeen-one-u26-one-fiftytwo-pairs-0001/SeventeenOneU26OneFiftyTwoPairs2829.olean'] = '8524ae955af168e356da3d7a7c0a40e475164cfdfd917c57bc42fdee46e22db6'
dependency_objects['/workspace/scratch/audit-seventeen-one-u26-one-thirteen-sixteen-future-lower30-0001/SeventeenOneU26OneThirteenSixteenFutureLower30.olean'] = '6b002b9ec26866e076352faf4c9979798a3ca85a1495b637d42d9c5339dc4dfa'
dependency_objects['/workspace/scratch/audit-growing-nine-reflected-obstruction-0001/GrowingNineReflectedObstruction.olean'] = 'bffd13d606e54bf635aed9d8996e67c11cb584858834a9f6351a130890a3fb08'
for path, expected in dependency_objects.items(): assert binding(path)['sha256'] == expected
obj = root / (module+'.olean')
assert not obj.exists() and not (root/'LEAN_VERIFICATION.json').exists()
env = dict(os.environ)
env['LEAN_PATH'] = os.pathsep.join([str(root),'/workspace/scratch/audit-seventeen-one-u26-one-fiftytwo-pairs-0001','/workspace/scratch/audit-seventeen-one-u26-one-thirteen-sixteen-future-lower30-0001','/workspace/scratch/audit-growing-nine-reflected-obstruction-0001','/workspace/scratch/audit-seventeen-one-u26-one-ten28-sixteen29-0001','/workspace/scratch/audit-seventeen-one-u26-one-eleven28-twenty29-0001','/workspace/scratch/audit-seventeen-one-u26-one-twelve28-sixteen29-0001','/workspace/scratch/audit-seventeen-one-u26-one-nine-two-future-lower30-0001','/workspace/scratch/audit-same-two-double-growth-port-0001','/workspace/scratch/audit-seventeen-one-u26-one-eleven28-twentyone29-0001','/workspace/scratch/audit-seventeen-one-u26-one-four-future-tails30-0001','/workspace/scratch/audit-same-one-double-growth-port-0001','/workspace/scratch/audit-seventeen-one-u26-one-q28-two-exclusion-0001','/workspace/scratch/audit-same-zero-double-growth-port-0001','/workspace/scratch/audit-seventeen-one-u26-one-q28-two-future-upper30-0001','/workspace/scratch/audit-seventeen-one-u26-one-nine27-ten-nine-exclusion-0001','/workspace/scratch/audit-seventeen-one-u26-one-q28-two-scalar30-0001','/workspace/scratch/audit-seventeen-one-u26-one-q28-two-future30-0001','/workspace/scratch/audit-seventeen-one-u26-one-nine27-transitions-0001','/workspace/scratch/audit-seventeen-one-u26-one-nine27-future-frame28-0001', '/workspace/scratch/audit-seventeen-one-u26-one-nine27-bounds29-0001', '/workspace/scratch/audit-seventeen-one-u26-one-nine27-scalar2829-0001', *['/workspace/scratch/audit-seventeen-one-nine-nine-u26-one-0001', '/workspace/scratch/root64-seventeen-one-column24', '/workspace/scratch/root64-seventeen-one-column25', '/workspace/scratch/root64-seventeen-one-future24', '/workspace/scratch/root64-seventeen-one-history24', '/workspace/scratch/root64-seventeen-one-history25', '/workspace/scratch/root64-seventeen-one-nine-nine-ancestor26', '/workspace/scratch/root64-seventeen-one-nine-nine-column26', '/workspace/scratch/root64-seventeen-one-nine-nine-future25', '/workspace/scratch/root64-seventeen-one-nine-nine-future26', '/workspace/scratch/root64-seventeen-one-nine-nine-ports26'], str(foundation_root), str(runtime/'lean4/lib/lean')])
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


