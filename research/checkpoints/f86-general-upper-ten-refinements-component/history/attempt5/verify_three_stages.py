import hashlib, json, os, pathlib, re, resource, signal, subprocess, time
root = pathlib.Path(__file__).resolve().parent
runtime = pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
foundation_root = pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects')
foundation = foundation_root / 'P196/Foundations/LychrelDigitSums.olean'
lean = runtime / 'lean4/bin/lean'
checker = runtime / 'checker/.lake/build/bin/lean4checker'
module = 'UpperTenRefinements'
flags = ['-j1', '-s65536', '-DElab.async=false', '-DwarningAsError=true', '-DautoImplicit=false']
limits = {'memory_bytes': 8589934592, 'cpu_seconds': 60, 'wall_seconds': 60, 'cpus': 1, 'stack_bytes': 67108864}
def binding(p):
    b = pathlib.Path(p).read_bytes()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(), 'git_blob_sha1': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), 'mode': '100644'}
assert binding(lean)['sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert binding(checker)['sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert binding(foundation)['sha256'] == 'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
dependency_objects = {'/workspace/scratch/uniform-eleven-upper-mismatch-0001/ElevenUpperMismatchTransition.olean': 'ad7b7b19693f4c57bbf1686b211835663dd51e048d3ed44a8551e75827bf2a80', '/workspace/scratch/uniform-future-nine-four-transition-0001/FutureNineFourTransition.olean': 'e0841d7938165b65c538f02422da33be35b8ee8ec84c2b76a068aeeb34a788ba', '/workspace/scratch/uniform-future-nine-two-transition-0001/FutureNineTwoTransition.olean': '989fa05013c9b79e4e8ff2f37edc6bce29fabc2d87737cd3c258c46d9ee98ffe', '/workspace/scratch/audit-seventeen-one-nine-nine-u26-one-0001/SeventeenOneU26OneForward27.olean': 'b564e57a57d5568160dfb10d4214e06e8b9d181b89eff450af3d5e02d7a4c328', '/workspace/scratch/root64-seventeen-one-nine-nine-ancestor26/SeventeenOneNineNineAncestor26.olean': '2e035bbacdde1eaa16e66a3fe80bde7669b93f2764c9655d6e36d4135e898dba', '/workspace/scratch/root64-seventeen-one-history25/SeventeenOneHistory25.olean': '22fcfc2ce4431790d6258b68c4688fe7fe81602da49416c704e932e9d4f04b0b', '/workspace/scratch/root64-seventeen-one-column25/SeventeenOneColumn25.olean': '0cb0524376fe459b30a9fbcab2a25f687a200162397ec2169418a8dc9ebc5fea', '/workspace/scratch/root64-seventeen-one-history24/SeventeenOneHistory24.olean': '60cefa2a7f625d2efde14904fcd00fd08965c5fdb3a8afe61373671a7ecf898f', '/workspace/scratch/root64-seventeen-one-column24/SeventeenOneColumn24Scalar.olean': '0c346c569bfb5724caaffd4ddf55f5a97c1258ebdf464bc8246c451748825307', '/workspace/scratch/root64-seventeen-one-future24/SeventeenOneFuture24.olean': '93a70bbde021afee74370af7108b554d53aad58bc66a87a3069301c06e8e3382', '/workspace/scratch/root64-seventeen-one-nine-nine-ports26/SeventeenOneNineNinePorts26.olean': 'ae29082056cb2b8ce691a3460430ffbb3706e4e707322fce7705ba639df9a9c9', '/workspace/scratch/root64-seventeen-one-nine-nine-future26/SeventeenOneNineNineFuture26.olean': '4e0ef10194c2d7e93316f032066991720538b07ab913058d297fb37f554e82bd', '/workspace/scratch/root64-seventeen-one-nine-nine-future25/SeventeenOneNineNineFuture25.olean': 'fea0aecc05ededb31cd34ab77b7c5605a92cbb30355d66d08f1beba3eedfd275', '/workspace/scratch/root64-seventeen-one-nine-nine-column26/SeventeenOneNineNineColumn26.olean': '7306ea85f4949ef27a29f22ba03794fcb10a954ad9f631f9a8031978b2366393', '/workspace/scratch/uniform-future-nine-frame-0001/FutureNineFrame.olean': '16e06c5c0d984018fc95011e6423725f2ed16b5840f57a76ab9c860363a0452a', '/workspace/scratch/root64-seventeen-u26-nine-forward27/SeventeenU26NineForward27.olean': '39b3a6076b0131a816f9e11bc96fcc9d0ef2bd9c720178cee7f7936abb9bd2de', '/workspace/scratch/uniform-future-nine-seven-transition-0001/FutureNineSevenTransition.olean': 'c55d360caa10f84b0b8d567be08044845f162156c376f42632bebb7784cdb80a', '/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.olean': '4176d6dbe92b39f1db4aaf366639e41609936d79491f88f43b1b1f7d6c01adeb', '/workspace/scratch/uniform-nine-matched-ancestor-ports-0001/NineMatchedAncestorPorts.olean': '52be3fdb9444012b1af381f6567bf4f1b57f4c1cac788cf40bcbb21afa9adf28', '/workspace/scratch/uniform-future-nine-two-obstruction-0001/FutureNineTwoObstruction.olean': '76ec1ce26bb588bd39968d50d39bb0620462f08a0ab710a5277a3a9fdfe90ad9', '/workspace/scratch/uniform-upper-one-successor-0001/UpperMismatchOneSuccessor.olean': '1bcee5a757586ab800fb9e7846b0567ba9eac423519108d737261cd036c1c7d6', '/workspace/scratch/root64-nine-phase-eleven-ports/NinePhaseElevenPorts.olean': 'cef01e55b0817bcc38f7c538bee6cb78b514ce022923e2bbc40c0c1b738bd589', '/workspace/scratch/root64-normal-matched-one-successor/NormalMatchedOneSuccessor.olean': '1efa6282298b35b25aeea5e86472f3d0b40d50c8c7ab4c6c1d67bc7f2b63bce7', '/workspace/scratch/root64-uniform-one-boundary/UniformOneBoundary.olean': '11ad1ede48afc573ef19410919727f990d7044c1a5fc646505a11e38aae52e13', '/workspace/scratch/root64-normal-one-fourteen-exit-0002/NormalOneFourteenExit.olean': 'a8da0ac5a14274d3d6d007e7bde14ddec22c6808f2244f3138731bc0bd0315ec', '/workspace/scratch/root64-normal-one-fourteen-complete-0001/NormalOneFourteenCompletePorts.olean': '327d3bed3d6b806e61d0de369b649cd68f47f2bd7b820426c5a09a85309968b2', '/workspace/scratch/root64-frame-high-exit-next-0001/FrameHighExitNext.olean': 'ab654e5ddf7d12506f0888563c4bed0388569db3fd48d8c04a6b50db356c3c35', '/workspace/scratch/root64-normal-one-fourteen-filtered-0001/NormalOneFourteenFiltered.olean': '0c4dfa6a4ee2be921d53fcfb0ffc72adaa2aff59ac842a6f34077d000a7ed4c3', '/workspace/scratch/root64-normal-one-fourteen-next-ancestor-0001/NormalOneFourteenNextAncestor.olean': 'ab9c544d4306367208985329ae466601f3f033bab93f8e96b65d54c4bcc8324c', '/workspace/scratch/root64-normal-one-fourteen-wrap-filter-0001/NormalOneFourteenWrapFilter.olean': '008e1df7556079db8d98adebd13854e41cc7d3bdb9ef0783b4b00f59c44c0d0b', '/home/agent/uniform-upper-ten-successor-0001/UpperTenSuccessor.olean': 'fec5d87b68db8cdde53e976a5d01ae7501bb6ce471c1212921cf89ac995447ee'}
for path, expected in dependency_objects.items(): assert binding(path)['sha256'] == expected
obj = root / (module+'.olean')
assert not obj.exists() and not (root/'LEAN_VERIFICATION.json').exists()
env = dict(os.environ)
env['LEAN_PATH'] = os.pathsep.join([str(root), *['/workspace/scratch/uniform-eleven-upper-mismatch-0001', '/workspace/scratch/uniform-future-nine-four-transition-0001', '/workspace/scratch/uniform-future-nine-two-transition-0001', '/workspace/scratch/audit-seventeen-one-nine-nine-u26-one-0001', '/workspace/scratch/root64-seventeen-one-nine-nine-ancestor26', '/workspace/scratch/root64-seventeen-one-history25', '/workspace/scratch/root64-seventeen-one-column25', '/workspace/scratch/root64-seventeen-one-history24', '/workspace/scratch/root64-seventeen-one-column24', '/workspace/scratch/root64-seventeen-one-future24', '/workspace/scratch/root64-seventeen-one-nine-nine-ports26', '/workspace/scratch/root64-seventeen-one-nine-nine-future26', '/workspace/scratch/root64-seventeen-one-nine-nine-future25', '/workspace/scratch/root64-seventeen-one-nine-nine-column26', '/workspace/scratch/uniform-future-nine-frame-0001', '/workspace/scratch/root64-seventeen-u26-nine-forward27', '/workspace/scratch/uniform-future-nine-seven-transition-0001', '/workspace/scratch/root64-uniform-nine-entry', '/workspace/scratch/uniform-nine-matched-ancestor-ports-0001', '/workspace/scratch/uniform-future-nine-two-obstruction-0001', '/workspace/scratch/uniform-upper-one-successor-0001', '/workspace/scratch/root64-nine-phase-eleven-ports', '/workspace/scratch/root64-normal-matched-one-successor', '/workspace/scratch/root64-uniform-one-boundary', '/workspace/scratch/root64-normal-one-fourteen-exit-0002', '/workspace/scratch/root64-normal-one-fourteen-complete-0001', '/workspace/scratch/root64-frame-high-exit-next-0001', '/workspace/scratch/root64-normal-one-fourteen-filtered-0001', '/workspace/scratch/root64-normal-one-fourteen-next-ancestor-0001', '/workspace/scratch/root64-normal-one-fourteen-wrap-filter-0001', '/home/agent/uniform-upper-ten-successor-0001'], str(foundation_root), str(runtime/'lean4/lib/lean')])
env['LD_LIBRARY_PATH'] = str(runtime/'lean4/lib/lean')
env['PATH'] = str(runtime/'lean4/bin') + os.pathsep + env.get('PATH','')
cpu = sorted(os.sched_getaffinity(0))[1]
def setup():
    os.setsid(); os.sched_setaffinity(0,{cpu})
    resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],limits['memory_bytes']))
    resource.setrlimit(resource.RLIMIT_CPU,(60,60))
    resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],limits['stack_bytes']))
report = {'schema':1,'status':'RUNNING','source':binding(root/(module+'.lean')),'audit':binding(root/(module+'Audit.lean')),'foundation':binding(foundation),'runtime':{'compiler':binding(lean),'checker':binding(checker)},'limits':limits,'stages':[],'full_project_endpoint_compiled':False,'accepted_global_pool_change':0,'P196':'UNDECIDED'}
def save():
    (root/'LEAN_VERIFICATION.json').write_text(json.dumps(report,indent=2)+'\n')
commands = [('compile',[str(lean),*flags,'-o',module+'.olean',module+'.lean']),('official_replay',[str(checker),module]),('imported_audit',[str(lean),*flags,module+'Audit.lean'])]
for stage,command in commands:
    path = root/(stage+'.log'); assert not path.exists()
    start = time.monotonic(); timed_out = False; usage_before = resource.getrusage(resource.RUSAGE_CHILDREN)
    with path.open('xb') as log:
        process = subprocess.Popen(command,cwd=root,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=setup)
        try: code = process.wait(timeout=60)
        except subprocess.TimeoutExpired:
            timed_out=True; os.killpg(process.pid,signal.SIGKILL); code=process.wait()
    usage_after = resource.getrusage(resource.RUSAGE_CHILDREN)
    row={'cpu_affinity':[cpu],'child_user_seconds':usage_after.ru_utime-usage_before.ru_utime,'child_system_seconds':usage_after.ru_stime-usage_before.ru_stime,'stage':stage,'command':command,'cwd':str(root),'returncode':code,'seconds':time.monotonic()-start,'timed_out':timed_out,'log':path.name,'log_sha256':binding(path)['sha256'],'foundation_sha256_after':binding(foundation)['sha256']}
    assert binding(root/(module+'.lean'))==report['source'] and binding(root/(module+'Audit.lean'))==report['audit']
    assert row['foundation_sha256_after']==report['foundation']['sha256']
    if obj.exists(): row['object']=binding(obj)
    row['dependency_objects_unchanged'] = all(binding(path)['sha256'] == expected for path, expected in dependency_objects.items())
    assert row['dependency_objects_unchanged']
    report['stages'].append(row); save(); print(json.dumps(row),flush=True)
    if code!=0 or timed_out: report['status']='FAILED'; save(); break
    if stage=='compile': report['object']=binding(obj)
    else: assert binding(obj)==report['object']
else:
    text=(root/'compile.log').read_text()+(root/'imported_audit.log').read_text()
    groups=re.findall(r'depends on axioms: \[([^\]]*)\]',text); assert len(groups)==4 and 'sorryAx' not in text
    axioms=sorted({a.strip() for g in groups for a in g.split(',') if a.strip()}); assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
    report['axioms']=axioms; report['status']='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'; save()
print(json.dumps({'status':report['status'],'stages':len(report['stages']),'P196':'UNDECIDED'}),flush=True)
