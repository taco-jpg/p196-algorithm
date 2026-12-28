import hashlib, json, os, pathlib, re, resource, signal, subprocess, time
root = pathlib.Path(__file__).resolve().parent
runtime = pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
foundation_root = pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects')
foundation = foundation_root / 'P196/Foundations/LychrelDigitSums.olean'
lean = runtime / 'lean4/bin/lean'
checker = runtime / 'checker/.lake/build/bin/lean4checker'
module = 'ZeroLowNinePhase'
flags = ['-j1', '-s65536', '-DElab.async=false', '-DwarningAsError=true', '-DautoImplicit=false']
limits = {'memory_bytes': 8589934592, 'cpu_seconds': 60, 'wall_seconds': 60, 'cpus': 1, 'stack_bytes': 67108864}
def binding(p):
    b = pathlib.Path(p).read_bytes()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(), 'git_blob_sha1': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), 'mode': '100644'}
assert binding(lean)['sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert binding(checker)['sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert binding(foundation)['sha256'] == 'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
dependency_objects = {'/home/agent/uniform-zero-low-four-return-0001/ZeroLowFourReturn.olean': '3805a9d4cb2893b32e7bc4363959f382e7bffc6382e6bb0ce390f2c0a1edd2f2', '/workspace/scratch/uniform-low-nine-eleven-seven-0001/LowNineElevenSevenTransition.olean': '258c419d781ad4657c63117b9b984ccad4e127e4192256a1232335e264099b02', '/workspace/scratch/uniform-low-nine-sixteen-0001/LowNineSixteenTransition.olean': '6c6cd4298a005d2a26d1f4dfabd91d89654af15b85811d4e246d90944aa1812a', '/workspace/scratch/uniform-six-nine-zero-obstruction-0001/SixNineZeroReturn.olean': 'd24935b817003333255d24fee933bff8d2676381f49e077d8b6683feeb1a87a6', '/workspace/scratch/uniform-low-nine-seven-0001/LowNineSevenTransition.olean': 'e6c3647f712293d02558c48151e873e6e8b0322e8e64ebd0661a7dbb27837f12', '/workspace/scratch/uniform-twelve-three-rows-0001/TwelveThreeRowSupport.olean': '8d659380c080511c26d1f4d78cd769640a4b2941b4a27988601c8b6bac76a790', '/workspace/scratch/uniform-twelve-six-exclusion-0001/TwelveSixPortExclusion.olean': '6269867deb0d9c10ade75293920d39747d09270f4375ab5527d31c93e975a00c', '/workspace/scratch/uniform-twelve-state-exit-0001/TwelveStateExitRestriction.olean': '7b1998d565d65141886e6adabb223d4dc877e57288158a1a2940df3648e47948', '/workspace/scratch/root64-uniform-one-boundary/UniformOneBoundary.olean': '11ad1ede48afc573ef19410919727f990d7044c1a5fc646505a11e38aae52e13', '/workspace/scratch/uniform-eleven-upper-mismatch-0001/ElevenUpperMismatchTransition.olean': 'ad7b7b19693f4c57bbf1686b211835663dd51e048d3ed44a8551e75827bf2a80', '/workspace/scratch/uniform-future-nine-four-transition-0001/FutureNineFourTransition.olean': 'e0841d7938165b65c538f02422da33be35b8ee8ec84c2b76a068aeeb34a788ba', '/workspace/scratch/uniform-future-nine-two-transition-0001/FutureNineTwoTransition.olean': '989fa05013c9b79e4e8ff2f37edc6bce29fabc2d87737cd3c258c46d9ee98ffe', '/workspace/scratch/audit-seventeen-one-nine-nine-u26-one-0001/SeventeenOneU26OneForward27.olean': 'b564e57a57d5568160dfb10d4214e06e8b9d181b89eff450af3d5e02d7a4c328', '/workspace/scratch/root64-seventeen-one-nine-nine-ancestor26/SeventeenOneNineNineAncestor26.olean': '2e035bbacdde1eaa16e66a3fe80bde7669b93f2764c9655d6e36d4135e898dba', '/workspace/scratch/root64-seventeen-one-history25/SeventeenOneHistory25.olean': '22fcfc2ce4431790d6258b68c4688fe7fe81602da49416c704e932e9d4f04b0b', '/workspace/scratch/root64-seventeen-one-column25/SeventeenOneColumn25.olean': '0cb0524376fe459b30a9fbcab2a25f687a200162397ec2169418a8dc9ebc5fea', '/workspace/scratch/root64-seventeen-one-history24/SeventeenOneHistory24.olean': '60cefa2a7f625d2efde14904fcd00fd08965c5fdb3a8afe61373671a7ecf898f', '/workspace/scratch/root64-seventeen-one-column24/SeventeenOneColumn24Scalar.olean': '0c346c569bfb5724caaffd4ddf55f5a97c1258ebdf464bc8246c451748825307', '/workspace/scratch/root64-seventeen-one-future24/SeventeenOneFuture24.olean': '93a70bbde021afee74370af7108b554d53aad58bc66a87a3069301c06e8e3382', '/workspace/scratch/root64-seventeen-one-nine-nine-ports26/SeventeenOneNineNinePorts26.olean': 'ae29082056cb2b8ce691a3460430ffbb3706e4e707322fce7705ba639df9a9c9', '/workspace/scratch/root64-seventeen-one-nine-nine-future26/SeventeenOneNineNineFuture26.olean': '4e0ef10194c2d7e93316f032066991720538b07ab913058d297fb37f554e82bd', '/workspace/scratch/root64-seventeen-one-nine-nine-future25/SeventeenOneNineNineFuture25.olean': 'fea0aecc05ededb31cd34ab77b7c5605a92cbb30355d66d08f1beba3eedfd275', '/workspace/scratch/root64-seventeen-one-nine-nine-column26/SeventeenOneNineNineColumn26.olean': '7306ea85f4949ef27a29f22ba03794fcb10a954ad9f631f9a8031978b2366393', '/workspace/scratch/uniform-future-nine-frame-0001/FutureNineFrame.olean': '16e06c5c0d984018fc95011e6423725f2ed16b5840f57a76ab9c860363a0452a', '/workspace/scratch/root64-seventeen-u26-nine-forward27/SeventeenU26NineForward27.olean': '39b3a6076b0131a816f9e11bc96fcc9d0ef2bd9c720178cee7f7936abb9bd2de', '/workspace/scratch/uniform-future-nine-seven-transition-0001/FutureNineSevenTransition.olean': 'c55d360caa10f84b0b8d567be08044845f162156c376f42632bebb7784cdb80a', '/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.olean': '4176d6dbe92b39f1db4aaf366639e41609936d79491f88f43b1b1f7d6c01adeb', '/workspace/scratch/uniform-nine-matched-ancestor-ports-0001/NineMatchedAncestorPorts.olean': '52be3fdb9444012b1af381f6567bf4f1b57f4c1cac788cf40bcbb21afa9adf28', '/workspace/scratch/uniform-future-nine-two-obstruction-0001/FutureNineTwoObstruction.olean': '76ec1ce26bb588bd39968d50d39bb0620462f08a0ab710a5277a3a9fdfe90ad9', '/workspace/scratch/uniform-upper-one-successor-0001/UpperMismatchOneSuccessor.olean': '1bcee5a757586ab800fb9e7846b0567ba9eac423519108d737261cd036c1c7d6', '/workspace/scratch/root64-nine-phase-eleven-ports/NinePhaseElevenPorts.olean': 'cef01e55b0817bcc38f7c538bee6cb78b514ce022923e2bbc40c0c1b738bd589', '/workspace/scratch/root64-normal-matched-one-successor/NormalMatchedOneSuccessor.olean': '1efa6282298b35b25aeea5e86472f3d0b40d50c8c7ab4c6c1d67bc7f2b63bce7', '/workspace/scratch/uniform-four-reentry-no-exit-0001/FourReentryNoExit.olean': 'c156ccdad362e579dd93971132340f06691f57037d91d5b9864e9c69abaf7a25'}
for path, expected in dependency_objects.items(): assert binding(path)['sha256'] == expected
obj = root / (module+'.olean')
assert not obj.exists() and not (root/'LEAN_VERIFICATION.json').exists()
env = dict(os.environ)
env['LEAN_PATH'] = os.pathsep.join([str(root), *['/home/agent/uniform-zero-low-four-return-0001', '/workspace/scratch/uniform-low-nine-eleven-seven-0001', '/workspace/scratch/uniform-low-nine-sixteen-0001', '/workspace/scratch/uniform-six-nine-zero-obstruction-0001', '/workspace/scratch/uniform-low-nine-seven-0001', '/workspace/scratch/uniform-twelve-three-rows-0001', '/workspace/scratch/uniform-twelve-six-exclusion-0001', '/workspace/scratch/uniform-twelve-state-exit-0001', '/workspace/scratch/root64-uniform-one-boundary', '/workspace/scratch/uniform-eleven-upper-mismatch-0001', '/workspace/scratch/uniform-future-nine-four-transition-0001', '/workspace/scratch/uniform-future-nine-two-transition-0001', '/workspace/scratch/audit-seventeen-one-nine-nine-u26-one-0001', '/workspace/scratch/root64-seventeen-one-nine-nine-ancestor26', '/workspace/scratch/root64-seventeen-one-history25', '/workspace/scratch/root64-seventeen-one-column25', '/workspace/scratch/root64-seventeen-one-history24', '/workspace/scratch/root64-seventeen-one-column24', '/workspace/scratch/root64-seventeen-one-future24', '/workspace/scratch/root64-seventeen-one-nine-nine-ports26', '/workspace/scratch/root64-seventeen-one-nine-nine-future26', '/workspace/scratch/root64-seventeen-one-nine-nine-future25', '/workspace/scratch/root64-seventeen-one-nine-nine-column26', '/workspace/scratch/uniform-future-nine-frame-0001', '/workspace/scratch/root64-seventeen-u26-nine-forward27', '/workspace/scratch/uniform-future-nine-seven-transition-0001', '/workspace/scratch/root64-uniform-nine-entry', '/workspace/scratch/uniform-nine-matched-ancestor-ports-0001', '/workspace/scratch/uniform-future-nine-two-obstruction-0001', '/workspace/scratch/uniform-upper-one-successor-0001', '/workspace/scratch/root64-nine-phase-eleven-ports', '/workspace/scratch/root64-normal-matched-one-successor', '/workspace/scratch/uniform-four-reentry-no-exit-0001'], str(foundation_root), str(runtime/'lean4/lib/lean')])
env['LD_LIBRARY_PATH'] = str(runtime/'lean4/lib/lean')
env['PATH'] = str(runtime/'lean4/bin') + os.pathsep + env.get('PATH','')
cpu = min(os.sched_getaffinity(0))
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
