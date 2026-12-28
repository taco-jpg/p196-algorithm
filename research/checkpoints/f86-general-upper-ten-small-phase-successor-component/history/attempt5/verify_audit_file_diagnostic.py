import hashlib, json, os, pathlib, re, resource, signal, subprocess, time, threading
root = pathlib.Path(__file__).resolve().parent
runtime = pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
foundation_root = pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects')
foundation = foundation_root / 'P196/Foundations/LychrelDigitSums.olean'
lean = runtime / 'lean4/bin/lean'
checker = runtime / 'checker/.lake/build/bin/lean4checker'
module = 'UpperTenSmallPhaseSuccessor'
flags = ['-j1', '-s65536', '-DElab.async=false', '-DwarningAsError=true', '-DautoImplicit=false']
limits = {'memory_bytes': 8589934592, 'cpu_seconds': 60, 'wall_seconds': 60, 'cpus': 1, 'stack_bytes': 67108864}
def binding(p):
    b = pathlib.Path(p).read_bytes()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(), 'git_blob_sha1': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), 'mode': '100644'}
assert binding(lean)['sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert binding(checker)['sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert binding(foundation)['sha256'] == 'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
dependency_objects = {'/workspace/scratch/uniform-eleven-upper-mismatch-0001/ElevenUpperMismatchTransition.olean': 'ad7b7b19693f4c57bbf1686b211835663dd51e048d3ed44a8551e75827bf2a80', '/workspace/scratch/uniform-future-nine-four-transition-0001/FutureNineFourTransition.olean': 'e0841d7938165b65c538f02422da33be35b8ee8ec84c2b76a068aeeb34a788ba', '/workspace/scratch/uniform-future-nine-two-transition-0001/FutureNineTwoTransition.olean': '989fa05013c9b79e4e8ff2f37edc6bce29fabc2d87737cd3c258c46d9ee98ffe', '/workspace/scratch/audit-seventeen-one-nine-nine-u26-one-0001/SeventeenOneU26OneForward27.olean': 'b564e57a57d5568160dfb10d4214e06e8b9d181b89eff450af3d5e02d7a4c328', '/workspace/scratch/root64-seventeen-one-nine-nine-ancestor26/SeventeenOneNineNineAncestor26.olean': '2e035bbacdde1eaa16e66a3fe80bde7669b93f2764c9655d6e36d4135e898dba', '/workspace/scratch/root64-seventeen-one-history25/SeventeenOneHistory25.olean': '22fcfc2ce4431790d6258b68c4688fe7fe81602da49416c704e932e9d4f04b0b', '/workspace/scratch/root64-seventeen-one-column25/SeventeenOneColumn25.olean': '0cb0524376fe459b30a9fbcab2a25f687a200162397ec2169418a8dc9ebc5fea', '/workspace/scratch/root64-seventeen-one-history24/SeventeenOneHistory24.olean': '60cefa2a7f625d2efde14904fcd00fd08965c5fdb3a8afe61373671a7ecf898f', '/workspace/scratch/root64-seventeen-one-column24/SeventeenOneColumn24Scalar.olean': '0c346c569bfb5724caaffd4ddf55f5a97c1258ebdf464bc8246c451748825307', '/workspace/scratch/root64-seventeen-one-future24/SeventeenOneFuture24.olean': '93a70bbde021afee74370af7108b554d53aad58bc66a87a3069301c06e8e3382', '/workspace/scratch/root64-seventeen-one-nine-nine-ports26/SeventeenOneNineNinePorts26.olean': 'ae29082056cb2b8ce691a3460430ffbb3706e4e707322fce7705ba639df9a9c9', '/workspace/scratch/root64-seventeen-one-nine-nine-future26/SeventeenOneNineNineFuture26.olean': '4e0ef10194c2d7e93316f032066991720538b07ab913058d297fb37f554e82bd', '/workspace/scratch/root64-seventeen-one-nine-nine-future25/SeventeenOneNineNineFuture25.olean': 'fea0aecc05ededb31cd34ab77b7c5605a92cbb30355d66d08f1beba3eedfd275', '/workspace/scratch/root64-seventeen-one-nine-nine-column26/SeventeenOneNineNineColumn26.olean': '7306ea85f4949ef27a29f22ba03794fcb10a954ad9f631f9a8031978b2366393', '/workspace/scratch/uniform-future-nine-frame-0001/FutureNineFrame.olean': '16e06c5c0d984018fc95011e6423725f2ed16b5840f57a76ab9c860363a0452a', '/workspace/scratch/root64-seventeen-u26-nine-forward27/SeventeenU26NineForward27.olean': '39b3a6076b0131a816f9e11bc96fcc9d0ef2bd9c720178cee7f7936abb9bd2de', '/workspace/scratch/uniform-future-nine-seven-transition-0001/FutureNineSevenTransition.olean': 'c55d360caa10f84b0b8d567be08044845f162156c376f42632bebb7784cdb80a', '/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.olean': '4176d6dbe92b39f1db4aaf366639e41609936d79491f88f43b1b1f7d6c01adeb', '/workspace/scratch/uniform-nine-matched-ancestor-ports-0001/NineMatchedAncestorPorts.olean': '52be3fdb9444012b1af381f6567bf4f1b57f4c1cac788cf40bcbb21afa9adf28', '/workspace/scratch/uniform-future-nine-two-obstruction-0001/FutureNineTwoObstruction.olean': '76ec1ce26bb588bd39968d50d39bb0620462f08a0ab710a5277a3a9fdfe90ad9', '/workspace/scratch/uniform-upper-one-successor-0001/UpperMismatchOneSuccessor.olean': '1bcee5a757586ab800fb9e7846b0567ba9eac423519108d737261cd036c1c7d6', '/workspace/scratch/root64-nine-phase-eleven-ports/NinePhaseElevenPorts.olean': 'cef01e55b0817bcc38f7c538bee6cb78b514ce022923e2bbc40c0c1b738bd589', '/workspace/scratch/root64-normal-matched-one-successor/NormalMatchedOneSuccessor.olean': '1efa6282298b35b25aeea5e86472f3d0b40d50c8c7ab4c6c1d67bc7f2b63bce7', '/workspace/scratch/root64-uniform-one-boundary/UniformOneBoundary.olean': '11ad1ede48afc573ef19410919727f990d7044c1a5fc646505a11e38aae52e13', '/workspace/scratch/root64-normal-one-fourteen-exit-0002/NormalOneFourteenExit.olean': 'a8da0ac5a14274d3d6d007e7bde14ddec22c6808f2244f3138731bc0bd0315ec', '/workspace/scratch/root64-normal-one-fourteen-complete-0001/NormalOneFourteenCompletePorts.olean': '327d3bed3d6b806e61d0de369b649cd68f47f2bd7b820426c5a09a85309968b2', '/workspace/scratch/root64-frame-high-exit-next-0001/FrameHighExitNext.olean': 'ab654e5ddf7d12506f0888563c4bed0388569db3fd48d8c04a6b50db356c3c35', '/workspace/scratch/root64-normal-one-fourteen-filtered-0001/NormalOneFourteenFiltered.olean': '0c4dfa6a4ee2be921d53fcfb0ffc72adaa2aff59ac842a6f34077d000a7ed4c3', '/workspace/scratch/root64-normal-one-fourteen-next-ancestor-0001/NormalOneFourteenNextAncestor.olean': 'ab9c544d4306367208985329ae466601f3f033bab93f8e96b65d54c4bcc8324c', '/workspace/scratch/root64-normal-one-fourteen-wrap-filter-0001/NormalOneFourteenWrapFilter.olean': '008e1df7556079db8d98adebd13854e41cc7d3bdb9ef0783b4b00f59c44c0d0b', '/home/agent/uniform-upper-ten-successor-0001/UpperTenSuccessor.olean': 'fec5d87b68db8cdde53e976a5d01ae7501bb6ce471c1212921cf89ac995447ee', '/home/agent/uniform-upper-ten-refinements-0001/UpperTenRefinements.olean': '72eb04e8413e38ee96e154726a6deca310f40422f01bc827705b01bd3e6b5644', '/workspace/scratch/uniform-low-nine-sixteen-0001/LowNineSixteenTransition.olean': '6c6cd4298a005d2a26d1f4dfabd91d89654af15b85811d4e246d90944aa1812a', '/workspace/scratch/uniform-six-nine-zero-obstruction-0001/SixNineZeroReturn.olean': 'd24935b817003333255d24fee933bff8d2676381f49e077d8b6683feeb1a87a6', '/workspace/scratch/uniform-low-nine-seven-0001/LowNineSevenTransition.olean': 'e6c3647f712293d02558c48151e873e6e8b0322e8e64ebd0661a7dbb27837f12', '/workspace/scratch/uniform-twelve-three-rows-0001/TwelveThreeRowSupport.olean': '8d659380c080511c26d1f4d78cd769640a4b2941b4a27988601c8b6bac76a790', '/workspace/scratch/uniform-twelve-six-exclusion-0001/TwelveSixPortExclusion.olean': '6269867deb0d9c10ade75293920d39747d09270f4375ab5527d31c93e975a00c', '/workspace/scratch/uniform-twelve-state-exit-0001/TwelveStateExitRestriction.olean': '7b1998d565d65141886e6adabb223d4dc877e57288158a1a2940df3648e47948', '/workspace/scratch/uniform-four-reentry-no-exit-0001/FourReentryNoExit.olean': 'c156ccdad362e579dd93971132340f06691f57037d91d5b9864e9c69abaf7a25', '/home/agent/uniform-ancestor-phase-closure-0001/ActualAncestorPhaseClosure.olean': '0f9768b818b845a6063d7da652feb4aecce591cb62765e25ce22e9b404335b6b', '/home/agent/uniform-upper-ten-next-ancestor-0001/UpperTenNextAncestor.olean': '603a7856dd0a7d083342ad3cdaf76c56bc0244d88115b8624de355c3ce9666d8', '/home/agent/uniform_six_native_prep_0001/accepted63_objects/P196/Actual196NongrowthAdjacency/Profiles.olean': '6cc777bcb4d3fa84844b0d671830d0d9a449eb95fd324dd1124acfcd39e1061d', '/home/agent/uniform_six_native_prep_0001/accepted63_objects/P196/Actual196NongrowthAdjacency/Basic.olean': '261ea9044c0aa256a63dd7a5d4b6ff889b7a1bd0f99e8a97fefdff2d4a0f6962', '/home/agent/uniform_six_native_prep_0001/accepted63_objects/P196/Drafts/Agent3TwoHistory/InverseFibers.olean': '8215bf2a1e8e5f0c0bcc82d5a7e615ff22fbf9d891bffb8cf210799bf4c32a55', '/home/agent/uniform_six_native_prep_0001/accepted63_objects/P196/Foundations/LychrelDigitSums.olean': 'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4', '/home/agent/uniform_six_native_prep_0001/accepted63_objects/P196/Drafts/Agent3TwoHistory/WordBridge.olean': '69421a532b29ab69db3e1c10fecc01276895f18996d23835c506eed1dfe9ed4b', '/home/agent/uniform_six_native_prep_0001/accepted63_objects/P196/Drafts/Agent3PrefixContraction/PathCounts.olean': '446cfabbe015829a29edef1a05057f4dffd6d7186d329fc6b81ce81e6c205315', '/home/agent/uniform-upper-ten-nine-reduction-0001/UpperTenNineReduction.olean': 'f0813b4842a9153b9e5b83c58c374fb2dd476e4cb59ee774d69b38e8a28e1d83', '/home/agent/uniform-upper-ten-eleven-reduction-0001/UpperTenElevenReduction.olean': '5a789be161ab43726aa54108cf1e59f7332183138c4ee93c0608ffb6bb8d95bb', '/home/agent/uniform-upper-ten-eleven-profile-0001/UpperTenElevenProfile.olean': '29c7a029997b1c2277c8784ebcb01781b389f895eda7a2633843e021edc3adec', '/home/agent/uniform-upper-ten-eleven-ancestor-filter-0001/UpperTenElevenAncestorFilter.olean': 'e09afa032b96e9977df2948fc3e99feb9d2a429169c4e8075e9b2685c567c1cb', '/home/agent/uniform-upper-ten-eleven-next-profiles-0001/UpperTenElevenNextProfiles.olean': '4220fa443c09506cb17f9d262fce1587c3cbb399564d260a45dca42f80c19ed1', '/home/agent/uniform-upper-ten-eleven-column34-restrictions-0001/UpperTenElevenColumn34Restrictions.olean': '2e3d77b82d0bb1e07d1c23b7dadfa8659fb2238f7f2d9b37e96eb0b680664a60', '/home/agent/uniform_six_native_prep_0001/accepted63_objects/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineMirrorTailForcesHighCut.olean': 'b81e46d8a86a5f819284d046a85ee109abddd45747ecff86084ce632408ef811', '/home/agent/uniform-upper-ten-eleven-zero-one-refinement-0001/UpperTenElevenZeroOneRefinement.olean': '2b64da0ea1c91f0a60796b3396d91cf8f0549d1e304bcf774e3f6a233e0ab5aa', '/home/agent/uniform-upper-ten-eleven-zero-successor-0001/UpperTenElevenZeroSuccessor.olean': 'bcde8a2249838077d5607c74a2be1cac0333b08fe200ba36cb3c37cbc7540008', '/home/agent/uniform-upper-ten-eleven-zero-small-return-0001/UpperTenElevenZeroSmallReturn.olean': 'b71e01a303108e1ef206cec1dc83317d4faa4f5e203a7e5be9d4bc9dad4f9f39'}
for path, expected in dependency_objects.items(): assert binding(path)['sha256'] == expected
obj = root / (module+'.olean')
base_path=root/'history/attempt2/LEAN_VERIFICATION.json'
base=json.loads(base_path.read_text())
assert base['status']=='FAILED' and len(base['stages'])==3
assert all(z['returncode']==0 and not z['timed_out'] for z in base['stages'][:2])
assert base['stages'][2]['timed_out'] and base['stages'][2]['returncode']==-9
assert binding(obj)==base['object']
assert binding(root/(module+'.lean'))==base['source']
assert binding(root/(module+'Audit.lean'))==base['audit']
diagnostic=json.loads((root/'AUDIT_FILE_PROGRESS_DIAGNOSTIC.json').read_text())
assert binding(root/diagnostic['effective_path'])==diagnostic['effective']
t=(root/diagnostic['effective_path']).read_text()
for marker in diagnostic['markers']:
    assert t.count(marker)==1
    t=t.replace(marker,'',1)
assert t==(root/diagnostic['original_path']).read_text()

env = dict(os.environ)
env['LEAN_PATH'] = os.pathsep.join([str(root), *['/workspace/scratch/uniform-eleven-upper-mismatch-0001', '/workspace/scratch/uniform-future-nine-four-transition-0001', '/workspace/scratch/uniform-future-nine-two-transition-0001', '/workspace/scratch/audit-seventeen-one-nine-nine-u26-one-0001', '/workspace/scratch/root64-seventeen-one-nine-nine-ancestor26', '/workspace/scratch/root64-seventeen-one-history25', '/workspace/scratch/root64-seventeen-one-column25', '/workspace/scratch/root64-seventeen-one-history24', '/workspace/scratch/root64-seventeen-one-column24', '/workspace/scratch/root64-seventeen-one-future24', '/workspace/scratch/root64-seventeen-one-nine-nine-ports26', '/workspace/scratch/root64-seventeen-one-nine-nine-future26', '/workspace/scratch/root64-seventeen-one-nine-nine-future25', '/workspace/scratch/root64-seventeen-one-nine-nine-column26', '/workspace/scratch/uniform-future-nine-frame-0001', '/workspace/scratch/root64-seventeen-u26-nine-forward27', '/workspace/scratch/uniform-future-nine-seven-transition-0001', '/workspace/scratch/root64-uniform-nine-entry', '/workspace/scratch/uniform-nine-matched-ancestor-ports-0001', '/workspace/scratch/uniform-future-nine-two-obstruction-0001', '/workspace/scratch/uniform-upper-one-successor-0001', '/workspace/scratch/root64-nine-phase-eleven-ports', '/workspace/scratch/root64-normal-matched-one-successor', '/workspace/scratch/root64-uniform-one-boundary', '/workspace/scratch/root64-normal-one-fourteen-exit-0002', '/workspace/scratch/root64-normal-one-fourteen-complete-0001', '/workspace/scratch/root64-frame-high-exit-next-0001', '/workspace/scratch/root64-normal-one-fourteen-filtered-0001', '/workspace/scratch/root64-normal-one-fourteen-next-ancestor-0001', '/workspace/scratch/root64-normal-one-fourteen-wrap-filter-0001', '/home/agent/uniform-upper-ten-successor-0001', '/home/agent/uniform-upper-ten-refinements-0001', '/workspace/scratch/uniform-low-nine-sixteen-0001', '/workspace/scratch/uniform-six-nine-zero-obstruction-0001', '/workspace/scratch/uniform-low-nine-seven-0001', '/workspace/scratch/uniform-twelve-three-rows-0001', '/workspace/scratch/uniform-twelve-six-exclusion-0001', '/workspace/scratch/uniform-twelve-state-exit-0001', '/workspace/scratch/uniform-four-reentry-no-exit-0001', '/home/agent/uniform-ancestor-phase-closure-0001', '/home/agent/uniform-upper-ten-next-ancestor-0001', '/home/agent/uniform-upper-ten-nine-reduction-0001', '/home/agent/uniform-upper-ten-eleven-reduction-0001', '/home/agent/uniform-upper-ten-eleven-profile-0001', '/home/agent/uniform-upper-ten-eleven-ancestor-filter-0001', '/home/agent/uniform-upper-ten-eleven-next-profiles-0001', '/home/agent/uniform-upper-ten-eleven-column34-restrictions-0001', '/home/agent/uniform-upper-ten-eleven-zero-one-refinement-0001', '/home/agent/uniform-upper-ten-eleven-zero-successor-0001', '/home/agent/uniform-upper-ten-eleven-zero-small-return-0001', '/home/agent/uniform_six_native_prep_0001/accepted63_objects'], str(foundation_root), str(runtime/'lean4/lib/lean')])
env['LD_LIBRARY_PATH'] = str(runtime/'lean4/lib/lean')
env['PATH'] = str(runtime/'lean4/bin') + os.pathsep + env.get('PATH','')
cpu = 8 if 8 in os.sched_getaffinity(0) else min(os.sched_getaffinity(0))
def setup():
    os.setsid(); os.sched_setaffinity(0,{cpu})
    resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],limits['memory_bytes']))
    resource.setrlimit(resource.RLIMIT_CPU,(60,60))
    resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],limits['stack_bytes']))
report=dict(base)
report['status']='RUNNING'
report['stages']=[]
report['audit_effective']=diagnostic['effective']
report['audit_effective_path']=diagnostic['effective_path']
report['audit_original']=base['audit']
report['reused_passed_stage_indices']=[0,1]
report['reused_report_path']='history/attempt2/LEAN_VERIFICATION.json'
report['reused_report_binding']=binding(base_path)
report['compile_or_replay_repeated']=False
report['cause_of_previous_timeout']='UNKNOWN'
report['file_progress_diagnostic']='AUDIT_FILE_PROGRESS_DIAGNOSTIC.json'
report['process_sample_file']='AUDIT_FILE_DIAGNOSTIC_PROCESS_SAMPLES.jsonl'

def save():
    (root/'AUDIT_FILE_DIAGNOSTIC_RESULT.json').write_text(json.dumps(report,indent=2)+'\n')
def timestamp():
    return {'unix_ns':time.time_ns(),'monotonic_ns':time.monotonic_ns()}
release=json.loads((root/'PARENT_FILE_DIAGNOSTIC_RELEASE.json').read_text());assert release['status']=='HOLD_RELEASED'
pre={'schema':1,'phase':'PRELAUNCH_AUDIT_ONLY_DIAGNOSTIC','timestamp':timestamp(),'source':base['source'],'audit_original':base['audit'],'audit_effective':diagnostic['effective'],'object':base['object'],'runtime':base['runtime'],'limits':limits,'selected_cpu':[cpu],'baseline_report':binding(base_path),'reused_passed_stage_indices':[0,1],'new_stages':['imported_audit'],'compile_or_replay_repeated':False,'cause_of_previous_timeout':'UNKNOWN','hold_release':release,'prior_native_processes':6,'prior_measured_stage_seconds':sum(z['seconds'] for z in json.loads((root/'history/attempt1/LEAN_VERIFICATION.json').read_text())['stages']+base['stages']+json.loads((root/'history/attempt3/AUDIT_RECOVERY_RESULT.json').read_text())['stages']+json.loads((root/'history/attempt4/AUDIT_RECOVERY_AFTER_HOLD_RESULT.json').read_text())['stages']),'source_changed':False,'dependency_inputs':binding(root/'INPUT_OBJECT_BINDINGS.json'),'runner':binding(__file__)}
prepath=root/'PRELAUNCH_AUDIT_FILE_DIAGNOSTIC_LEDGER.json';assert not prepath.exists();prepath.write_text(json.dumps(pre,indent=2)+'\n')
commands=[('imported_audit',[str(lean),*flags,diagnostic['effective_path']])]

def monitor_process(pid,stop):
    output=root/'AUDIT_FILE_DIAGNOSTIC_PROCESS_SAMPLES.jsonl'
    assert not output.exists()
    with output.open('x') as out:
        while True:
            sample={'timestamp':timestamp(),'pid':pid,'observations':{}}
            for name in ['status','stat','schedstat','io','wchan']:
                try:sample['observations'][name]=pathlib.Path('/proc/'+str(pid)+'/'+name).read_text()
                except OSError as error:sample['observations'][name]={'unavailable':str(error)}
            progress=root/'AUDIT_FILE_PROGRESS.txt'
            sample['audit_file_progress']=progress.read_text() if progress.exists() else None
            out.write(json.dumps(sample)+'\n');out.flush()
            if stop.wait(0.25):break

for stage,command in commands:
    path = root/'imported_audit_file_diagnostic.log'; assert not path.exists()
    start = time.monotonic(); timed_out = False
    timing = {'stage_start':timestamp(),'timeout_observed':None,'timeout_cleanup_start':None,'timeout_cleanup_end':None}
    cpu_before = resource.getrusage(resource.RUSAGE_CHILDREN)
    with path.open('xb') as log:
        timing['launch_start'] = timestamp()
        process = subprocess.Popen(command,cwd=root,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=setup)
        timing['launch_return'] = timestamp()
        actual_affinity = sorted(os.sched_getaffinity(process.pid)); assert actual_affinity == [cpu]
        monitor_stop=threading.Event();monitor=threading.Thread(target=monitor_process,args=(process.pid,monitor_stop),daemon=True);monitor.start()
        timing['wait_start'] = timestamp()
        try:
            code = process.wait(timeout=60)
            timing['wait_return'] = timestamp()
        except subprocess.TimeoutExpired:
            timing['timeout_observed'] = timestamp()
            timing['wait_return'] = timing['timeout_observed']
            timed_out = True
            timing['timeout_cleanup_start'] = timestamp()
            os.killpg(process.pid,signal.SIGKILL); code = process.wait()
            timing['timeout_cleanup_end'] = timestamp()
    monitor_stop.set();monitor.join(timeout=1);assert not monitor.is_alive()
    cpu_after = resource.getrusage(resource.RUSAGE_CHILDREN)
    timing['stage_end'] = timestamp()
    child_cpu = {'user_seconds_delta':cpu_after.ru_utime-cpu_before.ru_utime,
                 'system_seconds_delta':cpu_after.ru_stime-cpu_before.ru_stime,
                 'measurement':'RUSAGE_CHILDREN delta in this sequential runner; no other child launched between the samples.'}
    row={'stage':stage,'actual_cpu_affinity':actual_affinity,'timing':timing,'child_cpu':child_cpu,'elapsed_scope':'subprocess launch, wait, and any timeout cleanup; subsequent evidence hashing is outside seconds','command':command,'cwd':str(root),'returncode':code,'seconds':time.monotonic()-start,'timed_out':timed_out,'log':path.name,'log_sha256':binding(path)['sha256'],'foundation_sha256_after':binding(foundation)['sha256']}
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
    text=(root/'compile.log').read_text()+(root/'imported_audit_file_diagnostic.log').read_text()
    groups=re.findall(r'depends on axioms: \[([^\]]*)\]',text); assert len(groups)==6 and 'sorryAx' not in text
    axioms=sorted({a.strip() for g in groups for a in g.split(',') if a.strip()}); assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
    report['axioms']=axioms; report['status']='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'; save()
print(json.dumps({'status':report['status'],'stages':len(report['stages']),'P196':'UNDECIDED'}),flush=True)

assert binding(root/diagnostic['effective_path'])==diagnostic['effective']
if report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT':
    result=dict(base);result['status']=report['status'];result['stages']=base['stages'][:2]+report['stages'];result['axioms']=report['axioms']
    result['audit_effective']=report['audit_effective'];result['audit_effective_path']=report['audit_effective_path'];result['audit_marker_inverse']='AUDIT_FILE_PROGRESS_DIAGNOSTIC.json'
    result['stage_provenance']=[{'stage':'compile','report':'history/attempt2/LEAN_VERIFICATION.json','index':0,'whole_record_reused':True},{'stage':'official_replay','report':'history/attempt2/LEAN_VERIFICATION.json','index':1,'whole_record_reused':True},{'stage':'imported_audit','report':'AUDIT_FILE_DIAGNOSTIC_RESULT.json','index':0,'whole_record_reused':True}]
    result['preserved_incomplete_attempts']=['history/attempt1/LEAN_VERIFICATION.json','history/attempt2/LEAN_VERIFICATION.json','history/attempt3/AUDIT_RECOVERY_RESULT.json','history/attempt4/AUDIT_RECOVERY_AFTER_HOLD_RESULT.json']
    result['recovery_qualification']='Unchanged source and object; successful compile/replay reused exactly. Full original audit retained; only marker commands added, whose exact removal restores its entire body. All six literal examples and all three axiom queries remain. Original timeout cause UNKNOWN.'
    (root/'LEAN_VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
