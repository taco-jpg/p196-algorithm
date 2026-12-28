import hashlib, json, os, pathlib, re, resource, signal, subprocess, time
root = pathlib.Path(__file__).resolve().parent
runtime = pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
foundation_root = pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects')
foundation = foundation_root / 'P196/Foundations/LychrelDigitSums.olean'
lean = runtime / 'lean4/bin/lean'
checker = runtime / 'checker/.lake/build/bin/lean4checker'
module = 'UpperTenLowerNineSuccessor'
flags = ['-j1', '-s65536', '-DElab.async=false', '-DwarningAsError=true', '-DautoImplicit=false']
limits = {'memory_bytes': 8589934592, 'cpu_seconds': 60, 'wall_seconds': 60, 'cpus': 1, 'stack_bytes': 67108864}
def binding(p):
    p = pathlib.Path(p); size = p.stat().st_size
    sha = hashlib.sha256(); git = hashlib.sha1(b'blob '+str(size).encode()+b'\0')
    with p.open('rb') as f:
        for block in iter(lambda: f.read(1024*1024), b''):
            sha.update(block); git.update(block)
    return {'bytes': size, 'sha256': sha.hexdigest(), 'git_blob_sha1': git.hexdigest(), 'mode': '100644'}
assert binding(lean)['sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert binding(checker)['sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert binding(foundation)['sha256'] == 'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
dependency_objects = {'/workspace/scratch/uniform-eleven-upper-mismatch-0001/ElevenUpperMismatchTransition.olean': 'ad7b7b19693f4c57bbf1686b211835663dd51e048d3ed44a8551e75827bf2a80', '/workspace/scratch/uniform-future-nine-four-transition-0001/FutureNineFourTransition.olean': 'e0841d7938165b65c538f02422da33be35b8ee8ec84c2b76a068aeeb34a788ba', '/workspace/scratch/uniform-future-nine-two-transition-0001/FutureNineTwoTransition.olean': '989fa05013c9b79e4e8ff2f37edc6bce29fabc2d87737cd3c258c46d9ee98ffe', '/workspace/scratch/audit-seventeen-one-nine-nine-u26-one-0001/SeventeenOneU26OneForward27.olean': 'b564e57a57d5568160dfb10d4214e06e8b9d181b89eff450af3d5e02d7a4c328', '/workspace/scratch/root64-seventeen-one-nine-nine-ancestor26/SeventeenOneNineNineAncestor26.olean': '2e035bbacdde1eaa16e66a3fe80bde7669b93f2764c9655d6e36d4135e898dba', '/workspace/scratch/root64-seventeen-one-history25/SeventeenOneHistory25.olean': '22fcfc2ce4431790d6258b68c4688fe7fe81602da49416c704e932e9d4f04b0b', '/workspace/scratch/root64-seventeen-one-column25/SeventeenOneColumn25.olean': '0cb0524376fe459b30a9fbcab2a25f687a200162397ec2169418a8dc9ebc5fea', '/workspace/scratch/root64-seventeen-one-history24/SeventeenOneHistory24.olean': '60cefa2a7f625d2efde14904fcd00fd08965c5fdb3a8afe61373671a7ecf898f', '/workspace/scratch/root64-seventeen-one-column24/SeventeenOneColumn24Scalar.olean': '0c346c569bfb5724caaffd4ddf55f5a97c1258ebdf464bc8246c451748825307', '/workspace/scratch/root64-seventeen-one-future24/SeventeenOneFuture24.olean': '93a70bbde021afee74370af7108b554d53aad58bc66a87a3069301c06e8e3382', '/workspace/scratch/root64-seventeen-one-nine-nine-ports26/SeventeenOneNineNinePorts26.olean': 'ae29082056cb2b8ce691a3460430ffbb3706e4e707322fce7705ba639df9a9c9', '/workspace/scratch/root64-seventeen-one-nine-nine-future26/SeventeenOneNineNineFuture26.olean': '4e0ef10194c2d7e93316f032066991720538b07ab913058d297fb37f554e82bd', '/workspace/scratch/root64-seventeen-one-nine-nine-future25/SeventeenOneNineNineFuture25.olean': 'fea0aecc05ededb31cd34ab77b7c5605a92cbb30355d66d08f1beba3eedfd275', '/workspace/scratch/root64-seventeen-one-nine-nine-column26/SeventeenOneNineNineColumn26.olean': '7306ea85f4949ef27a29f22ba03794fcb10a954ad9f631f9a8031978b2366393', '/workspace/scratch/uniform-future-nine-frame-0001/FutureNineFrame.olean': '16e06c5c0d984018fc95011e6423725f2ed16b5840f57a76ab9c860363a0452a', '/workspace/scratch/root64-seventeen-u26-nine-forward27/SeventeenU26NineForward27.olean': '39b3a6076b0131a816f9e11bc96fcc9d0ef2bd9c720178cee7f7936abb9bd2de', '/workspace/scratch/uniform-future-nine-seven-transition-0001/FutureNineSevenTransition.olean': 'c55d360caa10f84b0b8d567be08044845f162156c376f42632bebb7784cdb80a', '/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.olean': '4176d6dbe92b39f1db4aaf366639e41609936d79491f88f43b1b1f7d6c01adeb', '/workspace/scratch/uniform-nine-matched-ancestor-ports-0001/NineMatchedAncestorPorts.olean': '52be3fdb9444012b1af381f6567bf4f1b57f4c1cac788cf40bcbb21afa9adf28', '/workspace/scratch/uniform-future-nine-two-obstruction-0001/FutureNineTwoObstruction.olean': '76ec1ce26bb588bd39968d50d39bb0620462f08a0ab710a5277a3a9fdfe90ad9', '/workspace/scratch/uniform-upper-one-successor-0001/UpperMismatchOneSuccessor.olean': '1bcee5a757586ab800fb9e7846b0567ba9eac423519108d737261cd036c1c7d6', '/workspace/scratch/root64-nine-phase-eleven-ports/NinePhaseElevenPorts.olean': 'cef01e55b0817bcc38f7c538bee6cb78b514ce022923e2bbc40c0c1b738bd589', '/workspace/scratch/root64-normal-matched-one-successor/NormalMatchedOneSuccessor.olean': '1efa6282298b35b25aeea5e86472f3d0b40d50c8c7ab4c6c1d67bc7f2b63bce7', '/workspace/scratch/root64-uniform-one-boundary/UniformOneBoundary.olean': '11ad1ede48afc573ef19410919727f990d7044c1a5fc646505a11e38aae52e13', '/workspace/scratch/root64-normal-one-fourteen-exit-0002/NormalOneFourteenExit.olean': 'a8da0ac5a14274d3d6d007e7bde14ddec22c6808f2244f3138731bc0bd0315ec', '/workspace/scratch/root64-normal-one-fourteen-complete-0001/NormalOneFourteenCompletePorts.olean': '327d3bed3d6b806e61d0de369b649cd68f47f2bd7b820426c5a09a85309968b2', '/workspace/scratch/root64-frame-high-exit-next-0001/FrameHighExitNext.olean': 'ab654e5ddf7d12506f0888563c4bed0388569db3fd48d8c04a6b50db356c3c35', '/workspace/scratch/root64-normal-one-fourteen-filtered-0001/NormalOneFourteenFiltered.olean': '0c4dfa6a4ee2be921d53fcfb0ffc72adaa2aff59ac842a6f34077d000a7ed4c3', '/workspace/scratch/root64-normal-one-fourteen-next-ancestor-0001/NormalOneFourteenNextAncestor.olean': 'ab9c544d4306367208985329ae466601f3f033bab93f8e96b65d54c4bcc8324c', '/workspace/scratch/root64-normal-one-fourteen-wrap-filter-0001/NormalOneFourteenWrapFilter.olean': '008e1df7556079db8d98adebd13854e41cc7d3bdb9ef0783b4b00f59c44c0d0b', '/home/agent/uniform-upper-ten-successor-0001/UpperTenSuccessor.olean': 'fec5d87b68db8cdde53e976a5d01ae7501bb6ce471c1212921cf89ac995447ee', '/home/agent/uniform-upper-ten-refinements-0001/UpperTenRefinements.olean': '72eb04e8413e38ee96e154726a6deca310f40422f01bc827705b01bd3e6b5644', '/workspace/scratch/uniform-low-nine-sixteen-0001/LowNineSixteenTransition.olean': '6c6cd4298a005d2a26d1f4dfabd91d89654af15b85811d4e246d90944aa1812a', '/workspace/scratch/uniform-six-nine-zero-obstruction-0001/SixNineZeroReturn.olean': 'd24935b817003333255d24fee933bff8d2676381f49e077d8b6683feeb1a87a6', '/workspace/scratch/uniform-low-nine-seven-0001/LowNineSevenTransition.olean': 'e6c3647f712293d02558c48151e873e6e8b0322e8e64ebd0661a7dbb27837f12', '/workspace/scratch/uniform-twelve-three-rows-0001/TwelveThreeRowSupport.olean': '8d659380c080511c26d1f4d78cd769640a4b2941b4a27988601c8b6bac76a790', '/workspace/scratch/uniform-twelve-six-exclusion-0001/TwelveSixPortExclusion.olean': '6269867deb0d9c10ade75293920d39747d09270f4375ab5527d31c93e975a00c', '/workspace/scratch/uniform-twelve-state-exit-0001/TwelveStateExitRestriction.olean': '7b1998d565d65141886e6adabb223d4dc877e57288158a1a2940df3648e47948', '/workspace/scratch/uniform-four-reentry-no-exit-0001/FourReentryNoExit.olean': 'c156ccdad362e579dd93971132340f06691f57037d91d5b9864e9c69abaf7a25', '/home/agent/uniform-ancestor-phase-closure-0001/ActualAncestorPhaseClosure.olean': '0f9768b818b845a6063d7da652feb4aecce591cb62765e25ce22e9b404335b6b', '/home/agent/uniform-upper-ten-next-ancestor-0001/UpperTenNextAncestor.olean': '603a7856dd0a7d083342ad3cdaf76c56bc0244d88115b8624de355c3ce9666d8', '/home/agent/uniform_six_native_prep_0001/accepted63_objects/P196/Actual196NongrowthAdjacency/Profiles.olean': '6cc777bcb4d3fa84844b0d671830d0d9a449eb95fd324dd1124acfcd39e1061d', '/home/agent/uniform_six_native_prep_0001/accepted63_objects/P196/Actual196NongrowthAdjacency/Basic.olean': '261ea9044c0aa256a63dd7a5d4b6ff889b7a1bd0f99e8a97fefdff2d4a0f6962', '/home/agent/uniform_six_native_prep_0001/accepted63_objects/P196/Drafts/Agent3TwoHistory/InverseFibers.olean': '8215bf2a1e8e5f0c0bcc82d5a7e615ff22fbf9d891bffb8cf210799bf4c32a55', '/home/agent/uniform_six_native_prep_0001/accepted63_objects/P196/Foundations/LychrelDigitSums.olean': 'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4', '/home/agent/uniform_six_native_prep_0001/accepted63_objects/P196/Drafts/Agent3TwoHistory/WordBridge.olean': '69421a532b29ab69db3e1c10fecc01276895f18996d23835c506eed1dfe9ed4b', '/home/agent/uniform_six_native_prep_0001/accepted63_objects/P196/Drafts/Agent3PrefixContraction/PathCounts.olean': '446cfabbe015829a29edef1a05057f4dffd6d7186d329fc6b81ce81e6c205315', '/home/agent/uniform-upper-ten-nine-reduction-0001/UpperTenNineReduction.olean': 'f0813b4842a9153b9e5b83c58c374fb2dd476e4cb59ee774d69b38e8a28e1d83', '/home/agent/uniform-upper-ten-eleven-reduction-0001/UpperTenElevenReduction.olean': '5a789be161ab43726aa54108cf1e59f7332183138c4ee93c0608ffb6bb8d95bb', '/home/agent/uniform-upper-ten-eleven-profile-0001/UpperTenElevenProfile.olean': '29c7a029997b1c2277c8784ebcb01781b389f895eda7a2633843e021edc3adec', '/home/agent/uniform-upper-ten-eleven-ancestor-filter-0001/UpperTenElevenAncestorFilter.olean': 'e09afa032b96e9977df2948fc3e99feb9d2a429169c4e8075e9b2685c567c1cb', '/home/agent/uniform-upper-ten-eleven-next-profiles-0001/UpperTenElevenNextProfiles.olean': '4220fa443c09506cb17f9d262fce1587c3cbb399564d260a45dca42f80c19ed1', '/home/agent/uniform-upper-ten-eleven-column34-restrictions-0001/UpperTenElevenColumn34Restrictions.olean': '2e3d77b82d0bb1e07d1c23b7dadfa8659fb2238f7f2d9b37e96eb0b680664a60', '/home/agent/uniform_six_native_prep_0001/accepted63_objects/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineMirrorTailForcesHighCut.olean': 'b81e46d8a86a5f819284d046a85ee109abddd45747ecff86084ce632408ef811', '/home/agent/uniform-upper-ten-eleven-zero-one-refinement-0001/UpperTenElevenZeroOneRefinement.olean': '2b64da0ea1c91f0a60796b3396d91cf8f0549d1e304bcf774e3f6a233e0ab5aa', '/home/agent/uniform-upper-ten-eleven-zero-successor-0001/UpperTenElevenZeroSuccessor.olean': 'bcde8a2249838077d5607c74a2be1cac0333b08fe200ba36cb3c37cbc7540008', '/home/agent/uniform-upper-ten-eleven-zero-small-return-0001/UpperTenElevenZeroSmallReturn.olean': 'b71e01a303108e1ef206cec1dc83317d4faa4f5e203a7e5be9d4bc9dad4f9f39', '/home/agent/uniform-upper-ten-small-phase-successor-0001/UpperTenSmallPhaseSuccessor.olean': '04fe403ef740232ccd67bea85f9f55c8398473228077742a2854c54e8414e8d2', '/home/agent/uniform-upper-ten-lower-return-interior-0001/UpperTenLowerReturnInterior.olean': '53f816a3c61113afac5ecdf01681d12e73041049913a097293118a1d24f3a7b3'}
for path, expected in dependency_objects.items(): assert binding(path)['sha256'] == expected
assert json.loads(pathlib.Path('/home/agent/uniform-upper-ten-lower-return-interior-0001/LEAN_VERIFICATION.json').read_text())['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
work = pathlib.Path('/workspace/scratch/uniform-lower-nine-successor-run-0001')
preparation = json.loads((root/'FIRST_RUN_PREPARATION.json').read_text())
for r in preparation['module_bindings']:
    assert binding(r['original_path']) == binding(r['current_path']) == r['binding']
for r in preparation['source_and_audit_copies']:
    assert binding(r['original_path']) == binding(r['current_path']) == r['binding']
obj = work / (module+'.olean')
assert not obj.exists() and not (root/(module+'.olean')).exists() and not (root/'LEAN_VERIFICATION.json').exists()
release_path = root/'ROOT_FIRST_RUN_AUTHORIZATION.json'
release = json.loads(release_path.read_text())
assert release['native_attempts_authorized'] == 1 and release['consumed'] is False
assert release['source_sha256'] == binding(root/(module+'.lean'))['sha256']
assert release['audit_sha256'] == binding(root/(module+'Audit.lean'))['sha256']
release['consumed'] = True
release['consumed_at_unix_ns'] = time.time_ns()
release_path.write_text(json.dumps(release,indent=2)+'\n')
env = dict(os.environ)
env['LEAN_PATH'] = os.pathsep.join([str(work), str(runtime/'lean4/lib/lean')])
env['LD_LIBRARY_PATH'] = str(runtime/'lean4/lib/lean')
env['PATH'] = str(runtime/'lean4/bin') + os.pathsep + env.get('PATH','')
cpu = 8 if 8 in os.sched_getaffinity(0) else min(os.sched_getaffinity(0))
def setup():
    os.setsid(); os.sched_setaffinity(0,{cpu})
    resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],limits['memory_bytes']))
    resource.setrlimit(resource.RLIMIT_CPU,(60,60))
    resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],limits['stack_bytes']))
report = {'schema':1,'status':'RUNNING','source':binding(root/(module+'.lean')),'audit':binding(root/(module+'Audit.lean')),'foundation':binding(foundation),'runtime':{'compiler':binding(lean),'checker':binding(checker)},'limits':limits,'stages':[],'full_project_endpoint_compiled':False,'accepted_global_pool_change':0,'P196':'UNDECIDED','selected_cpu_affinity':[cpu],'available_cpu_affinity':sorted(os.sched_getaffinity(0))}
report['execution_workdir'] = str(work)
report['environment'] = {k:env[k] for k in ['LEAN_PATH','PATH','LD_LIBRARY_PATH']}
report['first_run_preparation'] = binding(root/'FIRST_RUN_PREPARATION.json')
report['prior_same_component_native_attempts'] = 0
report['parent_native_history_is_separate'] = True
report['native_processes_started'] = 0
def save():
    (root/'LEAN_VERIFICATION.json').write_text(json.dumps(report,indent=2)+'\n')
save()
def timestamp():
    return {'unix_ns':time.time_ns(),'monotonic_ns':time.monotonic_ns()}
commands = [('compile',[str(lean),*flags,'-o',module+'.olean',module+'.lean']),('official_replay',[str(checker),module]),('imported_audit',[str(lean),*flags,module+'Audit.lean'])]
for stage,command in commands:
    path = root/(stage+'.log'); assert not path.exists()
    start = time.monotonic(); timed_out = False
    timing = {'stage_start':timestamp(),'timeout_observed':None,'timeout_cleanup_start':None,'timeout_cleanup_end':None}
    cpu_before = resource.getrusage(resource.RUSAGE_CHILDREN)
    with path.open('xb') as log:
        timing['launch_start'] = timestamp()
        process = subprocess.Popen(command,cwd=work,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=setup)
        report['native_processes_started'] += 1
        save()
        timing['launch_return'] = timestamp()
        actual_affinity = sorted(os.sched_getaffinity(process.pid)); assert actual_affinity == [cpu]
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
    cpu_after = resource.getrusage(resource.RUSAGE_CHILDREN)
    timing['stage_end'] = timestamp()
    child_cpu = {'user_seconds_delta':cpu_after.ru_utime-cpu_before.ru_utime,
                 'system_seconds_delta':cpu_after.ru_stime-cpu_before.ru_stime,
                 'measurement':'RUSAGE_CHILDREN delta in this sequential runner; no other child launched between the samples.'}
    row={'stage':stage,'actual_cpu_affinity':actual_affinity,'timing':timing,'child_cpu':child_cpu,'elapsed_scope':'subprocess launch, wait, and any timeout cleanup; subsequent evidence hashing is outside seconds','command':command,'cwd':str(work),'returncode':code,'seconds':time.monotonic()-start,'timed_out':timed_out,'log':path.name,'log_sha256':binding(path)['sha256'],'foundation_sha256_after':binding(foundation)['sha256']}
    assert binding(root/(module+'.lean'))==report['source'] and binding(root/(module+'Audit.lean'))==report['audit']
    assert row['foundation_sha256_after']==report['foundation']['sha256']
    if obj.exists(): row['object']=binding(obj)
    row['dependency_objects_unchanged'] = all(binding(path)['sha256'] == expected for path, expected in dependency_objects.items())
    assert row['dependency_objects_unchanged']
    row['exact_overlay_objects_unchanged'] = all(binding(r['current_path']) == r['binding'] for r in preparation['module_bindings'])
    row['exact_execution_source_audit_unchanged'] = all(binding(r['current_path']) == r['binding'] for r in preparation['source_and_audit_copies'])
    assert row['exact_overlay_objects_unchanged'] and row['exact_execution_source_audit_unchanged']
    report['stages'].append(row); save(); print(json.dumps(row),flush=True)
    if code!=0 or timed_out: report['status']='FAILED'; save(); break
    if stage=='compile': report['object']=binding(obj)
    else: assert binding(obj)==report['object']
else:
    text=(root/'compile.log').read_text()+(root/'imported_audit.log').read_text()
    groups=re.findall(r'depends on axioms: \[([^\]]*)\]',text); assert len(groups)==4 and 'sorryAx' not in text
    axioms=sorted({a.strip() for g in groups for a in g.split(',') if a.strip()}); assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
    report['axioms']=axioms; report['status']='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'; save()
if obj.exists():
    import shutil
    shutil.copyfile(obj,root/(module+'.olean'))
    assert binding(obj) == binding(root/(module+'.olean'))
    report['saved_object_copy'] = {'execution_path':str(obj),'saved_path':str(root/(module+'.olean')),'binding':binding(obj),'whole_equal':True}
report['cumulative_native_stage_seconds'] = sum(s['seconds'] for s in report['stages'])
save()
print(json.dumps({'status':report['status'],'stages':len(report['stages']),'P196':'UNDECIDED'}),flush=True)
