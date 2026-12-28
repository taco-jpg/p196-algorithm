from pathlib import Path
import base64, gzip, hashlib, json, re, sys

def fp(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(), 'git_blob_sha1': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), 'mode': '100644'}

def split_type(header):
    depth = 0
    for k, c in enumerate(header):
        depth += (c == '(') - (c == ')')
        if c == ':' and depth == 0:
            return header[:k], header[k+1:].strip()
    raise ValueError('Missing type delimiter')

def declarations(s):
    ms = list(re.finditer(r'(?m)^(?:private )?(?:theorem|def)\s+(\w+)', s))
    return {x.group(1): s[x.start():ms[k+1].start() if k+1 < len(ms) else len(s)].rstrip() for k,x in enumerate(ms)}

def verify(root):
    r = Path(root)
    checks = []
    def raw(n): return (r/n).read_bytes()
    def js(n): return json.loads(raw(n))
    def ck(n, a, b=True): checks.append({'name': n, 'passed': a == b})
    m = 'UpperTenLowerReturnInterior'
    s, a = raw(m+'.lean').decode(), raw(m+'Audit.lean').decode()
    v, scope, types = js('LEAN_VERIFICATION.json'), js('RESULT_AND_SCOPE.json'), js('PUBLIC_INTERFACES.json')
    ck('source', fp(s.encode()), v['source'])
    ck('audit', fp(a.encode()), v['audit'])
    ck('source_frozen', v['source'], js('DRAFT_FREEZE.json')['files'][m+'.lean'])
    ck('audit_frozen', v['audit'], js('DRAFT_FREEZE.json')['files'][m+'Audit.lean'])
    ck('threepass', v['status'], 'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')
    ck('no_new_axioms', re.search(r'\b(?:sorry|admit|axiom)\b', s) is None)
    ck('two_publics', len(types), 2)
    ck('argument_counts', [len(x['argument_names']) for x in types.values()], [15,51])
    examples = [a[z.end():a.index(':=',z.end())].rstrip() for z in re.finditer(r'(?m)^example\b',a)]
    ck('four_examples', len(examples), 4)
    names = []
    for i, (name,t) in enumerate(types.items()):
        names.append('P196.Research.'+m+'.'+name)
        ck(name+'.source_type', s.count(t['header']+' := by'), 1)
        ck(name+'.compact', examples[2*i], t['header'][len('theorem '+name):])
        ck(name+'.literal', examples[2*i+1], t['literal_audit_header'][len('theorem '+name):])
        ck(name+'.two_complete_applications', a.count(name+' '+' '.join(t['argument_names'])), 2)
        ck(name+'.axiom_query', a.count('#print axioms '+name+'\n'), 1)
        ck(name+'.fully_expanded', re.search(r'\b(?:Matched|LowerMismatch|UpperMismatch|FourteenNextValues|FourteenAncestorRows|FourteenFilteredRows|FourteenWrapRows|HighExitBad|UpperFiveRows|UpperFiveHighProfiles|EightMatchedPorts|UpperTenNextValues|ElevenZeroProfiles)\b',t['literal_audit_header']) is None)
    parent_name = 'same_u26_nine_one_fourteen_upper_ten_small_phase_successor'
    current_name = 'same_u26_nine_one_fourteen_upper_ten_lower_return_interior'
    prior = js('reference/Parent_PUBLIC_INTERFACES.json')[parent_name]
    current = types[current_name]
    p0,p1 = split_type(prior['header']); q0,q1 = split_type(current['header'])
    pl0,pl1 = split_type(prior['literal_audit_header']); ql0,ql1 = split_type(current['literal_audit_header'])
    ck('original51_telescope', q0.replace(current_name,parent_name,1), p0)
    ck('original51_literal_telescope', ql0.replace(current_name,parent_name,1), pl0)
    ck('original51_names', current['argument_names'], prior['argument_names'])
    ck('full_parent_first_conjunct', q1, '('+p1+') ∧\n    '+raw('ADDED_CONCLUSION.lean.txt').decode().strip())
    ck('full_expanded_parent_first_conjunct', ql1.startswith('('+pl1+') ∧\n    '))
    ck('no_new_actual_premises', js('PARENT_CONCLUSION_PRESERVATION.json')['new_actual_hypotheses'], 0)
    ck('width_is_conclusion', '37 < V' not in q0 and '37 < V' in q1)
    ck('exact_parent_call', s.count(parent_name+' '+' '.join(prior['argument_names'])), 1)
    ck('actual_future_joins', all(x in s for x in ['have noTwo : Q U L 35 = 16 → U 36 = 11 → U 37 ≠ 2', 'clear phase', 'two_nongrowth_profile_adjacent (nextColumns q L) (L + 1)', 'have positive : 1 ≤ base']))
    pv = js('reference/Parent_LEAN_VERIFICATION.json')
    for name,key in [('Parent.lean','source'),('ParentAudit.lean','audit')]: ck('parent.'+key,fp(raw('reference/'+name)),pv[key])
    ck('parent_status',pv['status'],'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')
    resolution = js('PARENT_CURRENT_RESOLUTION.json'); pub = js('reference/Parent_PUBLICATION.json')
    ck('parent_current_candidate',resolution['candidate'],pub['candidate'])
    ck('parent_current_readback',resolution['readback'],pub['readback'])
    ck('parent_readback_whole',resolution['complete_parent_readback'],fp(raw('reference/Parent_SOURCE_READBACK.json')))
    ck('parent_history_separate',resolution['parent_history_is_not_current_component_cost'])
    ck('historical_draft_parent_null_preserved',js('PARENT_CONCLUSION_PRESERVATION.json')['parent_commit'],None)
    ck('historical_pending_preserved',js('SCOPE_PREPARATION.json')['parent_literal_audit_pending'])
    ck('historical_source_report_not_rerun',js('PREPARED_STRUCTURE_REPORT.json')['native_launches'],0)
    ck('historical_structure_source_exact',js('PREPARED_STRUCTURE_REPORT.json')['source'],v['source'])
    ck('historical_structure_audit_exact',js('PREPARED_STRUCTURE_REPORT.json')['audit'],v['audit'])
    for row in js('SOURCE_PROVENANCE.json')['exact_private_copies']:
        ck('copy.'+row['name'],declarations(s)[row['name']],declarations(raw(row['source']).decode())[row['name']])
    limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864}
    ck('strict_limits',v['limits'],limits)
    ck('selected_cpu',v['selected_cpu_affinity'],[8])
    ck('stage_order',[z['stage'] for z in v['stages']],['compile','official_replay','imported_audit'])
    ck('three_processes',v['native_processes_started'],3)
    compiler='/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean'
    checker='/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker'
    flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
    commands=[[compiler,*flags,'-o',m+'.olean',m+'.lean'],[checker,m],[compiler,*flags,m+'Audit.lean']]
    prep=js('FIRST_RUN_PREPARATION.json')
    ck('first_run_preparation',v['first_run_preparation'],fp(raw('FIRST_RUN_PREPARATION.json')))
    for i,(z,c) in enumerate(zip(v['stages'],commands)):
        prefix=str(i)+'.'
        for key,expected in [('command',c),('returncode',0),('timed_out',False),('actual_cpu_affinity',[8]),('object',v['object']),('dependency_objects_unchanged',True),('exact_overlay_objects_unchanged',True),('exact_execution_source_audit_unchanged',True),('cwd',prep['workdir'])]: ck(prefix+key,z[key],expected)
        ck(prefix+'wall',0 <= z['seconds'] < 60)
        ck(prefix+'log',fp(raw(z['log']))['sha256'],z['log_sha256'])
        ck(prefix+'foundation',z['foundation_sha256_after'],v['foundation']['sha256'])
        t=z['timing']
        ck(prefix+'time_order',t['stage_start']['monotonic_ns']<=t['launch_start']['monotonic_ns']<=t['launch_return']['monotonic_ns']<=t['wait_start']['monotonic_ns']<=t['wait_return']['monotonic_ns']<=t['stage_end']['monotonic_ns'])
        ck(prefix+'no_timeout_cleanup',all(t[k] is None for k in ['timeout_observed','timeout_cleanup_start','timeout_cleanup_end']))
        ck(prefix+'nonnegative_child_cpu',z['child_cpu']['user_seconds_delta']>=0 and z['child_cpu']['system_seconds_delta']>=0)
    ck('empty_replay',raw('official_replay.log'),b'')
    for n in ['compile.log','imported_audit.log']:
        log=raw(n).decode();matches=list(re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*",log,re.S))
        ck(n+'.whole',''.join(x.group(0) for x in matches),log)
        ck(n+'.names',[x.group(1) for x in matches],names)
        ck(n+'.axioms',{z.strip() for x in matches for z in x.group(2).split(',')},set(v['axioms']))
    ck('standard_axioms',set(v['axioms'])<={'propext','Classical.choice','Quot.sound'})
    ck('compiler_pin',v['runtime']['compiler']['sha256'],'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
    ck('checker_pin',v['runtime']['checker']['sha256'],'4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
    ck('parent_runtime_reuse',v['runtime'],pv['runtime'])
    deps=js('DEPENDENCY_OBJECTS.json');ck('input_map',deps,js('INPUT_OBJECT_BINDINGS.json'));ck('input_count',len(deps),58)
    expected=dict(js('reference/Parent_INPUT_OBJECT_BINDINGS.json'));expected['/home/agent/uniform-upper-ten-small-phase-successor-0001/UpperTenSmallPhaseSuccessor.olean']=pv['object']['sha256']
    ck('exact_parent_dependency_extension',deps,expected)
    ck('exact_overlay_map',{z['original_path']:z['binding']['sha256'] for z in prep['module_bindings']},deps)
    ck('single_project_lean_path',v['environment']['LEAN_PATH'],prep['workdir']+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean')
    for row in prep['module_bindings']:
        ck('overlay.'+row['module'],row['current_path'],prep['workdir']+'/'+row['relative_path'])
        ck('permission.'+row['module'],row['permissions'] in [292,420])
    ck('preparation_failure_native_zero',js('PREPARATION_PERMISSION_SELECTOR_FAILURE.json')['native_processes_started'],0)
    ck('preparation_permission_corrected',"== row['permissions']" in raw('prepare_first_run.py').decode())
    delta=js('STREAMING_RUNNER_DELTA.json'); current_driver=raw('verify_three_stages_streaming.py').decode()
    ck('runner_current',fp(current_driver.encode()),delta['after']);ck('runner_old',fp(raw('verify_three_stages.py')),delta['before'])
    recovered=current_driver
    for i,op in enumerate(reversed(delta['operations'])):
        ck('runner_inverse_count.'+str(i),recovered.count(op['after']),1)
        recovered=recovered.replace(op['after'],op['before'],1)
    ck('runner_whole_inverse',recovered,raw('verify_three_stages.py').decode())
    ck('streaming_guard','f.read(1024*1024)' in current_driver)
    release=js('ROOT_FIRST_RUN_AUTHORIZATION.json');ck('one_release',release['native_attempts_authorized'],1);ck('release_consumed',release['consumed']);ck('release_source',release['source_sha256'],v['source']['sha256']);ck('release_audit',release['audit_sha256'],v['audit']['sha256'])
    enc=js('OBJECT_ENCODING.json');packed=base64.b64decode(raw(enc['path']));obj=gzip.decompress(packed)
    ck('carrier',fp(raw(enc['path'])),enc['text_carrier']);ck('gzip',fp(packed),enc['compressed']);ck('object',fp(obj),v['object']);ck('object_limit',len(obj),enc['decompression_limit_bytes'])
    ck('saved_object_copy',v['saved_object_copy']['binding'],v['object']);ck('saved_object_whole_equal',v['saved_object_copy']['whole_equal'])
    cumulative=js('CUMULATIVE_EXECUTION_LEDGER.json');ck('ledger_exact_stages',cumulative['stages'],v['stages']);ck('ledger_processes',cumulative['actual_native_processes'],3);ck('ledger_total',cumulative['native_cumulative_stage_seconds'],sum(x['seconds'] for x in v['stages']))
    ck('native_failures_none',scope['failed_attempts'],[])
    ck('following_fragment_outside_current_source',raw('FOLLOWING_LOWER_BOUNDARY_DRAFT.lean.txt').decode() not in s)
    ck('no_new_global_pool',v['accepted_global_pool_change'],0);ck('not_original17_compilation',v['full_project_endpoint_compiled'],False);ck('P196',v['P196'],'UNDECIDED')
    failed=[x for x in checks if not x['passed']]
    return {'schema':1,'status':'PASS' if not failed else 'FAIL','checks':checks,'count':len(checks),'failed':failed,'complete_types':js('LITERAL_TYPE_EXPANSION.json')['theorems'],'actual_processes':3,'failed_compiles':0,'historical_structure_checks_reused':js('PREPARED_STRUCTURE_REPORT.json')['passed'],'current_independent_review':None,'accepted_global_pool_change':0}

if __name__=='__main__':
    result=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
    print(json.dumps({'status':result['status'],'count':result['count'],'failed':result['failed']}))
    sys.exit(bool(result['failed']))
