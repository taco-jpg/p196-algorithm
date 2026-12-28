from pathlib import Path
from decimal import Decimal
import ast,copy,hashlib,json,re
root=Path(__file__).resolve().parent
recipe=json.loads((root/'CURRENT_DATA_INPUT_RECIPE.json').read_text())
files={p:(root/p).read_text() for p in recipe['ordered_texts']}
rows=[]
def check(name,value):rows.append({'name':name,'pass':bool(value)})
def J(name):return json.loads(files[name])
def pin_text(s):
    b=s.encode()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def apply_ops(value,operations,reverse=False):
    out=copy.deepcopy(value)
    preimages_exact=True
    for op in reversed(operations) if reverse else operations:
        path=op['path'];p=out
        for key in path[:-1]:p=p[key]
        key=path[-1];a,b=('after','before') if reverse else ('before','after')
        present=(key<len(p) if isinstance(p,list) else key in p)
        preimages_exact=preimages_exact and present==op[a+'_present']
        if present:preimages_exact=preimages_exact and p[key]==op[a]
        if op[b+'_present']:p[key]=copy.deepcopy(op[b])
        else:del p[key]
    check('All '+str(len(operations))+' JSON preimages exact '+('inverse' if reverse else 'forward'),preimages_exact)
    return out
runner=files['verify_three_stages.py'];baseline=files['reference/BASELINE_RUNNER.py']
tree=ast.parse(runner);baseline_tree=ast.parse(baseline)
delta=J('RUNNER_EXACT_DELTA.json')
check('Ten exact runner groups',delta['group_count']==len(delta['groups'])==10)
s=baseline
for e in delta['groups']:
    check('Unique runner forward '+e['name'],s.count(e['before'])==1)
    s=s.replace(e['before'],e['after'],1)
check('Complete forward runner',s==runner)
for e in reversed(delta['groups']):
    check('Unique runner inverse '+e['name'],s.count(e['after'])==1)
    s=s.replace(e['after'],e['before'],1)
check('Complete inverse runner',s==baseline)
check('Runner pins exact',delta['baseline']['binding']==pin_text(baseline) and delta['current']==pin_text(runner))
check('Entire execution engine unchanged',runner[runner.index('precheck=check_static()'):]==baseline[baseline.index('precheck=check_static()'):])
check('Hash resource and whole-log helpers unchanged',runner[:runner.index("assert authority['native_enabled']")]==baseline[:baseline.index("assert authority['native_enabled']")])
check('Same one-target three-stage engine',"assert len(stages)==3" in runner and "'planned_stages':3" in runner)
check('Same exact fence two assertions',runner.count("authority['fence']==2")==1 and runner.count("authority['task']['fence']==2")==1)
check('No current instrumentation command',"assert '#eval IO.FS.writeFile' not in source_text" in runner)
check('Atomic original activation consumption',"(root/'ACTIVATION_CONSUMED.json').open('x')" in runner)
check('Complete failure cleanup retained',"except BaseException as exc:" in runner and "os.killpg(process.pid,signal.SIGKILL)" in runner)
inputs=J('INPUT_BINDINGS.json');old=J('reference/BASELINE_INPUT_BINDINGS.json')
di=J('INPUT_MAP_EXACT_DELTA.json')
ops=[op for group in di['groups'] for op in group['operations']]
check('Seven input groups 141 operations',len(di['groups'])==di['group_count']==7 and len(ops)==di['operation_count']==141)
check('Whole input forward',apply_ops(old,ops)==inputs)
check('Whole input inverse',apply_ops(inputs,ops,True)==old)
check('Input map pins exact',di['baseline']==pin_text(files['reference/BASELINE_INPUT_BINDINGS.json']) and di['current']==pin_text(files['INPUT_BINDINGS.json']))
check('65 exact accepted modules',len(inputs['objects'])==inputs['object_count']==65 and len({x['module'] for x in inputs['objects']})==65)
for a,b in zip(old['objects'],inputs['objects']):
    aa=dict(a);bb=dict(b)
    for key in ['path','restoration_source']:aa.pop(key);bb.pop(key)
    check('Exact accepted object '+b['module'],aa==bb and b['restoration_source']==a['path'] and b['path']==str(root/'objects'/b['relative_path']))
check('No consumer or diagnostic input','LowerLongExitAncestorFilter' not in {x['module'] for x in inputs['objects']} and inputs['diagnostic_object_used'] is False)
check('1476 runtime rows exact',len(inputs['runtime_and_standard'])==1476 and inputs['runtime_and_standard']==old['runtime_and_standard'])
check('All target imports queries exact',inputs['targets']==old['targets'] and inputs['explicit_imports']==old['explicit_imports'] and inputs['explicit_project_imports']==old['explicit_project_imports'])
check('Three accepted component receipts exact',all(inputs[k]==old[k] for k in ['accepted_carrier_component','accepted_first_exit_component','accepted_long_exit_component']))
check('No unused head or return added',inputs['unused_head_or_return_objects_added'] is False)
check('Exact source candidate/root',inputs['source_commit']=='244c15af3159e91ac3ecc36b04025ecf88c04509' and inputs['source_root']=='research/checkpoints/f86-lower-ancestor-scalar-context-split-source178')
check('Exact source readback/root',inputs['source_readback']=='954b79ef98c2c40de9a7234d450cbbd26daf6ba6' and inputs['source_readback_root']==inputs['source_root']+'-readback')
source=files['source/LowerLongExitAncestorFilter.lean'];audit=files['source/LowerLongExitAncestorFilterAudit.lean']
check('Current canonical source pin',pin_text(source)==inputs['sources']['consumer_source']['binding'] and pin_text(source)['sha256']=='e4c72203535eb2b3104a8487a003387b66ff933377426cd8b4a26867037a28f2')
check('Complete literal audit unchanged',pin_text(audit)==old['sources']['consumer_audit']['binding']==inputs['sources']['consumer_audit']['binding'])
check('Canonical source has no marker', '#eval IO.FS.writeFile' not in source and 'ANCESTOR_DIAGNOSTIC_PROGRESS' not in source)
target=inputs['targets'][0]
check('Exact source imports',re.findall(r'^import (.+)$',source,re.M)==target['imports'])
check('Exact audit import',re.findall(r'^import (.+)$',audit,re.M)==[target['module']])
check('Four whole source queries',[target['query_namespace']+x for x in re.findall(r'^#print axioms (.+)$',source,re.M)]==target['source_queries'] and len(target['source_queries'])==4)
check('Four whole literal queries',re.findall(r'^#print axioms (.+)$',audit,re.M)==target['audit_queries'] and len(target['audit_queries'])==4)
physical=J('CURRENT_PHYSICAL_BINDINGS.json')
check('Current physical pass',physical['status']=='PASS_CURRENT_65_OBJECTS_1476_RUNTIME_AND_TWO_CANONICAL_SOURCES')
check('Current physical map pin',physical['input_map']==pin_text(files['INPUT_BINDINGS.json']))
check('Physical objects and sources exact',len(physical['objects'])==65 and len(physical['sources'])==2 and all(x['hardlink_verified'] for x in physical['objects']))
check('Physical runtime unchanged',physical['runtime_count']==1476 and physical['all_runtime_bytes_and_permissions_match'] is True)
expected_runtime=[{'path':x['path'],'binding':{k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']},'permissions':x['permissions']} for x in inputs['runtime_and_standard']]
check('Whole runtime physical digest',hashlib.sha256(json.dumps(expected_runtime,sort_keys=True,separators=(',',':')).encode()).hexdigest()==physical['runtime_current_rows_sha256'])
check('No target output or native result',not (root/'objects/LowerLongExitAncestorFilter.olean').exists() and not (root/'LEAN_VERIFICATION.json').exists() and not (root/'ACTIVATION_CONSUMED.json').exists())
review=J('SOURCE_REVIEW.json');rb=J('reference/SOURCE_REVIEW_READBACK.json');binding=J('SOURCE_REVIEW_BINDING.json')
check('Current genuine review and sidecar identity',binding['review_commit']=='9932d93577ca8f23da598a053b77a57f3a3d7ca3' and binding['review_readback']=='574709df3a47fedf34df275bebc7615710eb3738')
check('Genuine whole review pins',pin_text(files['SOURCE_REVIEW.json'])==binding['review_binding']==rb['files']['ROOT_SOURCE_REVIEW.json'] and pin_text(files['reference/SOURCE_REVIEW_READBACK.json'])==binding['readback_binding'])
check('Genuine raw review parent',binding['raw_commit']['sha']==binding['review_commit'] and [x['sha'] for x in binding['raw_commit']['parents']]==[inputs['source_readback']])
check('Genuine raw sidecar parent',binding['raw_readback']['sha']==binding['review_readback'] and [x['sha'] for x in binding['raw_readback']['parents']]==[binding['review_commit']])
check('Genuine source status untested',review['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_NATIVE_UNTESTED' and review['native_calls']==0 and review['native_authority'] is False and review['performance']=='UNTESTED')
check('Current review scope binding',review['candidate']['commit']==inputs['source_commit'] and review['candidate']['root']==inputs['source_root'] and review['readback']['commit']==inputs['source_readback'] and review['readback']['root']==inputs['source_readback_root'])
check('Inherited 39 observations retained not rerun',len(review['checks'])==39 and all(x['pass'] for x in review['checks']))
history=J('PRIOR_ATTEMPT_HISTORY.json');old_history=J('reference/BASELINE_PRIOR_HISTORY.json');dh=J('HISTORY_EXACT_DELTA.json')
check('Six history operations',len(dh['operations'])==dh['operation_count']==6)
check('Whole history forward',apply_ops(old_history,dh['operations'])==history)
check('Whole history inverse',apply_ops(history,dh['operations'],True)==old_history)
check('History input pins',dh['baseline']==pin_text(files['reference/BASELINE_PRIOR_HISTORY.json']) and dh['current']==pin_text(files['PRIOR_ATTEMPT_HISTORY.json']))
check('Full lower history bound',history['prior_full_history_lower_bound_seconds']=='972.92623565099588' and history['prior_comparable_native_seconds']=='684.66174066599588')
check('Earliest UNKNOWN and no reset',history['historical_first_wrapper_overhead']=='UNKNOWN' and history['cost_reset'] is False)
check('Original153 exact separate ledger',history['original153_separate_ledger']==old_history['original153_separate_ledger']=={'ceiling_seconds':'1200','consumed_seconds':'1177.128410577997596','residual_seconds':'22.871589422002404','new_charge_seconds':'0','new_authority':False})
canonical=J('reference/CLOSED_CANONICAL_TIMEOUT_REPORT.json');marker=J('reference/CLOSED_MARKER_REPORT.json');scope=J('reference/CLOSED_MARKER_SCOPE.json')
check('Exact earlier canonical timeout',history['last_timed_out_ancestor_filter']['report_binding']==pin_text(files['reference/CLOSED_CANONICAL_TIMEOUT_REPORT.json']) and canonical['status']=='FAILED' and canonical['generated_objects']=={})
check('Exact closed marker report',history['last_ancestor_marker_diagnostic']['report_binding']==pin_text(files['reference/CLOSED_MARKER_REPORT.json']) and scope['report']==pin_text(files['reference/CLOSED_MARKER_REPORT.json']))
check('Marker single failed compile',marker['status']=='FAILED' and marker['native_processes_started']==1 and len(marker['stages'])==1 and marker['stages'][0]['stage']=='compile' and marker['stages'][0]['returncode']==-9 and marker['stages'][0]['timed_out'] is True and marker['stages'][0]['object'] is None)
check('Marker object never admitted',marker['diagnostic_only'] is True and marker['diagnostic_objects']=={} and marker['diagnostic_object_acceptance'] is False and marker['replay_executions']==marker['audit_executions']==marker['downstream_launches']==0)
check('Marker source metadata exact',scope['canonical_source']==marker['canonical_source'] and scope['effective_source']==marker['instrumented_source'])
check('Exact last marker and absent after marker',marker['last_marker']['body']=='017 before four_predecessor_pairs_scalar' and marker['next_marker']=='after four_predecessor_pairs_scalar' and marker['last_marker']['complete_marker'] is True)
actual=J('reference/ROOT_MARKER_ACTUAL_REVIEW.json');cost=J('reference/ROOT_MARKER_COST_CHECK.json');ar=J('reference/ROOT_MARKER_ACTUAL_READBACK.json');ab=J('ROOT_MARKER_ACTUAL_BINDING.json')
check('Root actual identities',ab['review_commit']=='25427ea7f4c327586375e74ca08f8a2c404aab80' and ab['review_readback']=='0ff476f4ef9b9427bb810a8a7b7e8454453205b7')
check('Root actual whole main and cost pins',pin_text(files['reference/ROOT_MARKER_ACTUAL_REVIEW.json'])==ab['review_binding']==ar['files']['ROOT_ACTUAL_REVIEW.json'] and pin_text(files['reference/ROOT_MARKER_COST_CHECK.json'])==ab['cost_binding']==ar['files']['EXACT_TIME_AND_COST_CHECK.json'])
check('Root actual readback whole pin',pin_text(files['reference/ROOT_MARKER_ACTUAL_READBACK.json'])==ab['readback_binding'])
check('Root actual raw parent joins',ab['raw_commit']['sha']==ab['review_commit'] and [x['sha'] for x in ab['raw_commit']['parents']]==['55a8e3aba191ada277acd62423109fde2302ecdd'] and [x['sha'] for x in ab['raw_readback']['parents']]==[ab['review_commit']])
check('Root actual no admission',actual['status']=='DIAGNOSTIC_FAILURE_EVIDENCE_BOUND_NO_ADMISSION' and actual['object_admission'] is False and actual['source_error_observed'] is False and actual['timeout_cause']=='UNESTABLISHED')
check('All 16 Root observations retained',len(actual['checks'])==16 and all(actual['checks'].values()))
check('Exact integer timestamp joined',str(marker['last_marker']['mtime_ns'])==actual['marker']['exact_mtime_ns_decimal']==cost['marker_mtime_ns_decimal']==scope['last_marker']['mtime_ns_decimal'])
check('Root cost report pin',cost['report_sha256']==pin_text(files['reference/CLOSED_MARKER_REPORT.json'])['sha256'] and cost['inside_current_stage'] is True)
check('Exact full cost addition',Decimal(canonical['full_history_cost_lower_bound_seconds'])+Decimal(marker['current_full_wrapper_seconds'])==Decimal(history['prior_full_history_lower_bound_seconds']))
check('Exact native cost addition',Decimal(canonical['comparable_native_history_seconds'])+Decimal(marker['current_comparable_native_seconds'])==Decimal(history['prior_comparable_native_seconds']))
check('Current history agrees with actual review',actual['full_history_lower_bound_seconds']==cost['full_history_lower_bound_seconds']==marker['full_history_cost_lower_bound_seconds']==history['prior_full_history_lower_bound_seconds'] and actual['comparable_native_history_seconds']==cost['comparable_native_history_seconds']==marker['comparable_native_history_seconds']==history['prior_comparable_native_seconds'])
authority=J('PRELAUNCH_AUTHORITY.json');control=J('ROOT_CURRENT_CONTROL_REVIEW.json')
check('Disabled without launch authorization',authority['native_enabled'] is False and authority['new_processes_allowed']==0 and authority['root_review_complete'] is False and authority['approved_preparation_commit'] is None)
check('Current fence two selected without a live-lease claim',authority['agent']==468 and authority['fence']==2 and authority['task']['agentNumber']==468 and authority['task']['fence']==2 and 'Historical issuance snapshot' in authority['task_snapshot_qualification'])
check('Current source approval selected',authority['source_review_commit']==binding['review_commit'] and authority['source_review_readback']==binding['review_readback'] and authority['source_commit']==inputs['source_commit'] and authority['source_readback']==inputs['source_readback'])
check('Exact unchanged limits',authority['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':0})
check('Current controls pending',control['status']=='PENDING_ROOT_CURRENT_CONTROL_REVIEW' and control['approved_preparation_commit'] is None and control['native_enabled'] is False)
check('No external enabled descriptor yet',not (root/'PRELAUNCH_PUBLICATION.json').exists())
check('All accepted parents protected',authority['accepted_parent_reruns_allowed']==0 and authority['diagnostic_object_admission'] is False and authority['stop_on_first_failure'] is True)
assembly=J('PREPARATION_ASSEMBLY_HISTORY.json')
check('Assembly observations preserved',assembly['native_calls']==0 and assembly['files_changed_by_failed_attempt']==0 and assembly['second_selector_observation']['native_calls']==0 and len(files['history/INITIAL_LITERAL_REPLACEMENT_DRAFT.py'])>len(baseline))
report={'schema':1,'status':'PASS_CURRENT_CANONICAL_CONTEXT_RETRY_DATA' if all(x['pass'] for x in rows) else 'FAIL_CURRENT_CANONICAL_CONTEXT_RETRY_DATA','checks':rows,'count':len(rows),'failed':sum(not x['pass'] for x in rows),'runner_binding':pin_text(runner),'runner_ast_parsed':True,'runner_executed':False,'native_calls':0,'old_source_or_control_suites_rerun':0,'inherited_review_predicates_rerun':0,'accepted_parent_stages_rerun':0,'original153_unchanged':True,'P196':'UNDECIDED'}
(root/'CURRENT_PREPARATION_DATA.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['status','count','failed','runner_ast_parsed','runner_executed','native_calls']}))
raise SystemExit(0 if report['failed']==0 else 1)
