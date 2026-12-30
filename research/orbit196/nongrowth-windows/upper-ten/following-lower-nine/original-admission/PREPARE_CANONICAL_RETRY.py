from pathlib import Path
from decimal import Decimal
import ast, hashlib, json, os, re, shutil

root = Path(__file__).resolve().parent
donor = Path('/workspace/scratch/cap-normal-sixteen-upper-nine-ancestor-run-induction-retry-0001')
diagnostic = Path('/workspace/scratch/uniform-lower-nine-diagnostic-recovery-0003')
source = root / 'source'
objects = root / 'objects'
source.mkdir(parents=True, exist_ok=True)
objects.mkdir(parents=True, exist_ok=True)

def pin(p):
    b = Path(p).read_bytes()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), 'mode': '100644'}

old = json.loads((diagnostic / 'INPUT_BINDINGS.json').read_text())
closed = json.loads((diagnostic / 'DIAGNOSTIC_RESULT.json').read_text())
assert closed['status'] == 'DIAGNOSTIC_COMPILE_COMPLETE_NOT_ADMITTED'
new = json.loads(json.dumps(old))
new['status'] = 'CANONICAL_UNINSTRUMENTED_RETRY_PREPARATION_DISABLED'
new['sources'] = {}
for label, donor_label, filename in [('source', 'canonical', 'UpperTenLowerNineSuccessor.lean'),
                                    ('audit', 'historical_audit', 'UpperTenLowerNineSuccessorAudit.lean')]:
    original = Path(old['sources'][donor_label]['path'])
    assert pin(original) == old['sources'][donor_label]['binding']
    target = source / filename
    if target.exists():
        assert target.read_bytes() == original.read_bytes()
    else:
        shutil.copy2(original, target)
    new['sources'][label] = {'path': str(target), 'relative_path': filename,
                             'binding': pin(target), 'permissions': target.stat().st_mode & 0o777}
new['objects'] = []
for item in old['objects']:
    target = objects / item['relative_path']
    target.parent.mkdir(parents=True, exist_ok=True)
    if not target.exists():
        os.link(item['path'], target)
    assert pin(target) == item['binding']
    assert target.stat().st_mode & 0o777 == item['permissions']
    new['objects'].append({**item, 'path': str(target), 'restoration_source': item['path'],
                            'method': 'exact_checked_dependency_hardlink'})
assert len(new['objects']) == 59
assert not (objects / 'UpperTenLowerNineSuccessor.olean').exists()
assert all('diagnostic_object' not in item['path'] for item in new['objects'])
new['search_path']['LEAN_PATH'] = str(objects) + ':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'
new['explicit_imports'] = ['UpperTenLowerReturnInterior']
new['explicit_project_imports'] = new['explicit_imports']
assert re.findall(r'^import (\S+)$', (source/'UpperTenLowerNineSuccessor.lean').read_text(), re.M) == new['explicit_imports']
assert new['runtime_and_standard'] == old['runtime_and_standard']
(root / 'INPUT_BINDINGS.json').write_text(json.dumps(new, indent=2) + '\n')
history = {'schema': 1, 'scope': 'UpperTenLowerNineSuccessor canonical retry after completed diagnostic',
    'prior_native_attempts': 2, 'prior_comparable_native_seconds': '74.92109131599588',
    'prior_full_history_lower_bound_seconds': '81.70775184299588',
    'historical_first_wrapper_overhead': 'UNKNOWN', 'first_timeout_cause': 'UNESTABLISHED',
    'first_timeout_native_seconds': '60.03289868399588',
    'diagnostic_native_seconds': '14.888192632', 'diagnostic_wrapper_seconds': '21.674853159',
    'first_failure_commit': 'ab3be8c9391aaa9c1c6d5053b88b312e8a8bb5b4',
    'diagnostic_result_commit': '92f3065eea4447bb5dc924591c5590daa720d72b',
    'diagnostic_object_admitted': False, 'original153_ledger_is_separate': True, 'cost_reset': False,
    'current_charge_scope': 'Stage charges and total current wrapper measured separately; only total wrapper adds to historical full-cost lower bound.'}
assert Decimal(history['first_timeout_native_seconds']) + Decimal(history['diagnostic_native_seconds']) == Decimal(history['prior_comparable_native_seconds'])
assert Decimal(history['first_timeout_native_seconds']) + Decimal(history['diagnostic_wrapper_seconds']) == Decimal(history['prior_full_history_lower_bound_seconds'])
(root / 'PRIOR_ATTEMPT_HISTORY.json').write_text(json.dumps(history, indent=2)+'\n')

original = (donor / 'verify_three_stages.py').read_text()
runner = original
operations = []
def replace(before, after, count=1):
    global runner
    assert runner.count(before) == count, (before, runner.count(before), count)
    runner = runner.replace(before, after)
    operations.append({'before': before, 'after': after, 'count': count})

replace("'cpu':2", "'cpu':0")
replace("==66", "==59")
replace("'input_objects':66", "'input_objects':59")
replace("authority['fence']==2", "authority['fence']==3")
replace("authority['task']['fence']==2", "authority['task']['fence']==3")
replace('p196-f86-normal-sixteen-upper-nine-ancestor-run-native-first', 'p196-f86-upperten-following-lower-nine-full51')
replace('be89b199afde7491d4325e0d3a7fd90d7e174877', 'b06c992312ba606c7a91611d08afa89a05fa65a5')
replace('assert 2 in os.sched_getaffinity(0)', 'assert 0 in os.sched_getaffinity(0)')
replace('NormalSixteenUpperNineAncestorRun', 'UpperTenLowerNineSuccessor', 3)
replace("['NormalSixteenSixRowsAncestorTransition']", "['UpperTenLowerReturnInterior']")
replace("os.sched_setaffinity(0,{2})", "os.sched_setaffinity(0,{0})")
replace("'affinity':[2]", "'affinity':[0]")
replace("names=['same_upper_nine_successor','same_upper_nine_preserves_on_upper','same_upper_nine_has_finite_matched_exit','same_u26_nine_one_nine_upper_has_finite_matched_exit']",
        "names=['same_lower_nine_low_zero_successor','same_u26_nine_one_fourteen_upper_ten_lower_nine_successor']")
replace("audit_names=['P196.Research.UpperTenLowerNineSuccessorAudit.literal_'+x for x in names]", 'audit_names=source_names')
replace("prior=Decimal(history['prior_consumed_seconds'])\nassert prior==Decimal('11.44127249') and history['cost_reset'] is False",
        "prior=Decimal(history['prior_full_history_lower_bound_seconds'])\nprior_native=Decimal(history['prior_comparable_native_seconds'])\nassert prior==Decimal('81.70775184299588') and prior_native==Decimal('74.92109131599588') and history['cost_reset'] is False\nassert history['historical_first_wrapper_overhead']=='UNKNOWN' and history['diagnostic_object_admitted'] is False")
replace("root=Path(__file__).resolve().parent", "wrapper_started=time.monotonic_ns()\nroot=Path(__file__).resolve().parent")
replace("'prior_consumed_seconds':str(prior),'current_charge_seconds':'0','all_component_seconds':str(prior)",
        "'prior_full_history_lower_bound_seconds':str(prior),'current_charge_seconds':'0','full_history_cost_lower_bound_seconds':str(prior),'historical_first_wrapper_overhead':'UNKNOWN'")
replace("        active['process_returned']=True", "        native_interval_end=stamp()\n        active['process_returned']=True")
replace("'wait_start':wait_start,'wait_end':wait_end,'timeout_cleanup_start':cleanup_start,'timeout_cleanup_end':cleanup_end,",
        "'wait_start':wait_start,'wait_end':wait_end,'native_interval_end':native_interval_end,'timeout_cleanup_start':cleanup_start,'timeout_cleanup_end':cleanup_end,")
replace("'wait_seconds':(wait_end['monotonic_ns']-wait_start['monotonic_ns'])/1e9,",
        "'native_interval_seconds':str(Decimal(native_interval_end['monotonic_ns']-launch_start['monotonic_ns'])/Decimal(1000000000)),\n            'wait_seconds':(wait_end['monotonic_ns']-wait_start['monotonic_ns'])/1e9,")
replace("report['all_component_seconds']=str(prior+current_charge)", "update_costs()", 2)
replace("current_charge=Decimal(0)\nactive=None", """current_charge=Decimal(0)
def update_costs():
    wrapper=Decimal(time.monotonic_ns()-wrapper_started)/Decimal(1000000000)
    measured=[x.get('native_interval_seconds') for x in report['stages']]
    report['current_full_wrapper_seconds']=str(wrapper)
    report['current_wrapper_scope']='Wrapper entry through latest measurement; final JSON write and terminal print excluded.'
    report['full_history_cost_lower_bound_seconds']=str(prior+wrapper)
    report['full_history_qualification']='First-attempt wrapper overhead UNKNOWN; this is a lower bound, not an exact full historical total.'
    report['current_comparable_native_seconds']=str(sum((Decimal(x) for x in measured if x is not None),Decimal(0)))
    report['comparable_native_history_seconds']=str(prior_native+Decimal(report['current_comparable_native_seconds']))
    report['comparable_native_measurement_complete']=all(x is not None for x in measured)
active=None""")
replace("print(json.dumps({'status':report['status'],'stage_count':len(report['stages']),'current_charge_seconds':report['current_charge_seconds'],\n                  'all_component_seconds':report['all_component_seconds'],'P196':'UNDECIDED'}),flush=True)",
        "update_costs();save()\nprint(json.dumps({'status':report['status'],'stage_count':len(report['stages']),'current_stage_charge_seconds':report['current_charge_seconds'],\n                  'current_full_wrapper_seconds':report['current_full_wrapper_seconds'],'full_history_cost_lower_bound_seconds':report['full_history_cost_lower_bound_seconds'],'comparable_native_history_seconds':report['comparable_native_history_seconds'],'P196':'UNDECIDED'}),flush=True)")
ast.parse(runner)
inverse=runner
for op in reversed(operations):
    assert inverse.count(op['after']) == op['count'], ('inverse',op['after'])
    inverse=inverse.replace(op['after'],op['before'])
assert inverse==original
(root/'verify_three_stages.py').write_text(runner)
(root/'RUNNER_EXACT_DELTA.json').write_text(json.dumps({'schema':1,'donor':str(donor/'verify_three_stages.py'),'donor_binding':pin(donor/'verify_three_stages.py'),'operations':operations,'forward_and_reverse_exact':True,'AST_pass':True,'new_native_processes':0},indent=2)+'\n')
review={'schema':1,'status':'PASS_CURRENT_CANONICAL_RETRY_PREPARATION_DISABLED','source':new['sources']['source']['binding'],'audit':new['sources']['audit']['binding'],'both_original_source_files_exact':True,'checked_dependencies':59,'all_current_dependency_bytes_and_modes_exact':True,'runtime_map_unchanged':1476,'source_import':'UpperTenLowerReturnInterior','diagnostic_object_excluded':True,'current_output_absent':True,'runner_delta_groups':len(operations),'exact_runner_forward_and_reverse':True,'audit_query_names_match_original_source':True,'historical_costs_preserved_with_unknown_overhead':True,'source_proof_review':'Previously completed Root current source review and successful diagnostic; no mathematical source edits.','no_native_processes':True}
(root/'ROOT_PREPARATION_REVIEW.json').write_text(json.dumps(review,indent=2)+'\n')
(root/'DISABLED_PREPARATION.json').write_text(json.dumps({'schema':1,'native_enabled':False,'reason':'Await exact preparation publication, current Root task authority and prelaunch readback.','new_native_processes':0,'P196':'UNDECIDED'},indent=2)+'\n')
print(json.dumps({'status':review['status'],'runner':pin(root/'verify_three_stages.py'),'input':pin(root/'INPUT_BINDINGS.json'),'source':review['source'],'audit':review['audit'],'delta_groups':len(operations),'native':0}))
