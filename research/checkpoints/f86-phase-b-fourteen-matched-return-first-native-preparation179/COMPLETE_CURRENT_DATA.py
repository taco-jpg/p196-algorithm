from pathlib import Path
from decimal import Decimal
import ast, copy, hashlib, json, re
root=Path(__file__).resolve().parent
records=[]
def ck(name,value):
    records.append({'id':name,'pass':bool(value)})
    assert value,name
def pin(p):
    b=Path(p).read_bytes()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def obj(name):return json.loads((root/name).read_text())
def dump(x):return (json.dumps(x,indent=2,ensure_ascii=False)+'\n').encode()
spec=obj('INPUT_BUILD_SPEC.json');cur=obj('INPUT_BINDINGS.json');hist=obj('PRIOR_ATTEMPT_HISTORY.json');delta=obj('INPUT_EXACT_DELTA.json');rd=obj('RUNNER_EXACT_DELTA.json')
initial=(root/'history/INITIAL_MATERIALIZE_CURRENT_INPUTS.py').read_text();fixed=(root/'MATERIALIZE_CURRENT_INPUTS.py').read_text();cor=obj('history/DATA_SELECTOR_CORRECTION.json')
ck('one-selector-whole-inverse',fixed.count(cor['after'])==1 and fixed.replace(cor['after'],cor['before'])==initial)
ck('preserved-initial-failure',"AssertionError: source-queries:EightSeventeenFourteenMatchedReturn" in (root/'history/INITIAL_DATA_STDERR.txt').read_text())
proc=obj('history/DATA_PROCESS_RECEIPTS.json');ck('initial-data-terminal-one',proc['terminal']['exit_code']==1 and proc['native_processes']==0)
runner=(root/'verify_six_stages.py').read_text();base=(root/'baseline/verify_six_stages.py').read_text();s=base
for i,x in enumerate(rd['groups']):
    ck('forward-unique-'+str(i),s.count(x['before'])==1);j=s.index(x['before']);s=s[:j]+x['after']+s[j+len(x['before']):]
ck('whole-runner-forward',s==runner);s=runner
for i,x in reversed(list(enumerate(rd['groups']))):
    ck('inverse-unique-'+str(i),s.count(x['after'])==1);j=s.index(x['after']);s=s[:j]+x['before']+s[j+len(x['after']):]
ck('whole-runner-inverse',s==base);ck('stage-engine-exact',runner[runner.index('current_charge=Decimal(0)'):]==base[base.index('current_charge=Decimal(0)'):]);ck('runner-pinned',pin(root/'verify_six_stages.py')==spec['runner'])
tree=ast.parse(runner)
def assignment(name):return next(ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in n.targets))
cs=assignment('component_specs');limits=assignment('limits')
ck('exact-limits',limits=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3})
for name,source,audit,endpoints,queries in cs:
    s=(root/'source'/spec['source_files'][source]).read_text();a=(root/'source'/spec['source_files'][audit]).read_text()
    ck('exact-namespace-'+name,'namespace P196.Research.'+name+'\n' in s and 'end P196.Research.'+name in s)
    ck('corrected-source-query-'+name,re.findall(r'^#print axioms\s+([A-Za-z0-9_.]+)\s*$',s,re.M)==endpoints)
    ck('complete-literal-query-'+name,re.findall(r'^#print axioms\s+([A-Za-z0-9_.]+)\s*$',a,re.M)==queries)
ck('two-current-targets',[x[0] for x in cs]==cur['component_order']==spec['new_component_names'])
bind=obj('CURRENT_SOURCE_BINDINGS.json');peer=obj('SOURCE_REVIEW.json');pb=obj('SOURCE_REVIEW_BINDING.json')
ck('current-source-root-commit-readback',cur['source_commit']==spec['source_commit']==bind['source']['commit']==peer['source']['commit'] and cur['source_readback']==spec['source_readback']==bind['source_readback']['commit']==peer['readback']['commit'] and cur['source_root']==spec['source_root']==bind['source']['root']==peer['source']['root'])
for p,b in bind['files'].items():ck('immutable-source-'+p,pin(root/p)=={k:b[k] for k in ['bytes','sha256','git_blob_sha1','mode']})
ck('current-genuine-source-review',pb['review_binding']==pin(root/'SOURCE_REVIEW.json')==bind['genuine_source_peer']['binding'] and pb['review_commit']==bind['genuine_source_peer']['commit'] and pb['review_readback']==bind['genuine_source_peer']['readback'])
ck('current-arities-parent-guards',peer['public_arities']==[24,19,31,50] and peer['actual_complete_guarded_parent']['leading12_exact'] and peer['actual_complete_guarded_parent']['whole_parent_tail_retained'] and peer['original_guards']=={'leading':12,'later':5})
ck('no-old-source-suites',peer['native_runs']==peer['old_suite_runs']==peer['finite_enumerations']==0)
inv=copy.deepcopy(cur);inv['objects']=inv['objects'][:123]
for x in delta['path_only_operations']:inv['objects'][x['index']]['path']=x['before']
for x in delta['metadata_operations']:inv[x['key']]=x['before']
ck('complete-map-inverse',dump(inv)==(root/'baseline/INPUT_BINDINGS.json').read_bytes())
ck('125-unique-inputs',len(cur['objects'])==len({x['module'] for x in cur['objects']})==125 and len(delta['path_only_operations'])==123 and cur['objects'][123:]==delta['two_exact_additions'])
ck('runtime-map-complete-inherited',cur['runtime_and_standard']==inv['runtime_and_standard'] and len(cur['runtime_and_standard'])==1476)
ck('complete-old-history-retained',dump(hist['previous_history'])==(root/'baseline/PRIOR_ATTEMPT_HISTORY.json').read_bytes())
ck('separate-cost-ledgers',hist['prior_consumed_seconds']=='1284.9387259939926' and hist['separate_phase_b_seconds']==hist['separate_phase_b_history']['full_component_seconds']=='191.541972642' and hist['lower_history_included'] is False and hist['original153_history_included'] is False and hist['cost_reset'] is False)
run=obj('reference/CheckedMatchedExit/LEAN_VERIFICATION.json');reuse=obj('CHECKED_MATCHED_EXIT_REUSE.json')
ck('checked-parent-fixed-pair',reuse['candidate']['commit']=='b04f02a0f8c8a14d93bf828a5ed5576475193b8d' and reuse['candidate']['readback']=='7235950b7f0529c3cb0df4e9e6b96d12c1482de1')
ck('checked-report-exact',pin(root/'reference/CheckedMatchedExit/LEAN_VERIFICATION.json')==reuse['report_binding']==spec['parent_report'] and reuse['objects']==run['generated_objects'])
ck('parent-stage-success',len(run['stages'])==6 and run['native_processes_started']==6 and all(x['returncode']==0 and x['timed_out'] is False for x in run['stages']))
ck('decimal-column-charge',sum((Decimal(x['seconds']) for x in run['stages']),Decimal(0))==Decimal(run['current_charge_seconds']) and Decimal(run['prior_consumed_seconds'])+Decimal(run['current_charge_seconds'])==Decimal(hist['prior_consumed_seconds']))
ck('never-repeat-parent-stages',reuse['repeat_stages_allowed']==hist['accepted_parent_replays']==0)
for m,b in reuse['objects'].items():ck('accepted-output-'+m,len([x for x in cur['objects'] if x['module']==m and x['binding']==b])==1)
auth=obj('PRELAUNCH_AUTHORITY.json');pub=obj('PRELAUNCH_PUBLICATION.json');review=obj('ROOT_CURRENT_CONTROL_REVIEW.json')
ck('no-authority',auth['native_enabled'] is False and auth['new_processes_allowed']==0 and auth['root_review_complete'] is False and auth['root_control_review_source'] is None)
ck('fence5-issuance-only',auth['fence']==auth['task']['fence']==5 and auth['agent']==468 and obj('CURRENT_TASK_SNAPSHOT.json')['live_authority'] is False)
ck('pending-control-publication',review['status']=='PENDING_ROOT_CURRENT_CONTROL_REVIEW' and pub['commit'] is None and pub['approved_preparation_commit'] is None)
ck('no-native-files',not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists())
for m in cur['component_order']:ck('no-current-output-'+m,not (root/'objects'/(m+'.olean')).exists())
report={'schema':1,'status':'PASS_CURRENT_BOUNDED_COMPLETION_WITH_PRESERVED_DATA_SELECTOR_CORRECTION','checks':records,'count':len(records),'failed':0,'physical_initial_passes':{'inputs':125,'runtime':1476,'source_files':4,'evidence':'history/INITIAL_MATERIALIZE_CURRENT_INPUTS.py plus history/INITIAL_DATA_STDERR.txt and history/DATA_PROCESS_RECEIPTS.json','qualification':'Initial fail-fast DATA execution completed all physical hashes/modes before the namespace selector failed. Those bulk checks are retained without repetition.'},'initial_data_selector_failures':1,'current_data_selector_failures':0,'native_runs':0,'historical_suites_rerun':0,'accepted_stage_repeats':0,'runner_imported_or_executed':False,'P196':'UNDECIDED'}
(root/'CURRENT_DATA_REPORT.json').write_bytes(dump(report))
print(json.dumps({'status':report['status'],'checks':len(records),'failed':0,'native_runs':0,'input_binding':pin(root/'INPUT_BINDINGS.json')}),flush=True)
