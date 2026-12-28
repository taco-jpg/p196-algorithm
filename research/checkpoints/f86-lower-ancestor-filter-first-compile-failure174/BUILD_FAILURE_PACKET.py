from pathlib import Path
from decimal import Decimal
import hashlib,json,re,shutil
R=Path(__file__).resolve().parent;P=R/'packet'
OP=Path('/workspace/scratch/uniform-lower-ancestor-filter-native-preparation173')
EN=Path('/workspace/scratch/uniform-lower-ancestor-filter-enabled174')
def pin(path):
 b=Path(path).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(name,d):
 p=P/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(d,indent=2)+'\n')
def transfer(path,name):
 p=P/name;p.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,p);assert p.read_bytes()==Path(path).read_bytes()
report=json.loads((OP/'LEAN_VERIFICATION.json').read_text());inputs=json.loads((OP/'INPUT_BINDINGS.json').read_text())
authority=json.loads((OP/'PRELAUNCH_AUTHORITY.json').read_text());enabled=json.loads((EN/'PUBLICATION_COMPLETE.json').read_text())
checks=[]
def check(name,ok):
 checks.append({'name':name,'pass':bool(ok)});assert ok,name
check('terminal failure after one process',report['status']=='FAILED' and report['native_processes_started']==1 and len(report['stages'])==1)
stage=report['stages'][0];module='LowerLongExitAncestorFilter'
check('concrete compile failure',stage['stage']=='compile' and stage['module']==module and stage['returncode']==1 and stage['timed_out'] is False)
check('unchanged current source authority',report['source_commit']=='a09232d5f98a9f3ec971481a1be2bdb08615abf1' and report['source_readback']=='cba2ece5ef554346bfdfbadf1449ccb343e09447')
check('exact enabled authority',enabled['candidate']['commit']=='8d9a6b5e4e2a40ca6dd2bf1572d3c28a0c5d97e5' and enabled['readback']['commit']=='d6224b8756b911ec6f6bd875eab16b40a7fb4cb7')
check('complete recorded inputs unchanged',report['input_bindings']==pin(OP/'INPUT_BINDINGS.json') and stage['input_postcheck']=={'input_objects':65,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True})
check('no new object',stage['object'] is None and report['generated_objects']=={} and not (OP/'objects'/(module+'.olean')).exists())
check('no replay or audit',all(s['stage']=='compile' for s in report['stages']))
log=OP/stage['log'];resource=OP/stage['resource_file'];text=log.read_text()
check('whole exact failed log',pin(log)==stage['log_binding'] and pin(log)['bytes']==19806 and pin(log)['sha256']=='ded2e1ad9d63809a5b6704c5a32fb5d7ebbb77fc9e536fa82f91f58312883ef1')
check('whole exact resource record',pin(resource)==stage['resource_binding'] and json.loads(resource.read_text())==stage['resources'])
check('all actual limits retained',stage['resources']=={'affinity':[0],'cpu':[60,60],'file_bytes':[67108864,67108864],'memory':[8589934592,8589934592],'stack':[67108864,67108864]})
locations=[{'line':int(a),'column':int(b),'diagnostic':c} for a,b,c in re.findall(r'^LowerLongExitAncestorFilter\.lean:(\d+):(\d+): error: ([^\n]+)',text,re.M)]
check('exact four diagnostic locations',[(x['line'],x['column']) for x in locations]==[(90,2),(152,40),(317,4),(332,44)])
check('failed sorryAx rejected','sorryAx' in text and stage['query_reports']==[])
ts=stage['phase_timestamps']
check('claim valid throughout native stage',ts['launch_start']['unix_ns']//1000000<authority['task']['expiresAt'] and ts['stage_end']['unix_ns']//1000000<authority['task']['expiresAt'])
check('no timeout cleanup',ts['timeout_cleanup_start'] is None and ts['timeout_cleanup_end'] is None)
check('exact native interval',Decimal(stage['native_interval_seconds'])==Decimal(ts['native_interval_end']['monotonic_ns']-ts['launch_start']['monotonic_ns'])/Decimal(1000000000))
check('full stage charge exact',Decimal(stage['seconds'])==Decimal(ts['stage_end']['monotonic_ns']-ts['stage_begin']['monotonic_ns'])/Decimal(1000000000))
check('wrapper cost exact addition',Decimal(report['full_history_cost_lower_bound_seconds'])==Decimal('763.23987527099588')+Decimal(report['current_full_wrapper_seconds']))
check('comparable native cost exact addition',Decimal(report['comparable_native_history_seconds'])==Decimal('509.04536259299588')+Decimal(stage['native_interval_seconds']))
check('actual current totals',report['current_full_wrapper_seconds']=='68.762452275' and report['full_history_cost_lower_bound_seconds']=='832.00232754599588' and report['comparable_native_history_seconds']=='564.53848449399588')
check('no accepted parent repetition',report['accepted_parent_stages_rerun']==0)
check('prior failures and unknown earliest overhead retained',report['history']['cost_reset'] is False and report['historical_first_wrapper_overhead']=='UNKNOWN' and report['history']['last_canonical_outcome']['failed_sorryAx_rejected'] is True)
check('original153 untouched',report['history']['original153_separate_ledger']['consumed_seconds']=='1177.128410577997596' and report['history']['original153_separate_ledger']['residual_seconds']=='22.871589422002404' and report['history']['original153_separate_ledger']['new_charge_seconds']=='0')
for key,p in inputs['sources'].items():check('source unchanged '+key,pin(p['path'])==p['binding'])
for name in ['LEAN_VERIFICATION.json','INPUT_BINDINGS.json','PRIOR_ATTEMPT_HISTORY.json','PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ROOT_CURRENT_CONTROL_REVIEW.json','SOURCE_REVIEW.json','SOURCE_REVIEW_BINDING.json','CHECKED_CARRIER_REUSE.json','CHECKED_FIRST_EXIT_REUSE.json','CHECKED_LONG_EXIT_REUSE.json','verify_three_stages.py','ACTIVATION_CONSUMED.json','EXEC_RECEIPTS.json','01_compile.log','01_compile.resource.json','source/LowerLongExitAncestorFilter.lean','source/LowerLongExitAncestorFilterAudit.lean']:
 transfer(OP/name,name)
transfer(EN/'readback/SOURCE_READBACK.json','reference/ENABLED_PRELAUNCH_READBACK.json')
transfer(OP/'reference/GENUINE_SOURCE_REVIEW_READBACK.json','reference/GENUINE_SOURCE_REVIEW_READBACK.json')
transfer(OP/'reference/CHECKED_LONG_EXIT_READBACK.json','reference/CHECKED_LONG_EXIT_READBACK.json')
assessment={'schema':1,'status':'CONCRETE_SOURCE_ELABORATION_FAILURE_NO_OBJECT','locations':locations,
 'source_regions':{'90':'private high_triple_scalar','152':'same_matched_lower_high_triple_impossible / nextSmall','317':'same_four_lower_exit_next_ports / nextValues','332':'same_four_lower_exit_next_ports / values'},
 'failure_kinds':['three omega arithmetic joins were not proved','one generated Omega proof-term application had a type mismatch'],
 'mathematical_counterexample_established':False,'diagnostic_countermodels_are_not_global_actual_witnesses':True,
 'corrected_source':None,'repair_native_authorized':False,'prior_genuine_source_review_retained_as_uncompiled_history':True,
 'no_object_or_axiom_acceptance':True,'source_and_full_audit_unchanged':True,'native_reruns':0}
put('FAILURE_LOCATION_ASSESSMENT.json',assessment)
scope={'schema':1,'status':'CLOSED_FAILED_COMPILE_NO_OBJECT','session':70543,'closed_exit_code':1,'source_commit':report['source_commit'],'source_readback':report['source_readback'],
 'enabled_commit':enabled['candidate']['commit'],'enabled_readback':enabled['readback']['commit'],'module':module,'source':inputs['sources']['consumer_source']['binding'],'audit':inputs['sources']['consumer_audit']['binding'],
 'compile_returncode':1,'timed_out':False,'native_interval_seconds':stage['native_interval_seconds'],'wait_seconds':stage['wait_seconds'],'full_stage_charge_seconds':stage['seconds'],
 'current_full_wrapper_seconds':report['current_full_wrapper_seconds'],'lower_full_history_lower_bound_seconds':report['full_history_cost_lower_bound_seconds'],'lower_comparable_native_seconds':report['comparable_native_history_seconds'],
 'historical_first_wrapper_overhead':'UNKNOWN','source_diagnostic_locations':locations,'object':None,'replay_ran':False,'literal_audit_ran':False,
 'failed_sorryAx_rejected':True,'input_postchecks':stage['input_postcheck'],'native_processes_started':1,'accepted_parent_stages_repeated':0,
 'no_additional_authority':True,'all_prior_failures_retained':True,'original153_separate_ledger':report['history']['original153_separate_ledger'],
 'global_pool_admission':False,'branch_closure':False,'P196':'UNDECIDED'}
put('CURRENT_RESULT_SCOPE.json',scope)
put('SAVED_FAILURE_DATA.json',{'schema':1,'status':'PASS_SAVED_FAILURE_BINDINGS','passed':len(checks),'failed':0,'checks':checks,'native_calls':0,'old_suites_rerun':0})
(P/'README.md').write_text('# Preserved first AncestorFilter compile failure\n\nThe single authorized attempt stopped after a concrete rc1 compile failure. There was no timeout, object, official replay or literal-audit stage. All65 accepted inputs and1476 runtime/standard entries remained exact. The complete diagnostic log records three unresolved omega joins and one generated proof-term type mismatch; it does not establish a mathematical counterexample. Failed sorryAx output is rejected.\n\nThe current wrapper68.762452275s is retained, giving lower full-history lower bound832.00232754599588s and comparable native564.53848449399588s. Earliest overhead remains UNKNOWN, all earlier failures are retained, and original153 accounting is separate. The complete prior source review remains genuine source-only history; any repair needs its own current source/control review and grant. No accepted parent stage repeats.\n')
transfer(R/'BUILD_FAILURE_PACKET.py','BUILD_FAILURE_PACKET.py')
files={str(x.relative_to(P)):x.read_text() for x in sorted(P.rglob('*')) if x.is_file()}
rows=[{'path':n,**pin(P/n)} for n in files]
(R/'PUBLICATION_BUNDLE.json').write_text(json.dumps({'files':files,'rows':rows},indent=2)+'\n')
print(json.dumps({'status':scope['status'],'files':len(rows),'checks':len(checks),'object':None,'native_calls':0}))
