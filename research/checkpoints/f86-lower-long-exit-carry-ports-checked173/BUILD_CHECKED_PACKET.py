from pathlib import Path
from decimal import Decimal
import base64,gzip,hashlib,json,re,shutil
R=Path(__file__).resolve().parent;P=R/'packet'
OP=Path('/workspace/scratch/uniform-lower-long-exit-native-preparation172')
EN=Path('/workspace/scratch/uniform-lower-long-exit-enabled173')
REVIEW=Path('/workspace/scratch/root468-long-exit-review170')
def pin_bytes(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def pin(path):return pin_bytes(Path(path).read_bytes())
def put(name,d):
 p=P/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(d,indent=2)+'\n')
def transfer(path,name):
 p=P/name;p.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,p);assert p.read_bytes()==Path(path).read_bytes()
report=json.loads((OP/'LEAN_VERIFICATION.json').read_text())
inputs=json.loads((OP/'INPUT_BINDINGS.json').read_text())
authority=json.loads((OP/'PRELAUNCH_AUTHORITY.json').read_text())
enabled=json.loads((EN/'PUBLICATION_COMPLETE.json').read_text())
checks=[]
def check(name,ok,observed=None):
 checks.append({'name':name,'pass':bool(ok),'observed':observed});assert ok,name
check('closed three-stage success',report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and len(report['stages'])==3 and report['native_processes_started']==3)
check('exact source and full audit authority',report['source_commit']=='45950fe70eb410ec288389a95c8fab237c1804ee' and report['source_readback']=='64b5f2fed84dd6269cebc75d63ca2caa4d4a0416')
check('complete enabled prelaunch',enabled['candidate']['commit']=='7f08f0a33f38c45d40f500421aebb2f5834009c8' and enabled['readback']['commit']=='ddf775b1a79744a118001631ed6816c321dfcfab')
check('one sequence without accepted parent stages',authority['new_processes_allowed']==3 and authority['one_attempt_only'] is True and authority['accepted_carrier_stages_allowed']==authority['accepted_first_exit_stages_allowed']==0)
check('exact source and input receipt',report['input_bindings']==pin(OP/'INPUT_BINDINGS.json') and report['prelaunch_authority']==pin(OP/'PRELAUNCH_AUTHORITY.json'))
target=inputs['targets'][0];module='LowerLongExitCarryPorts'
check('only current target',inputs['targets']==[target] and target['module']==module and report['target_count']==1 and report['planned_stages']==3)
for entry in inputs['sources'].values():
 check('unchanged source bytes '+entry['relative_path'],pin(entry['path'])==entry['binding'])
obj=OP/'objects'/(module+'.olean');object_bytes=obj.read_bytes();object_binding=pin_bytes(object_bytes)
check('exact generated and checked object',object_binding==report['generated_objects'][module]==report['components'][module]['object'])
check('checked component status',report['components'][module]['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')
check('actual object identity',object_binding['bytes']==2581840 and object_binding['sha256']=='63d806928044cc290325b1b3e019023aef8f003cf0b1d440b4c8801fe3b38133')
check('actual stage order',[s['stage'] for s in report['stages']]==['compile','official_replay','literal_audit'])
expected_resources={'affinity':[0],'cpu':[60,60],'file_bytes':[67108864,67108864],'memory':[8589934592,8589934592],'stack':[67108864,67108864]}
expected_post={'input_objects':64,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True}
for stage in report['stages']:
 label=stage['label'];kind=stage['stage'];log=OP/stage['log'];resource=OP/stage['resource_file']
 check(label+' actual success',stage['returncode']==0 and stage['timed_out'] is False and stage['module']==module)
 check(label+' same object',stage['object']==object_binding)
 check(label+' whole log bytes',pin(log)==stage['log_binding'])
 check(label+' exact resource bytes',pin(resource)==stage['resource_binding'] and json.loads(resource.read_text())==stage['resources']==expected_resources)
 check(label+' whole input postcheck',stage['input_postcheck']==expected_post)
 check(label+' wall and CPU limits retained',stage['wall_wait_limit_seconds']=='60' and stage['wait_seconds']<=60 and stage['child_cpu_delta']['user_seconds']>=0 and stage['child_cpu_delta']['system_seconds']>=0)
 ts=stage['phase_timestamps']
 check(label+' no cleanup needed',ts['timeout_cleanup_start'] is None and ts['timeout_cleanup_end'] is None and stage['timeout_cleanup_seconds'] is None)
 check(label+' current claim live',ts['launch_start']['unix_ns']//1000000<authority['task']['expiresAt'] and ts['stage_end']['unix_ns']//1000000<authority['task']['expiresAt'])
 check(label+' native interval exact',Decimal(stage['native_interval_seconds'])==Decimal(ts['native_interval_end']['monotonic_ns']-ts['launch_start']['monotonic_ns'])/Decimal(1000000000))
 if kind=='official_replay':check(label+' replay log exactly empty',log.read_bytes()==b'' and stage['query_reports']==[])
 else:
  names=target['source_queries'] if kind=='compile' else target['audit_queries'];text=log.read_text();position=0;queries=[]
  for name in names:
   m=re.compile("'"+re.escape(name)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*").match(text,position)
   assert m is not None,name
   ax={a.strip() for a in (m.group(1) or '').split(',') if a.strip()};assert ax<={'propext','Classical.choice','Quot.sound'}
   queries.append({'name':name,'axioms':sorted(ax)});position=m.end()
  check(label+' all expected whole axiom queries',position==len(text) and queries==stage['query_reports'] and 'sorryAx' not in text)
 transfer(log,stage['log']);transfer(resource,stage['resource_file'])
check('full wrapper addition',Decimal(report['full_history_cost_lower_bound_seconds'])==Decimal('670.06375538599588')+Decimal(report['current_full_wrapper_seconds']))
native=sum((Decimal(s['native_interval_seconds']) for s in report['stages']),Decimal(0))
check('comparable native addition',native==Decimal(report['current_comparable_native_seconds']) and Decimal(report['comparable_native_history_seconds'])==Decimal('450.45655887499588')+native)
check('exact current cost totals',report['current_full_wrapper_seconds']=='93.176119885' and report['full_history_cost_lower_bound_seconds']=='763.23987527099588' and report['comparable_native_history_seconds']=='509.04536259299588')
check('unknown earliest overhead retained',report['historical_first_wrapper_overhead']=='UNKNOWN')
check('accepted parents not rerun',report['accepted_parent_stages_rerun']==0 and all(s['module']==module for s in report['stages']))
for parent,sha in [('ExistingNeutralBandRunSupplier','6df006d3de5f7a5eec45f509becdb69ce531e0dddff959c0d9ca40cd604b595b'),('LowerFirstExitCarryPorts','1e7f8cfea5f71de830edcc2e9a101b7aefb46820cba5f476a537ee85cb99bcd7')]:
 x=next(x for x in inputs['objects'] if x['module']==parent)
 check('exact accepted input '+parent,x['binding']['sha256']==sha and pin(x['path'])==x['binding'])
check('rejected prior consumer remains rejected',report['history']['last_canonical_outcome']['session']==97222 and report['history']['last_canonical_outcome']['failed_sorryAx_rejected'] is True)
check('prior timeout and diagnostic retained',report['history']['last_failed_carrier']['session']==41603 and report['history']['last_carrier_diagnostic']['session']==60319 and report['history']['last_carrier_diagnostic']['admitted'] is False)
check('original153 ledger unchanged',report['history']['original153_separate_ledger']['consumed_seconds']=='1177.128410577997596' and report['history']['original153_separate_ledger']['residual_seconds']=='22.871589422002404' and report['history']['original153_separate_ledger']['new_charge_seconds']=='0')
compressed=gzip.compress(object_bytes,compresslevel=9,mtime=0);encoded=base64.b64encode(compressed).decode();parts=[]
for index,start in enumerate(range(0,len(encoded),192000)):
 name='object/part-'+str(index+1).zfill(3)+'.txt';body=encoded[start:start+192000]+'\n';(P/name).parent.mkdir(parents=True,exist_ok=True);(P/name).write_text(body)
 parts.append({'path':name,**pin(P/name),'base64_characters':len(body)-1})
joined=''.join((P/x['path']).read_text().strip() for x in parts)
check('complete object reconstruction exact',gzip.decompress(base64.b64decode(joined,validate=True))==object_bytes)
put('OBJECT_ENCODING.json',{'schema':1,'module':module,'format':'ordered UTF-8 base64 of deterministic gzip(mtime0) raw Lean object','raw_object':object_binding,'gzip_bytes':len(compressed),'gzip_sha256':hashlib.sha256(compressed).hexdigest(),'base64_characters':len(encoded),'parts':parts,'local_exact_object':str(obj),'whole_reconstruction_verified':True,'native_reruns':0})
for name in ['LEAN_VERIFICATION.json','INPUT_BINDINGS.json','PRIOR_ATTEMPT_HISTORY.json','PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ROOT_CURRENT_CONTROL_REVIEW.json','SOURCE_REVIEW.json','SOURCE_REVIEW_BINDING.json','CHECKED_CARRIER_REUSE.json','CHECKED_FIRST_EXIT_REUSE.json','verify_three_stages.py','ACTIVATION_CONSUMED.json','EXEC_RECEIPTS.json','source/LowerLongExitCarryPorts.lean','source/LowerLongExitCarryPortsAudit.lean']:
 transfer(OP/name,name)
transfer(EN/'readback/SOURCE_READBACK.json','reference/ENABLED_PRELAUNCH_READBACK.json')
transfer(EN/'packet/CONTROL_CHECK_RECOVERY.json','reference/ROOT_CONTROL_CHECK_RECOVERY.json')
transfer(REVIEW/'packet/COMPLETE_BINDING.json','reference/GENUINE_SOURCE_REVIEW_BINDINGS.json')
transfer(REVIEW/'packet/FINAL_INTERFACE_ASSESSMENT.json','reference/GENUINE_SOURCE_INTERFACE_ASSESSMENT.json')
transfer(REVIEW/'readback/SOURCE_READBACK.json','reference/GENUINE_SOURCE_REVIEW_READBACK.json')
for n in ['CHECKED_FIRST_EXIT_REPORT.json','CHECKED_FIRST_EXIT_SCOPE.json','CHECKED_FIRST_EXIT_READBACK.json','CHECKED_FIRST_EXIT_TWO_GROUP_CORRECTION.json']:
 transfer(OP/'reference'/n,'reference/'+n)
transfer('/workspace/scratch/root468-first-exit-checked-review173/ROOT_ACTUAL_REVIEW.json','reference/ROOT_FIRST_EXIT_ACTUAL_REVIEW.json')
scope={'schema':1,'status':'CHECKED_COMPONENT_THREEPASS','session':35323,'closed_exit_code':0,
 'source_commit':report['source_commit'],'source_readback':report['source_readback'],'source_root':report['source_root'],'source_readback_root':report['source_readback_root'],
 'source_review_commit':'e7adf054bdf21f5a6ba7285b5727558cce45eb62','source_review_readback':'cc133b15d11b635e342c64d6d0b560ed92ebb78d',
 'enabled_commit':enabled['candidate']['commit'],'enabled_readback':enabled['readback']['commit'],
 'module':module,'object':object_binding,'public_arities':[23,51],'complete_reviewed_public_interfaces_unchanged':True,
 'full_literal_audit_unchanged':True,'complete_source_axiom_queries':2,'complete_literal_axiom_queries':2,
 'same_selected_j_base_run':True,'all_eight_returned_guards_preserved':True,'base_zero_and_interior_lower_mismatch_retained':True,
 'stages':[{'stage':s['stage'],'native_interval_seconds':s['native_interval_seconds'],'full_stage_charge_seconds':s['seconds'],'returncode':s['returncode'],'timed_out':s['timed_out']} for s in report['stages']],
 'native_processes_started':3,'accepted_parent_stages_repeated':0,'all_input_postchecks':expected_post,'limits':report['limits'],
 'current_wrapper_charge_seconds':report['current_full_wrapper_seconds'],'lower_full_history_lower_bound_seconds':report['full_history_cost_lower_bound_seconds'],
 'lower_comparable_native_seconds':report['comparable_native_history_seconds'],'historical_first_wrapper_overhead':'UNKNOWN',
 'prior_rejected_consumer_status_unchanged':True,'old_carrier_timeout_cause':'UNESTABLISHED','original153_separate_ledger':report['history']['original153_separate_ledger'],
 'frozen_source_only_qualifications':'Historical preparation state superseded for this exact LongExit component by its three completed stages. Other source-only descendants remain uncompiled.',
 'source_and_old_suites_rerun':0,'new_publication_native_calls':0,'global_pool_admission':False,'branch_closure':False,'P196':'UNDECIDED'}
put('CURRENT_RESULT_SCOPE.json',scope)
put('SAVED_RESULT_DATA.json',{'schema':1,'status':'PASS_SAVED_RESULT_BINDINGS','checks':checks,'passed':len(checks),'failed':0,'native_calls':0,'old_suites_rerun':0})
(P/'README.md').write_text('# Checked lower long-exit carry ports\n\nThe unchanged reviewed generic23 and actual51 source passed compilation, same-object official replay and the full literal audit in session35323. The two source and two literal queries use only the standard three axioms. SAME selected j/base/run and all eight returned guards are preserved. Base zero and interior lower mismatch remain explicit.\n\nThe accepted carrier and FirstExit are exact inputs and none of their stages repeated. Current wrapper93.176119885s gives lower full-history lower bound763.23987527099588s and comparable native509.04536259299588s. All earlier failures remain preserved, earliest overhead is unknown, and original153 accounting is separate. This component does not assert global pool admission or P196 closure.\n')
transfer(R/'BUILD_CHECKED_PACKET.py','BUILD_CHECKED_PACKET.py')
files={str(x.relative_to(P)):x.read_text() for x in sorted(P.rglob('*')) if x.is_file()}
rows=[{'path':n,**pin(P/n)} for n in files]
(R/'PUBLICATION_BUNDLE.json').write_text(json.dumps({'files':files,'rows':rows},indent=2)+'\n')
print(json.dumps({'status':scope['status'],'files':len(rows),'checks':len(checks),'object':object_binding,'carrier_parts':len(parts),'gzip_bytes':len(compressed),'native_reruns':0}))
