from pathlib import Path
from decimal import Decimal
import base64,gzip,hashlib,json,re,shutil

R=Path(__file__).resolve().parent;P=R/'packet'
OP=Path('/workspace/scratch/uniform-lower-first-exit-consumer-retry172')
EN=Path('/workspace/scratch/uniform-lower-first-exit-consumer-enabled172')
REVIEW=Path('/workspace/scratch/root468-first-exit-repair-review172')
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
check('exact source and full audit',report['source_commit']=='e4067759944d385ff658e62d714e6b2e4215780b' and report['source_readback']=='b2f62a6c97134c9f1c6e1417edcaa9e06a4e515c')
check('complete enabled prelaunch',enabled['candidate']['commit']=='456f430ae2ba488f7dfb04778a8c3ddad8dccd43' and enabled['readback']['commit']=='f65909582badf30eabe01060602841d7455bd967')
check('single authorized sequence',authority['new_processes_allowed']==3 and authority['one_attempt_only'] is True and authority['accepted_carrier_stages_allowed']==0)
check('source and input receipt exact',report['input_bindings']==pin(OP/'INPUT_BINDINGS.json') and report['prelaunch_authority']==pin(OP/'PRELAUNCH_AUTHORITY.json'))
target=inputs['targets'][0];module='LowerFirstExitCarryPorts'
check('only current consumer target',inputs['targets']==[target] and target['module']==module and report['target_count']==1 and report['planned_stages']==3)
obj=OP/'objects'/(module+'.olean');object_bytes=obj.read_bytes();object_binding=pin_bytes(object_bytes)
check('exact checked object',object_binding==report['generated_objects'][module]==report['components'][module]['object'])
check('checked component status',report['components'][module]['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')
check('new object identity',object_binding['bytes']==4019816 and object_binding['sha256']=='1e7f8cfea5f71de830edcc2e9a101b7aefb46820cba5f476a537ee85cb99bcd7')
check('actual stage order',[s['stage'] for s in report['stages']]==['compile','official_replay','literal_audit'])
expected_resources={'affinity':[0],'cpu':[60,60],'file_bytes':[67108864,67108864],'memory':[8589934592,8589934592],'stack':[67108864,67108864]}
expected_post={'input_objects':63,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True}
for stage in report['stages']:
 label=stage['label'];kind=stage['stage'];log=OP/stage['log'];resource=OP/stage['resource_file']
 check(label+' actual success',stage['returncode']==0 and stage['timed_out'] is False and stage['module']==module)
 check(label+' same object',stage['object']==object_binding)
 check(label+' complete log bytes',pin(log)==stage['log_binding'])
 check(label+' exact resource bytes',pin(resource)==stage['resource_binding'] and json.loads(resource.read_text())==stage['resources']==expected_resources)
 check(label+' complete input postcheck',stage['input_postcheck']==expected_post)
 check(label+' wall and CPU limits retained',stage['wall_wait_limit_seconds']=='60' and stage['wait_seconds']<=60 and stage['child_cpu_delta']['user_seconds']>=0 and stage['child_cpu_delta']['system_seconds']>=0)
 ts=stage['phase_timestamps'];check(label+' no timeout cleanup',ts['timeout_cleanup_start'] is None and ts['timeout_cleanup_end'] is None and stage['timeout_cleanup_seconds'] is None)
 check(label+' grant live throughout stage',ts['launch_start']['unix_ns']//1000000<authority['task']['expiresAt'] and ts['stage_end']['unix_ns']//1000000<authority['task']['expiresAt'])
 check(label+' measured native interval',Decimal(stage['native_interval_seconds'])==Decimal(ts['native_interval_end']['monotonic_ns']-ts['launch_start']['monotonic_ns'])/Decimal(1000000000))
 if kind=='official_replay':check(label+' exact empty replay log',log.read_bytes()==b'' and stage['query_reports']==[])
 else:
  names=target['source_queries'] if kind=='compile' else target['audit_queries'];text=log.read_text();position=0;queries=[]
  for name in names:
   m=re.compile("'"+re.escape(name)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*").match(text,position)
   assert m is not None,name
   ax={a.strip() for a in (m.group(1) or '').split(',') if a.strip()};assert ax<={'propext','Classical.choice','Quot.sound'}
   queries.append({'name':name,'axioms':sorted(ax)});position=m.end()
  check(label+' whole expected axiom reports',position==len(text) and queries==stage['query_reports'] and 'sorryAx' not in text)
 transfer(log,stage['log']);transfer(resource,stage['resource_file'])
check('current full wrapper addition',Decimal(report['full_history_cost_lower_bound_seconds'])==Decimal('539.00140347399588')+Decimal(report['current_full_wrapper_seconds']))
native=sum((Decimal(s['native_interval_seconds']) for s in report['stages']),Decimal(0))
check('complete comparable native addition',native==Decimal(report['current_comparable_native_seconds']) and Decimal(report['comparable_native_history_seconds'])==Decimal('344.15344160399588')+native)
check('exact current historical totals',report['current_full_wrapper_seconds']=='131.062351912' and report['full_history_cost_lower_bound_seconds']=='670.06375538599588' and report['comparable_native_history_seconds']=='450.45655887499588')
check('earliest overhead unknown',report['historical_first_wrapper_overhead']=='UNKNOWN')
check('no accepted parent stage repeated',report['accepted_parent_stages_rerun']==0 and all(s['module']==module for s in report['stages']))
carrier=next(x for x in inputs['objects'] if x['module']=='ExistingNeutralBandRunSupplier')
check('exact carrier reused',carrier['binding']['sha256']=='6df006d3de5f7a5eec45f509becdb69ce531e0dddff959c0d9ca40cd604b595b' and pin(carrier['path'])==carrier['binding'])
check('original rejected consumer retained',report['history']['last_canonical_outcome']['session']==97222 and report['history']['last_canonical_outcome']['failed_sorryAx_rejected'] is True)
check('old timeout and diagnostic retained',report['history']['last_failed_carrier']['session']==41603 and report['history']['last_carrier_diagnostic']['session']==60319 and report['history']['last_carrier_diagnostic']['admitted'] is False)
check('separate original153 ledger unchanged',report['history']['original153_separate_ledger']['consumed_seconds']=='1177.128410577997596' and report['history']['original153_separate_ledger']['residual_seconds']=='22.871589422002404' and report['history']['original153_separate_ledger']['new_charge_seconds']=='0')
compressed=gzip.compress(object_bytes,compresslevel=9,mtime=0);encoded=base64.b64encode(compressed).decode();parts=[]
for index,start in enumerate(range(0,len(encoded),192000)):
 name='object/part-'+str(index+1).zfill(3)+'.txt';body=encoded[start:start+192000]+'\n';(P/name).parent.mkdir(parents=True,exist_ok=True);(P/name).write_text(body)
 parts.append({'path':name,**pin(P/name),'base64_characters':len(body)-1})
joined=''.join((P/x['path']).read_text().strip() for x in parts)
check('whole object reconstruction exact',gzip.decompress(base64.b64decode(joined,validate=True))==object_bytes)
encoding={'schema':1,'module':module,'format':'ordered UTF-8 base64 of deterministic gzip(mtime0) raw Lean object','raw_object':object_binding,
 'gzip_bytes':len(compressed),'gzip_sha256':hashlib.sha256(compressed).hexdigest(),'base64_characters':len(encoded),'parts':parts,
 'local_exact_object':str(obj),'whole_reconstruction_verified':True,'native_reruns':0}
put('OBJECT_ENCODING.json',encoding)
for name in ['LEAN_VERIFICATION.json','INPUT_BINDINGS.json','PRIOR_ATTEMPT_HISTORY.json','PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json',
 'ROOT_CURRENT_CONTROL_REVIEW.json','SOURCE_REVIEW.json','SOURCE_REVIEW_BINDING.json','CHECKED_CARRIER_REUSE.json','verify_three_stages.py',
 'ACTIVATION_CONSUMED.json','EXEC_RECEIPTS.json','source/LowerFirstExitCarryPorts.lean','source/LowerFirstExitCarryPortsAudit.lean']:
 transfer(OP/name,name)
transfer(EN/'readback/SOURCE_READBACK.json','reference/ENABLED_PRELAUNCH_READBACK.json')
transfer(REVIEW/'packet/COMPLETE_BINDING.json','reference/GENUINE_SOURCE_REVIEW_BINDINGS.json')
transfer(REVIEW/'packet/EXACT_SOURCE_CORRECTION_REVIEW.json','reference/GENUINE_SOURCE_CORRECTION_REVIEW.json')
transfer(REVIEW/'readback/SOURCE_READBACK.json','reference/GENUINE_SOURCE_REVIEW_READBACK.json')
transfer(OP/'reference/CLOSED_CANONICAL_REPORT.json','reference/PRIOR_CARRIER_SUCCESS_CONSUMER_FAILURE.json')
transfer(OP/'reference/FAILED_CONSUMER.log','reference/PRIOR_REJECTED_CONSUMER.log')
transfer(OP/'reference/SOURCE_CORRECTION.json','reference/EXACT_TWO_JOIN_SOURCE_CORRECTION.json')
scope={'schema':1,'status':'CHECKED_COMPONENT_THREEPASS','session':4913,'closed_exit_code':0,
 'source_commit':report['source_commit'],'source_readback':report['source_readback'],
 'source_root':report['source_root'],'source_readback_root':report['source_readback_root'],
 'source_review_commit':'05a38493c07f93d3ce087f575160ef012437b6f3','source_review_readback':'2a3e25d41590fcd63d2c936a9159658e8be7b020',
 'enabled_commit':enabled['candidate']['commit'],'enabled_readback':enabled['readback']['commit'],
 'module':module,'object':object_binding,'actual_arguments':51,'all11_theorem_headers_and_complete_parent_unchanged':True,
 'full_literal_audit_unchanged':True,'complete_source_axiom_queries':5,'complete_literal_axiom_queries':5,
 'stages':[{'stage':s['stage'],'native_interval_seconds':s['native_interval_seconds'],'full_stage_charge_seconds':s['seconds'],'returncode':s['returncode'],'timed_out':s['timed_out']} for s in report['stages']],
 'native_processes_started':3,'accepted_carrier_stages_repeated':0,'all_input_postchecks':expected_post,'limits':report['limits'],
 'current_wrapper_charge_seconds':report['current_full_wrapper_seconds'],
 'lower_full_history_lower_bound_seconds':report['full_history_cost_lower_bound_seconds'],
 'lower_comparable_native_seconds':report['comparable_native_history_seconds'],'historical_first_wrapper_overhead':'UNKNOWN',
 'prior_rejected_consumer_status_unchanged':True,'old_carrier_timeout_cause':'UNESTABLISHED',
 'original153_separate_ledger':report['history']['original153_separate_ledger'],
 'frozen_preparation_source_only_qualifications':'Historical preparation state; superseded for this exact component only by the three completed stages. Failed earlier source remains rejected.',
 'source_and_old_suites_rerun':0,'new_publication_native_calls':0,'global_pool_admission':False,'branch_closure':False,'P196':'UNDECIDED'}
put('CURRENT_RESULT_SCOPE.json',scope)
put('SAVED_RESULT_DATA.json',{'schema':1,'status':'PASS_SAVED_RESULT_BINDINGS','checks':checks,'passed':len(checks),'failed':0,'native_calls':0,'old_suites_rerun':0})
(P/'README.md').write_text('# Checked FirstExit carry ports\n\nThe exact reviewed two-join repair completed compilation, same-object official replay and the complete unchanged literal audit. All five public source queries and all five literal-audit queries use only the standard three axioms. The actual51 boundary, complete parent result and all returned guards remain unchanged.\n\nThe canonical carrier is the exact previously checked847456-byte input; its stages were not repeated. The earlier failed consumer and both carrier attempts remain preserved. Current wrapper131.062351912s yields lower full-history lower bound670.06375538599588s and comparable native450.45655887499588s. Earliest overhead remains unknown; the original153 ledger is separate. This is a checked standalone component, not global P196 closure or canonical pool admission.\n')
transfer(R/'BUILD_CHECKED_PACKET.py','BUILD_CHECKED_PACKET.py')
files={str(x.relative_to(P)):x.read_text() for x in sorted(P.rglob('*')) if x.is_file()}
rows=[{'path':n,**pin(P/n)} for n in files]
(R/'PUBLICATION_BUNDLE.json').write_text(json.dumps({'files':files,'rows':rows},indent=2)+'\n')
print(json.dumps({'status':scope['status'],'files':len(rows),'checks':len(checks),'object':object_binding,'carrier_parts':len(parts),'gzip_bytes':len(compressed),'native_reruns':0}))
