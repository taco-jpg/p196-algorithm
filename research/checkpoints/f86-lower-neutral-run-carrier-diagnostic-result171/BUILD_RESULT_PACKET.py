from pathlib import Path
from decimal import Decimal
import base64,gzip,hashlib,json,shutil
R=Path(__file__).resolve().parent;P=R/'packet'
N=Path('/workspace/scratch/uniform-neutral-run-carrier-diagnostic-preparation170')
E=Path('/workspace/scratch/uniform-neutral-run-carrier-diagnostic-enabled171')
def bytepin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def pin(p):return bytepin(Path(p).read_bytes())
def copy(src,name):
 out=P/name;out.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,out);assert out.read_bytes()==Path(src).read_bytes()
report=json.loads((N/'DIAGNOSTIC_RESULT.json').read_text())
assert report['status']=='DIAGNOSTIC_COMPILE_COMPLETE_NOT_ADMITTED'
assert report['returncode']==0 and report['timed_out'] is False and report['native_processes_started']==1
pinset=json.loads((N/'EXECUTION_PINSET.json').read_text())
for name,binding in pinset['files'].items():
 assert pin(N/name)==binding;copy(N/name,name)
for name in ['DIAGNOSTIC_RESULT.json','EXECUTION_PINSET.json','ROOT_DIAGNOSTIC_AUTHORIZATION.json','CURRENT_CONTROL_REVIEW.json','PRELAUNCH_PUBLICATION.json','ACTIVATION_CONSUMED.json','compile.log','compile.resource.json','RUNNER_EXACT_DELTA.json','HOST_AFTER_FAILURE_SNAPSHOT.json','INPUT_RESTORATION.json','reference/EXACT_DECLARATION_EXTRACTION.json']:
 copy(N/name,name)
copy(N/'source/CARRIER_DIAGNOSTIC_PROGRESS_170.txt','CARRIER_DIAGNOSTIC_PROGRESS_170.txt')
copy(R/'EXEC_RECEIPTS.json','EXEC_RECEIPTS.json')
copy(E/'PUBLICATION_COMPLETE.json','reference/ENABLED_PUBLICATION_COMPLETE.json')
copy(E/'readback/SOURCE_READBACK.json','reference/ENABLED_SOURCE_READBACK.json')
raw=(N/'diagnostic_object/ExistingNeutralBandRunSupplier.olean').read_bytes()
assert bytepin(raw)==report['diagnostic_object']
compressed=gzip.compress(raw,compresslevel=9,mtime=0)
encoded=base64.b64encode(compressed).decode();parts=[]
for i in range(0,len(encoded),160000):
 name='diagnostic_object/part'+str(len(parts)).zfill(3)+'.txt'
 p=P/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(encoded[i:i+160000])
 parts.append(dict(path=name,**pin(p)))
assert gzip.decompress(base64.b64decode(''.join((P/x['path']).read_text() for x in parts)))==raw
encoding={'schema':1,'status':'EXACT_DIAGNOSTIC_OBJECT_CARRIER_UNADMITTED','module':'ExistingNeutralBandRunSupplier',
 'raw':bytepin(raw),'gzip':bytepin(compressed),'base64_characters':len(encoded),'parts':parts,
 'source_binding':report['effective_source'],'canonical_source_binding':report['canonical_source'],
 'local_raw_path':str(N/'diagnostic_object/ExistingNeutralBandRunSupplier.olean'),
 'encoding':'gzip, mtime0, level9; base64 exact concatenation of ordered text parts',
 'reconstruction_exact':True,'replay_executed':False,'literal_audit_executed':False,'admitted':False}
(P/'DIAGNOSTIC_OBJECT_ENCODING.json').write_text(json.dumps(encoding,indent=2)+'\n')
scope={'schema':1,'status':'CLOSED_DIAGNOSTIC_COMPILE_COMPLETE_NOT_ADMITTED','session_id':60319,
 'returncode':0,'timed_out':False,'last_marker':report['last_marker'],'next_marker':report['next_marker'],
 'all13_declarations_reached':True,'three_original_axiom_queries_completed':True,
 'canonical_source_compiled':False,'diagnostic_object_admission':False,'replay_executions':0,'audit_executions':0,'downstream_launches':0,
 'object':report['diagnostic_object'],'report':pin(N/'DIAGNOSTIC_RESULT.json'),'exec_receipts':pin(R/'EXEC_RECEIPTS.json'),
 'current_native_interval_seconds':report['current_native_interval_seconds'],
 'current_full_wrapper_charge_seconds':report['current_full_wrapper_charge_seconds'],
 'full_history_cost_lower_bound_seconds':report['full_history_cost_lower_bound_seconds'],
 'cumulative_comparable_native_stage_seconds':report['cumulative_comparable_native_stage_seconds'],
 'historical_first_wrapper_overhead':'UNKNOWN','current_charge_scope':report['current_charge_scope'],
 'prior_timeout_preserved':'761f29073f504a42be8048df406016441840c124','prior_timeout_readback':'fa17c810fe6600c027de9052ae386929e4becf5d',
 'earlier_timeout_cause':'UNESTABLISHED','no_source_defect_localized':True,
 'interpretation':'This separately authorized marked-source compile reached every boundary. It does not identify the earlier timeout cause or establish equivalence of runtime conditions.',
 'original153_separate_ledger':report['history']['original153_separate_ledger'],
 'native_authority_consumed':True,'new_native_authority':False,'cost_reset':False,'P196':'UNDECIDED'}
(P/'CURRENT_RESULT_SCOPE.json').write_text(json.dumps(scope,indent=2)+'\n')
records=[]
def check(n,ok):
 records.append({'name':n,'pass':bool(ok)});assert ok,n
check('actual session closed',json.loads((R/'EXEC_RECEIPTS.json').read_text())['closed'] is True)
check('single diagnostic process',report['native_processes_started']==1 and report['native_launch_attempts']==1)
check('complete final marker',report['last_marker']['index']==27 and report['next_marker'] is None)
check('marker body exact',pin(N/'source/CARRIER_DIAGNOSTIC_PROGRESS_170.txt')==report['last_marker']['binding'])
check('full log exact',pin(N/'compile.log')==report['log_binding'])
check('resource file exact',pin(N/'compile.resource.json')==report['resource_binding'])
check('three standard-only axiom reports',len(report['axiom_reports'])==3 and all(set(x['axioms'])<={'propext','Classical.choice','Quot.sound'} for x in report['axiom_reports']))
check('same62 input pre and post',report['input_precheck']==report['input_postcheck'] and report['input_precheck']['objects']==62)
check('same1471+5 runtime scope',report['input_precheck']['standard']==1471 and report['input_precheck']['runtime']==5)
check('exact5 source postcheck',report['input_postcheck']['source_files']==5)
check('same CPU0 measured',report['resources']['affinity']==[0])
check('same60 CPU measured',report['resources']['cpu']==[60,60])
check('same8GiB measured',report['resources']['memory']==[8589934592]*2)
check('same64MiB stack/log measured',report['resources']['stack']==report['resources']['file_bytes']==[67108864]*2)
check('no timeout or lingering child',report['timed_out'] is False and report['unobserved_post_report_child_cost']=='NO_CHILD_REMAINS')
check('full wrapper accumulation exact',Decimal(report['full_history_cost_lower_bound_seconds'])==Decimal('447.78576110099588')+Decimal(report['current_full_wrapper_charge_seconds']))
check('comparable native accumulation exact',Decimal(report['cumulative_comparable_native_stage_seconds'])==Decimal('295.73671175799588')+Decimal(report['current_native_interval_seconds']))
check('no replay audit downstream',report['replay_executions']==report['audit_executions']==report['downstream_launches']==0)
check('diagnostic object not admitted',report['diagnostic_object_acceptance'] is False)
check('old failure remains separate',scope['prior_timeout_preserved']==report['history']['last_failed_carrier']['commit'])
check('old cause remains unknown',scope['earlier_timeout_cause']=='UNESTABLISHED')
check('original153 no new charge',scope['original153_separate_ledger']['new_charge_seconds']=='0')
check('object carrier reconstructs exactly',gzip.decompress(base64.b64decode(''.join((P/x['path']).read_text() for x in parts)))==raw)
check('no extra authority',scope['new_native_authority'] is False)
for name,binding in pinset['files'].items():check('unchanged operative '+name,pin(P/name)==binding)
(P/'PRESERVATION_DATA.json').write_text(json.dumps({'schema':1,'status':'PASS_SAVED_EVIDENCE_DATA','checks':records,'passed':len(records),'failed':0,'native_reruns':0,'historical_suites_rerun':0},indent=2)+'\n')
copy(R/'BUILD_RESULT_PACKET.py','BUILD_RESULT_PACKET.py')
files={str(x.relative_to(P)):x.read_text() for x in sorted(P.rglob('*')) if x.is_file()}
rows=[dict(path=n,**pin(P/n)) for n in files]
(R/'PUBLICATION_BUNDLE.json').write_text(json.dumps(dict(files=files,rows=rows),indent=2)+'\n')
print(json.dumps({'files':len(rows),'checks':len(records),'object':encoding['raw'],'parts':len(parts),'scope':scope['status'],'native_reruns':0}))
