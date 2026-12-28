from pathlib import Path
import json,re,hashlib,base64,gzip
root=Path(__file__).resolve().parent
packet=Path('/workspace/scratch/cap-middle-future-scalar-repair-0002/packet')
original=Path('/workspace/scratch/root64-six-r92-original-20261225/evidence/r64-middle-eleven-twelve-through-seventeen-bootstrap')
inputs=json.loads((root/'REMOTE_WHOLE_INPUTS.json').read_text())
checks=[]
def check(name,condition):
 checks.append({'name':name,'pass':bool(condition)})
 if not condition:raise AssertionError(name)
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def raw(name):return (packet/name).read_bytes()
def obj(name):return json.loads(raw(name))
for name,binding in inputs['expected'].items():check('whole_remote_local:'+name,pin(raw(name))==binding)
check('whole42',len(inputs['expected'])==len(inputs['whole_readbacks'])==42)
check('raw_source_parent',inputs['raw_commit']['parents'][0]['sha']=='17702bab4961dd3b43a702d81b082011a0e6fe95' and len(inputs['raw_commit']['parents'])==1)
check('raw_whole_tree',inputs['raw_commit']['tree']['sha']==inputs['candidate']['tree'])
srcname='draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.lean.txt'
src=raw(srcname).decode();old=raw('history/ORIGINAL_MIDDLE_SOURCE.lean').decode();audit=raw('draft/FullTypeAudit.lean.txt').decode();delta=obj('EXACT_PRIVATE_PROOF_DELTA.json');types=obj('PUBLIC_TYPES.json')
check('frozen_original_source',old.encode()==(original/'targets/middle/Source.lean.txt').read_bytes())
check('frozen_original_audit',audit.encode()==(original/'targets/middle/FullTypeAudit.lean.txt').read_bytes()==raw('history/ORIGINAL_FULL_TYPE_AUDIT.lean'))
check('saved_original_log',raw('history/ORIGINAL_COMPILE.log')==b'INTERNAL PANIC: out of memory\n')
check('source_descriptor',pin(src.encode())==delta['current_source']==types['source'])
check('audit_descriptor',pin(audit.encode())==delta['unchanged_audit']==types['audit'])
check('one_replacement',len(delta['operations'])==1)
op=delta['operations'][0]
check('old_unique_span',old.count(op['before'])==1)
check('new_unique_span',src.count(op['after'])==1)
check('whole_forward',old.replace(op['before'],op['after'],1)==src)
check('whole_inverse',src.replace(op['after'],op['before'],1)==old)
check('changed_private_header_exact',op['before'].split(' := by',1)[0]==op['after'].split(' := by',1)[0])
check('operation_old_binding',pin(op['before'].encode())==op['before_pin'])
check('operation_new_binding',pin(op['after'].encode())==op['after_pin'])
pattern=r'(?m)^(?:private )?(?:theorem|lemma|def|abbrev)\s+([A-Za-z0-9_]+)'
old_decls=list(re.finditer(pattern,old));new_decls=list(re.finditer(pattern,src))
check('all49_declaration_names',[m.group(1) for m in old_decls]==[m.group(1) for m in new_decls] and len(old_decls)==49)
for i,(a,b) in enumerate(zip(old_decls,new_decls)):
 oa=old[a.start():old_decls[i+1].start() if i+1<len(old_decls) else len(old)]
 nb=src[b.start():new_decls[i+1].start() if i+1<len(new_decls) else len(src)]
 if a.group(1)=='middle_future_scalar':check('changed_header_only_scope',oa.split(' := by',1)[0]==nb.split(' := by',1)[0])
 else:check('unchanged_full_declaration:'+a.group(1),oa==nb)
marker='theorem '+types['endpoint'].rsplit('.',1)[-1]
check('unique_full_endpoint',src.count(marker)==old.count(marker)==1)
source_type=src.split(marker,1)[1].split(' := by',1)[0];audit_type=audit.split('\nexample',1)[1].split(' :=',1)[0]
check('source_type_exact',source_type==types['complete_source_type']==types['full_type'])
check('literal_audit_type_exact',audit_type==types['complete_literal_audit_type']==types['full_literal_type'])
check('full_public_suffix_exact',src.split(marker,1)[1]==old.split(marker,1)[1])
check('full_telescope_prefix',source_type.startswith(types['public_telescope']) and audit_type.startswith(types['public_telescope']))
oldreview=json.loads((original/'authority/middle/INDEPENDENT_SOURCE_REVIEW.json').read_text())
for key in ['original_binders','original_premises','original_conclusion_implications','public_telescope','complete_source_type','complete_literal_audit_type']:
 value=oldreview[key]
 if key=='public_telescope' and isinstance(value,dict):value=value['text']
 check('original_contract:'+key,types[key]==value)
check('original_counts',types['original_binders']==17 and types['original_premises']==14 and types['original_conclusion_implications']==5)
check('no_new_premises',type(types['additional_public_premises']) is int and types['additional_public_premises']==0 and types['new_public_premises']==[])
component=raw('component/MiddleFutureScalarIsolated.lean').decode();component_audit=raw('component/MiddleFutureScalarIsolatedAudit.lean').decode()
newdecl=op['after'].replace('private theorem middle_future_scalar','theorem middle_future_scalar',1).rstrip()
check('component_exact_replacement',newdecl in component)
check('component_only_standard_import',re.findall(r'(?m)^import (.+)$',component)==['Lean.Elab.Tactic.Omega'])
check('no_placeholder_or_extra_axiom',not re.search(r'\b(?:sorry|admit|native_decide)\b|(?m:^axiom\s)',component+'\n'+component_audit))
rep=obj('component/LEAN_VERIFICATION.json');check('three_saved_current_stages',rep['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and [s['stage'] for s in rep['stages']]==['compile','official_replay','imported_audit'])
check('current_processes',rep['native_processes_started']==rep['launch_attempts']==3 and rep['historical_suites_rerun']==0 and rep['full_original_consumer_compiled'] is False)
check('current_source_binding',rep['source']==pin(component.encode()))
check('current_audit_binding',rep['audit']==pin(component_audit.encode()))
check('exact_caps',rep['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
compressed=base64.b64decode(raw('component/MiddleFutureScalarIsolated.olean.gz.base64.txt'),validate=False);decoded=gzip.decompress(compressed)
check('saved_object_exact',pin(decoded)==rep['object'])
for stage in rep['stages']:
 k=stage['stage'];log=raw('component/'+stage['log']);resource=obj('component/'+stage['resource_receipt_file'])
 check(k+':actual_pass',stage['returncode']==0 and stage['timed_out'] is False and 0<stage['seconds']<60)
 check(k+':same_object',stage['object']==rep['object'])
 check(k+':whole_log',hashlib.sha256(log).hexdigest()==stage['log_sha256'])
 check(k+':resource_binding',pin(raw('component/'+stage['resource_receipt_file']))==stage['resource_receipt'])
 check(k+':measured_caps',resource['memory']==[8589934592]*2 and resource['cpu']==[60]*2 and resource['stack']==[67108864]*2 and len(resource['affinity'])==1)
 check(k+':memory_within_cap',stage['child_maxrss_kib_cumulative']*1024<8589934592)
check('official_replay_log_empty',raw('component/official_replay.log')==b'')
check('standard_axioms',set(rep['axioms'])=={'propext','Quot.sound'} and b'sorryAx' not in raw('component/compile.log')+raw('component/imported_audit.log'))
fail=obj('history/failed_import/LEAN_VERIFICATION.json')
check('failed_import_retained',fail['status']=='FAILED' and len(fail['stages'])==1 and fail['stages'][0]['returncode']!=0)
check('failed_import_log_bound',hashlib.sha256(raw('history/failed_import/compile.log')).hexdigest()==fail['stages'][0]['log_sha256'])
check('failed_import_audit_retained',raw('history/failed_import/MiddleFutureScalarIsolatedAudit.lean')==raw('component/MiddleFutureScalarIsolatedAudit.lean'))
check('only_import_repaired',raw('history/failed_import/MiddleFutureScalarIsolated.lean').replace(b'import Std.Tactic.Omega',b'import Lean.Elab.Tactic.Omega',1)==raw('component/MiddleFutureScalarIsolated.lean'))
author=obj('AUTHOR_DATA_REPORT.json')
check('current160_saved_data',author['check_count']==160 and author['failed']==0 and len(author['checks'])==160)
check('whole_endpoint_uncompiled',author['full_consumer_native_executions']==0 and author['old_scalar_suite_executions']==0)
report={'schema':1,'status':'PASS','checks':checks,'check_count':len(checks),'failed':0,'reviewer_native_executions':0,'saved_component_gzip_decodes':1,'author_driver_executions':0,'historical_suites_rerun':0,'provider_original_requests':0,'P196':'UNDECIDED'}
(root/'INDEPENDENT_DATA_REPORT.json').write_text(json.dumps(report,indent=2)+'\n')
review={'schema':1,'status':'PASS_UNCOMPILED','review_kind':'GENUINE_INDEPENDENT_EXACT_PRIVATE_PROOF_REPAIR','reviewer':'Root64 independently of cap_continuation author','candidate':{'commit':inputs['candidate']['commit'],'root':inputs['candidate']['root'],'packet_tree':inputs['candidate']['packet_tree'],'whole_tree':inputs['candidate']['tree']},'module':types['module'],'endpoint':types['endpoint'],'exact_source_scope':{'new_modules':1,'endpoints':1},'compiled':False,'native_acceptance':False,'new_object':None,'source':{'file':srcname,**types['source']},'audit':{'file':'draft/FullTypeAudit.lean.txt',**types['audit']},'original_binders':17,'original_premises':14,'original_conclusion_implications':5,'conclusion_implications':5,'additional_public_premises':0,'new_public_premises':[],'complete_source_type':source_type,'full_type':source_type,'complete_literal_audit_type':audit_type,'full_literal_type':audit_type,'public_telescope':types['public_telescope'],'preservation':{'all49_headers':True,'unchanged48_other_declarations':True,'full_public_suffix':True,'same_A_P_U_witnesses':True,'no_hypothesis_weakening':True,'one_private_body_forward_inverse':True},'checked_isolated_component':{'source':rep['source'],'audit':rep['audit'],'object':rep['object'],'stages':rep['stages'],'axioms':rep['axioms'],'failed_import_attempt_preserved':True,'whole_endpoint_compiled':False},'independent_data':{'checks':len(checks),'failed':0,'report':'INDEPENDENT_DATA_REPORT.json','native_executions':0,'saved_component_decodes':1},'original_failure':{'head':'17702bab4961dd3b43a702d81b082011a0e6fe95','run':52199266506,'message':'INTERNAL PANIC: out of memory','declaration_locator':None,'custody_commit':inputs['frozen_original']['custody_commit']},'limitations':['Original OOM declaration and tactic location are unknown.','Passing the isolated replacement does not establish a full-module memory improvement.','The complete endpoint still requires native compile, official replay and full literal audit.'],'source_change_requested':False,'P196':'UNDECIDED'}
(root/'INDEPENDENT_SOURCE_REVIEW.json').write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps({'status':'PASS_UNCOMPILED','checks':len(checks),'source':review['source'],'object':rep['object'],'review_bytes':(root/'INDEPENDENT_SOURCE_REVIEW.json').stat().st_size,'full_consumer_compiled':False}))
