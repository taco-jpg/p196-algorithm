import base64,gzip,hashlib,json,re,sys
from pathlib import Path

root=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve()
assert not out.exists(),'Preserve the single current DATA execution.'
def load(n):return json.loads((root/n).read_text())
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
checks=[]
def check(n,b,detail=None):checks.append({'id':n,'passed':bool(b),'detail':detail})
old=(root/'history/ORIGINAL_MIDDLE_SOURCE.lean').read_text()
new=(root/'draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.lean.txt').read_text()
audit=(root/'draft/FullTypeAudit.lean.txt').read_bytes()
delta=load('EXACT_PRIVATE_PROOF_DELTA.json');types=load('PUBLIC_TYPES.json');scope=load('SOURCE_SCOPE.json');old_types=load('component/OLD_EXACT_ENDPOINT_CONTRACT.json')
check('source.exact_failed_original',pin(old.encode())==delta['original_source'] and pin(old.encode())['sha256']=='27bcbd5c81fe44432e60f8e20a8321a3874e595d0cafbb5c22a23a3b94846e57')
check('source.exact_new_source',pin(new.encode())==delta['current_source']==types['source'])
check('audit.literal_byte_equality',audit==(root/'history/ORIGINAL_FULL_TYPE_AUDIT.lean').read_bytes() and pin(audit)==delta['unchanged_audit']==types['audit'])
op=delta['operations'][0]
check('delta.exactly_one_operation',len(delta['operations'])==1)
check('delta.whole_forward',old.count(op['before'])==1 and old.replace(op['before'],op['after'],1)==new)
check('delta.whole_inverse',new.count(op['after'])==1 and new.replace(op['after'],op['before'],1)==old)
check('delta.whole_span_fingerprints',pin(op['before'].encode())==op['before_pin'] and pin(op['after'].encode())==op['after_pin'])
def declarations(s):
 matches=list(re.finditer(r'^(?:private )?(?:def|theorem)\s+(\w+)',s,re.M));result={}
 for i,m in enumerate(matches):
  end=matches[i+1].start() if i+1<len(matches) else s.index('\n#print axioms',m.start())
  result[m[1]]=s[m.start():end].rstrip()+'\n'
 return result
a=declarations(old);b=declarations(new)
check('declarations.exact49_names',list(a)==list(b) and len(a)==49)
for name in a:
 check('header.'+name,a[name].split(':=',1)[0]==b[name].split(':=',1)[0])
 if name!='middle_future_scalar':check('unchanged_declaration.'+name,a[name]==b[name])
check('declarations.only_changed_body',[name for name in a if a[name]!=b[name]]==['middle_future_scalar'])
check('declarations.no_new_placeholder',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',new))
public='theorem actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_middle_support'
check('public.entire_suffix_exact',old[old.index(public):]==new[new.index(public):])
check('imports.entire_prefix_exact',old[:old.index('def TwentiethMiddleRows')]==new[:new.index('def TwentiethMiddleRows')])
for field in ['complete_source_type','complete_literal_audit_type','public_telescope','original_binders','original_premises','conclusion_implications','additional_public_premises']:
 check('types.exact_original_'+field,types[field]==old_types[field])
check('types.literal_source_occurs',types['complete_source_type'] in new)
check('types.literal_audit_occurs',types['complete_literal_audit_type'] in audit.decode())
check('types.full_aliases',types['full_type']==types['complete_source_type'] and types['full_literal_type']==types['complete_literal_audit_type'])
check('types.full17_14_five',types['original_binders']==17 and types['original_premises']==14 and types['conclusion_implications']==types['original_conclusion_implications']==5 and types['additional_public_premises']==0 and types['new_public_premises']==[])
component=(root/'component/MiddleFutureScalarIsolated.lean').read_text()
component_audit=(root/'component/MiddleFutureScalarIsolatedAudit.lean').read_text()
statement=b['middle_future_scalar'].removeprefix('private ')
check('component.identical_replacement_proof',statement in component)
literal_header=statement.split(' := by\n',1)[0].replace('theorem middle_future_scalar','theorem literal',1)
check('component.exact_expanded_literal_type',literal_header+' :=\n' in component_audit)
check('component.only_one_isolated_omega',len(re.findall(r'\bomega\b',op['before']))==24 and len(re.findall(r'\bomega\b',op['after']))==1 and 'clear hqh21 hbh21 hch20 hch21 hqback hbback hcback hbe hce19 hce20 hd19 hd20\n    omega' in op['after'])
check('component.four_bit_cuts',all('rcases bit_cases '+x+' '+h+' with ' in op['after'] for x,h in [('qh21','hqh21'),('bh21','hbh21'),('ch20','hch20'),('ch21','hch21')]))
report=load('component/LEAN_VERIFICATION.json');failed=load('history/failed_import/LEAN_VERIFICATION.json');fix=load('component/IMPORT_CORRECTION.json')
check('component.positive_saved_status',report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT')
check('component.source_audit_pins',report['source']==pin(component.encode()) and report['audit']==pin(component_audit.encode()))
check('component.native_stage_order',[x['stage'] for x in report['stages']]==['compile','official_replay','imported_audit'])
check('component.strict60_limits',report['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
for stage in report['stages']:
 n=stage['stage']
 check(n+'.actual_success',stage['returncode']==0 and stage['timed_out'] is False and 0<stage['seconds']<60)
 check(n+'.exact_log',pin((root/'component'/stage['log']).read_bytes())['sha256']==stage['log_sha256'])
 check(n+'.same_object',stage['object']==report['object'])
 raw=(root/'component'/stage['resource_receipt_file']).read_bytes();receipt=json.loads(raw)
 check(n+'.measured_receipt_hash',pin(raw)==stage['resource_receipt'])
 check(n+'.measured_limits',receipt['memory']==[8589934592,8589934592] and receipt['cpu']==[60,60] and receipt['stack']==[67108864,67108864] and len(receipt['affinity'])==1)
check('component.official_replay_empty',(root/'component/official_replay.log').read_bytes()==b'')
check('component.exact_compile_axioms',(root/'component/compile.log').read_text()=="'P196.Research.MiddleFutureScalarIsolated.middle_future_scalar' depends on axioms: [propext, Quot.sound]\n")
check('component.exact_audit_axioms',(root/'component/imported_audit.log').read_text()=="'P196.Research.MiddleFutureScalarIsolatedAudit.literal' depends on axioms: [propext, Quot.sound]\n")
check('component.standard_axioms',report['axioms']==['Quot.sound','propext'])
check('history.failed_import_preserved',failed['status']=='FAILED' and failed['native_processes_started']==1 and len(failed['stages'])==1 and failed['stages'][0]['returncode']==1 and '/Std/Tactic/Omega.olean' in (root/'history/failed_import/compile.log').read_text())
failed_source=(root/'history/failed_import/MiddleFutureScalarIsolated.lean').read_text()
check('history.exact_import_inverse',failed_source.replace(fix['before'],fix['after'],1)==component and component.replace(fix['after'],fix['before'],1)==failed_source)
check('history.audit_unchanged',(root/'history/failed_import/MiddleFutureScalarIsolatedAudit.lean').read_bytes()==component_audit.encode())
check('execution.honest_two_attempts_four_processes',scope['actual_component_attempts']==2 and scope['actual_component_processes']==failed['native_processes_started']+report['native_processes_started']==4)
enc=load('component/OBJECT_ENCODING.json');carrier=(root/enc['carrier']['path']).read_bytes();gz=base64.b64decode(carrier.rstrip(b'\n'),validate=True);obj=gzip.decompress(gz)
check('object.complete_carrier',carrier.endswith(b'\n') and pin(carrier)=={k:enc['carrier'][k] for k in ['bytes','sha256','git_blob_sha1','mode']})
check('object.complete_gzip',pin(gz)==enc['gzip'])
check('object.complete_raw',pin(obj)==enc['raw']==report['object'])
native=load('history/ORIGINAL_RUN.json')
check('original.exact_failed_head',native['source_commit']=='17702bab4961dd3b43a702d81b082011a0e6fe95' and native['status']=='failed' and native['targets']==[])
check('original.one_compile_only',native['native_processes_started']==1 and len(native['stages'])==1 and native['stages'][0]['stage']=='compile' and native['stages'][0]['returncode']==1)
check('original.literal_panic',(root/'history/ORIGINAL_COMPILE.log').read_text()=='INTERNAL PANIC: out of memory\n')
check('original.imports_and_runtime_unchanged',native['stages'][0]['postcheck']['accepted_import_count']==63 and native['stages'][0]['postcheck']['runtime']['declared_records']==5145 and native['stages'][0]['postcheck']['status']=='passed')
check('scope.no_full_consumer_acceptance',scope['full_consumer_compile']==0 and scope['native_acceptance'] is False and scope['new_full_module_object'] is None and scope['control_approval'] is False)
check('scope.no_route_or_resource_change',scope['native_route_change'] is False and scope['resource_expansion'] is False and scope['current_global_pool_change']==0)
result={'schema':1,'status':'PASS' if all(x['passed'] for x in checks) else 'FAIL','checks':checks,'check_count':len(checks),'failed':sum(not x['passed'] for x in checks),'current_source':types['source'],'current_audit':types['audit'],'complete_declarations':len(a),'unchanged_complete_declarations':48,'changed_private_bodies':1,'full_consumer_native_executions':0,'old_scalar_suite_executions':0,'new_native_executions_by_this_DATA_checker':0}
out.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':result['status'],'checks':len(checks),'failed':result['failed'],'failures':[x for x in checks if not x['passed']]}))
