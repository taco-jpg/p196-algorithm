from pathlib import Path
import hashlib,json,re
B=Path(__file__).resolve().parent
G=Path('/workspace/scratch/root64-refined-rows-scalar120/packet')
O=Path('/workspace/scratch/root64-refined-local-diagnostic117/ORIGINAL_SOURCE.lean.txt')
F=Path('/workspace/scratch/root64-forward-private14-normalization112/packet/FULL_SOURCE_REPAIRED.lean.txt')
checks=[]
def fp(p):
 b=Path(p).read_bytes()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def ck(n,v):
 checks.append({'check':n,'pass':bool(v)})
 assert v,n
def read(p):return json.loads(Path(p).read_text())
def blocks(s):
 matches=list(re.finditer(r'^(?:(?:private|protected) )?(?:theorem|lemma|def|abbrev|instance)\s+(\w+)',s,re.M));result={}
 for i,m in enumerate(matches):
  part=s[m.start():matches[i+1].start() if i+1<len(matches) else len(s)]
  if '#print axioms' in part:part=part.split('#print axioms',1)[0]
  result[m.group(1)]=part.strip()
 return result
original=O.read_text();full=(G/'FULL_SOURCE_REPAIRED.lean.txt').read_text();old=blocks(original);new=blocks(full)
changed={'eleven_twelve_future22_scalar','eleven_twelve_forward_bound_scalar','eleven_twelve_refined_scalar'}
helpers={'carry_bit_cases','bounded_eighteen_cases','five_fifteen_cases'}
ck('original47',len(old)==47);ck('current50',len(new)==50);ck('three_helpers',set(new)-set(old)==helpers)
for name,decl in old.items():
 ck('header.'+name,decl.split(' :=',1)[0]==new[name].split(' :=',1)[0])
 if name not in changed:ck('body.'+name,decl==new[name])
public='theorem actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_refined'
ck('whole_public_suffix',full[full.index(public):]==original[original.index(public):]==(G/'FULL_PUBLIC_SUFFIX_UNCHANGED.lean.txt').read_text())
ck('original_full_audit',(G/'FULL_AUDIT_UNCHANGED.lean.txt').read_bytes()==Path('/workspace/scratch/root64-refined-full114/target_01/FullTypeAudit.lean').read_bytes())
ck('full_source_pin',fp(G/'FULL_SOURCE_REPAIRED.lean.txt')['sha256']=='360a8039d3f4b6b4c282972f73b6ed662b1aa2abc7683e4e4b42d5dff54822e4')
stages=[]
specs=[('42','/workspace/scratch/root64-refined-future22-scalar-repair118','RefinedFuture22ScalarIsolated','refined_future22_scalar','eleven_twelve_future22_scalar',['carry_bit_cases'],18),('45','/workspace/scratch/root64-refined-forward-bound-scalar119','RefinedForwardBoundIsolated','refined_forward_bound_scalar','eleven_twelve_forward_bound_scalar',['carry_bit_cases','bounded_eighteen_cases'],15),('46','/workspace/scratch/root64-refined-rows-scalar120','RefinedRowsScalarIsolated','refined_rows_scalar','eleven_twelve_refined_scalar',['carry_bit_cases','five_fifteen_cases'],26)]
for label,directory,module,name,private,used_helpers,arity in specs:
 p=Path(directory);r=read(p/'LEAN_VERIFICATION.json');isource=blocks((p/(module+'.lean')).read_text())
 ck(label+'.status',r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT')
 ck(label+'.three_stages',len(r['stages'])==3 and [s['stage'] for s in r['stages']]==['compile','official_replay','imported_audit'])
 ck(label+'.limits',r['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
 for key,suffix in [('source','.lean'),('audit','Audit.lean'),('object','.olean')]:ck(label+'.fresh_'+key,fp(p/(module+suffix))==r[key])
 ck(label+'.standard_axioms',set(r['axioms'])<= {'propext','Quot.sound','Classical.choice'})
 ck(label+'.no_dependencies',r['dependency_count']==0)
 ck(label+'.no_pool_or_old_rerun',r['accepted_pool_change']==0 and r['old_stage_reruns']==0)
 ck(label+'.exact_checked_body',isource[name].replace('theorem '+name,'private theorem '+private,1)==new[private])
 for helper in used_helpers:ck(label+'.exact_helper.'+helper,isource[helper]==new[helper])
 interfaces=read(p/'PUBLIC_INTERFACES.json')
 ck(label+'.literal_interface_arity',list(interfaces)==[name] and len(interfaces[name]['argument_names'])==arity)
 ck(label+'.exact_interface_header',interfaces[name]['header']==isource[name].split(' :=',1)[0])
 for s in r['stages']:
  prefix=label+'.'+s['stage']
  ck(prefix+'.success',s['returncode']==0 and s['timed_out'] is False)
  ck(prefix+'.same_object',s['object']==r['object'])
  ck(prefix+'.input_identity',s['dependency_objects_unchanged'] and s['foundation_unchanged'] and s['runtime_unchanged'])
  ck(prefix+'.fresh_log',fp(p/s['log'])==s['log_binding'])
  ck(prefix+'.fresh_resource',fp(p/s['resource_receipt_file'])==s['resource_receipt'])
  ck(prefix+'.no_sorryAx','sorryAx' not in (p/s['log']).read_text())
 stages.append({'private_declaration':private,'directory':str(p),'report':fp(p/'LEAN_VERIFICATION.json'),'source':r['source'],'audit':r['audit'],'object':r['object'],'stages':r['stages'],'interface_arity':arity})
rows_source=blocks(Path(specs[2][1],'RefinedRowsScalarIsolated.lean').read_text())
ck('exact_forward_row_definition',rows_source['ElevenTwelveNextRows']==blocks(F.read_text())['ElevenTwelveNextRows'])
ck('exact_refined_row_definition',rows_source['ElevenTwelveRefinedRows']==new['ElevenTwelveRefinedRows'])
reuse=read(B/'PREDECESSOR_REUSE.json');fr=read(B/'target_00/RUN.json')
ck('exact_forward_report_copy',fp(B/'target_00/RUN.json')==fp(reuse['forward_source_run'])==reuse['forward_report'])
ck('forward_three_stages',len(fr['stages'])==3 and all(s['returncode']==0 and not s.get('timed_out',False) for s in fr['stages']))
ck('input_count65',reuse['input_count']==65 and len(reuse['input_bindings'])==65)
for rel,pin in reuse['input_bindings'].items():
 actual=fp(B/'objects'/rel)
 ck('predecessor.'+rel,all(actual[k]==v for k,v in pin.items()))
ck('zero_predecessor_reruns',reuse['new_native_processes']==0)
result={'schema':1,'status':'PASS_ROOT_SOURCE_AND_SCALAR_BINDINGS_PEER_PENDING','candidate':'f2ecf5f4ab32c9ea3988bad69bec11d33c1c1b85','source':fp(G/'FULL_SOURCE_REPAIRED.lean.txt'),'unchanged_audit':fp(G/'FULL_AUDIT_UNCHANGED.lean.txt'),'original_source':fp(O),'original_declarations':47,'current_declarations':50,'unchanged_bodies':44,'changed_private_bodies':sorted(changed),'new_private_helpers':sorted(helpers),'public_arguments':17,'original_premises':14,'original_implications':5,'additional_public_hypotheses':0,'checks':checks,'check_count':len(checks),'failed':0,'checked_scalar_stages':stages,'wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'wrapper_diff':fp(B/'WRAPPER_EXACT_DIFF.patch'),'full_native_processes':0,'full_source_compiled':False,'native_admission':False,'P196':'UNDECIDED'}
(B/'ROOT_PRELIMINARY_SOURCE_REVIEW.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'checks':len(checks),'failed':0,'source':result['source'],'native_processes':0}))
