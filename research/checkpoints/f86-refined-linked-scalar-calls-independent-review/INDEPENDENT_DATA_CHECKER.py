#!/usr/bin/env python3
"""Current three-call linkage review only. No Lean or historical suite execution."""
import hashlib,json,re,sys
from pathlib import Path

def fp(b):
 if isinstance(b,str):b=b.encode()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def blocks(s):
 ms=list(re.finditer(r'(?m)^(private )?(theorem|def) ([A-Za-z0-9_]+)',s));out={}
 for i,m in enumerate(ms):
  b=s[m.start():ms[i+1].start() if i+1<len(ms) else len(s)]
  out[m.group(3)]=(b.split(':= by' if ':= by' in b else ':=',1)[0],b)
 return out
def verify(r):
 read=lambda p:(r/p).read_text();j=lambda p:json.loads(read(p));c='inputs/candidate/'
 rows=[]
 def ck(n,v):rows.append(dict(id=n,passed=bool(v)))
 custody=j('CURRENT_CANDIDATE_CUSTODY.json'); candidate=custody['candidate']
 ck('candidate_commit',candidate['commit']=='bc8b112b98e9ddcaf86d538a7d777928b25e6097')
 ck('candidate_tree',candidate['whole_tree']=='66763965de16b2a022784ba781f120ead8f3acf0')
 ck('authentic_two_parents',custody['parents']==['067903c726aaea1c6b958cb4e4fcc5aedf965ef2','eef81917b93ca54570f9426598684e7908966e2a'])
 ck('fourteen_whole_bodies',len(custody['whole_reads'])==14 and all(z['verified'] for z in custody['whole_reads']))
 for z in j('INPUT_IDENTITIES.json')['rows']:ck('input_identity.'+z['path'],fp((r/z['path']).read_bytes())=={k:z[k] for k in ['bytes','sha256','git_blob_sha1','mode']})
 before,after=read(c+'FULL_SOURCE_BEFORE.lean.txt'),read(c+'FULL_SOURCE_REPAIRED.lean.txt');inv=j(c+'EXACT_SOURCE_INVERSE.json');cmp=j(c+'EXACT_SOURCE_COMPARISON.json')
 ck('before_pin',fp(before)==inv['before']==cmp['before']);ck('after_pin',fp(after)==inv['after']==cmp['after'])
 working=before
 for name,op in inv['declarations'].items():
  ck('one_before.'+name,working.count(op['before'])==1);working=working.replace(op['before'],op['after'],1)
  ck('exact_carrier.'+name,read(c+name+'.lean.txt')==op['after']+'\n')
  ck('same_header.'+name,op['before'].split(':= by',1)[0]==op['after'].split(':= by',1)[0])
 imports=inv['added_import_text'];at=working.index('\n')+1;working=working[:at]+imports+working[at:]
 ck('complete_forward',working==after);ck('unique_three_imports',after.count(imports)==1)
 working=after.replace(imports,'',1)
 for name,op in inv['declarations'].items():
  ck('one_after.'+name,working.count(op['after'])==1);working=working.replace(op['after'],op['before'],1)
 ck('complete_inverse',working==before)
 b,a=blocks(before),blocks(after);ck('all_fifty_declarations',list(a)==list(b) and len(a)==50)
 changed=set(inv['declarations']);helpers={'carry_bit_cases','bounded_eighteen_cases','five_fifteen_cases'}
 ck('exact_five_changed_names',changed=={'eleven_twelve_future22_scalar','eleven_twelve_forward_bound_scalar','eleven_twelve_refined_scalar','middle_predecessor_scalar','eleven_twelve_future22_exclusions'})
 for n in b:
  ck('header.'+n,b[n][0]==a[n][0])
  if n not in changed:ck('unchanged_whole.'+n,b[n][1]==a[n][1])
 ck('forty_two_original_bodies_unchanged',len(set(b)-changed-helpers)==42)
 ck('three_retained_helpers',len(helpers & set(b))==3)
 public=next(n for n in a if n.startswith('actual196_'));ck('whole_public_suffix',a[public][1]==b[public][1])
 ck('literal_audit_pin',fp(read(c+'FULL_AUDIT_UNCHANGED.lean.txt'))==cmp['audit'])
 prior=j('inputs/prior45_46/INDEPENDENT_SOURCE_REVIEW.json')
 ck('genuine_prior221_reused',j('inputs/prior42/INDEPENDENT_SOURCE_REVIEW.json')['static_verification']['check_count']==221)
 ck('genuine_prior370_reused',prior['static_verification']['check_count']==370 and prior['static_verification']['failed']==0)
 ck('full_source_type_reused',a[public][0]=='theorem '+public+prior['full_type']+' ')
 audit=read(c+'FULL_AUDIT_UNCHANGED.lean.txt');ai=audit.index('example\n')
 ck('full_literal_type_reused',audit[ai:audit.index(':= by',ai)]=='example'+prior['full_literal_type']+' ')
 ck('seventeen_fourteen_five',prior['original_binders']==17 and prior['original_premises']==14 and prior['original_conclusion_implications']==5 and cmp['new_public_hypotheses']==0)
 ck('own43_bytes_only_not_independent_proof_review',a['eleven_twelve_future22_exclusions'][1].strip()==read('inputs/OWN_PRIVATE43_EXCLUDED_FROM_INDEPENDENT_REVIEW.lean.txt').strip())
 prov=j(c+'SOURCE_PROVENANCE.json');ck('middle_peer_bound',prov['middle_reuse_review']=='eaf279f7e33cc7a8f13fe8358ca8e173621f04fe' and prov['middle_reuse_readback']==custody['parents'][1])
 ck('middle_replacement_exact',fp(read(c+'middle_predecessor_scalar.lean.txt'))['sha256']==prov['middle_replacement_sha256'])
 spec=[('future22','RefinedFuture22ScalarIsolated','refined_future22_scalar','eleven_twelve_future22_scalar',18),('forward_bound','RefinedForwardBoundIsolated','refined_forward_bound_scalar','eleven_twelve_forward_bound_scalar',15),('refined_rows','RefinedRowsScalarIsolated','refined_rows_scalar','eleven_twelve_refined_scalar',26)]
 inp=j(c+'CHECKED_SCALAR_INPUTS.json');phys=j('ACTUAL_SCALAR_OBJECT_HASHES.json')
 ck('three_only_imports',imports==''.join('import '+m+'\n' for _,m,_,_,_ in spec))
 ck('other_imports_exact',re.findall(r'(?m)^import .+$',after.replace(imports,'',1))==re.findall(r'(?m)^import .+$',before))
 for alias,module,theorem,private,count in spec:
  pre='inputs/'+alias+'/';source=read(pre+module+'.lean');run=j(pre+'LEAN_VERIFICATION.json');interface=j(pre+'PUBLIC_INTERFACES.json')[theorem];obj=inp['objects'][module+'.olean']
  h=source[source.index('theorem '+theorem):source.index(':= by',source.index('theorem '+theorem))]
  ck(module+'.complete_api',h==interface['header']+' ')
  ck(module+'.same_entire_header',a[private][0]==h.replace('theorem '+theorem,'private theorem '+private,1))
  args=interface['argument_names'];ck(module+'.arity',len(args)==count)
  body=a[private][1].split(':= by',1)[1].strip()
  ck(module+'.single_exact_call',body=='exact P196.Research.'+module+'.'+theorem+'\n    '+' '.join(args))
  ck(module+'.source_binding',fp(source)==obj['source']==run['source'])
  ck(module+'.audit_binding',fp(read(pre+module+'Audit.lean'))==obj['audit']==run['audit'])
  ck(module+'.run_binding',fp(read(pre+'LEAN_VERIFICATION.json'))==obj['run'])
  ck(module+'.actual_object_binding',phys['objects'][module+'.olean']['binding']==obj['binding']==run['object'])
  ck(module+'.same_saved_stages',obj['stages']==run['stages'])
  ck(module+'.existing_three_pass',run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and len(run['stages'])==3 and all(z['returncode']==0 and not z['timed_out'] for z in run['stages']))
  ck(module+'.existing_axioms',obj['axioms']==run['axioms']==['Quot.sound','propext'])
  ck(module+'.no_new_supplier_execution',next(z for z in cmp['scalar_calls'] if z['declaration']==private)['new_native_supplier_processes']==0)
  for stage in run['stages']:
   ck(module+'.saved_log.'+stage['stage'],fp(read(pre+stage['log']))==stage['log_binding'])
   ck(module+'.resource_receipt.'+stage['stage'],fp(read(pre+stage['resource_receipt_file']))==stage['resource_receipt'])
   ck(module+'.same_object.'+stage['stage'],stage['object']==obj['binding'])
  ck(module+'.no_added_axiom',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',body))
 inrows=read('inputs/refined_rows/INPUT_ROWS_DEFINITION.lean.txt');outrows=read('inputs/refined_rows/OUTPUT_ROWS_DEFINITION.lean.txt');scalar=read('inputs/refined_rows/RefinedRowsScalarIsolated.lean');forward=read('inputs/FORWARD_ACCEPTED_SOURCE.lean.txt')
 ck('ten_row_definition_actual_parent',forward.count(inrows)==1 and scalar.count(inrows)==1)
 ck('five_row_definition_actual_target',after.count(outrows)==1 and scalar.count(outrows)==1)
 ck('ten_and_five_outer_rows',len(re.findall(r'(?m)^  \(u =',inrows))==10 and len(re.findall(r'(?m)^  \(u =',outrows))==5)
 ck('ordinary_reducible_definitions',inrows.startswith('def ') and outrows.startswith('def ') and 'irreducible' not in scalar+after)
 ck('accepted_forward_source_identity',fp(forward)['sha256']=='f4f525bcabfb80e308ef3fde3038aa3c41f67ee970eac3667d32b2f6ab259413')
 failure=j('inputs/CLOSED_FULL121_RUN.json');ck('closed_actual_failure_source',failure['source']==fp(before));ck('closed_actual_failure_log',fp(read('inputs/CLOSED_FULL121_compile.log'))==failure['stages'][0]['log'])
 ck('closed_actual_failure_one_compile',len(failure['stages'])==1 and failure['stages'][0]['returncode']==-9 and failure['stages'][0]['timed_out'] is False)
 ck('sixty_five_prior_plus_three_inputs',len(failure['input_objects'])==65 and len(inp['objects'])==3)
 ck('no_new_full_acceptance',cmp['full_compiled'] is False and inp['new_native_supplier_processes']==0 and prov['accepted_pool_change']==0)
 f=sum(not z['passed'] for z in rows)
 return dict(schema=1,status='PASS_CURRENT_THREE_CALL_LINKAGE_SOURCE_ONLY' if f==0 else 'FAIL',check_count=len(rows),failed=f,checks=rows,lean_executions=0,historical_suite_executions=0,provider_original_calls=0)
if __name__=='__main__':
 result=verify(Path(sys.argv[1]));Path(sys.argv[2]).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:v for k,v in result.items() if k!='checks'}));sys.exit(bool(result['failed']))
