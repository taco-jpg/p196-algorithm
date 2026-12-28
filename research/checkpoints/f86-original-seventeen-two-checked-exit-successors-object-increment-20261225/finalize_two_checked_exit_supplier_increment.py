from pathlib import Path
import json,hashlib,re,ast,shutil
R=Path('/home/agent/audit-two-checked-exit-supplier-increment-0001');B=Path('/workspace/scratch/root468-original-u26-one-sevenrows49-full151')
old=json.loads((B/'EXTRA_CHECKED_OBJECTS.json').read_text());part=json.loads((R/'INCREMENT_COLLECTION_PARTIAL.json').read_text());assert not part['gaps'];rows=part['rows'];checks=list(part['checks']);qualifications=list(part['qualifications'])
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def ck(n,v):checks.append({'check':n,'pass':bool(v)});assert v,n
def put(n,j):(R/n).write_text(json.dumps(j,indent=2)+'\n')
def save(p,rel):
 p=Path(p);q=R/'evidence'/rel;q.parent.mkdir(parents=True,exist_ok=True)
 if q.exists():assert q.read_bytes()==p.read_bytes()
 else:shutil.copyfile(p,q)
 return {'path':str(p),'saved_path':str(q),'identity':fp(p)}
def logical(p):return ('P196.'+p.split('/P196/',1)[1].removesuffix('.olean').replace('/','.'))if '/P196/'in p else Path(p).stem
accepted=json.loads(Path('/workspace/scratch/root64-middle-local-diagnostic102/ROOT_PREPARATION_REVIEW.json').read_text())['accepted_objects'];known={v['module']:v['binding']for v in old['objects'].values()};known.update({p.removesuffix('.olean').replace('/','.'):v for p,v in accepted.items()});known.update({r['module']:{k:r[k]for k in ['bytes','sha256','git_blob_sha1','mode']}for r in rows})
for row in rows:
 m=row['module'];rec=row['saved_receipt'];rp=Path(row['receipt_path']);d=rp.parent;pfx=m+'/';deps=rec.get('dependency_objects_before');basis='complete saved receipt dependency_objects_before'
 candidates=[]
 for n in ['INPUT_OBJECT_BINDINGS.json','DEPENDENCY_OBJECTS.json','EXACT_OBJECT_OVERLAY.json','FIRST_RUN_PREPARATION.json','REFERENCE_BINDINGS.json','SOURCE_PROVENANCE.json','COMPONENT_REPORT.json','verify_three_stages.py']:
  p=d/n
  if p.is_file():candidates.append(p);row['dependency_manifest_candidates'].append(save(p,pfx+n))
 if deps is None:
  for n in ['INPUT_OBJECT_BINDINGS.json','DEPENDENCY_OBJECTS.json']:
   p=d/n
   if p.exists():
    v=json.loads(p.read_text())
    if isinstance(v,dict) and all(k.endswith('.olean') and isinstance(q,(str,dict))for k,q in v.items()):deps=v;basis=str(p);break
 if deps is None:
  p=d/'verify_three_stages.py';tree=ast.parse(p.read_text())
  deps=next(ast.literal_eval(z.value) for z in tree.body if isinstance(z,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in z.targets));basis='Exact saved wrapper read as DATA: '+str(p)
 ck('dependency-map-present:'+m,isinstance(deps,dict)and (bool(deps) or m=='ComplementaryFutureNineEighteenNine'))
 joined=[]
 for path,pin in deps.items():
  mod=logical(path);sha=pin if isinstance(pin,str)else pin['sha256'];ck('dependency-join:'+m+':'+mod,mod in known and known[mod]['sha256']==sha)
  joined.append({'module':mod,'original_path':path,'sha256':sha,'known_exact_binding':known[mod]})
 row['saved_dependency_join']={'basis':basis,'path_count':len(deps),'unique_modules':len({x['module']for x in joined}),'rows':joined}
 source=Path(row['source']['exact_pinned_body_path']).read_text();imports=[x for line in re.findall(r'^import (.+)$',source,re.M)for x in line.split()];row['direct_imports']=imports
 for mod in imports:ck('direct-import:'+m+':'+mod,mod in known)
 if not deps:ck('Foundation-only-empty-map:'+m,imports==['P196.Foundations.LychrelDigitSums'])
 for st in row['stages']:
  ck('saved-stage-unchanged-inputs:'+m+':'+st['stage'],st.get('dependency_objects_unchanged')is True or st.get('all_input_object_source_audit_and_runtime_bindings_unchanged')is True)
  if 'resource_body'in st:
   v=st['resource_body'];ck('saved-measured-resource:'+m+':'+st['stage'],v['cpu']==[60,60]and v['memory']==[8589934592,8589934592]and v['stack']==[67108864,67108864]and len(v['affinity'])==1)
  text=Path(st['log_evidence']['saved_path']).read_text();ck('no-sorry-in-saved-log:'+m+':'+st['stage'],'sorryAx'not in text)
  ax=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',text)
  ck('saved-log-axioms:'+m+':'+st['stage'],all({x.strip()for x in a.split(',')if x.strip()}<={'propext','Classical.choice','Quot.sound'}for a in ax))
 if m=='NormalSixteenEighteenAncestors':
  q={'classification':'EXISTING_AUDIT_ONLY_REPAIR','saved_counter_qualification':rec['counter_qualification'],'original_failed_audit':rec['original_failed_audit'],'compile_and_replay_reruns':rec['successful_compile_and_replay_reruns'],'selected_successful_stages':rec['selected_successful_stages'],'source_and_object_unchanged':True}
  orig=d.parent/'LEAN_VERIFICATION.json'
  if orig.is_file():q['original_failed_report']=save(orig,pfx+'historical_original_failed_report.json')
  row['existing_qualifications'].append(q)
 if m=='NormalSixteenFiveNextPorts':
  v=json.loads((d/'diagnostic/COMPLETE_LITERAL_AUDIT_VERIFICATION.json').read_text());delta=json.loads((d/'diagnostic/INSTRUMENTATION_DELTA.json').read_text());effective=d/'diagnostic/PROGRESS_LITERAL_AUDIT.lean'
  ck('qualified_cap_instrumented_audit_identity',fp(effective)==rec['effective_audit']==v['effective_audit']==delta['instrumented'])
  ck('qualified_cap_original_literal_identity',v['original_audit']==rec['audit']==delta['original'])
  ck('qualified_cap_saved_exact_inverse',v['instrumentation_inverse_exact']is True and delta['inverse_exact']is True and v['all_original_types_and_applications_unchanged']is True and v['same_checked_source_object']is True)
  ev=[save(d/n,pfx+n)for n in ['diagnostic/COMPLETE_LITERAL_AUDIT_VERIFICATION.json','diagnostic/INSTRUMENTATION_DELTA.json','diagnostic/PROGRESS_LITERAL_AUDIT.lean','diagnostic/ORIGINAL_LITERAL_AUDIT.lean']]
  q={'classification':'EXISTING_COMPLETE_INSTRUMENTED_EXPANDED_LITERAL_AUDIT','status':rec['status'],'original_uninstrumented_audit_status':rec['original_uninstrumented_audit_status'],'original_failure_cause':rec['original_failure_cause'],'effective_audit':rec['effective_audit'],'complete_verification':v,'instrumentation_delta':delta,'saved_evidence':ev,'new_native_processes':0}
  row['existing_qualifications'].append(q)
 if m=='UpperTenSmallPhaseSuccessor':
  effective=Path(rec['audit_effective_path']);ck('qualified_uniform_effective_audit_identity',fp(effective)==rec['audit_effective'])
  ev=[save(d/n,pfx+n)for n in ['AUDIT_ELABORATION_CORRECTION.json','AUDIT_REPAIRED_MARKER_DIAGNOSTIC.json','EXACT_OBJECT_OVERLAY.json','AUDIT_OVERLAY_STREAMING_RESULT.json','OVERLAY_STREAMING_HASH_PREPARATION.json']]
  ev.append(save(effective,pfx+'EFFECTIVE_LITERAL_AUDIT.lean'))
  overlay=json.loads((d/'EXACT_OBJECT_OVERLAY.json').read_text());mine=[x for x in overlay['module_path_and_whole_byte_bindings']if x['module']==m]
  ck('qualified_uniform_overlay_current_object',len(mine)==1 and mine[0]['binding']==rec['object'])
  ck('qualified_uniform_saved_inverse',overlay['effective_audit_marker_inverse_verified']is True and overlay['canonical_audit_proof_term_inverse_verified']is True and overlay['six_example_headers_and_three_axiom_queries_preserved']is True)
  row['existing_qualifications'].append({'classification':'EXISTING_CANONICAL_AUDIT_PROOF_TERM_REPAIR_AND_INSTRUMENTED_STREAMING_AUDIT','recovery_qualification':rec['recovery_qualification'],'audit_original_before_proof_term_repair':rec['audit_original_before_proof_term_repair'],'canonical_audit':rec['audit'],'effective_audit':rec['audit_effective'],'stage_provenance':rec['stage_provenance'],'preserved_incomplete_attempts':rec['preserved_incomplete_attempts'],'saved_evidence':ev,'new_native_processes':0})
runp=B/'target_11/RUN.json';run=json.loads(runp.read_text());authority=json.loads((B/'FIVE_LOCAL_AUTHORITY.json').read_text())
ck('checked_full151_run',run['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT'and run['object']['sha256']=='6439101d239c9bfae6952812efd650c06a29cd586ddc9a58a7e0a5da088314bf'and all(z['returncode']==0 and z['timed_out']is False and z['object']==run['object']for z in run['stages']))
ck('prior_registry_root_authority',fp(B/'EXTRA_CHECKED_OBJECTS.json')==authority['extra_checked_objects'] and fp(B/'FIVE_LOCAL_AUTHORITY.json')==run['authority'])
base_full=dict(run['input_objects']);base_full[run['module'].replace('.','/')+'.olean']=run['object'];ck('base177',len(base_full)==177)
newby={r['module'].replace('.','/')+'.olean':r for r in rows}
ck('49_new_modules_distinct',len(newby)==49 and not(set(newby)&set(old['objects'])))
ck('49_modules_not_in_full151',not(set(newby)&set(base_full)))
ck('98_retained_modules_in_full151',set(old['objects'])<=set(base_full) and all(v['binding']==base_full[k]for k,v in old['objects'].items()))
resources=[s for r in rows for s in r['stages']if s['resource_receipt_bound']]
ck('147_new_saved_stages',sum(len(r['stages'])for r in rows)==147)
ck('81_separately_pinned_resource_receipts',len(resources)==81)
base_evidence=save(B/'EXTRA_CHECKED_OBJECTS.json','baseline/PREVIOUS_CHECKED_REGISTRY.json');run_evidence=save(runp,'baseline/FULL151_RUN.json');authority_evidence=save(B/'FIVE_LOCAL_AUTHORITY.json','baseline/FULL151_AUTHORITY.json')
preserved={k:v for k,v in old.items()if any(x in k for x in ['qualification','recovery','recoveries','materialization'])}
result={'schema':1,'status':'RESTORE_ONLY_CHECKED_SUPPLIER_INCREMENT_COMPLETE','consumer':{'commit':'3629bea6544b29515a2b8036f68a59fbde30c65d','readback':'e68593d81c1e0dd3fb3ace6437680e2c39ed0f39','root':'research/checkpoints/f86-original-seventeen-two-checked-exit-successors-source-20261225','module':'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneCheckedExitSuccessorsSupport','source_only':True},'baseline':{'registry':base_evidence,'full_run':run_evidence,'full_authority':authority_evidence,'full_publication':'e1ea9bbf6fcddac563b8033528b53dd92394d3ea','standalone_modules':98,'saved_successful_stages':294,'old_checker_reruns':0,'old_native_reruns':0},'reused_prior_object_rows':old['objects'],'reused_prior_import_rows':old['imports'],'reused_prior_evidence_rows':old['evidence'],'preserved_prior_qualifications':preserved,'additional_objects':rows,'current_qualifications':qualifications,'foundation':old['foundation'],'runtime':old['runtime'],'counts':{'supplier_union_with_two_results':84,'intersection_with_previous_standalones':28,'accepted63_base_members':7,'additional_standalone_modules':49,'prior_standalone_modules':98,'combined_standalone_modules':147,'prior_saved_successful_stages':294,'additional_saved_successful_stages':147,'combined_saved_successful_stages':441,'current_base_inputs_including_full151_result':177,'combined_native_inputs_if_restored':226,'standalone_intersection_with_current_base':98,'separately_pinned_new_stage_resource_receipts':81,'new_stages_without_separate_historical_resource_pin':66},'checks':checks,'passed':len(checks),'failed':0,'new_source_body_recoveries':0,'new_LF_qualifications':[],'new_native_invocations':0,'native_reruns':0,'source_checker_reruns':0,'new_original_provider_calls':0,'accepted_pool_change':0,'full_consumer_compiled':False,'P196':'UNDECIDED','qualifications':['All98 old object/import/evidence rows are copied literally from the current Root-bound registry; no old checker or stage was repeated.','All49 additional original receipts and147 selected saved successful stages are retained. Qualified Cap marker audit and Uniform repaired streaming audit remain explicitly distinguished.','Historical failures, costs, proof-term audit repair and source-time pending labels are preserved in the original receipts and attached provenance.','No new native acceptance is granted by this DATA-only handoff.','The66 historical stages without separate resource-pin fields retain their original limits/command/affinity records; no new measured-resource assertion is inferred.']}
put('CHECKED_SUPPLIER_INCREMENT.json',result)
put('FINAL_HANDOFF.json',{'schema':1,'status':result['status'],'increment':{'path':str(R/'CHECKED_SUPPLIER_INCREMENT.json'),**fp(R/'CHECKED_SUPPLIER_INCREMENT.json')},'counts':result['counts'],'passed':len(checks),'failed':0,'current_source':result['consumer'],'native_reruns':0,'source_checker_reruns':0})
print(json.dumps({'status':result['status'],'increment':fp(R/'CHECKED_SUPPLIER_INCREMENT.json'),'checks':len(checks),'counts':result['counts'],'historical_audit_qualifications':[{ 'module':r['module'],'kinds':[q['classification']for q in r['existing_qualifications']]}for r in rows if r['existing_qualifications']]},indent=2))
