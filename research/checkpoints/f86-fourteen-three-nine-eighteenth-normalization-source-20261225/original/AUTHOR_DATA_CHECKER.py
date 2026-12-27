"""Pure DATA/string/hash verification of this source packet. No project execution."""
from pathlib import Path
import hashlib,json,re,sys
def fingerprint(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def verify(files):
 checks=[];seen=set()
 def ck(name,ok):
  assert name not in seen,name;seen.add(name);checks.append({'name':name,'pass':bool(ok)})
 def eq(name,a,b):ck(name,a==b)
 def J(n):return json.loads(files[n])
 def F(n):return fingerprint(files[n])
 def same(pin,row):return all(pin[k]==row[k] for k in pin)
 recipe=J('AUTHOR_DATA_INPUT_RECIPE.json');types=J('PUBLIC_TYPES.json');scope=J('SOURCE_SCOPE.json');closure=J('EXACT_SOURCE_CLOSURE.json')
 s=files[types['source']['file']].decode();a=files[types['audit']['file']].decode();prior=J('prior/PUBLIC_TYPES.json')
 eq('ordered_real_recipe',list(files),recipe['paths']);eq('recipe_code_only',recipe['evaluate_only'],['AUTHOR_DATA_CHECKER.py'])
 ck('no_project_evaluation',recipe['project_execution'] is False and recipe['model_execution'] is False)
 eq('SHA256_empty',fingerprint(b'')['sha256'],'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855')
 eq('SHA256_abc',fingerprint(b'abc')['sha256'],'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad')
 ck('source_identity',same(F(types['source']['file']),types['source']));ck('audit_identity',same(F(types['audit']['file']),types['audit']))
 endpoint=types['endpoint'].split('.')[-1]
 actual_type=s.split('theorem '+endpoint,1)[1].split(' := by\n',1)[0]
 audit_type=a.split('\nexample',1)[1].split(' := by\n',1)[0]
 eq('complete_source_type',actual_type,types['complete_source_type']);eq('complete_literal_audit_type',audit_type,types['complete_literal_audit_type'])
 eq('retained_prior_source_type',types['prior_complete_source_type'],prior['complete_source_type']);eq('retained_prior_literal_type',types['prior_complete_literal_audit_type'],prior['complete_literal_audit_type'])
 marker='    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →\n'
 ph,pb=prior['complete_source_type'].split(marker);ah,ab=prior['complete_literal_audit_type'].split(marker)
 eq('exact_old_source_wrapping',actual_type,ph+marker+'    (\n'+pb+'\n    ) ∧\n'+types['new_appendix'])
 eq('exact_old_literal_wrapping',audit_type,ah+marker+'    (\n'+ab+'\n    ) ∧\n'+types['new_appendix'])
 params=re.findall(r'\((\w+)\s*:',ph.split('    columnSum d L 4 = 9')[0]);eq('exact_original_binder_names',params,['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree'])
 eq('original_17_14_5',[types['original_binders'],types['original_premises'],types['conclusion_implications']],[17,14,5]);eq('new_public_premises',scope['new_public_premises'],0)
 ck('prior_entire_conclusion_retained',scope['full_prior_conclusion_preserved'] and pb in actual_type and ab in audit_type)
 eq('source_import',[x for x in re.findall(r'^import (\S+)',s,re.M)],[prior['module']]);eq('literal_audit_import',re.findall(r'^import (\S+)',a,re.M),[types['module']])
 ck('literal_audit_existing_binders_not_reintroduced','\n  intro t ht d L' not in a)
 ck('source_print_contract','\n#print axioms '+endpoint+'\n' in s);ck('audit_print_contract','\n#print axioms '+types['endpoint']+'\n' in a)
 for bad in ['sorry','admit','native_decide','run_tac','unsafe','axiom']:
  text=re.sub(r'^#print axioms.*$','',s,flags=re.M);ck('no_forbidden_proof_token:'+bad,re.search(r'\b'+bad+r'\b',text) is None)
 for option in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 1024','set_option maxHeartbeats 8000000']:
  ck('source_option:'+option,option in s);ck('audit_option:'+option,option in a)
 copies=J('EXACT_COPIES.json')['copies'];eq('thirty_exact_private_copies',len(copies),30)
 for row in copies:
  body=files[row['provider_file']][row['provider_start_utf8']:row['provider_end_utf8']]
  cur=files[types['source']['file']][row['current_start_utf8']:row['current_end_utf8']]
  eq('exact_private_copy:'+row['name'],cur,body);ck('copy_identity:'+row['name'],same(fingerprint(body),row['identity']));ck('private_copy_provenance:'+row['name'],body.startswith(('private theorem '+row['name']).encode()) and row['private_copy_is_new_proof_text'] is True)
 apis=J('API_BINDINGS.json');eq('eleven_actual_APIs',len(apis['headers']),11)
 for row in apis['headers']:
  b=files[row['provider_file']];h=row['header'].encode();start=row['provider_utf8_start']
  ck('API_provider_body:'+row['name'],same(fingerprint(b),row['provider_identity']));eq('API_exact_header:'+row['name'],b[start:start+len(h)],h);ck('API_header_identity:'+row['name'],same(fingerprint(h),row['header_identity']))
 headers=J('DECLARATION_HEADERS.json')['headers'];eq('complete35_headers',len(headers),35);eq('private34_public1',[sum(r['private'] for r in headers),sum(not r['private'] for r in headers)],[34,1])
 for r in headers:
  h=r['header'].encode();eq('current_exact_header:'+r['name'],files[types['source']['file']][r['utf8_start']:r['utf8_start']+len(h)],h);ck('current_header_identity:'+r['name'],same(fingerprint(h),r['identity']))
 comp=J('SOURCE_COMPOSITION.json');eq('four_new_private_lemmas',comp['new_private_declarations'],['incoming_eighteenth_lower','eighteenth_seven_scalar','eighteenth_eight_scalar','future_eighteenth_filter']);eq('one_new_full_endpoint',comp['new_public_declarations'],[types['endpoint']])
 for point in ['hP17cases','hLower18','hP18','hHigh19','hW20','hLower19','hFuture.1 hQ17seven','hFuture.2 hQ17eight','hTzero','hU19','hT19','hUh19']:
  ck('physical_join_text:'+point,point in s)
 ck('same_canonical_P_witness','actual_incoming_three_seed t ht d L hcan' in s and 'incoming_eighteenth_lower (columnSum p W) (columnSum d L) W' in s)
 ck('same_canonical_future_rows','actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal' in s)
 ck('correct_future_width','let B := nextColumns q L\n  let C := nextColumns B (L + 1)' in s)
 ck('future_cut18_orientation','carry B ((L + 1) - 18)' in s and 'carry C ((L + 1) - 18)' in s)
 ck('future_cut19_orientation','carry B ((L + 1) - 19)' in s and 'carry C ((L + 1) - 19)' in s)
 ck('internal_boundary_width','have hW19 : W = 19 := by omega' in s and 'hP.2.2.2.1 1 (by omega)' in s and 'have hL21 : 21 ≤ L := by omega' in s)
 ck('no_new_finite_enumeration','List.range' not in files['author/NewHelpers.lean.part'].decode() and 'interval_cases' not in s)
 oldclosure=J('prior/EXACT_SOURCE_CLOSURE.json');eq('unchanged_54_acceptance_records',closure['accepted_records'],oldclosure['accepted_records']);eq('unchanged_accepted_graph',closure['accepted_graph'],oldclosure['accepted_graph'])
 eq('exact_single_import_graph_extension',closure['graph'],oldclosure['graph']+[[types['module'],[prior['module']]]]);eq('exact_topological_extension',closure['topological_order'],oldclosure['topological_order']+[types['module']])
 graph=dict(closure['graph']);order={n:i for i,n in enumerate(closure['topological_order'])};eq('54_plus4_plus1',[closure['accepted_inputs'],closure['pending_dependencies'],closure['new_modules'],closure['total_nodes']],[54,4,1,59])
 eq('59_unique_nodes',len(graph),59);eq('96_project_edges',sum(sum(x.startswith('P196.') for x in ims) for ims in graph.values()),96);eq('5_Std_edges',sum(sum(x.startswith('Std') for x in ims) for ims in graph.values()),5)
 for name,ims in closure['graph']:
  ck('graph_node_unique:'+name,name in order)
  for imp in ims:ck('topological_import:'+name+'->'+imp,not imp.startswith('P196.') or imp in order and order[imp]<order[name])
 eq('whole_original_provider_records',J('INPUT_BINDINGS.json')['accepted_records'],J('prior/INPUT_BINDINGS.json')['accepted_records'])
 for i,r in enumerate(closure['accepted_records']):eq('unchanged_actual_record:'+str(i),r,oldclosure['accepted_records'][i])
 pending=J('PENDING_DEPENDENCIES.json');eq('four_pending_objects',pending['count'],4);eq('new_target_object_null',pending['new_target']['object'],None)
 for i,r in enumerate(pending['pending']):
  ck('pending_source_body:'+str(i),r['source_file'] in files and same(F(r['source_file']),r['source']));ck('pending_audit_body:'+str(i),r['audit_file'] in files and same(F(r['audit_file']),r['audit']));ck('pending_no_invented_object:'+str(i),r.get('object',r.get('object_in_this_packet')) is None)
 review=J('prior_review/INDEPENDENT_SOURCE_REVIEW.json');ck('genuine_Seventeenth_source_review',review['schema']==1 and review['status']=='PASS_UNCOMPILED' and review['candidate']['commit']=='3d7608206cec5c4989f445c2ad6d47128b332f78')
 eq('genuine_Seventeenth_review_source_type',review['complete_source_type'],prior['complete_source_type']);eq('genuine_Seventeenth_review_literal_type',review['complete_literal_audit_type'],prior['complete_literal_audit_type']);eq('genuine_Seventeenth_exact_scope',review['exact_source_scope'],{'new_modules':1,'endpoints':1})
 ck('genuine_exact_43398_body',F('prior_review/INDEPENDENT_SOURCE_REVIEW.json')['bytes']==43398 and F('prior_review/INDEPENDENT_SOURCE_REVIEW.json')['sha256']=='dacbb267b54b52b953e27352eca09cabc94c72d8be1a1a90b187b10153eee0e9')
 transport=J('PRIOR_REVIEW_TRANSPORT_QUALIFICATION.json');x=files[transport['historical_body']['file']];y=files[transport['genuine_original']['file']];eq('honest_one_terminal_LF',x,y+b'\n');eq('same_prior_review_JSON',json.loads(x),json.loads(y))
 for r in J('authority/PRIOR_COMPLETE_BINDINGS.json')['rows']:ck('whole_prior_body:'+r['file'],same(F('prior/'+r['file']),r))
 for r in J('authority/Seventeenth_ROOT_PUBLICATION_READBACK.json')['readbacks']:ck('whole_genuine_review_body:'+r['path'],all(F('prior_review/'+r['path'])[k]==r[k] for k in ['bytes','sha256','git_blob_sha1']))
 for r in J('EARLY_SOURCE_READBACK.json')['readbacks']:ck('five_early_body_unchanged:'+r['path'],same(F(r['path']),r))
 bind=J('BODY_BINDINGS.json');manifest=J('SOURCE_MANIFEST.json');eq('manifest_bindings_same_core_rows',[r for r in manifest['rows'] if r['file'] not in ['BODY_BINDINGS.json','AUTHOR_DATA_CHECKS.json']],bind['rows']);eq('map_exclusions',bind['excluded'],['BODY_BINDINGS.json','SOURCE_MANIFEST.json','AUTHOR_DATA_CHECKS.json']);eq('manifest_only_self_exclusion',manifest['excluded'],['SOURCE_MANIFEST.json']);eq('complete_manifest_paths',sorted(r['file'] for r in manifest['rows']),sorted([n for n in files if n!='SOURCE_MANIFEST.json']+['AUTHOR_DATA_CHECKS.json']));ck('manifest_current_bindings',same(F('BODY_BINDINGS.json'),next(r for r in manifest['rows'] if r['file']=='BODY_BINDINGS.json')))
 eq('complete_map_path_set',sorted(r['file'] for r in bind['rows']),sorted(n for n in files if n not in bind['excluded']))
 for row in bind['rows']:
  ck('complete_current_body:'+row['file'],same(F(row['file']),row));ck('current_regular_mode:'+row['file'],row['mode']=='100644')
 claim=J('SOURCE_OWNERSHIP.json')['task'];ck('genuine_source_ownership',claim['taskId']=='p196-r64-fourteen-three-nine-eighteenth-source' and claim['owner']=='bowen' and claim['agentNumber']==64 and claim['fence']==1 and claim['updatedAt']==1798329563020 and claim['expiresAt']==1798330463020)
 ck('no_claim_of_live_lease',recipe['frozen_claim_is_not_live_check'] is True)
 for n in ['model_executions','native_executions','original_acquisitions','ref_mutations']:eq('execution_zero:'+n,scope[n],0)
 ck('current_final_source_only',J('FINAL_STATUS.json')['status']=='COMPLETE_SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_REVIEW' and J('FINAL_STATUS.json')['native_acceptance'] is None and scope['current_source_review'] is None)
 failed=[r for r in checks if not r['pass']]
 return {'schema':1,'status':'PASS_SOURCE_ONLY_DATA' if not failed else 'FAIL_SOURCE_ONLY_DATA','check_count':len(checks),'checks':checks,'failed':failed,'qualification':'Pure text/hash/graph/type/provenance checks only; no Lean, model, native, controller, helper or provider execution. Not independent review or compiled theorem acceptance.'}
if __name__=='__main__':
 packet=Path(sys.argv[1]);output=Path(sys.argv[2]);recipe=json.loads((packet/'AUTHOR_DATA_INPUT_RECIPE.json').read_text());files={n:(packet/n).read_bytes() for n in recipe['paths']};result=verify(files);output.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n');print(json.dumps({'status':result['status'],'checks':result['check_count'],'failed':result['failed']}));sys.exit(bool(result['failed']))
