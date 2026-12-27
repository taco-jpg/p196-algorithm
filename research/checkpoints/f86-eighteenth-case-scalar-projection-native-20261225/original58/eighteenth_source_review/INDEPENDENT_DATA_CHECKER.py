#!/usr/bin/env python3
"""Independent current Eighteenth source DATA, with exact earlier whole-reading reuse.
Only local regular-file reads, hashes, JSON, strings and graphs. No mathematical
enumeration, Lean, controller, helper, subprocess, network, native or ref action.
"""
from pathlib import Path
import hashlib,json,re,sys

COMMIT='725d5ddd1cad3c1553a2a5fb36d4d4c069a438ad'
TREE='46cf2183ce728ec88424f2ea7dcddb68c65401ae'
PACKET='b4ad3c77942849ff4be8c8ff93ab65f4c640a23e'
PARENTS=['49c66fa9e6c084765de52b7c2507eb26c0e3f5bd','a7df426dae7cec5c0927c61b0e06ada2658e9935']
PREFIX='research/checkpoints/f86-eighteenth-carry-modulo-source-20261225'
INSERTION='  have hMod17 : (8 + carry P (W - 17)) % 10 = 8 + carry P (W - 17) :=\n    Nat.mod_eq_of_lt (by omega)\n  rw [hMod17] at emit17\n'
KEYS=('bytes','sha256','git_blob_sha1','mode')
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def enc(v):return (json.dumps(v,ensure_ascii=False,indent=2)+'\n').encode()
def treehash(rows):
 b=b''.join((('40000' if r['type']=='tree' else r['mode'])+' '+r['path']).encode()+b'\0'+bytes.fromhex(r['sha']) for r in sorted(rows,key=lambda r:(r['path']+('/' if r['type']=='tree' else '')).encode()))
 return hashlib.sha1(b'tree '+str(len(b)).encode()+b'\0'+b).hexdigest()
def declarations(s,author=False):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def)\s+(\w+)',s));out={}
 for i,m in enumerate(ms):
  t=s[m.start():ms[i+1].start() if i+1<len(ms) else len(s)];n=t.index(':=') if author else t.find(' := by')
  if n<0:n=t.index(' :=')
  out[m.group(1)]={'header':t[:n],'body':t[n:],'complete':t}
 return out
def verify(root):
 checks=[]
 def check(n,v):checks.append({'name':n,'passed':bool(v)})
 def read(n):
  p=root/n
  if not p.is_file() or p.is_symlink():raise ValueError('required regular input '+n)
  return p.read_bytes()
 def js(n):return json.loads(read(n))
 def cur(n):return read('input/current/'+n)
 def cj(n):return json.loads(cur(n))
 recipe=js('DATA_INPUT_RECIPE.json')
 for row in recipe['files']:check('whole_current_review_input:'+row['file'],fp(read(row['file']))=={k:row[k] for k in KEYS})
 raw=js('CURRENT_RAW.json');rows=js('LOCAL_CURRENT_ROWS.json');actual={r['path']:r for r in raw['packet']['tree'] if r['type']=='blob'}
 check('exact_current_commit_tree_parents',raw['commit']['sha']==COMMIT and raw['commit']['tree']['sha']==TREE and [x['sha'] for x in raw['commit']['parents']]==PARENTS)
 check('exact14_current_files_and_packet',raw['packet']['sha']==PACKET and raw['packet']['truncated'] is False and len(actual)==14 and set(actual)=={x['path'] for x in rows})
 for row in rows:
  a=actual[row['path']];check('current_Git_identity:'+row['path'],(a['sha'],a['size'],a['mode'])==(row['git_blob_sha1'],row['bytes'],row['mode']) and fp(cur(row['path']))=={k:row[k] for k in KEYS})
 dirs={}
 for r in raw['packet']['tree']:
  d,_,n=r['path'].rpartition('/');dirs.setdefault(d,[]).append({**r,'path':n})
 check('recomputed_current_packet',treehash(dirs[''])==PACKET)
 for row in raw['packet']['tree']:
  if row['type']=='tree':check('recomputed_nested_tree:'+row['path'],treehash(dirs[row['path']])==row['sha'])
 parts=['research','checkpoints',PREFIX.split('/')[-1]]
 for i,t in enumerate(raw['spine']):
  check('raw_path_spine_hash:'+str(i),treehash(t['tree'])==t['sha'])
  check('raw_path_spine_link:'+str(i),next(x['sha'] for x in t['tree'] if x['path']==parts[i])==(raw['spine'][i+1]['sha'] if i<2 else PACKET))
 check('raw_top_tree_exact',raw['spine'][0]['sha']==TREE)
 c=raw['compare'];check('exact14_added_paths',c['base']==PARENTS[0] and c['head']==COMMIT and len(c['files'])==14 and all(r['status']=='added' for r in c['files']) and {r['filename'] for r in c['files']}=={PREFIX+'/'+x for x in actual})
 remote=js('WHOLE_CURRENT_READBACK.json')['rows'];check('all14_fresh_whole_remote_reads',len(remote)==14 and all(x['whole'] and x['passed'] for x in remote))

 spec=cj('REPAIR_SPEC.json');old=cur('original/Source.lean.txt').decode();new=cur(spec['source_file']).decode();audit=cur('FullTypeAudit.lean.txt').decode()
 check('exact_original_source',fp(old)==spec['original_source'] and fp(old)['sha256']=='5755524bd13d6a945a3c8908436fc400f830c792358db39f8ccfeccae9114122')
 check('exact_current_source',fp(new)==spec['current_source'] and fp(new)['sha256']=='8ff950cea888afc19ab3f250b41698bc96eaccaf62a263b4b0206cc8dc0a697f')
 check('complete_literal_audit_exact',fp(audit)==spec['audit'] and cur('FullTypeAudit.lean.txt')==cur('original/FullTypeAudit.lean.txt'))
 check('exact126_byte_insertion',spec['insertion']==INSERTION and len(INSERTION.encode())==126 and len(new.encode())==len(old.encode())+126)
 a,b=declarations(old),declarations(new);check('all35_declarations_same_order',len(a)==len(b)==35 and list(a)==list(b))
 for name in a:
  check('unchanged_complete_header:'+name,a[name]['header']==b[name]['header'])
  if name!='incoming_nine_bound':check('unchanged_complete_other_body:'+name,a[name]['body']==b[name]['body'])
 before,after=a['incoming_nine_bound']['body'],b['incoming_nine_bound']['body']
 check('exact_private_forward',before.count(spec['anchor'])==1 and after==before.replace(spec['anchor'],INSERTION+spec['anchor'],1))
 check('exact_whole_inverse',new.count(INSERTION)==1 and new.replace(INSERTION,'',1)==old)
 check('existing_same_P_carry_bound','have bit17 := row_bit P W (W - 17) hP (Nat.sub_le W 17)' in before and before.index('have bit17')<before.index('have emit17'))
 check('existing_actual_emission_normalized','have emit17 : U 17 = P 17 % 10 + (8 + carry P (W - 17)) % 10 := by' in before)
 check('rewrite_before_unchanged_split',after.index(INSERTION)<after.index('have hP17 : P 17 = 1 ∨ P 17 = 10'))
 check('same_original_predecessor_argument','(hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)' in b['incoming_nine_bound']['header'])
 check('no_added_hypothesis_or_escape',not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',new) and a['incoming_nine_bound']['header']==b['incoming_nine_bound']['header'])
 check('exact_imports_and_options',re.findall(r'(?m)^(?:import|set_option)[^\n]*',new)==re.findall(r'(?m)^(?:import|set_option)[^\n]*',old))

 prior_types=js('input/prior_reading/CURRENT_PUBLIC_TYPES.json');prior_report=js('input/prior_reading/INDEPENDENT_DATA_REPORT.json');prior_bindings=js('input/prior_reading/COMPLETE_REVIEW_BINDINGS.json');prior_recipe=js('input/prior_reading/INDEPENDENT_INPUT_RECIPE.json')
 check('earlier_whole_reading_source_and_audit_join',prior_report['source']==fp(old) and prior_report['audit']==fp(audit) and prior_types['source']['sha256']==fp(old)['sha256'])
 check('earlier1603_DATA_result_explicitly_reused',prior_report['check_count']==1603 and prior_report['failed']==0 and len(prior_report['checks'])==1603 and all(x['passed'] for x in prior_report['checks']))
 check('earlier828_author_result_explicitly_reused',prior_report['author_report_reproduced_exactly']['bytes']==94678 and prior_report['qualification'].startswith('DATA identities'))
 check('old_packet_was_blocked_not_approved',prior_bindings['source_approval'] is None and prior_bindings['native_acceptance'] is None and 'BLOCKER' in prior_bindings['status'])
 reused=js('REUSED_COMPLETE_BODY_BINDINGS.json');check('exact80_prior_complete_body_reuses',reused['count']==len(reused['rows'])==80 and len(prior_recipe['whole_candidate_files'])==80)
 oldrows={r['path']:r for r in prior_bindings['actual_current_git_rows']}
 for r,p in zip(reused['rows'],prior_recipe['whole_candidate_files']):
  check('exact_reused_complete_body_binding:'+r['path'],r['path']==p['file'] and {k:r[k] for k in KEYS}=={k:p[k] for k in KEYS} and (oldrows[r['path']]['sha'],oldrows[r['path']]['size'])==(r['git_blob_sha1'],r['bytes']) and r['fresh_remote_read_this_delta'] is False)
 endpoint=spec['endpoint'].split('.')[-1];marker='theorem '+endpoint
 full=new.split(marker,1)[1].split(' := by',1)[0];literal=audit.split('\nexample',1)[1].split(' := by',1)[0]
 check('entire_public_proof_suffix_unchanged',new[new.index(marker):]==old[old.index(marker):])
 check('complete_source_type_exact_initial_LF',full==prior_types['complete_source_type'] and full.startswith('\n'))
 check('complete_literal_type_exact_initial_LF',literal==prior_types['complete_literal_audit_type'] and literal.startswith('\n'))
 check('full_original17_14_five_no_new_premises',(spec['original_binders'],spec['original_premises'],spec['conclusion_implications'])==(17,14,5) and type(spec['additional_public_premises']) is list and spec['additional_public_premises']==[])
 check('entire_prior_conclusion_first_conjunct','refine ⟨hOld, ?_⟩' in b[endpoint]['body'] and prior_types['new_appendix'] in full)
 check('exact_original_endpoint_audit_application','t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree' in audit)
 for anchor in prior_recipe['reviewed_mathematical_anchors']:
  check('complete_prior_mathematical_join_preserved:'+anchor['label'],anchor['text'] in b[anchor['declaration']]['complete'])
 transport=cj('history/PUBLIC_TYPE_TRANSPORT_CORRECTION.json');check('preserved_author_transport_error',cur('history/INITIAL_PUBLIC_SOURCE_TYPE.lean.txt')==cur('PUBLIC_SOURCE_TYPE.lean.txt')+b'\n' and cj('history/INITIAL_AUTHOR_DATA_CHECKS.json')['failed']>0 and bool(transport))

 supplier=js('input/current_supplier/INDEPENDENT_SOURCE_REVIEW.json');sspec=js('input/current_supplier/REPAIR_SPEC.json');snew=read('input/current_supplier/'+sspec['source_file']).decode();sdecl=declarations(snew)
 check('genuine_current_supplier30a_source_only',supplier['schema']==1 and supplier['status']=='PASS_UNCOMPILED' and supplier['candidate']['commit']==PARENTS[1] and supplier['exact_source_scope']=={'new_modules':1,'endpoints':1})
 check('complete_supplier_source_and_audit',fp(snew)=={k:supplier['source'][k] for k in KEYS} and fp(read('input/current_supplier/FullTypeAudit.lean.txt'))=={k:supplier['audit'][k] for k in KEYS})
 check('same_corrected_private_body_byte_exact',b['incoming_nine_bound']['complete']==sdecl['incoming_nine_bound']['complete'])
 check('supplier_modification_and_lemma_identical',sspec['insertion']==INSERTION and sspec['shared_private_body']['insertion']==INSERTION)
 check('supplier_full_old_conclusion_preserved',supplier['complete_source_type']==prior_types['prior_complete_source_type'] and supplier['complete_literal_audit_type']==prior_types['prior_complete_literal_audit_type'])
 check('supplier_current278_result',supplier['static_verification']['check_count']==278 and supplier['static_verification']['failed']==0 and js('input/current_supplier/INDEPENDENT_DATA_REPORT.json')['failed']==0)
 check('supplier_not_native_accepted',supplier['native_acceptance'] is None and supplier['new_object'] is None and supplier['control_approval'] is False)

 run=js('input/actual_failure/OriginalRun.json');log=cur('original/compile.log').decode();binding=js('input/prior_reading/AUTHENTICATED_FAILURE_BINDING.json')
 check('actual_original_failure_only_Seventeenth',spec['observed_failure_applies_directly_to_this_module'] is False and spec['shared_private_body_failure'] is True and spec['actual_failed_run']==52044631773 and spec['actual_failed_job']==160921217986)
 check('actual_complete_failed_diagnostic',fp(log)==spec['original_compile_log'] and log.count(':1134:31: error: omega could not prove the goal:')==2 and log.count('d := ↑(8 + carry P (W - 17)) / 10')==2)
 check('actual_failed_source_pool_preserved',run['source_commit']==spec['original_native_head']=='05889c54e74681e5a4af70b8d2ae9a3ee31bc15e' and run['scope']=={'accepted_inputs':57,'new_modules':1,'new_endpoints':1,'native_stages':3})
 check('actual_no_new_acceptance_after_failure',run['status']=='failed' and len(run['stages'])==run['native_processes_started']==1 and run['stages'][0]['returncode']==1 and run['stages'][0]['log_sha256']==fp(log)['sha256'] and run['stages'][0]['postcheck']['new_object_hashes']=={} and run['targets']==[])
 check('Eighteenth_never_executed',spec['native_acceptance'] is False and spec['control_approval'] is False and all(x['module']!=spec['module'] for x in run['stages']))

 accepted=js('input/current_context/accepted_imports.json');context=js('input/current_context/EXACT_SOURCE_CLOSURE.json');oldcontext=js('input/prior_source/EXACT_SOURCE_CLOSURE.json');scope=js('input/prior_source/SOURCE_SCOPE.json');admission=js('input/current_context/ROOT_NATIVE_ACCEPTANCE.json')
 imports=accepted['imports'];graph=dict(context['graph']);graph[spec['module']]=re.findall(r'(?m)^import\s+(\S+)',new)
 check('current57_pool_bound_to_actual',len(imports)==len({r['module'] for r in imports})==57 and set(context['accepted_graph'])=={r['module'] for r in imports} and run['source_graph']==context['graph'])
 for row in imports:
  check('accepted_actual_graph:'+row['module'],row['imports']==context['accepted_graph'][row['module']])
  check('accepted_actual_object:'+row['module'],run['accepted_import_snapshot'][row['module'].replace('.','/')+'.olean']==row['object']['sha256'])
 check('current_graph59_96_5',len(graph)==59 and sum(x in graph for v in graph.values() for x in v)==96 and sum(x not in graph for v in graph.values() for x in v)==5)
 check('same_historical_graph_topology',isinstance(oldcontext['graph'],list) and len(dict(oldcontext['graph']))==len(oldcontext['graph']) and graph==dict(oldcontext['graph']))
 check('pending_supplier_and_target_only',set(graph)-set(context['accepted_graph'])=={sspec['module'],spec['module']} and graph[spec['module']]==[sspec['module']])
 check('historical54_plus4_labels_exact',oldcontext['accepted_inputs']==54 and oldcontext['pending_dependencies']==4 and scope['scope']['accepted_inputs']==54 and scope['scope']['pending_dependencies']==4 and scope['current_source_review'] is None)
 check('current57_admission_separately_joined',admission['accepted_inputs_before']==56 and admission['branch_closure_count_after']==57 and admission['accepted_modules']==admission['accepted_endpoints']==1)
 check('no_old_accepted_proof_reexecution',accepted['old_source_compilations']==accepted['old_replays']==0)

 auth=cj('AUTHOR_DATA_CHECKS.json');translated=[]
 def ach(n,v):translated.append({'name':n,'passed':bool(v)})
 x,y=declarations(old,True),declarations(new,True)
 ach('original immutable source',fp(old)==spec['original_source']);ach('current immutable source',fp(new)==spec['current_source']);ach('unchanged whole literal audit',cur('FullTypeAudit.lean.txt')==cur('original/FullTypeAudit.lean.txt') and fp(audit)==spec['audit']);ach('same declaration names and order',list(x)==list(y))
 for n in x:
  ach('unchanged header:'+n,x[n]['header']==y[n]['header'])
  if n!='incoming_nine_bound':ach('unchanged other body:'+n,x[n]['body']==y[n]['body'])
 bef,aft=x['incoming_nine_bound']['body'],y['incoming_nine_bound']['body']
 ach('exact private insertion',bef.count(spec['anchor'])==1 and aft==bef.replace(spec['anchor'],INSERTION+spec['anchor'],1));ach('exact whole-source inverse',new.count(INSERTION)==1 and new.replace(INSERTION,'',1)==old);ach('existing carry bit17 bound','have bit17 := row_bit P W (W - 17) hP (Nat.sub_le W 17)' in bef);ach('entire public suffix unchanged',old[old.index('theorem actual196_'):]==new[new.index('theorem actual196_'):]);ach('public source type exact',cur('PUBLIC_SOURCE_TYPE.lean.txt').decode()==x[endpoint]['header']);ach('no sorry admit axiom tokens',not re.search(r'\b(sorry|admit|axiom)\b',new));ach('original complete error exact',fp(cur('original/compile.log'))==spec['original_compile_log']);ach('original public dimensions retained',spec['original_binders']==17 and spec['original_premises']==14 and spec['conclusion_implications']==5 and spec['additional_public_premises']==[])
 check('all81_structural_author_records_exact',len(translated)==81 and translated==auth['records'][:-2] and all(r['passed'] for r in translated))
 check('saved83_author_records_authenticated',auth['checks']==83 and auth['failed']==0 and len(auth['records'])==83 and [r['name'] for r in auth['records'][-2:]]==['exact residual arithmetic models','carry-bit modulo reduction'])
 failed=[r for r in checks if not r['passed']]
 return {'schema':1,'status':'PASS_INDEPENDENT_SOURCE_DATA' if not failed else 'FAIL_INDEPENDENT_SOURCE_DATA','candidate':COMMIT,'check_count':len(checks),'failed':len(failed),'checks':checks,'source':fp(new),'audit':fp(audit),'full_type':full,'full_literal_type':literal,'public_telescope':full[:full.index(' :\n')],'current_source_graph':graph,'current_accepted_inputs':57,'current_pending_dependencies':1,'new_modules':1,'total_nodes':59,'project_edges':96,'standard_edges':5,'saved_author_records':83,'structural_author_records_reproduced':translated,'author_enumeration_records_not_rerun':2,'prior_1603_and828_results_reused':True,'prior_whole_bodies_reused':80,'execution':{'Lean':0,'controller':0,'project_helper':0,'model':0,'original_acquisition':0,'ref_action':0}}
if __name__=='__main__':
 r=verify(Path(sys.argv[1]));Path(sys.argv[2]).write_bytes(enc(r));print(json.dumps({'checks':r['check_count'],'failed':r['failed'],'failed_names':[x['name'] for x in r['checks'] if not x['passed']]}));raise SystemExit(1 if r['failed'] else 0)
