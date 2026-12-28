from pathlib import Path
import json,hashlib
B=Path(__file__).resolve().parent
def fp(x):
 b=x.encode() if isinstance(x,str) else x
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def j(p):return json.loads((B/p).read_text())
records=[]
def check(n,v):
 records.append({'name':n,'pass':bool(v)})
 if not v:raise AssertionError(n)
e=j('CANDIDATE_GIT_EVIDENCE.json');rb=j('author_readback/SOURCE_READBACK.json');rbe=j('AUTHOR_READBACK_GIT_EVIDENCE.json')
d=j('INDEPENDENT_DATA_REPORT.json');a=j('candidate/AUTHOR_DATA_REPORT.json');au=j('candidate/SOURCE_AUTHORITY.json');scope=j('candidate/SOURCE_SCOPE.json');cl=j('candidate/EXACT_SOURCE_CLOSURE.json');app=j('candidate/ACTUAL49_APPLICATION.json');ex=j('candidate/EXPANDED_RESULT_BINDINGS.json');parts=j('candidate/BUILD_PARTS.json');co=j('candidate/PUBLIC_COMPOSITION.json')
check('candidate exact immutable commit',e['candidate']['commit']=='bc523b5e1b1e94dfd410777db299b6dd8febb8da')
check('candidate raw tree and sole actual parent',e['raw']['tree']==e['candidate']['tree'] and e['raw']['parents']==['d0db4c3a32ac15e3540413cbc28768774e7365b1'])
for row in e['rows']:
 pin=fp((B/'candidate'/row['path']).read_bytes());actual=next(x for x in e['actual_rows'] if x['path']==row['path'])
 check('current whole body and actual Git '+row['path'],all(row[k]==v for k,v in pin.items()) and all(actual[k]==pin[k] for k in ['bytes','mode','git_blob_sha1']))
check('exact thirty-eight additions only',len(e['rows'])==len(e['actual_rows'])==len(e['exact_additions'])==38 and all(x['status']=='added' and x['path'].startswith(e['candidate']['root']+'/') for x in e['exact_additions']))
check('nine fresh reviewer whole remote reads',len(e['whole_reads'])==9 and all(x['verified'] for x in e['whole_reads']))
check('author complete readback exact current candidate',rb['candidate']['commit']==e['candidate']['commit'] and rb['candidate']['whole_tree']==e['candidate']['tree'] and rb['candidate']['packet_tree']==e['candidate']['packet_tree'] and rb['candidate']['root']==e['candidate']['root'])
check('author all thirty-eight whole identities',rb['whole_body_coverage']['fresh_complete_remote_reads']==38 and rb['whole_body_coverage']['identity_only_reuses']==0 and len(rb['whole_body_coverage']['rows'])==38 and all(x['whole_body_equal'] for x in rb['whole_body_coverage']['rows']))
check('author and reviewer exact current row set',{(x['path'],x['git_blob_sha1'],x['bytes']) for x in rb['whole_body_coverage']['rows']}=={(x['path'],x['git_blob_sha1'],x['bytes']) for x in e['rows']})
check('author source-only native flags',rb['full_source_compiled'] is False and rb['native_acceptance'] is False and rb['new_object'] is None and rb['control_approval'] is False)
check('author sidecar actual raw and two additions',rbe['commit']=='146627920cf02dc3e5644caeff3427b8f58aea14' and rbe['raw']['parents']==[e['candidate']['commit']] and len(rbe['delta'])==2 and all(x['status']=='added' for x in rbe['delta']))
for row in rbe['rows']:check('own complete author sidecar body '+row['path'],all(fp((B/'author_readback'/row['path']).read_bytes())[k]==row[k] for k in ['bytes','sha256','git_blob_sha1','mode']))
check('current independent one complete structural report',d['check_count']==138 and d['failed']==0 and len(d['records'])==138 and all(x['pass_'] for x in d['records']))
check('current author168 authenticated without reexecution',a['checks']==a['passed']==len(a['records'])==168 and a['failed']==0 and all(x['pass'] for x in a['records']))
check('author report exact readback binding',fp((B/'candidate/AUTHOR_DATA_REPORT.json').read_bytes())==rb['data']['report'])
check('new source and audit authority exact',all(au['new_source'][k]==d['source'][k] and au['new_audit'][k]==d['audit'][k] for k in ['bytes','sha256','git_blob_sha1','mode']))
check('parent authority exact prior genuine',au['parent']['review_commit']=='694462cf74ab295307c8012a813a2105a721cb8b' and au['parent']['readback_commit']=='aaa5b4e7d71e20863614a1361a018bb239997004')
check('supplier authority exact checked component',au['supplier']['commit']=='15ea64a76d9641bc547817268a071e334e83b16a' and au['supplier']['complete_native_input_objects']==14 and au['supplier']['reexecutions']==0)
sr=j('authority/SUPPLIER_INDEPENDENT_COMPONENT_REVIEW.json')
check('supplier object reuses exact genuine saved object',au['supplier']['object']==sr['saved_execution']['object'])
check('actual49 map exact independent application',app['argument_count']==49 and [{'formal':x['formal'],'actual':x['actual']} for x in app['rows']]==d['actual_supplier_arguments'])
check('actual49 map proof pin exact',app['public_proof_pin']==fp(co['public_proof']))
check('actual49 guards remain conclusions',app['caller_premise_delta']==0 and app['new_conclusion_guards']==['Q23=1','Q24=9','Q25=9','U26=9'])
check('two frame primary spans unchanged',all(ex[k]['span'] in (B/'candidate'/ex[k]['file']).read_text() for k in ['RunFrame','Frame']))
check('expanded supplier result exact across metadata',app['expanded_result']==ex['expanded_result']==parts['new_result_expanded'])
check('source scope exact original boundary',scope['original_binders']==17 and scope['original_premises']==14 and scope['conclusion_implications']==5 and scope['additional_public_premises']==0)
check('source scope three exact helpers and four exact selection spans',scope['new_private_proofs']==0 and scope['exact_private_copies']==3 and scope['exact_public_selection_spans']==4 and scope['new_public_proofs']==1)
check('source scope same witnesses and guarded result',scope['same_witnesses']==['a','p','V','W'] and scope['conditional_guards']==['Q23=1','Q24=9','Q25=9','U26=9'])
check('all current source execution counters zero',all(x==0 for x in scope['execution'].values()) and all(x==0 for x in a['execution'].values()))
check('no merged native manifest or admission claimed',cl['current_combined_native_manifest'] is None and au['native_acceptance'] is False and au['new_object'] is None and au['control_approval'] is False and au['P196']=='UNDECIDED')
check('closure names the exact two source suppliers',[x['commit'] for x in cl['direct_imports']]==['7c1a23a693efdad11ccfd6cdf89511c6a726f5b9','15ea64a76d9641bc547817268a071e334e83b16a'])
check('reviewer-only failures preserved with no candidate mutation',j('REVIEWER_SELECTOR_CORRECTIONS.json')['aborted_data_selector_runs']==3 and j('REVIEWER_SELECTOR_CORRECTIONS.json')['candidate_edits']==0)
out={'schema':1,'status':'PASS_CURRENT_IMMUTABLE_BINDINGS','checks':len(records),'failed':0,'records':records,'candidate':e['candidate'],'author_readback':{k:rbe[k] for k in ['commit','tree','root']},'structural_data_reexecution':0,'author_data_reexecution':0,'historical_suite_reexecution':0,'Lean_processes':0,'provider_calls':0}
p=B/'FINAL_BINDING_REPORT.json';assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'checks':len(records),'failed':0,'pin':fp(p.read_bytes())}))
