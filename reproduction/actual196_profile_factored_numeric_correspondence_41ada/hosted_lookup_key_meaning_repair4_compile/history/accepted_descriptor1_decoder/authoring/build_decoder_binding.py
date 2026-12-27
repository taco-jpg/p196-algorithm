"""Bind unchanged repair3 decoder bytes to corrected operations; metadata only."""
import copy,hashlib,json
from pathlib import Path
H=Path(__file__).resolve().parent;B=H.parent;P=H/'packet';D=B/'matching_decoder_packet';O=H/'decoder_packet';O.mkdir(exist_ok=False)
OPS='9f8cda6636f8c032708704d5b1da019208c14a0f';ROOT='86a577408379edf9a4eb633c4964e1e74db066b1';OWN='6456c95f401645991ebd998dc5b214569c369a12'
PARENT='32f1d1e00ad1d25b39ed43c760ca10ac2bc19471';OLDTREE='c389a7406830818d8bed50f620ed2d077e561f50'
PREFIX='reproduction/actual196_profile_factored_numeric_correspondence_41ada/owned_lookup_key_meaning_repair3_compile_decoder_restorer_boundary_binding_0001';HIST='history/decoder_source_32f1d1e0'
def enc(x):return (json.dumps(x,indent=2)+'\n').encode()
def read(p):return json.loads(p.read_bytes())
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
opspub=read(H/'publication_plan.json');opsrows={x['path']:x for x in opspub['files']};oldpub=read(B/'matching_decoder_publication_plan.json');oldrows={x['path']:x for x in oldpub['files']};rows=copy.deepcopy(oldrows);raws=[];checks=[];assignments=[]
def desc(p):return {k:rows[p][k] for k in ['path','sha256','bytes','git_blob']}
def alias(p,r,role='CURRENT_CORRECTED_OPERATIONS_SUPPORT'):
 rows[p]={'path':p,**{k:r[k] for k in ['sha256','bytes','git_blob']},'role':role};return desc(p)
def put(p,x,role='CURRENT_RESTORER_CORRECTION_DECODER_BINDING'):
 b=x if isinstance(x,bytes) else enc(x);f=O/p;f.parent.mkdir(parents=True,exist_ok=True)
 with f.open('xb') as s:s.write(b)
 raws.append(p);return alias(p,pin(b),role)
def check(n,a,e=True):
 r={'id':len(checks)+1,'name':n,'actual':a,'expected':e,'status':'PASS' if type(a) is type(e) and a==e else 'FAIL'};checks.append(r)
 with (H/'decoder_binding_progress.jsonl').open('a')as f:f.write(json.dumps(r)+'\n')
for p,r in oldrows.items():alias(HIST+'/'+p,r,'EXACT_PRIOR_DECODER_SOURCE_AND_PUBLICATION_HISTORY')
for p in list(oldrows):
 if p.startswith('operations/') and p[len('operations/'):] in opsrows:alias(p,opsrows[p[len('operations/'):]])
for p in ['restorer_current_boundary_correction.json','metadata/restorer_boundary_correction_result.json','metadata/restorer_boundary_source_delta.json','metadata/current_executable_gate_coverage.json']:
 alias('operations/'+p,opsrows[p])
for src,dst in [('readback/publication_readback.json','operations/publication_readback.json'),('readback/commit_metadata.json','operations/readback/commit_metadata.json'),('readback/root_tree_metadata.json','operations/readback/root_tree_metadata.json'),('readback/owned_recursive_tree_metadata.json','operations/readback/owned_recursive_tree_metadata.json'),('readback/path_identity_checks.json','operations/readback/path_identity_checks.json'),('readback/new_raw_identity_checks.json','operations/readback/raw_identity_checks_partial.json'),('publication_plan.json','operations/publication_plan.json'),('tree_plan.json','operations/tree_assembly_plan.json'),('blob_queue.json','operations/blob_publication_queue.json'),('publication_history/blob_creation.json','operations/current_correction_publication_history/blob_creation.json'),('publication_history/tree_and_commit_creation.json','operations/current_correction_publication_history/tree_and_commit_creation.json')]:put(dst,(H/src).read_bytes())
historical_top=[p for p in oldrows if p.startswith('operations/publication_history/') or p.startswith('publication_incidents/') or p.startswith('authoring/')]
for p in historical_top:rows[p]['role']='EXPLICIT_INITIAL_4443_PUBLICATION_HISTORY_NOT_CURRENT_CORRECTION'
alias('decode_owned_compile_stdout.js',opsrows['decoder/decode_owned_compile_stdout.js'],'UNCHANGED_CURRENT_DECODER_SOURCE')
alias('print_retained_diagnostics.py',opsrows['print_retained_diagnostics.py'],'UNCHANGED_CURRENT_PRODUCER_SOURCE')
oldcontract=read(D/'decoder_source_contract.json');contract=copy.deepcopy(oldcontract)
updates={'prepared_operations_commit':OPS,'prepared_operations_root_tree':ROOT,'prepared_operations_owned_tree':OWN,
 'prepared_operations_request':desc('operations/review_request.json'),'prepared_operations_manifest':desc('operations/source_manifest.json'),
 'prepared_operations_publication_readback':desc('operations/publication_readback.json'),'prepared_plan':desc('operations/plan.json'),
 'current_operations_binding_scope':'Exact corrected operations 9f8cda66. The unchanged decoder/producer and prior results are adopted. The inherited 8.8MB remote failure remains closed and explicit.',
 'current_restorer_correction':desc('operations/restorer_current_boundary_correction.json'),
 'current_restorer_source_sha256':opsrows['restore_inputs.py']['sha256'],
 'current_correction_new_bounded_raw_readback_complete':True,
 'inherited_failed_remote_read_operations_commit':'4443cabad1ec0bdfe05c31a0602b2f650f8fa4b6',
 'inherited_failed_body_current_path_is_historical':True}
for k,v in updates.items():
 assignments.append({'file':'decoder_source_contract.json','field':k,'before':oldcontract.get(k),'after':v});contract[k]=v
put('decoder_source_contract.json',contract)
oldintake=read(D/'original_intake_binding_contract.json');intake=copy.deepcopy(oldintake)
iupdates={'operations_source_commit':OPS,'operations_source_root_tree':ROOT,'operations_plan':desc('operations/plan.json'),'operations_request':desc('operations/review_request.json'),'operations_manifest':desc('operations/source_manifest.json'),'decoder_contract':desc('decoder_source_contract.json')}
for k,v in iupdates.items():assignments.append({'file':'original_intake_binding_contract.json','field':k,'before':oldintake.get(k),'after':v});intake[k]=v
put('original_intake_binding_contract.json',intake)
put('source_derivation.json',{'schema':'p196-repair3-unchanged-decoder-source-current-restorer-binding-v1','current_operations_commit':OPS,'parent_decoder_source_commit':PARENT,'parent_source_derivation':desc(HIST+'/source_derivation.json'),'decoder_source':desc('decode_owned_compile_stdout.js'),'producer_source':desc('print_retained_diagnostics.py'),'decoder_source_bytes_changed':0,'producer_source_bytes_changed':0,'adopted_decoder_operations':3,'adopted_decoder_substitutions':6,'adopted_producer_operations':2,'adopted_producer_substitutions':4,'unchanged_byte_helpers':5,'whole_input_guard_bytes':566,'completed_source_comparisons_adopted':165,'completed_parent_binding_comparisons_adopted':47,'old_comparisons_replayed':0,'source_evaluations':0})
for k,v in updates.items():check('current decoder JSON assignment '+k,contract[k],v)
for k,v in iupdates.items():check('current intake JSON assignment '+k,intake[k],v)
check('decoder other fields unchanged',{k:v for k,v in contract.items() if k not in updates},{k:v for k,v in oldcontract.items() if k not in updates})
check('intake other fields unchanged',{k:v for k,v in intake.items() if k not in iupdates},{k:v for k,v in oldintake.items() if k not in iupdates})
check('current decoder exact parent identity',{k:desc('decode_owned_compile_stdout.js')[k] for k in ['bytes','sha256','git_blob']},{k:oldrows['decode_owned_compile_stdout.js'][k] for k in ['bytes','sha256','git_blob']})
check('current producer exact parent identity',{k:desc('print_retained_diagnostics.py')[k] for k in ['bytes','sha256','git_blob']},{k:oldrows['print_retained_diagnostics.py'][k] for k in ['bytes','sha256','git_blob']})
request_ops=read(P/'review_request.json');plan=read(P/'plan.json');receipt=read(H/'readback/publication_readback.json')
for field,path in [('prepared_operations_request','review_request.json'),('prepared_operations_manifest','source_manifest.json'),('prepared_plan','plan.json')]:
 expected=opsrows[path]
 check('bound immutable operations pin '+field,{k:contract[field][k] for k in ['sha256','bytes','git_blob']},{k:expected[k] for k in ['sha256','bytes','git_blob']})
check('bound current request restorer digest',contract['current_restorer_source_sha256'],request_ops['required_review_fields']['restorer_sha256'])
check('bound current receipt source commit',receipt['source_commit'],OPS)
check('bound corrected restorer current counts',request_ops['required_review_fields']['restorer_current_destination_literal_gates'],[2442,2442])
check('bound corrected restorer contents count',request_ops['required_review_fields']['restorer_current_contents_literal_gate'],1466)
check('current correction new bounded readback exact',receipt['new_raw_bodies_exact'],25)
check('inherited failed large read remains closed',receipt['inherited_failed_large_read']['retries'],0)
check('full historical raw readback is not falsely promoted',contract['prepared_operations_remote_raw_readback_complete'],False)
check('current mathematical source unaffected',contract['prepared_mathematical_source']['sha256'],plan['source_sha256'])
check('current source API unaffected',contract['source_API_sha256'],plan['source_api_review_sha256'])
put('binding_assignments.json',{'schema':'p196-repair3-restorer-current-decoder-json-assignments-v1','parent_decoder_commit':PARENT,'current_operations_commit':OPS,'assignments':assignments,'decoder_assignments':len(updates),'intake_assignments':len(iupdates),'source_edits':0,'old_comparisons_replayed':0})
put('current_and_historical_roles.json',{'schema':'p196-repair3-restorer-decoder-current-history-roles-v1','current_operations_commit':OPS,'entire_prior_decoder_source':{'commit':PARENT,'owned_tree':OLDTREE,'path':HIST},'historical_top_level_paths':historical_top,'historical_top_level_scope':'Exact prior publication history; not current correction metadata.','adopted_prior_source_results':desc('adopted_completed_source_comparisons.json'),'old_source_and_binding_checks_replayed':0})
result={'schema':'p196-repair3-restorer-current-decoder-binding-comparisons-v1','checks':len(checks),'passed':sum(x['status']=='PASS' for x in checks),'failed':sum(x['status']!='PASS' for x in checks),'records':checks,'current_operations_commit':OPS,'adopted_prior_source_records':165,'adopted_prior_binding_records':47,'old_comparisons_replayed':0,'subject_calls':0,'decoder_calls':0,'original_calls':0}
put('new_binding_comparisons.json',result);put('new_binding_comparison_progress.jsonl',(H/'decoder_binding_progress.jsonl').read_bytes())
if result['failed']:raise RuntimeError('New binding comparison failed; retain successes without replay.')
put('authoring/build_decoder_binding.py',Path(__file__).read_bytes())
put('README.md',b'# Factored repair3 decoder binding after restorer correction\n\nThe producer and decoder source bytes are unchanged. The current immutable operations binding is 9f8cda6636f8c032708704d5b1da019208c14a0f, whose only executable correction is three restorer count literals plus the dependent coordinator plan digest. Current requirements remain 2442 destinations and 1466 locators; the exact checkout fixture remains 1353 payloads, 104854044 bytes and maximum 5361593 bytes.\n\nThe complete prior 32f1d1e0 decoder package is retained under history/decoder_source_32f1d1e0. Initial source comparisons and binding comparisons are adopted without replay. Historical publication traces are explicitly scoped. New corrected operations paths and bounded raw bodies read back exactly. The inherited 8813659-byte transport-closed read remains failed, closed and unretried; complete historical remote-body readback is not claimed. All future actual fields remain null. Independent review and Root activation remain pending. P196 remains UNRESOLVED.\n')
manifest=read(D/'source_manifest.json');manifest.update({'schema':'p196-repair3-restorer-corrected-operations-decoder-source-manifest-v1','prefix':PREFIX,'operations_commit':OPS,'operations_root_tree':ROOT,'operations_owned_tree':OWN,'previous_decoder_commit':PARENT,'previous_decoder_owned_tree':OLDTREE,'previous_decoder_history_prefix':HIST,'files':[rows[p] for p in sorted(rows) if p not in ['source_manifest.json','review_request.json']]});put('source_manifest.json',manifest)
request=read(D/'review_request.json');required=copy.deepcopy(request['required_review_fields'])
required.update({'operations_commit':OPS,'operations_root_tree':ROOT,'operations_owned_tree':OWN,'operations_request_sha256':opsrows['review_request.json']['sha256'],'operations_manifest_sha256':opsrows['source_manifest.json']['sha256'],'operations_plan_sha256':opsrows['plan.json']['sha256'],'decoder_contract_sha256':desc('decoder_source_contract.json')['sha256'],'intake_binding_contract_sha256':desc('original_intake_binding_contract.json')['sha256'],'source_manifest_sha256':desc('source_manifest.json')['sha256'],'restorer_current_boundary_correction_status':'PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_LOOKUP_KEY_MEANING_REPAIR3_RESTORER_CURRENT_BOUNDARY','restorer_current_source_sha256':opsrows['restore_inputs.py']['sha256'],'restorer_current_boundary_correction_sha256':opsrows['restorer_current_boundary_correction.json']['sha256'],'current_correction_new_bounded_raw_readback_complete':True,'current_restorer_destination_gates':[2442,2442],'current_restorer_contents_gate':1466})
request.update({'schema':'p196-repair3-restorer-corrected-operations-decoder-review-request-v1','prefix':PREFIX,'publication_parent':OPS,'operations_commit':OPS,'decoder_contract':desc('decoder_source_contract.json'),'intake_binding_contract':desc('original_intake_binding_contract.json'),'manifest':desc('source_manifest.json'),'source_derivation':desc('source_derivation.json'),'adopted_source_comparisons':desc('adopted_completed_source_comparisons.json'),'new_binding_comparisons':desc('new_binding_comparisons.json'),'required_review_fields':required,'required_review_field_count':len(required),'binding_assignments':desc('binding_assignments.json'),'current_and_historical_roles':desc('current_and_historical_roles.json'),'previous_decoder_commit':PARENT,'previous_decoder_history_prefix':HIST,'review_scope':'Only the new current-operations JSON bindings and preserved scope after the narrow restorer correction. Adopt all completed source and prior binding comparisons without replay.'});put('review_request.json',request)
pub={'schema':'p196-repair3-restorer-current-decoder-publication-plan-v1','parent_commit':OPS,'parent_root_tree':ROOT,'base_owned_tree':OLDTREE,'prefix':PREFIX,'files':[rows[p] for p in sorted(rows)],'new_raw_paths':raws,'history_tree_alias':{'path':HIST,'tree':OLDTREE},'new_binding_checks':result['checks'],'new_binding_passed':result['passed'],'new_binding_failed':result['failed'],'old_comparisons_replayed':0,'consumer_fields':len(required),'request':desc('review_request.json'),'contract':desc('decoder_source_contract.json'),'manifest':desc('source_manifest.json'),'source_only':True,'execution_authorized':False}
(H/'decoder_publication_plan.json').write_bytes(enc(pub))
print(json.dumps({'paths':len(rows),'new_raw_paths':len(raws),'binding_checks':result['checks'],'passed':result['passed'],'failed':result['failed'],'consumer_fields':len(required),'request':desc('review_request.json'),'contract':desc('decoder_source_contract.json'),'manifest':desc('source_manifest.json')}))
