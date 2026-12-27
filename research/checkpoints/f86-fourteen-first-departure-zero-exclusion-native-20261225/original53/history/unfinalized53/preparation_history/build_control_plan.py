from pathlib import Path
import json,hashlib
ROOT=Path('/home/agent/uniform_four_fifteenth53_prep_0001');OUT=ROOT/'packet'
def read(p):return json.loads(p.read_text())
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(p,v):
 p=OUT/p;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
old=(OUT/'baseline51/run_gate.py').read_text();draft=old;groups=[]
def replace(label,b,a):
 global draft
 n=draft.count(b)
 if n!=1:raise RuntimeError(label+': '+str(n))
 draft=draft.replace(b,a)
 groups.append({'label':label,'before':b,'after':a,'occurrences':1,'before_identity':fp(b),'after_identity':fp(a)})
def line(label,prefix,new):
 b=next(x for x in draft.splitlines() if x.startswith(prefix))
 replace(label,b,new)
T=read(OUT/'SELECTED_TARGET.json');R=read(OUT/'source_current/INDEPENDENT_SOURCE_REVIEW.json');A=read(OUT/'SOURCE_AUTHORITY.json')
authority={k:A[k] for k in ('review_commit','candidate_commit','file','bytes','sha256','git_blob_sha1','bindings_file','exact_source_scope','source_file','audit_file')}
for k in ('bytes','sha256','git_blob_sha1'):authority['bindings_'+k]=A['bindings'][k]
for k in ('complete_source_type','complete_literal_audit_type','public_telescope','original_binders','original_premises','conclusion_implications'):authority[k+'_field']=k
line('description','"""','"""UNFINALIZED single FourteenFourFifteenth consumer proposal; actual Fourth/Pruning admissions and native claim are pending."""')
line('schema','SCHEMA =',"SCHEMA = 'p196-r64-fourteen-four-fifteenth-native-v1'")
line('unissued_task_is_explicit_null','TASK =',"TASK = None  # No native claim has been issued for this preparation.")
line('proposed_route','BRANCH =',"BRANCH = 'research/f86-fourteen-four-fifteenth-native-20261225'")
line('intended_scope_only','SCOPE =','SCOPE = {"accepted_inputs":53,"new_modules":1,"new_endpoints":1,"native_stages":3}')
line('archive_code_paths','CODE =','CODE = ("run_gate.py", "runtime_helpers.py", "restore_imports.py", "consumer_runtime_hydrate.py", "original51/run_gate.py", "original51/original50/run_gate.py")')
line('single_current_source_audit','EXACT_TARGETS =','EXACT_TARGETS = '+json.dumps([[T['module'],T['source_sha256'],T['audit_sha256']]],separators=(',',':')))
line('single_complete_endpoint','EXACT_ENDPOINTS =','EXACT_ENDPOINTS = '+json.dumps({T['module']:T['endpoints'][0]},separators=(',',':')))
line('only_pruning_import','EXACT_TARGET_IMPORTS =','EXACT_TARGET_IMPORTS = '+json.dumps({T['module']:T['source_imports']},separators=(',',':')))
line('actual_genuine_source_review','EXACT_SOURCE_AUTHORITIES =','EXACT_SOURCE_AUTHORITIES = '+json.dumps({T['module']:authority},separators=(',',':')))
line('single_literal_contract','EXACT_CONTRACTS =','EXACT_CONTRACTS = '+json.dumps({T['module']:'CURRENT_ENDPOINT_CONTRACT.json'},separators=(',',':')))
line('retained_full_pruning','EXACT_RETENTION_KEYS =','EXACT_RETENTION_KEYS = '+json.dumps({T['module']:'retained_entire_pruning_conclusion'},separators=(',',':')))
replace('restore_count_only','and len(intake["modules"]) == 51, "Fifty-one original inputs were not restored"','and len(intake["modules"]) == 53, "Fifty-three original inputs were not restored"')
start=draft.index('        need(len(record["targets"])');end=draft.index('\n        record["status"] = "passed"',start)
b=draft[start:end]
a=b.replace('len(record["targets"]) == 3','len(record["targets"]) == 1').replace('len(record["stages"]) == 9','len(record["stages"]) == 3').replace('record["native_processes_started"] == 9','record["native_processes_started"] == 3').replace('record["native_launch_attempts"] == 9','record["native_launch_attempts"] == 3').replace('len(objects) == 3','len(objects) == 1').replace('for t in record["targets"]) == 3','for t in record["targets"]) == 1')
replace('exact_one_target_three_stages',b,a)
b=next(s for s in draft.splitlines() if 'record["acceptance_scope"] =' in s)
replace('prospective_acceptance_scope',b,'        record["acceptance_scope"] = "Only the full original17/14/five FourteenFourFifteenth endpoint. All53 admitted inputs, including Fourth and Pruning, must remain unchanged. No Fifth dependency or accepted-proof rerun. This string is a future success description, not a current admission."')
inverse=draft
for g in reversed(groups):
 assert inverse.count(g['after'])==1,g['label']
 inverse=inverse.replace(g['after'],g['before'])
assert inverse==old
unresolved=[]
for label,start,end,reason in [
 ('accepted53_authority','def validate_reviewed_original50','def validate_current_source_boundary','Replace historical50/51 authority wrapper with exact archived51 validation plus two genuine Root original admissions, actual same-object stages/providers/modes/nulls. Real admission schemas and identities are unavailable; no success placeholders are generated.'),
 ('current42_source_boundary','def validate_current_source_boundary','def preflight','Use exact82be source34 plus genuine887 review8, preserve historical51+2 labels, and prove the explicit current53 resolution after actual receipts.'),
 ('current_preflight','def preflight','def bind_restored','Bind the new genuinely issued task/fence and complete current review/pins, exact one-target source schema and53 closure; keep all strict file, mode, runtime, route and disabled guards. No guessed claim is inserted.')]:
 a=old.index(start);b=old.index(end,a)
 unresolved.append({'label':label,'start_marker':start,'end_marker':end,'before_offset':a,'before_identity':fp(old[a:b]),'after':None,'required_resolution':reason})
write('CONTROLLER_EDIT_PLAN.json',{'schema':1,'status':'UNFINALIZED_KNOWN_TEXT_DELTAS_WITH_EXPLICIT_UNRESOLVED_AUTHORITY','baseline':'baseline51/run_gate.py','baseline_identity':fp(old),'known_groups':groups,'known_group_count':len(groups),'known_groups_whole_inverse_exact':True,'unfinalized_projection_identity':fp(draft),'unresolved_full_spans':unresolved,'additional_required_known_edits':['Record accepted Fourth/Pruning counts only after current admission validation.','Require current53 handoff, source42 body map and source endpoint contract.','Preserve the entire baseline51 packet and genuine9ceb review as historical data; bind actual new run controls separately if they differ.'],'native_controller_emitted':False,'native_claim':None,'controller_execution':0})
write('PREPARATION_PROGRESS.json',{'schema':1,'status':'SOURCE_AUDIT_INPUTS_WORKFLOW_AND_EXACT_EDIT_PLAN_READY_PENDING_ADMISSIONS','completed':['Authenticated complete local34 source bodies against genuine887 companion','Bound exact source and full literal audit without edits','Selected operative51 resolver records and documented descriptive-catalog distinction','Derived exact54-node graph with51 accepted and two explicitly pending source nodes','Prepared seven exact whole-workflow inverses and one new-object projection','Prepared fifteen exact known controller text groups and three explicitly unresolved authority/preflight spans','Preserved exact3921 native routine and all resource/runtime descriptors'],'not_completed':['Root actual Fourth/Pruning original admission receipts and object/provider identities','Fresh actual native task claim','Final source/authority53 controller assembly and complete operative pins','Genuine independent current controls review and full final candidate readback'],'native_ready':False,'new_native_success':False,'enabled':False,'source_reviewer_and_control_preparation_author':'root/uniform_gluing; source author Root; current controls require a different reviewer'})
hist=OUT/'preparation_history';hist.mkdir(exist_ok=True)
for p in (ROOT/'history').glob('*'): (hist/p.name).write_bytes(p.read_bytes())
(hist/'MATERIALIZATION.json').write_bytes((ROOT/'MATERIALIZATION.json').read_bytes())
(hist/'INPUT_TRANSPORT.json').write_bytes((ROOT/'INPUT_TRANSPORT.json').read_bytes())
for name in ('build_preparation.py','build_control_plan.py'):
 p=ROOT/name
 if p.exists():(hist/name).write_bytes(p.read_bytes())
rows=[]
for p in sorted(OUT.rglob('*')):
 if p.is_file() and p.name!='PREPARATION_MANIFEST.json': rows.append({'path':p.relative_to(OUT).as_posix(),**fp(p.read_bytes())})
write('PREPARATION_MANIFEST.json',{'schema':1,'status':'UNFINALIZED_PREPARATION_BODY_BINDINGS','self_excluded':True,'rows':rows})
print(json.dumps({'known_controller_groups':len(groups),'whole_known_inverse':True,'unresolved_spans':len(unresolved),'files':len(rows)+1,'native_ready':False,'path':str(OUT)}))
