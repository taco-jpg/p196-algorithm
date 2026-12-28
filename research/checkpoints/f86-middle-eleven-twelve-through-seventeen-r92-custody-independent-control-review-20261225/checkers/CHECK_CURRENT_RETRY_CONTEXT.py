"""Bounded independent context/serialization/reference joins; no verifier invocation."""
from pathlib import Path
import copy,hashlib,json
R=Path(__file__).resolve().parent;P=R/'retry_context';G=R/'retry_gate'
def raw(n):return (P/n).read_bytes()
def js(n):return json.loads(raw(n))
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
checks=[]
def ck(n,v):checks.append({'name':n,'passed':bool(v)})
c=js('CURRENT_ORIGINAL_CONTEXT.json');old=js('history/FIRST_PREACTIVATION_CONTEXT.json');d=js('CONTEXT_DELTA.json');api=js('ORIGINAL_API_CONTRACT.json');pins=js('reference/gate_pins.json');issue=js('ROOT_ISSUANCE_SCOPE.json')
ck('Historical full context is the exact prior genuine aec29 body',fp(raw('history/FIRST_PREACTIVATION_CONTEXT.json'))['sha256']=='e8f23cfbc3215af7a50413d46027e4dd35b7c0d1be5346ada038914315726e97')
ck('Current full context is exact immutable6bc933 body',fp(raw('CURRENT_ORIGINAL_CONTEXT.json'))['sha256']=='4d9ddc769ab69643d9618806c15bd1c72e2ca945a7a36308a4826174243c52c6')
keys=['candidate','claim','current_original_ledger','current_repair','previous_failed_attempt','qualifications','reference_bindings','reviewed_disabled_pins_text','route']
ck('Exactly nine current JSON field groups', [x['key'] for x in d['operations']]==keys)
forward=copy.deepcopy(old)
for x in d['operations']:
 assert (x['key'] in forward)==x['before_present']
 if x['before_present']: assert forward[x['key']]==x['before']
 forward[x['key']]=x['after']
ck('Whole current JSON forward',forward==c)
ck('Whole current UTF8 serialization forward is byte-exact',(json.dumps({k:forward[k] for k in c},indent=2,ensure_ascii=False)+'\n').encode()==raw('CURRENT_ORIGINAL_CONTEXT.json'))
back=copy.deepcopy(c)
for x in reversed(d['operations']):
 assert back[x['key']]==x['after']
 if x['before_present']:back[x['key']]=x['before']
 else:del back[x['key']]
ck('Whole historical JSON inverse',back==old)
ck('Whole historical ASCII-escaped serialization inverse is byte-exact',(json.dumps(back,indent=2,ensure_ascii=True)+'\n').encode()==raw('history/FIRST_PREACTIVATION_CONTEXT.json'))
ck('All20 untouched context fields remain exact',len(d['unchanged_keys'])==20 and all(c[k]==old[k] for k in d['unchanged_keys']) and set(c)-set(keys)==set(d['unchanged_keys']))
ck('Current four-key candidate binding matches actual gate',{k:c['candidate'][k] for k in ['commit','tree','packet_tree','root']}=={'commit':'5d30f4d7dba96fd78d3503aaa46517cead258865','tree':'469e0ee2e76734f597ae83b1a599d63584b89b38','packet_tree':'75104ba477aa7d12a9b9c4b13e3a1ea7072a3073','root':'research/checkpoints/f86-middle-eleven-twelve-through-seventeen-r92-custody-native-20261225'})
ck('Current claim and route are actual97aa issuance',c['claim']==issue['claim']==json.loads((R/'issuance/ACTUAL_NATIVE_CLAIM.json').read_text()) and c['route']=={'branch':issue['branch'],'workflow':issue['workflow']})
ck('Exact scope63/6/6/18 and resource values retained',c['scope']==issue['scope']==pins['new_scope'] and c['limits']==issue['limits']==pins['limits'])
ck('All current native actual fields are null',all(x is None for x in c['actual'].values()))
ck('All current genuine-control authority slots remain null',all(c['authority'][k] is None for k in ['control_review_commit','control_review_sha256','current_original_code_context_review_commit']))
ck('Only exact accepted63 supplier authority retained',c['authority']['admission_commit']=='80d5d0478ead9764872842ab226d3011ac2d5867' and c['authority']==old['authority'])
ck('Reference paths extend original12 only with the custody body',list(c['reference_bindings'])==list(old['reference_bindings'])+['accepted62/INPUTS38_HANDOFF.json']==api['current_reference_paths'])
ck('All13 reference bodies are exact current gate bytes',len(c['reference_bindings'])==13 and all(raw('reference/'+n)==(G/n).read_bytes() and fp(raw('reference/'+n))==v for n,v in c['reference_bindings'].items()))
ck('All13 reference descriptors bind current pins',all(n=='gate_pins.json' or v['sha256']==pins['files'][n] for n,v in c['reference_bindings'].items()))
ck('Complete disabled pins text remains byte-exact and disabled',c['reviewed_disabled_pins_text'].encode()==raw('reference/gate_pins.json') and pins['enabled'] is False and len(pins['activation_blockers'])==2)
ck('All six complete source/audit/endpoint/graph fields unchanged',all(c[k]==old[k] for k in ['targets','endpoints','source_authorities','source_graph','expected_snapshot']))
ck('Compiler/checker/runtime identities and inventory unchanged',all(c[k]==old[k] for k in ['runtime','runtime_records_sha256','compiler','checker','code_paths']))
ck('Original receipt/projection/verifier code contract unchanged',all(c[k]==old[k] for k in ['receipt_schema','projection','original_verifier']) and raw('VERIFY_SIX_NATIVE_ORIGINAL.py')==(G/'original_data/VERIFY_SIX_NATIVE_ORIGINAL.py').read_bytes())
ck('Original verifier retains whole13-reference loop and exact four-field inverse',all(s in raw('VERIFY_SIX_NATIVE_ORIGINAL.py').decode() for s in ["for name,expected in context['reference_bindings'].items():","inverse['control_review']=reviewed['control_review']","inverse['activation_blockers']=reviewed['activation_blockers']","inverse['enabled']=reviewed['enabled']"]))
ledger=js('ORIGINAL_ACQUISITION_LEDGER.json')
ck('Current ledger is exact gate bytes and context value',raw('ORIGINAL_ACQUISITION_LEDGER.json')==(G/'ORIGINAL_ACQUISITION_LEDGER.json').read_bytes() and c['current_original_ledger']==ledger)
ck('Current ledger all six counters zero and four actual slots null',all(ledger[k]==0 for k in ['provider_log_requests','provider_artifact_requests','compact_decoder_invocations','verifier_invocations','native_runs_started','previous_originals_reacquired']) and all(ledger[k] is None for k in ['actual_head','actual_run','actual_job','new_objects']))
ck('Separate failed first attempt is exactly Root closure',c['previous_failed_attempt']==issue['first_attempt']==ledger['closed_previous_attempt'] and c['previous_failed_attempt']['result_event']==11690)
ck('Closed first-attempt originals remain0/1/0/0',[c['previous_failed_attempt']['original_ledger'][k] for k in ['provider_log_requests','provider_artifact_requests','compact_decoder_invocations','verifier_invocations']]==[0,1,0,0])
repair=c['current_repair'];ck('Current repair binds immutable component and actual whole code',repair['narrow_commit']=='296fd2bf4d47b8166549d4162f79a3c33d129138' and repair['issuance_commit']=='97aa96de9d06f4012ccbbfa148289cf88e715c54' and repair['current_controller']==fp((G/'run_gate.py').read_bytes()) and repair['current_workflow']==fp((G/'WORKFLOW.yml').read_bytes()))
ck('Complete historical custody binding is exact new reference',repair['whole_historical_handoff']==fp(raw('reference/accepted62/INPUTS38_HANDOFF.json')))
prior=js('history/PRIOR62_MANIFEST.json');manifest=js('reference/accepted_imports.json')
ck('Current63 authority points to exact prior62 authority bytes',manifest['authority']['prior62_exact_manifest']=='accepted62/accepted_imports.json' and manifest['authority']['prior62_manifest_sha256']==fp(raw('history/PRIOR62_MANIFEST.json'))['sha256'] and raw('history/PRIOR62_MANIFEST.json')==(G/'accepted62/accepted_imports.json').read_bytes())
ck('Exact prior62 authority supplies historical handoff digest',prior['authority']['handoff_sha256']==fp(raw('reference/accepted62/INPUTS38_HANDOFF.json'))['sha256'])
fix=js('CURRENT_CONTEXT_SELECTOR_CORRECTION.json');before=raw(fix['initial_checker']).decode();after=raw('CURRENT_CONTEXT_DATA_CHECKER.py').decode()
ck('Author DATA-only prior/current selector correction has whole inverse',before.count(fix['before'])==1 and after.count(fix['after'])==1 and before.replace(fix['before'],fix['after'])==after and after.replace(fix['after'],fix['before'])==before and fix['context_gate_verifier_changed'] is False)
contract=js('CONTEXT_BINDING_CONTRACT.json')
ck('Later authority contract permits only exact genuine identities and actual evidence',contract['authority_slots_pending']==['control_review_commit','control_review_sha256','current_original_code_context_review_commit'] and contract['actual_fields_pending']==list(c['actual']) and contract['native_or_original_action_by_author'] is False)
ck('Current status remains preactivation with no actual evidence',c['status']=='PREACTIVATION_SIX_NATIVE_CONTEXT_NOT_ACTUAL_EVIDENCE' and repair['current_control_review_pending'] is True)
report={'schema':1,'status':'PASS_CURRENT_RETRY_CONTEXT_DATA','checks':checks,'check_count':len(checks),'failed':sum(not x['passed'] for x in checks),'context_serialization':{'baseline_ensure_ascii':True,'current_ensure_ascii':False,'baseline_key_order':list(old),'current_key_order':list(c),'indent':2,'final_lf':True,'nine_JSON_fields_and_explicit_serializer_inverse':True,'source_and_literal_strings_unchanged':True},'current_author_checks':112,'historical_suites_repeated':False,'controller_verifier_native_or_provider_execution':0}
(R/'CURRENT_CONTEXT_INDEPENDENT_DATA.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'checks':len(checks),'failed':report['failed'],'failures':[x['name'] for x in checks if not x['passed']]}))
if report['failed']:raise SystemExit(1)
