"""Pure current-context text and parameter joins; never imports the original verifier."""
from pathlib import Path
import copy,hashlib,json,sys
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def enc(v):return json.dumps(v,indent=2,ensure_ascii=False)+'\n'
def verify(root):
    p=Path(root);checks=[]
    def b(n):return (p/n).read_bytes()
    def j(n):return json.loads(b(n))
    def check(n,v):checks.append({'name':n,'passed':bool(v)})
    c=j('CURRENT_ORIGINAL_CONTEXT.json');old=j('history/r92_context/CURRENT_ORIGINAL_CONTEXT.json');d=j('CONTEXT_DELTA.json')
    pins=j('reference/gate_pins.json');claim=j('ACTUAL_NATIVE_CLAIM.json');issue=j('ROOT_ISSUANCE_SCOPE.json');contract=j('CONTEXT_BINDING_CONTRACT.json');api=j('ORIGINAL_API_CONTRACT.json');prov=j('R98_CONTEXT_PROVENANCE.json')
    check('exact_current_candidate',c['candidate']['commit']=='91ab9b974b3b2b15029e5fe717fd0d9708c3943d' and c['candidate']['tree']=='43605494a2c65526f16363a536ff30921123b768' and c['candidate']['packet_tree']=='51be51aa7530d18dd7214d051b1b94ce70806eea')
    check('candidate_every_companion',contract['candidate']==prov['candidate']==j('CURRENT_GATE_REFERENCE_BINDINGS.json')['candidate']=={k:v for k,v in c['candidate'].items() if k!='qualification'})
    back=copy.deepcopy(c)
    for i,op in reversed(list(enumerate(d['operations']))):
        check('context_inverse_current.'+str(i),back[op['key']]==op['after'])
        if op['before_present']:back[op['key']]=op['before']
        else:del back[op['key']]
    check('whole_context_inverse',enc(back).encode()==b('history/r92_context/CURRENT_ORIGINAL_CONTEXT.json'))
    check('whole_context_before_after_pins',d['current']==fp(b('CURRENT_ORIGINAL_CONTEXT.json')) and all(d['baseline'][k]==v for k,v in fp(b('history/r92_context/CURRENT_ORIGINAL_CONTEXT.json')).items()))
    check('exact_unchanged_fields',all(c[k]==old[k] for k in d['unchanged_fields']))
    check('current_pre_activation_phase',c['status']=='PREACTIVATION_SIX_NATIVE_CONTEXT_NOT_ACTUAL_EVIDENCE' and pins['enabled'] is False)
    check('scope63_6_6_18',c['scope']==pins['new_scope']==api['scope']==old['scope']=={'accepted_inputs':63,'new_modules':6,'new_endpoints':6,'native_stages':18})
    check('limits_and_runtime_exact',c['limits']==pins['limits']==old['limits'] and c['runtime']==pins['runtime']==old['runtime'])
    check('current_actual_claim',claim==issue['task']==c['claim']==j('ORIGINAL_ACQUISITION_LEDGER.json')['task'] and claim['taskId']=='p196-r64-middle-scalar-isolation-r98-native-63-6-6' and claim['fence']==1)
    check('current_route',c['route']=={'branch':issue['branch'],'workflow':issue['workflow_path']} and pins['proposed_branch']==c['route']['branch'] and pins['proposed_workflow']==c['route']['workflow'])
    check('unchanged_verifier19311',len(b('VERIFY_SIX_NATIVE_ORIGINAL.py'))==19311 and b('VERIFY_SIX_NATIVE_ORIGINAL.py')==b('reference/original_data/VERIFY_SIX_NATIVE_ORIGINAL.py') and fp(b('VERIFY_SIX_NATIVE_ORIGINAL.py'))['sha256']=='1d32788667eed98265cf380522cf1a60b3ecd0a0ecbec3d2a8ca8764ef0c94e8' and c['original_verifier']==old['original_verifier']==api['verifier'])
    check('exact13_reference_names',list(c['reference_bindings'])==api['current_reference_paths']==list(old['reference_bindings']) and len(c['reference_bindings'])==13)
    for n,v in c['reference_bindings'].items():
        check('reference_full_fingerprint.'+n,fp(b('reference/'+n))==v)
        if n!='gate_pins.json':check('reference_pin.'+n,v['sha256']==pins['files'][n])
    check('reference_map_join',j('CURRENT_GATE_REFERENCE_BINDINGS.json')['references']==c['reference_bindings'])
    check('whole_disabled_pins_text',c['reviewed_disabled_pins_text'].encode()==b('reference/gate_pins.json'))
    check('exact_four_activation_fields_contract',j('reference/CONTROL_REVIEW_REQUIREMENTS.json')['required_status']==c['required_control_status']==old['required_control_status'] and len(pins['activation_blockers'])==2)
    check('all_six_current_targets',c['targets']==pins['targets']==j('reference/TARGETS.json')['targets'])
    check('all_six_current_endpoints',c['endpoints']==j('reference/ENDPOINTS.json')['endpoints'])
    check('all_six_current_authorities',c['source_authorities']==j('reference/SOURCE_CURRENT_BINDINGS.json')['source_authorities'])
    check('five_unchanged_targets',c['targets'][1:]==old['targets'][1:] and c['endpoints'][1:]==old['endpoints'][1:] and c['source_authorities'][1:]==old['source_authorities'][1:])
    t=c['targets'][0];a=c['source_authorities'][0]
    check('current_Middle_pair',t['source_bytes']==a['source']['bytes']==102302 and t['source_sha256']==a['source']['sha256']=='dd0b6376fce76c036a028390a22867b9ffe6a7cafb9aa52654ced801ac987b20')
    check('current_Middle_source_authority',a['candidate']['commit']=='fd85cae74af3213bac48facd8d774a18b9191a06' and a['genuine_review']['commit']=='94063a84f6564f7b8c3f5fead6376d9707c04f81' and c['current_repair']['source_review']['commit']==a['genuine_review']['commit'])
    check('whole_public_source_literal_types_exact',all(c['endpoints'][i][k]==old['endpoints'][i][k] for i in range(6) for k in ['complete_source_type','complete_literal_audit_type','original_binders','original_premises','original_conclusion_implications','additional_public_premises','new_public_premises']))
    check('all_six_audits_exact',all(t['audit_bytes']==u['audit_bytes'] and t['audit_sha256']==u['audit_sha256'] for t,u in zip(c['targets'],old['targets'])))
    check('projection_source_pair_join',sum(v=={'bytes':t['source_bytes'],'sha256':t['source_sha256']} for v in c['projection']['text_targets'].values())==1)
    wf=b('reference/WORKFLOW.yml').decode();pair=repr({'bytes':t['source_bytes'],'sha256':t['source_sha256']})
    check('workflow_source_pair_join',wf.count(pair)==1 and issue['branch'] in wf and issue['packet_root'] in wf)
    check('receipt_prefix_paths_counts_exact',all(c['projection'][k]==old['projection'][k] for k in ['prefix','receipt_schema','export_schema','expected_paths','allowed_new_objects','count','per_file_raw','total_raw','total_gzip']) and c['receipt_schema']==old['receipt_schema'])
    check('source_graph_expected_snapshot_exact',c['source_graph']==old['source_graph'] and c['expected_snapshot']==old['expected_snapshot'] and len(c['expected_snapshot'])==63 and len(c['source_graph'])==69)
    check('current_controller_workflow_pins',c['current_repair']['current_controller']==fp(b('reference/run_gate.py')) and c['current_repair']['current_workflow']==fp(b('reference/WORKFLOW.yml')))
    check('actual_R92_handoff_exact',c['current_repair']['whole_historical_handoff']==old['current_repair']['whole_historical_handoff']==fp(b('reference/accepted62/INPUTS38_HANDOFF.json')))
    check('genuine_control_slots_pending',c['authority']==old['authority'] and c['authority']['control_review_commit'] is None and c['authority']['control_review_sha256'] is None and c['authority']['current_original_code_context_review_commit'] is None)
    for k,v in c['actual'].items():check('current_actual_pending.'+k,v is None)
    ledger=c['current_original_ledger'];previous=c['previous_failed_attempt']
    check('current_ledger_exact',ledger==j('ORIGINAL_ACQUISITION_LEDGER.json'))
    check('current_counters_zero',all(ledger[k]==0 for k in ['provider_artifact_requests','provider_log_requests','compact_decoder_invocations','verifier_invocations','native_runs_started','previous_originals_reacquired']))
    check('R92_closed_original',previous['custody_commit']=='5935cec9f2654bfc6739e278cff18c0b812541a6' and previous['original_ledger']==ledger['closed_previous_attempt'] and previous['original_ledger']['status']=='CLOSED_ORIGINAL_RECOVERED_MIDDLE_COMPILE_OOM' and previous['identity']['head']=='17702bab4961dd3b43a702d81b082011a0e6fe95')
    check('R92_actual_failure_no_objects',previous['failure_summary']['stages'][0]['returncode']==1 and previous['failure_summary']['targets']==[] and previous['failure_summary']['new_objects']=={} and previous['original_ledger']['provider_artifact_requests']==1 and previous['original_ledger']['verifier_invocations']==0)
    check('original35_startup_failure_separate',previous['original_ledger']['closed_previous_attempt']==old['previous_failed_attempt'])
    check('fresh_gate_source_only',c['current_repair']['full_Middle_consumer_compiled'] is False and c['current_repair']['current_control_review_pending'] is True)
    return {'schema':1,'status':'PASS_CURRENT_R98_CONTEXT_DATA' if all(x['passed'] for x in checks) else 'FAIL_CURRENT_R98_CONTEXT_DATA','check_count':len(checks),'failed':[x for x in checks if not x['passed']],'checks':checks,
        'execution':{'controller':0,'project_helpers':0,'original_verifier':0,'compact_decoder':0,'native':0,'provider_requests':0,'historical_suites':0}}
if __name__=='__main__':
    r=verify(sys.argv[1]);Path(sys.argv[2]).write_text(enc(r));print(json.dumps({k:r[k] for k in ['status','check_count','failed']}));raise SystemExit(0 if not r['failed'] else 1)
