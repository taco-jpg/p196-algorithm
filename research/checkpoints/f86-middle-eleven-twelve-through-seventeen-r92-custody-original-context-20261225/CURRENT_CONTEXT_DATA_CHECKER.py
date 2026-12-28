"""Pure current context/reference DATA; never invokes original verifier or controller."""
from pathlib import Path
import copy,hashlib,json,sys
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def verify(root):
 root=Path(root);checks=[]
 def raw(n):return (root/n).read_bytes()
 def js(n):return json.loads(raw(n))
 def ck(n,a,e=True):checks.append({'name':n,'passed':a==e})
 c=js('CURRENT_ORIGINAL_CONTEXT.json');old=js('history/FIRST_PREACTIVATION_CONTEXT.json');d=js('CONTEXT_DELTA.json');issue=js('ROOT_ISSUANCE_SCOPE.json');api=js('ORIGINAL_API_CONTRACT.json');pins=js('reference/gate_pins.json')
 ck('exact.before',fp(raw('history/FIRST_PREACTIVATION_CONTEXT.json')),d['baseline']['binding']);ck('exact.after',fp(raw('CURRENT_ORIGINAL_CONTEXT.json')),d['current'])
 back=copy.deepcopy(c)
 for op in reversed(d['operations']):
  ck('delta.after.'+op['key'],back[op['key']],op['after'])
  if op['before_present']:back[op['key']]=op['before']
  else:del back[op['key']]
 ck('delta.whole_inverse',back,old);ck('delta.group_count',len(d['operations']),9)
 for k in d['unchanged_keys']:ck('preserved.'+k,c[k],old[k])
 ck('candidate.exact', {k:c['candidate'][k] for k in ['commit','tree','packet_tree','root']},js('CURRENT_GATE_REFERENCE_BINDINGS.json')['candidate'])
 ck('candidate.commit',c['candidate']['commit'],'5d30f4d7dba96fd78d3503aaa46517cead258865')
 ck('claim.exact',c['claim'],js('ACTUAL_NATIVE_CLAIM.json'));ck('claim.issuance',c['claim'],issue['claim']);ck('route.branch',c['route']['branch'],issue['branch']);ck('route.workflow',c['route']['workflow'],issue['workflow'])
 ck('references.count',len(c['reference_bindings']),13);ck('references.api',list(c['reference_bindings']),api['current_reference_paths']);ck('references.historical_custody','accepted62/INPUTS38_HANDOFF.json' in c['reference_bindings'])
 for n,p in c['reference_bindings'].items():
  ck('reference.whole.'+n,fp(raw('reference/'+n)),p)
  if n!='gate_pins.json':ck('reference.current_pin.'+n,p['sha256'],pins['files'][n])
 ck('pins.whole_reviewed_text',c['reviewed_disabled_pins_text'].encode(),raw('reference/gate_pins.json'));ck('pins.disabled',pins['enabled'] is False);ck('pins.two_blockers',len(pins['activation_blockers']),2)
 for k,e in [('new_scope',c['scope']),('limits',c['limits']),('native_task',c['claim']['taskId']),('native_task_fence',c['claim']['fence']),('proposed_branch',c['route']['branch']),('proposed_workflow',c['route']['workflow']),('targets',c['targets']),('runtime',c['runtime'])]:ck('pins.join.'+k,pins[k],e)
 req=js('reference/CONTROL_REVIEW_REQUIREMENTS.json');ck('requirements.status',req['required_status'],c['required_control_status']);ck('requirements.claim',req['native_task'],c['claim'])
 ck('scope.exact',c['scope'],{'accepted_inputs':63,'new_modules':6,'new_endpoints':6,'native_stages':18})
 ck('verifier.whole',fp(raw('VERIFY_SIX_NATIVE_ORIGINAL.py')),{k:api['verifier'][k] for k in ['bytes','sha256','git_blob_sha1','mode']});ck('verifier.reference',raw('VERIFY_SIX_NATIVE_ORIGINAL.py'),raw('reference/original_data/VERIFY_SIX_NATIVE_ORIGINAL.py'))
 ck('verifier.unchanged',fp(raw('VERIFY_SIX_NATIVE_ORIGINAL.py'))['sha256'],'1d32788667eed98265cf380522cf1a60b3ecd0a0ecbec3d2a8ca8764ef0c94e8')
 ck('verifier.dynamic_route',"context['route']['branch']" in raw('VERIFY_SIX_NATIVE_ORIGINAL.py').decode());ck('verifier.all_reference_loop',"for name,expected in context['reference_bindings'].items():" in raw('VERIFY_SIX_NATIVE_ORIGINAL.py').decode())
 for k in ['control_review_commit','control_review_sha256','current_original_code_context_review_commit']:ck('authority.pending.'+k,c['authority'][k],None)
 ck('actual.all_null',all(v is None for v in c['actual'].values()))
 ledger=js('ORIGINAL_ACQUISITION_LEDGER.json');ck('ledger.context',c['current_original_ledger'],ledger);ck('ledger.claim',ledger['task'],c['claim']);ck('ledger.previous',ledger['closed_previous_attempt'],issue['first_attempt']);ck('history.separate',c['previous_failed_attempt'],issue['first_attempt'])
 for k in ['provider_log_requests','provider_artifact_requests','compact_decoder_invocations','verifier_invocations','native_runs_started','previous_originals_reacquired']:ck('ledger.zero.'+k,ledger[k],0)
 for k in ['actual_head','actual_run','actual_job','new_objects']:ck('ledger.null.'+k,ledger[k],None)
 ck('history.previous_closed',c['previous_failed_attempt']['task_outcome'],'failed');ck('history.previous_event',c['previous_failed_attempt']['result_event'],11690)
 ck('history.previous_counts',{k:c['previous_failed_attempt']['original_ledger'][k] for k in ['provider_log_requests','provider_artifact_requests','compact_decoder_invocations','verifier_invocations']},{'provider_log_requests':0,'provider_artifact_requests':1,'compact_decoder_invocations':0,'verifier_invocations':0})
 h=js('reference/accepted62/INPUTS38_HANDOFF.json')['original35'];m=js('reference/accepted_imports.json');records=[r['original_acceptance']['original_record'] for r in m['imports'] if r['original_acceptance'].get('cohort')=='R92_ORIGINAL35']
 ck('custody.all35',len(records),35);ck('custody.exact_current_manifest',h['records'],records)
 prior=js('history/PRIOR62_MANIFEST.json');ck('custody.prior_manifest_pointer',m['authority']['prior62_exact_manifest'],'accepted62/accepted_imports.json');ck('custody.prior_manifest_identity',fp(raw('history/PRIOR62_MANIFEST.json'))['sha256'],m['authority']['prior62_manifest_sha256'])
 ck('custody.historical_authority',fp(raw('reference/accepted62/INPUTS38_HANDOFF.json'))['sha256'],prior['authority']['handoff_sha256'])
 return {'schema':1,'status':'PASS' if all(x['passed'] for x in checks) else 'FAIL','checks':len(checks),'failed':sum(not x['passed'] for x in checks),'records':checks,'controller_executions':0,'native_executions':0,'original_verifier_invocations':0,'original_provider_requests':0,'compact_decoder_invocations':0,'historical_suites_rerun':False}
if __name__=='__main__':
 r=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:r[k] for k in ['status','checks','failed']}));raise SystemExit(bool(r['failed']))
