"""Pure context/packet comparison; no controller or original-verifier calls."""
from pathlib import Path
import hashlib,json,sys
def verify_context(packet,context_packet):
 P=Path(packet);C=Path(context_packet);checks=[]
 def j(root,name):return json.loads((root/name).read_bytes())
 def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
 def ck(n,b):checks.append({'name':n,'passed':bool(b)})
 c=j(C,'CURRENT_ORIGINAL_CONTEXT.json');p=j(P,'gate_pins.json');api=j(P,'ORIGINAL_INPUT_API_CONTRACT.json')
 ck('preactivation.status',c['status']=='PREACTIVATION_SIX_NATIVE_CONTEXT_NOT_ACTUAL_EVIDENCE')
 ck('candidate.publication_pending',c['candidate']['commit'] is None and c['candidate']['tree'] is None)
 ck('controls.pending',all(c['authority'][k] is None for k in ['control_review_commit','control_review_sha256','current_original_code_context_review_commit']))
 ck('authority.actual63',c['authority']['admission_commit']=='80d5d0478ead9764872842ab226d3011ac2d5867' and c['authority']['admission_binding']==fp((P/'authority/accepted63/ROOT_NATIVE_ACCEPTANCE.json').read_bytes()))
 ck('reference.count',len(c['reference_bindings'])==len(api['current_reference_paths'])==12)
 ck('reference.paths',list(c['reference_bindings'])==api['current_reference_paths'])
 for n,b in c['reference_bindings'].items():
  ck('reference.whole.'+n,(C/'reference'/n).read_bytes()==(P/n).read_bytes())
  ck('reference.pin.'+n,fp((P/n).read_bytes())==b)
 for k,x in [('scope',p['new_scope']),('limits',p['limits']),('runtime',p['runtime']),('targets',p['targets']),('code_paths',p['code_paths'])]:ck('exact.'+k,c[k]==x)
 ck('exact.original_types',c['endpoints']==j(P,'ENDPOINTS.json')['endpoints'])
 ck('exact.source_authorities',c['source_authorities']==j(P,'SOURCE_CURRENT_BINDINGS.json')['source_authorities'])
 ck('exact.original_verifier',c['original_verifier']==api['verifier'] and c['original_verifier']['executed_by_author'] is False)
 ck('exact.route',c['route']=={'branch':p['proposed_branch'],'workflow':p['proposed_workflow']})
 ck('exact.claim',c['claim']==j(P,'ACTUAL_NATIVE_CLAIM.json') and c['claim']['fence']==1)
 ck('exact.projection',c['projection']==j(P,'CURRENT_PROJECTION_CONTRACT.json') and len(c['projection']['expected_paths'])==39)
 ck('exact.receipt_schema',c['receipt_schema']==p['schema']+'-receipt')
 ck('exact.snapshot63',c['expected_snapshot']==j(P,'authority/accepted63/ACCEPTED63_OBJECTS.json')['objects'] and len(c['expected_snapshot'])==63)
 ck('exact.graph',c['source_graph']==j(P,'EXACT_SOURCE_CLOSURE.json')['graph'] and len(c['source_graph'])==69)
 ck('exact.disabled_pins_text',c['reviewed_disabled_pins_text'].encode()==(P/'gate_pins.json').read_bytes())
 ck('actual.fields_null',set(c['actual'])==set(api['actual_fields_must_be_supplied_after_run']) and all(v is None for v in c['actual'].values()))
 ck('actual.counts_zero',c['current_original_ledger']==j(P,'ORIGINAL_ACQUISITION_LEDGER.json') and all(c['current_original_ledger'][k]==0 for k in ['provider_log_requests','provider_artifact_requests','compact_decoder_invocations','verifier_invocations','native_runs_started']))
 ck('artifact_only_plan',api['acquisition_plan']['provider_artifact_requests']==1 and api['acquisition_plan']['provider_log_requests']==0 and api['acquisition_plan']['compact_decoder_invocations']==0)
 failed=[x for x in checks if not x['passed']]
 return {'schema':1,'status':'PASS_PREACTIVATION_CONTEXT_BINDINGS_PENDING_GIT_AND_CONTROLS' if not failed else 'FAIL','check_count':len(checks),'failed':failed,'checks':checks,'controller_executions':0,'original_verifier_executions':0,'native_executions':0,'provider_requests':0}
if __name__=='__main__':
 r=verify_context(sys.argv[1],sys.argv[2]);Path(sys.argv[3]).write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({'check_count':r['check_count'],'failed':r['failed']}));sys.exit(0 if not r['failed'] else 1)
