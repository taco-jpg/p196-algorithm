#!/usr/bin/env python3
"""Pure review JSON schema and exact candidate-map verification."""
import hashlib,json,sys
from pathlib import Path
packet=Path(sys.argv[1]);reviewdir=Path(sys.argv[2]);output=Path(sys.argv[3])
def J(base,name):return json.loads((base/name).read_text())
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
r=J(reviewdir,'INDEPENDENT_CONTROL_REVIEW.json');p=J(packet,'gate_pins.json');q=J(packet,'CONTROL_REVIEW_REQUIREMENTS.json')
checks=[]
def ck(name,ok):checks.append({'id':name,'ok':bool(ok)})
for key in q['required_review_fields']:ck('required/'+key,key in r)
ck('schema',r['schema']==1)
ck('status',r['status']==q['required_status']=='PASS_FOURTEEN_FOUR_ZERO_OUTPUT_QUALIFICATION54_SOURCE_CONTROL_REVIEW_INACTIVE')
ck('candidate',r['candidate']['commit']=='32d3baa6371fac1a63bc927b9b5857ba7a3ad14e' and r['candidate']['packet_tree']=='63e0a5c2e04864f8fad1427039c1fc406573af4e')
ck('scope',r['approved_scope']==p['new_scope']==q['approved_scope'])
ck('limits',r['approved_limits']==p['limits']==q['limits'])
ck('code',r['approved_code_sha256']==q['approved_code_sha256']=={n:p['files'][n] for n in q['code_files']})
ck('immutable',r['approved_immutable_input_sha256']=={n:h for n,h in p['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'})
ck('immutable_count',len(r['approved_immutable_input_sha256'])==3090)
ck('workflow',r['approved_workflow_sha256']==digest(packet/'WORKFLOW.yml'))
ck('handoff',r['approved_input_handoff_sha256']==digest(packet/'ACCEPTED54_HANDOFF.json'))
ck('claim',r['approved_current_claim_snapshot']==J(packet,'ACTUAL_NATIVE_CLAIM.json')['task'])
ck('report',J(reviewdir,'INDEPENDENT_DATA_CHECKS.json')['check_count']==r['static_verification']['independent_check_count']==19550 and J(reviewdir,'INDEPENDENT_DATA_CHECKS.json')['failed']==[])
ck('author_reproduction',(reviewdir/'AUTHOR_DATA_REPRODUCED.json').read_bytes()==(packet/'ZERO_OUTPUT_AUTHOR_DATA_CHECKS.json').read_bytes())
ck('source_type',r['complete_source_type']==J(packet,'contracts/zero_exclusion.json')['literal_type'])
ck('literal_audit_type',r['complete_literal_audit_type']==J(packet,'contracts/zero_exclusion.json')['audit_literal_type'])
ck('inactive',r['candidate']['enabled'] is False and p['enabled'] is False and r['activation'] is False and r['native_acceptance'] is False)
ck('independent_author',r['current_control_author']=='Audit' and r['reviewer']=='Uniform')
ck('original_scope',r['original_binders']==17 and r['original_premises']==14 and r['conclusion_implications']==5 and r['additional_public_premises']==[])
ck('zero_execution',all(v==0 for v in r['execution'].values()))
failed=[x for x in checks if not x['ok']]
result={'schema':1,'status':'PASS' if not failed else 'FAIL','check_count':len(checks),'failed':failed,'checks':checks}
output.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:result[k] for k in ('status','check_count','failed')}))
raise SystemExit(0 if not failed else 1)
