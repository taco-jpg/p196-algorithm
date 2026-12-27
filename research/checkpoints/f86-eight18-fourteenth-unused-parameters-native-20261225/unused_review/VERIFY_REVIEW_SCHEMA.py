import json,pathlib,sys
p=pathlib.Path(sys.argv[1]);r=json.loads((p/'INDEPENDENT_SOURCE_REVIEW.json').read_text());u=json.loads((p/'INDEPENDENT_PUBLIC_TYPES.json').read_text());old=json.loads((p/'inputs/prior_review/INDEPENDENT_SOURCE_REVIEW.json').read_text());d=json.loads((p/'INDEPENDENT_DATA_CHECKS.json').read_text())
checks=[]
def ck(n,v):
 checks.append({'name':n,'passed':bool(v)})
 if not v:raise ValueError(n)
ck('schema_status',r['schema']==1 and r['status']=='PASS_UNCOMPILED')
ck('exact_candidate',r['candidate']['commit']==r['candidate_commit']==u['candidate_commit']=='68734c56359dfce5433e1661fba8cf7e5e65661b')
ck('module_endpoint',r['module']==u['module']==old['module'] and r['endpoint']==u['endpoint']==old['endpoint'])
ck('exact_source_scope',r['exact_source_scope']=={'new_modules':1,'endpoints':1})
ck('current_scope',r['current_source_scope']=={'accepted_inputs':51,'pending_inputs':0,'new_modules':1,'endpoints':1,'prospective_native_stages':3})
ck('exact_closure',r['exact_closure']=={'accepted_inputs':51,'new_modules':1,'total_nodes':52,'project_edges':88,'standard_edges':5})
ck('counts',r['original_binders']==17 and r['original_premises']==14 and r['conclusion_implications']==5)
ck('no_new_premise',r['new_public_premises']==r['new_universal_premises']==u['new_public_premises']==0)
for k in ['complete_source_type','complete_literal_audit_type','public_telescope','full_type','full_literal_type']:
 ck('full_literal_'+k,r[k]==u[k]==old[k] and r[k].startswith('\n'))
ck('source_pin',r['source']==u['source'] and r['source']['bytes']==77780 and r['source']['sha256']=='22877a0c76c987ad380f5ec53f6231640312e53ff5552376200f1764d6f89a14')
ck('audit_pin',r['audit']==u['audit'] and r['audit']['bytes']==8441 and r['audit']['sha256']=='fe9e41f472f8b608ff4074d6d61aad2a512fe9d32c2aef21455dfe10b7fa6fe9')
ck('whole_genuine_boundary',r['current_accepted_boundary']==old['current_accepted_boundary'])
ck('actual_checks',r['static_verification']['check_count']==d['check_count']==422 and r['static_verification']['failed']==d['failed']==0)
ck('not_native_or_controls',r['native_acceptance'] is False and r['control_approval'] is False and r['object'] is None)
ck('no_execution',set(r['execution'].values())=={0})
out={'schema':1,'status':'PASS_OPERATIVE_CURRENT_SOURCE_REVIEW_SCHEMA','check_count':len(checks),'failed':0,'checks':checks}
path=pathlib.Path(sys.argv[2]);path.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'checks':len(checks),'failed':0}))
