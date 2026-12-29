import copy,datetime,json,pathlib,re,sys
sys.path.insert(0,'/workspace/p196-root301-work')
from p196_io import ROOT,identity,exact,encode,save
from git_objects import write_blob,make_tree,list_tree,create_commit
base=ROOT/'native-continuation'
pin=lambda name:identity((base/name).read_bytes())
s=json.loads((base/'SOURCE.json').read_bytes());rs={r['role']:r for r in s['records']}
peer=json.loads((base/'independent-source-review.json').read_bytes())
assert peer['status']=='PASS_FINITE_SOURCE_AND_EXACT_DERIVED_BINDING'
assert pin('independent-source-review.json')=={'git_blob':'150dbdadebba0d0192fc13cca4083aec293ac9e9','bytes':8716,'sha256':'dd98673011bc48df555a597233f28d2ab71f5f14fad9ac223d34a456705c9d3c'}
checks=json.loads((base/'Root-source-checks.json').read_bytes());assert checks['status']=='PASS_SOURCE_AND_DERIVED_BINDING_ONLY' and checks['count']==463 and all(x['passed'] for x in checks['checks'])
binding=json.loads((base/'derived-binding.json').read_bytes())
assert pin('derived-binding.json')=={'git_blob':'741fefc214d940e85ecf3bd9eea53390009b47c9','bytes':13501130,'sha256':'5fb7b206a2033d6fc0c65d3278c8d94cb9bb55129435682dd02811dc13424fdb'}
leases=json.loads((base/'lease-observation-current.json').read_bytes())['leases']
now=datetime.datetime.now(datetime.timezone.utc).replace(microsecond=0)
assert len(leases)==2 and all(t['agentNumber']==301 and t['status']=='active' and t['expiresAt']>now.timestamp()*1000 for t in leases)
assert {t['fence'] for t in leases}=={26,28}
source_approval={'schema':'p196.root301.native-continuation.source-approval.v1','status':'ROOT_SOURCE_APPROVED_FINITE_SAME_POLICY_CONTINUATION','approver':'/root','serotine_agent':301,'issued_at_utc':now.isoformat(),'source':pin('SOURCE.json'),'source_index':pin('INDEX.json'),'independent_review':pin('independent-source-review.json'),'independent_evidence_index':pin('independent-source-evidence-index.json'),'root_checks':pin('Root-source-checks.json'),'root_parent_preimages':pin('Root-parent-comparison.json'),'closed_failed_donor_adoption':identity((ROOT/'failed-full-Root-DATA-adoption.json').read_bytes()),'leases':leases,'decision':'Approve exact sealed producer SOURCE and whole derived binding, preserving original failed evidence, all current source/runtime/native semantics, all7492 fresh official replays and five audits. Only authenticated compilation artifacts may carry forward; no replay credit is inherited.','current_source_author':'Prior','historical_recipe_attribution_preserved':'Union','native_acceptance':False,'actual_controller':None,'activation':None,'main_updated':False}
save('native-continuation/Root-SOURCE-approval.json',encode(source_approval))
input_approval={'schema':'p196.root301.native-continuation.input-approval.v1','status':'ROOT_INPUT_APPROVED_EXACT_COMPLETE_BINDING','approver':'/root','serotine_agent':301,'issued_at_utc':now.isoformat(),'Root_SOURCE':pin('Root-SOURCE-approval.json'),'binding':pin('derived-binding.json'),'derivation':pin('Root-binding-derivation.json'),'whole_old_binding':pin('donor-binding.json'),'changed_top_level_fields':['compiler_policy_execution','control_files'],'candidate':{'commit':binding['candidate_commit'],'tree':binding['candidate_tree']},'source_counts':binding['source']['counts'],'source_state_sha256':binding['compiler_policy_execution']['source_state_sha256'],'control_count':12,'external_input_count':21,'independent_whole_binding_review':pin('independent-source-review.json'),'native_acceptance':False,'cache_availability':None,'actual_controller':None,'activation':None,'main_updated':False}
save('native-continuation/Root-INPUT-approval.json',encode(input_approval))
auth=json.loads(rs['authority-template.json']['body'])
branch='maintenance/subject-migration-final-full301-f23-f25-r1'
auth.update(status='ROOT_AUTHORIZED_SINGLE_SAME_POLICY_FULL_CONTINUATION',executor='301',assembly_fence=26,transport_fence=28,binding=pin('derived-binding.json'),branch='refs/heads/'+branch,candidate=input_approval['candidate'],expected_counts=binding['source']['counts'],source_state_sha256=input_approval['source_state_sha256'],root_source_approval=pin('Root-SOURCE-approval.json'),root_input_approval=pin('Root-INPUT-approval.json'),not_before_utc=now.isoformat(),execution_expires_at_utc=(now+datetime.timedelta(hours=7)).isoformat())
assert auth['fresh_official_replays_required']==7492 and auth['accepted_unchanged_count_required']==0 and auth['progress_donor']==binding['compiler_policy_execution']['donor']
save('native-continuation/authority.json',encode(auth))
workflow=rs['controls/workflow.yml.in']['body']
substitutions={'@@BRANCH@@':branch,'@@CANDIDATE_COMMIT@@':binding['candidate_commit'],'@@CANDIDATE_TREE@@':binding['candidate_tree'],'@@BINDING_SHA256@@':pin('derived-binding.json')['sha256'],'@@POLICY_AUTHORIZATION_SHA256@@':pin('authority.json')['sha256']}
assert set(re.findall(r'@@[A-Z_0-9]+@@',workflow))==set(substitutions)
for token,value in substitutions.items():workflow=workflow.replace(token,value)
assert '@@' not in workflow
save('native-continuation/rendered-workflow.yml',workflow.encode())
prefix='docs/audit/migrations/final-full-gate/'
entries={}
recipe=json.loads(rs['recipe.json']['body'])
for item in recipe['input_materialization']['control_files']+recipe['input_materialization']['input_data_files']:
    body=(base/'materialized/controls'/item['path']).read_bytes();assert exact(identity(body),item)
    path=prefix+item['path'];save('native-continuation/controller/'+path,body)
    entries[path]={'mode':'100644','type':'blob','sha':write_blob(body)}
for path,body in [(prefix+'final-binding.json',(base/'derived-binding.json').read_bytes()),(prefix+'compiler-policy-authorization.json',(base/'authority.json').read_bytes()),('.github/workflows/subject-migration-final.yml',workflow.encode())]:
    assert path not in entries;save('native-continuation/controller/'+path,body);entries[path]={'mode':'100644','type':'blob','sha':write_blob(body)}
assert len(entries)==36
tree=make_tree(entries);assert list_tree(tree)==entries
parent='ebdd86588eabbf104fcd10306562d1d2b7cc68ab'
commit=create_commit(tree,[parent],'Continue unchanged migrated Lean source from authenticated compilation progress; require fresh complete replay')
result={'schema':'p196.root301.native-continuation.controller-preparation.v1','status':'CREATED_LOCALLY_NOT_ACTIVATED','commit':commit,'tree':tree,'ordered_parents':[parent],'leaf_count':36,'entries':entries,'SOURCE':pin('Root-SOURCE-approval.json'),'INPUT':pin('Root-INPUT-approval.json'),'authority':pin('authority.json'),'binding':pin('derived-binding.json'),'workflow':pin('rendered-workflow.yml'),'source':pin('SOURCE.json'),'independent_source':pin('independent-source-review.json'),'activation_branch':branch,'expected_activation_parent':parent,'custody_branch':'p196-custody/full-continuation-source-741fefc214d9','native_acceptance':False,'activation':None,'main_updated':False}
save('native-continuation/controller-preparation.json',encode(result))
print(json.dumps({k:v for k,v in result.items() if k!='entries'},sort_keys=True),flush=True)
