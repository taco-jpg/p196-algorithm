from pathlib import Path
import ast,hashlib,json,sys
root=Path(sys.argv[1]);records=[]
def check(n,v):records.append({'name':n,'pass':v is True})
def load(n):return json.loads((root/n).read_text())
def pin(p):
 b=Path(p).read_bytes()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
scope=load('FENCE_ROTATION_SCOPE.json');delta=load('EXACT_FENCE_DELTA.json')
old=(root/'reference/FENCE1_VERIFY_THREE_STAGES.py').read_text();new=(root/'verify_three_stages.py').read_text()
check('exact_two_assertion_groups',len(delta['operations'])==2)
forward=old
for i,op in enumerate(delta['operations']):
 check('unique_before_'+str(i),forward.count(op['before'])==1)
 forward=forward.replace(op['before'],op['after'],1)
check('full_forward_exact',forward==new)
inverse=new
for i,op in enumerate(reversed(delta['operations'])):
 check('unique_after_'+str(i),inverse.count(op['after'])==1)
 inverse=inverse.replace(op['after'],op['before'],1)
check('full_inverse_exact',inverse==old)
check('old_runner_binding',pin(root/'reference/FENCE1_VERIFY_THREE_STAGES.py')==delta['baseline']==scope['operational_runner_expected_before'])
check('new_runner_binding',pin(root/'verify_three_stages.py')==delta['current']==scope['proposed_runner'])
check('new_python_ast_valid',isinstance(ast.parse(new),ast.Module))
check('whole_stage_engine_unchanged',new[new.index('current_charge=Decimal(0)'):]==old[old.index('current_charge=Decimal(0)'):])
check('top_level_fence2_assertion',"authority['fence']==2" in new)
check('task_fence2_assertion',"authority['task']['fence']==2" in new)
check('old_authority_fence_assertions_absent',"authority['fence']==1" not in new and "authority['task']['fence']==1" not in new)
claim=load('ACTUAL_FENCE2_CLAIM.json')['task']
check('exact_claim_payload',claim==scope['actual_task'])
check('claim_bytes',pin(root/'ACTUAL_FENCE2_CLAIM.json')==scope['claim_binding'])
check('same_task_owner',claim['taskId']=='p196-f86-normal-sixteen-upper-nine-matched-return' and claim['agentNumber']==468 and claim['owner']=='bowen')
check('actual_fence2_active_snapshot',claim['fence']==2 and claim['status']=='active' and claim['resultEventId'] is None)
check('actual_issuance_timestamps',claim['updatedAt']==1798471325608 and claim['expiresAt']==1798472225608)
operative=Path(scope['operational_root'])
check('operational_fence1_runner_not_overwritten',pin(operative/'verify_three_stages.py')==scope['operational_runner_expected_before'])
check('operational_input_map_unchanged',pin(operative/'INPUT_BINDINGS.json')==scope['current_inputs'])
check('operational_history_unchanged',pin(operative/'PRIOR_ATTEMPT_HISTORY.json')==scope['current_history'])
inputs=json.loads((operative/'INPUT_BINDINGS.json').read_text())
check('source_commit_unchanged',inputs['source_commit']==scope['current_source']['commit']=='dbc565db26edcdeb3d4f91e2f4b030def8e394dc')
check('source_readback_unchanged',inputs['source_readback']==scope['current_source']['readback']=='36b52e502206d21a58ab8a9ef5cc9f582f8ce53f')
check('two_source_files_exact',pin(inputs['sources']['source']['path'])==scope['current_source']['binding'] and pin(inputs['sources']['audit']['path'])==scope['current_source']['audit'])
check('unchanged67_and1476_map',len(inputs['objects'])==67 and len(inputs['runtime_and_standard'])==1476)
check('strict_runtime_guard_retained',"len(inputs['objects'])==67 and len(inputs['runtime_and_standard'])==1476" in new)
check('strict_cost_guard_retained',"prior==Decimal('16.867842739')" in new)
check('separate_parent_cost_retained',scope['parent_all_component_seconds_separate']=='46.888642463' and scope['parent_failed_seconds_included']=='11.441272490')
check('cpu2_and_strict_limits_retained',scope['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':2})
check('old_fence1_candidate_preserved',scope['historical_preparation']['commit']=='1e11647ae2d376edca6f9fd9a27c8530558cc21b' and scope['historical_readback']['commit']=='03bf8da2959dc6b43c0918ccada91a9203152639')
review=load('reference/ROOT_FENCE1_CONTROL_REVIEW.json')
check('root_fence1_review_bound',pin(root/'reference/ROOT_FENCE1_CONTROL_REVIEW.json')==scope['completed_fence1_review']['control_binding'])
check('root_fence1_binding_bound',pin(root/'reference/ROOT_FENCE1_COMPLETE_BINDING.json')==scope['completed_fence1_review']['binding'])
check('root_fence1_review_requires_overlay',review['f1_metadata_historical'] is True and review['fresh_f2_overlay_required'] is True)
check('root_fence1_control_did_not_activate',review['native_authority'] is False and review['native_processes']==0)
check('proposed_application_not_applied',scope['proposed_application']['applied'] is False and scope['proposed_application']['apply_only_after_root_current_binding_and_grant'] is True)
check('overlay_disabled',scope['native_enabled'] is False and scope['current_root_retry_authority'] is None)
check('no_new_native_execution',scope['native_processes_started']==0 and not (operative/'ACTIVATION_CONSUMED.json').exists() and not (operative/'LEAN_VERIFICATION.json').exists())
check('no_new_object',scope['new_object'] is None and not (operative/'objects/NormalSixteenUpperNineMatchedReturn.olean').exists())
check('old274_not_rerun',scope['author274_suite_rerun'] is False)
result={'schema':1,'status':'PASS' if all(x['pass'] for x in records) else 'FAIL','checks':len(records),'passed':sum(x['pass'] for x in records),'failed':sum(not x['pass'] for x in records),'records':records,'operational_runner_changed':False,'prior274_rerun':False,'native_runs':0}
out=root/'CURRENT_FENCE2_DATA_REPORT.json';body=json.dumps(result,indent=2)+'\n'
if out.exists():assert out.read_text()==body
else:
 with out.open('x') as f:f.write(body)
print(json.dumps({'status':result['status'],'checks':result['checks'],'failed_names':[r['name'] for r in records if not r['pass']]}))
