from pathlib import Path
import ast, hashlib, json
base=Path('/workspace/scratch/ffba608bf883/p196-runtime')
p=base/'accepted488-preparation'
raw=(p/'inputs.json').read_bytes()
inp=json.loads(raw)
expected=json.loads((base/'root-pins34/expected_original34_metadata_inputs.json').read_bytes())
checks=[]
def check(name, value):
    checks.append({'name':name,'pass':bool(value)})
check('input_sha',hashlib.sha256(raw).hexdigest()=='582194ec3fd4a8cf5e2a7e47baf5abf1930d21e8772d7e53a6e1872b86b87cae')
check('reader_sha',hashlib.sha256((p/'recover_metadata.py').read_bytes()).hexdigest()=='d99ab062aa8674fe2bda62b44b9b97060ec0b2530d9d6752442ce49fa8c93ecb')
check('root_expected_sha',hashlib.sha256((base/'root-pins34/expected_original34_metadata_inputs.json').read_bytes()).hexdigest()=='c9d59e40f86dfe4ae4a4918cf4b45d68f2314691c26dc242f0f597abd9df7190')
ast.parse((p/'recover_metadata.py').read_text())
check('reader_ast_parses',True)
for field, key in [('expected_published_files','publication_files'),('original_receipt_pins','receipt_pins'),('recorded_member_hashes','recorded_hashes'),('artifact','artifact'),('source_publication','source_publication'),('controller_publication','controller_publication')]:
    check('exact_'+field,inp[field]==expected[key])
for name,row in expected['publication_files'].items():
    check('publication:'+name,inp['expected_published_files'].get(name)==row)
check('root_members',inp['exact_root_members']==['plan.json','accepted486.json','intake.json','prepare_status.json','reuse_prepare_status.json','static_review_validation.json','static_review_validation.log','trusted_build.py'])
check('counts',inp['expected_counts']=={'blocked':21,'endpoint_audits':6,'failed':4,'passed':2,'prior_accepted_pairs':486,'prior_history_members':5439,'published_controls':28,'published_intake':894,'published_sources':465,'requested_endpoint_audits':57,'stdout_receipts':11,'targets':27,'zip_members':8756})
check('original_identity',(inp['original_run'],inp['original_job'],inp['original_head'])==(51794174954,160122233004,'7dbb458041370d69ac7d9c9b98fcb3d6021eb12a'))
check('old_core',inp['accepted486_core_sha256']=='90a55598bd67c0b58f3ca999c80fe07c57d49fd65eb1e6721f4c9128e0d78aee')
check('new_core',inp['accepted488_core_sha256']=='910d97066c6dcccb92f58b4fb3bcd524320f50a17dff3e123452d26ff948e42c')
check('original_gate',inp['original_gate_sha256']==expected['recorded_hashes']['new_target_gate/receipt.json'])
check('original_root_acceptance',inp['root_original_review_sha256']=='aa53a7e67afe871cad5a067cf2df66437831e0709fca8d298eedd344cc0f96b0')
for name in ['accepted_rows_calls','checker_calls','compiler_calls','intake_calls','numeric_queries']:
    check('zero_'+name,inp[name]==0)
check('no_proof_execution',inp['new_original_proof_execution'] is False)
check('no_acceptance_change',inp['accepted_count_changed'] is False)
check('prior_intake_identity',inp['prior_intake_binding_preparation_read']['sha256']=='d77e2d3b8c36ab1daa645e141a6e4d723bbb6a4d668673bfb44fc3fed838f83b')
result={'schema':'ffba-accepted488-root-local-input-review-v1','status':'PASS' if all(c['pass'] for c in checks) else 'FAIL','check_count':len(checks),'checks':checks,'metadata_reader_executed':False,'compiler_calls':0,'original_archive_opened_by_reviewer':False}
(p/'root_input_validation.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'check_count':len(checks),'failed':[c for c in checks if not c['pass']]}))
