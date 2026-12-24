from pathlib import Path
import hashlib,json,importlib.util,ast,difflib,os
D=Path('/tmp/p196_r77_length4/gate_held');B=Path('/tmp/p196_r77_dfs16/gate_v2')
def meta(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def h(n):return meta(D/n)['sha256']
def write(n,v):(D/n).write_text(json.dumps(v,indent=2)+'\n')
p=json.loads((D/'input_plan.json').read_text());t=p['targets'][p['target_order'][0]];base=json.loads((B/'manifest.json').read_text())
m={'schema':'p196.lengthtransport4.held-hosted-controls.v1','repository':p['repository'],
 'branch':'research/serotine77-tailbridge-verify-20261224','payload_prefix':'research/ci/serotine77_length4',
 'root_owned_future_workflow_path':'.github/workflows/research-serotine77-tailbridge.yml',
 'status':'HELD_AWAITING_GENUINE_LOADEDTABLES11_ACCEPTANCE','ready_to_execute':False,'launch_enabled':False,
 'ownership':{'author_manager':88,'native_verifier':77,'task':'p196-k1-lengthtransport4-exclusive-lean-verification','fence':1,
 'owner_assignment_event':4506,'root_acknowledgment_event':4524},
 'controller_sha256':h('controller.py'),'bounded_sha256':h('bounded.py'),'input_plan_sha256':h('input_plan.json'),
 'existing_blob_bindings_sha256':h('existing_blob_bindings.json'),'existing_blob_tree_entries_sha256':h('existing_blob_tree_entries.json'),'required_blobs_sha256':h('required_blobs.txt'),
 'target_order':p['target_order'],'accepted_module_count':6,'required_accepted_module_count':7,'pending_dependency_count':1,
 'new_endpoint_count':4,'project_closure_count':8,'source_checkpoint':t['source_checkpoint'],
 'source_sha256':t['source_sha256'],'audit_sha256':t['audit_sha256'],'contracts_sha256':t['contracts_sha256'],
 'reused_independent_review_sha256':h('provenance/INDEPENDENT_REVIEW.md'),
 'loaded_original_source_sha256':'01221bb6ec8633208270a7a36a4b4187db34dfa5674e6f74a3d6b0d6554598bb',
 'loaded_object_sha256':None,'loaded_acceptance_intake_sha256':None,'loaded_acceptance_checkpoint':None,
 'loaded_object_receipt_transport':None,'requires_reviewed_loaded_intake_revision':True,
 'hold_reason':'Original LoadedTables11 source is unaccepted. Its genuine compile object, SAME-object replay, full11 type/axiom audit, raw receipts/logs and transport bindings are unavailable. This held controller cannot be enabled by flipping manifest flags.',
 'source_binding_qualification':p['historical_binding_qualification'],
 'native_stage_order':['strict-compile','official-same-object-replay','imported-types-and-axioms'],
 'target_native_stage_budget':3,'official_checker_bootstrap_budget':1,
 'accepted_dependency_compilations':0,'accepted_dependency_replays':0,'norm_original_warning_as_error':False,
 'new_mathematical_review_performed':False,'local_native_invocations':0,'workflow_created':False,'workflow_activation':False,
 'no_other_target_reruns':True,'p196_resolution_claim':False}
for k in ['official_release_url','official_release_archive_sha256','compiler_sha256','checker_repository','checker_source_commit','checker_sha256','limits','strict_flags','allowed_axioms']:m[k]=base[k]
write('manifest.json',m)
spec=importlib.util.spec_from_file_location('length4_held',D/'controller.py');mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
mod.validate_metadata(h('manifest.json'))
for k in ['accepted_modules','transport','norm_qualification']:assert p[k]==json.loads((B/'input_plan.json').read_text())[k]
assert (D/'bounded.py').read_bytes()==(B/'bounded.py').read_bytes()
oldc=(B/'controller.py').read_text();newc=(D/'controller.py').read_text()
oldf={x.name:ast.get_source_segment(oldc,x) for x in ast.parse(oldc).body if isinstance(x,ast.FunctionDef)}
newf={x.name:ast.get_source_segment(newc,x) for x in ast.parse(newc).body if isinstance(x,ast.FunctionDef)}
unchanged=['check_inputs','bind_runtime','axioms','main'];assert all(oldf[k]==newf[k] for k in unchanged)
for forbidden in ['ORIGINAL_SOURCE_SHA','REPAIR_SHA','declaration_header','repair_data','failed_run','DFS.original']:assert forbidden not in newc
os.environ.update(GITHUB_REPOSITORY=m['repository'],GITHUB_REF_NAME=m['branch'],GITHUB_EVENT_NAME='push',GITHUB_RUN_ATTEMPT='1')
try:mod.control(h('manifest.json'));raise RuntimeError('held control unexpectedly passed')
except AssertionError as exc:
 assert 'HELD:' in str(exc);hold_message=str(exc)
report={'status':'HELD_STATIC_SOURCE_PLAN_CHECKS_PASS','native_invocations':0,'metadata_validator':'PASS','source':meta(D/t['source_file']),
 'audit':meta(D/t['audit_file']),'contracts':meta(D/t['contracts_file']),'controller':meta(D/'controller.py'),'manifest':meta(D/'manifest.json'),
 'reused_independent_review':meta(D/'provenance/INDEPENDENT_REVIEW.md'),'new_mathematical_review_performed':False,
 'checks':{'four_contracts':True,'explicit_outer_arguments':23,'six_accepted_records_unchanged':True,'one_unaccepted_loaded_dependency':True,
 'closure_nodes':8,'existing_transport_refs':33,'all_loaded_object_and_receipt_bindings_null':True,
 'hold_guard_rejection':hold_message,'bounded_helper_unchanged':True,'native_runtime_and_flags_unchanged':True,
 'unchanged_baseline_functions':unchanged,'no_inherited_dfs_repair_assumptions':True,'workflow_created':False},
 'pending_native_result':True,'p196_resolution_claim':False}
write('static_validation.json',report)
(D/'controller-delta.diff').write_text(''.join(difflib.unified_diff(oldc.splitlines(True),newc.splitlines(True),fromfile='proven-dfs16-v2/controller.py',tofile='held-lengthtransport4/controller.py')))
print(json.dumps({'controller':meta(D/'controller.py'),'manifest':meta(D/'manifest.json'),'plan':meta(D/'input_plan.json'),'hold_guard':hold_message,'native_invocations':0},indent=2))
