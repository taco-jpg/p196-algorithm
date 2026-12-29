from pathlib import Path
import ast,copy,hashlib,json
BASE=Path('/workspace/p196-prior-review301/full-continuation')
BEFORE,AFTER=BASE/'before',BASE/'after'
OUT=BASE/'package';OUT.mkdir(exist_ok=True)
def pin(raw):
    if isinstance(raw,str): raw=raw.encode()
    return dict(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest())
def enc(value): return (json.dumps(value,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()
def read(name): return json.loads((BEFORE/name).read_bytes())
def save(name,value):
    raw=enc(value);(OUT/name).write_bytes(raw);return pin(raw)
def pair(value): return {k:value[k] for k in ('bytes','sha256')}
tree=ast.parse((AFTER/'compilation_progress.py').read_bytes())
DONOR=next(ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='DONOR' for t in n.targets))
OLD={name:pin((BEFORE/name).read_bytes()) for name in ('source-manifest.json','contract.json','recipe.json','role-interface.json','binding-template.json','authority-template.json')}
CENSUS={'git_blob':'b8489b3ec78c1dbdf5bb1ba9bd2f71f2fe3f14a8','bytes':3027,'sha256':'578b469e41e3622aec9d2a54722f5db8d57ed2d10a4426d4f444c56e461ad707'}
DATA_REVIEW={'git_blob':'cb50562877db1ff6ef31755324191d35a93b12d8','bytes':7363,'sha256':'5daab42c7936527037bc7e9a621481fc2c01b895867116fc6a3138289872b793'}
AUTHOR=pin((BASE/'author-fixtures-2/author-run.json').read_bytes())
FAILED_AUTHOR=pin((BASE/'author-fixtures-1/author-run.json').read_bytes())
MODE='same-policy-build-progress'
manifest=read('source-manifest.json')
controls=[{'path':r['path'],'mode':r['mode'],**pin((AFTER/r['path']).read_bytes())} for r in manifest['files']]
donor_files=[{'path':'inputs/compilation-progress/'+n,'mode':'100644',**v['identity']} for n,v in DONOR['files'].items()]
assert len(controls)==12 and len(donor_files)==10
manifest.update(scope='SOURCE-only exact00e9 same-policy compilation-progress continuation. No native acceptance or runtime fit is asserted.',mode=MODE,files=controls,predecessor=OLD['source-manifest.json'],explicit_step_budget_minutes=360,explicit_step_count=17,current_census_context=CENSUS,actual_candidate=DONOR['candidate'],required_assembly_fence=26,required_transport_fence=28,inactive_retained_controls=[],input_data_files=manifest['input_data_files']+donor_files)
manifest['historical_census_context']=read('source-manifest.json')['current_census_context']
manifest['fresh_boundary']={'restore':True,'fallback':False,'old_project_build_artifacts':'Only the complete marker-bound exact donor build census.','inherited_replay_credit':0,'all_current_official_replays_required':True,'post_attempt_source_bound_progress_save':'Unchanged guarded save. Later reuse requires separately reviewed source and genuine Root authority.'}
manifest['authoring_execution']={'python':True,'syntax':True,'AST':True,'tests':True,'native':False,'cache':False,'originals':False,'ref_mutation':False,'scope':'Local author synthetic suite only; no GitHub execution.','receipt':AUTHOR,'preserved_failed_draft':FAILED_AUTHOR}
manifest['actual_synthetic_test_count']=None
manifest.update(progress_donor=DONOR,cache_metadata_seconds=45,cache_restore_step_minutes=2,source_counts=DONOR['source_counts'],donor_DATA_review=DATA_REVIEW)
roles=read('role-interface.json');restored=roles['removed_active_roles']
assert len(restored)==18 and len(roles['required_original_roles'])==50
roles.update(predecessor=OLD['role-interface.json'],active_mode=MODE,required_original_roles=roles['required_original_roles']+restored,required_full_roles=68,optional_original_roles=[roles['removed_optional_role']],removed_active_roles=[],removed_optional_role=None)
roles['counts'].update(official_replays_required=7492,baseline_materialization_roles=75,current_materialization_roles=92,maximum_with_conditional_retained_ledger=93)
roles['full_aliases']='Sort all68 required names, plus the ledger only when its complete census proves presence. Assign contiguous full-original-XX.bin aliases; no positional inheritance.'
roles['schemas'].update(execution='p196.compiler-policy.same-policy-full-continuation.v1',cache_preflight_action='same-policy-compilation-progress-fresh-replay-required',runtime_transition_status='AUTHORIZED_SAME_POLICY_BUILD_PROGRESS_RUNTIME_SETUP',root_authority_status='ROOT_AUTHORIZED_SINGLE_SAME_POLICY_FULL_CONTINUATION')
roles['existing_donor_input_roles']={n:v['identity'] for n,v in DONOR['files'].items()}
roles['donor_role_custody']='Ten donor/ roles are already-retained immutable inputs, not new Actions requests. Eight other added roles are current metadata/restored originals. The optional retained ledger grants zero acceptance.'
roles['consumer_implementation']='A distinct consumer/bootstrap/exporter SOURCE must implement this domain and preserve the mandatory40-test gate before packaging acceptance. It is not approved by this producer SOURCE.'
role_pin=save('role-interface.json',roles)
manifest['original_role_interface']=role_pin
manifest_pin=save('source-manifest.json',manifest)
binding=read('binding-template.json')
binding.update(purpose='Inert continuation template. Derive the whole binding from authenticatedd38e by changing only control_files and compiler_policy_execution.',candidate_commit=DONOR['candidate']['commit'],candidate_tree=DONOR['candidate']['tree'],control_files={r['path']:pair(r) for r in controls})
binding['compiler_policy_execution']={'schema':'p196.compiler-policy.same-policy-full-continuation.v1','mode':MODE,'source_state_sha256':None,'donor':DONOR,'cache_restore_allowed':True,'cache_fallback_allowed':False,'compilation_progress_only':True,'inherited_replay_acceptance':False,'fresh_official_replays_required':7492,'accepted_unchanged_count_required':0,'prior_probe_success_required':False,'native_acceptance':False}
binding_pin=save('binding-template.json',binding)
authority=read('authority-template.json')
authority.update(mode=MODE,cache_restore_allowed=True,progress_donor=DONOR,compilation_progress_only=True,fresh_official_replays_required=7492,accepted_unchanged_count_required=0)
authority_pin=save('authority-template.json',authority)
contract=read('contract.json')
contract.update(predecessor=OLD['contract.json'],source_manifest=manifest_pin,mode=MODE,current_census_context=CENSUS,actual_candidate=DONOR['candidate'],original_role_interface=role_pin)
contract['historical_census_context']=read('contract.json')['current_census_context']
contract['controls']['source']=manifest_pin
contract['requirements'].update(empty_project_cache_before_runtime=False,cache_restore=True,donor_metadata_retirement=True,exact_donor_marker_and_complete_cache_census=True,retire_only_after_complete_original_retention=True,fresh_runtime_binding_and_empty_replay_ledger_before_native=True,all40_policy_tests_current=True)
contract['budgets'].update(explicit_step_minutes=360,cache_metadata_seconds=45,cache_restore_step_minutes=2)
contract['authority'].update(assembly_fence=26,transport_fence=28)
contract.update(progress_donor=DONOR,actual_restored_census=None,runtime_fit=None,local_author_fixtures={'receipt':AUTHOR,'tests':40,'github_native_or_authority_credit':False,'earlier_failed_fixture_run':FAILED_AUTHOR})
contract['final_binding_order']=[
 'Reuse the accepted complete immutable00e9/cf938 source and exact Census; newer migrations do not change this native candidate.',
 'Authenticate all twelve current controls and complete oldd38e binding. Derive a distinct binding changing only control_files and compiler_policy_execution; all source/runtime/native-command/cache-epoch values remain exact.',
 'Independently review the full derived binding, donor DATA and finite SOURCE. Root issues genuine current26/28 SOURCE/INPUT and finite authority, requiring all7492 fresh replays.',
 'Use the exact donor branch for cache visibility. Root reviews a new controller with sole terminalebdd parent and checks actual head, fresh leases and finite time before one nonforce update.',
 'Run all40 tests, exact bounded metadata preflight, strict restore and complete marker/file census. Retain then retire only donor marker/runtime binding/ledger; build bytes remain exact.',
 'Run unchanged official preparation and full verification, all7492 fresh replays,8181/8185 source joins and five fresh audits. Timeout remains failure and only preserves new progress for separate later review.',
 'Distinct consumer/exporter SOURCE must admit this progress interface and all40 tests before package acceptance; producer execution does not imply consumer or Final11 acceptance.'
]
contract_pin=save('contract.json',contract)
recipe=read('recipe.json')
recipe.update(predecessor=OLD['recipe.json'],source_manifest=manifest_pin,runtime_contract=contract_pin,role_interface=role_pin,binding_template=binding_pin,authorization_template=authority_pin,current_observed_census=CENSUS)
recipe['preparation_boundary']='Producer-first fixed00e9 continuation. Candidate and source counts are fixed; new whole binding, genuine grants, controller, restore availability, runtime outcome and downstream consumer acceptance remain separately unbound.'
recipe['input_materialization'].update(control_files=controls,input_data_files=manifest['input_data_files'],controller_static_leaf_count=33,expected_total_controller_leaf_count=36,required_source_parent=DONOR['controller_commit'])
recipe['workflow_rendering']['template']=next({k:r[k] for k in ('bytes','sha256','git_blob')} for r in controls if r['path']=='workflow.yml.in')
recipe['unchanged_bounds']['explicit_step_minutes']=360
recipe['step_budget_transition']={'before':358,'after':360,'job_limit':360,'only_new_step_minutes':2,'metadata_phase_seconds':45,'metadata_inside_existing_control_step_minutes':1}
recipe['runtime_order']=[
 'Authenticate controls and genuine authority; run exact one-request key/ref cache metadata within45s inside the existing1min control step. No restore occurs in this preflight.',
 'Run all40 policy tests within45s, checkout00e9/cf938, then perform the sole exact-key restore within2min, fail-on-cache-miss with no prefix or fallback.',
 'Authenticate ten donor inputs, exact failed phase, source/runtime tuple, marker and complete regular cache census. Retain complete old marker/runtime binding/ledger before retiring only those metadata files.',
 'Require unchanged build census; prepare unchanged official runtime and sole-j1 wrappers; require a fresh runtime binding and no inherited ledger or replay credit.',
 'Run unchanged18480s full phase with1200s per file,8GiB virtual memory,64MiB stack andj1. Require all7492 fresh replays,8181/8185 input identities and every registered endpoint axiom obligation.',
 'Execute incoming/twelve/fourteen/OneLow/Full22 fresh full-type and axiom phases in the same5min step, each270s. Bind complete report and unchanged standard axioms.',
 'Retain complete bounded streams and actual status. Unchanged guarded save preserves exact new progress after success or timeout; later reuse needs separately reviewed source and Root authority.',
 'Preserve complete new originals. Join already-held donor roles without new Actions acquisition. Separate consumer SOURCE must admit68 roles plus conditional ledger and preserve all40 tests; no archive or runtime fit is inferred.'
]
recipe['final_source_steps']=[{'step':i+1,'action':s,'actual':None} for i,s in enumerate(contract['final_binding_order'])]
recipe['final_source_steps'][1]['old_binding']=DONOR['files']['final-binding.json']['identity']
recipe['qualifications']=[
 'Local author40-tests passed; source-bound GitHub tests remain mandatory. No native, cache restore, original intake, authority or reference action occurred.',
 'Earlier38/40 local result remains immutable. Importing progress before the temporary verifier mock corrected test setup without relaxing production checks.',
 '2081 Built records are a visible output lower bound only; later process observations continued. No total cache count, stall or runtime-fit inference is made.',
 'Actual cache availability and complete restored census remain required. The4,014,086-byte marker was recorded by the donor but its body must be authenticated on restore.',
 'Historical23/25 branch label is exact cache scope. New operative ownership is26/28. Genuine grants and controls are null until Root binds them.',
 'Failure and prior source bytes stay preserved. No automatic later continuation, inherited replay, consumer acceptance or canonical mutation is authorized.'
]
contract['status']='SOURCE_ONLY_FIXED_SOURCE_CONTINUATION_UNEXECUTED'
contract_pin=save('contract.json',contract)
recipe['runtime_contract']=contract_pin
recipe['status']='SOURCE_ONLY_FIXED_SOURCE_BINDING_AND_EXECUTION_UNBOUND'
recipe['actual']['final_candidate']=DONOR['candidate']
recipe['binding_derivation']={'author_script':pin((BASE/'derive_binding.py').read_bytes()),'argv':['python3','-I','-B','derive_binding.py','--controls','<complete-current-control-directory>','--manifest','<this-source-manifest>','--manifest-sha256',manifest_pin['sha256'],'--donor-binding','<whole-authenticated-d38e>','--output','<new-exclusive-final-binding.json>'],'expected_changed_top_level_fields':['control_files','compiler_policy_execution'],'all_other_parsed_values_identical':True,'old_whole':DONOR['files']['final-binding.json']['identity'],'bounded_old_parts':pin((BASE/'evidence/donor-binding-parts.json').read_bytes()),'actual_output':None,'scope':'Author-side preparation only, not an additional controller leaf or native command.'}
recipe_pin=save('recipe.json',recipe)
save('donor.json',DONOR)
save('metadata-summary.json',{'manifest':manifest_pin,'contract':contract_pin,'recipe':recipe_pin,'roles':role_pin,'binding_template':binding_pin,'authority_template':authority_pin,'controls':controls,'donor_inputs':donor_files,'actuals':{k:None for k in ['binding','authority','controller','run','restored_census','native','consumer']}})
print(json.dumps({'manifest':manifest_pin,'contract':contract_pin,'recipe':recipe_pin,'roles':role_pin,'static_leaves':33,'total_leaves':36},sort_keys=True))
