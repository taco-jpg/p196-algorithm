#!/usr/bin/env python3
"""Seal inactive metadata and pure DATA inputs; no control/project code is executed."""
import copy,difflib,hashlib,json,shutil
from pathlib import Path
ROOT=Path(__file__).resolve().parent
P=ROOT/'packet';B=Path('/home/agent/cap_current56_original_review_0001/authority/active')
state=json.loads((ROOT/'BUILD_STATE.json').read_text());seed=json.loads((ROOT/'SEED_STATE.json').read_text())
rows=json.loads((ROOT/'ROWS_DRAFT.json').read_text());scope=state['scope'];code=state['code_files']
REQUIRED='PASS_SEVENTEENTH_NORMALIZATION57_SOURCE_CONTROL_REVIEW_INACTIVE'
def jb(o):return (json.dumps(o,indent=2,ensure_ascii=False)+'\n').encode()
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def read(n):return json.loads((P/n).read_bytes())
def put(n,b):
 if isinstance(b,str):b=b.encode()
 q=P/n;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
 rows[n]={'path':n,'mode':'100644',**fp(b),'origin':rows.get(n,{}).get('origin','current_author')}
def putj(n,o):put(n,jb(o))
def capture():
 for q in P.rglob('*'):
  if q.is_file():
   assert not q.is_symlink();n=q.relative_to(P).as_posix();put(n,q.read_bytes())
capture()
for n in ['BUILD_GATE.py','BUILD_CONTROLS.py','VALIDATOR_PREFIX.py.txt','SEAL_PACKET.py']:
 put('author/'+n,(ROOT/n).read_bytes())
for q in (ROOT/'history').iterdir():
 if q.is_file():put('author/history/'+q.name,q.read_bytes())
putj('AUTHOR_RECOVERY_HISTORY.json',{'schema':1,'runtime_replaced_after_early_freeze':True,
 'durable_early_commit':'382ae357d97a50db978900eaa23644c7019a5ce2','local_files_survived':True,
 'two_ordinary_saved_Git_read_responses_unavailable_after_reset':True,
 'recovered_using_exact_saved_Git_bodies_and_local_maps':True,'original_provider_requests':0,
 'root_task_fence_changed':False,'source_or_native_execution':False,
 'initial_data_materialization_failure':'author/history/INITIAL_MATERIALIZATION_FAILURE.json'})
putj('BASELINE_CONTRACT.json',{'schema':1,'head':seed['baseline_active'],
 'root':'research/checkpoints/f86-fourteen-three-fifteenth-seventeenth-native-20261225',
 'packet_tree':'e694a9ca9a2a14988834b67282f8b28526b5eadd','actual_files':2813,
 'genuine_review_commit':'afbd3d8459ce4e74e44f20dd304f581684461898',
 'review_file':'original56/INDEPENDENT_CONTROL_REVIEW.json',
 'review':{k:rows['original56/INDEPENDENT_CONTROL_REVIEW.json'][k] for k in ['bytes','sha256','git_blob_sha1']},
 'pins_file':'original56/gate_pins.json','pins':{k:rows['original56/gate_pins.json'][k] for k in ['bytes','sha256','git_blob_sha1']},
 'scope':state['baseline_pins']['new_scope'],'outcome':'FAILED_AGGREGATE_FIRST_TARGET_GENUINELY_ADMITTED_SEPARATELY',
 'whole_immutable_graft':'BASELINE56_PRESERVATION.json','accepted56_reexecuted':False})
putj('NATIVE_BOUNDARY.json',{'schema':1,'scope':scope,'accepted_restore_only':57,
 'only_new_modules':[state['target']['module']],'only_new_endpoints':state['target']['endpoints'],
 'ordered_stages':['compile','official_replay','imported_audit'],'max_native_processes':3,
 'stop_on_first_failure':True,'automatic_retries':0,'same_new_object_all_stages':True,
 'runtime':state['baseline_pins']['runtime'],'limits':state['baseline_pins']['limits'],
 'native_span':read('CONTROLLER_DELTA.json')['native_body'],
 'new_source_status':'PASS_UNCOMPILED','root_only_finalization_activation_original_intake':True,
 'old_source_compilations':0,'old_replays':0,'version_probes':0,'canonical_key_updates':0,
 'original_compiler_binary_sha256':None,'original_full_std_inventory':None,
 'historical_unknowns_preserved':True,'main_or_ref_update':False,
 'current_activation_or_native_acceptance':None})
putj('PRIOR_FAILURE_AND_ROLE_DISCLOSURE.json',{'schema':1,
 'prior_actual_head':seed['baseline_active'],'original_run':52036712608,'original_job':160895761513,'attempt':1,
 'failed_aggregate':True,'successful_prefix_only':state['admitted_record']['module'],
 'original_native_stage_count':4,'successful_prefix_stages':3,'failed_successor_stages':1,
 'original_log_requests':1,'original_log_closed':True,'original_artifact_requests':0,'full_ZIP_read':False,
 'genuine_prefix_admission':seed['accepted_prefix'],'failed_second_has_no_object_or_acceptance':True,
 'prior_whole_original_DATA_review':'2f805459306166d4b60c15ad14e9a3b7392262a4',
 'gate_author':'Cap / Root64 delegated author','gate_author_prior_roles':[
 'Earlier related source authorship and independent source/control reviews are retained in the exact original56 packet.',
 'Cap independently verified the original56 selected evidence and successful prefix; Root separately issued native admission.',
 'The current repaired Seventeenth source was authored by Root and independently reviewed by Audit; Cap authors this disabled control successor.'],
 'current_independent_controls':'PENDING_ROOT_REVIEW','self_approval':False})
putj('INDEPENDENT_CONTROL_REVIEW.json',{'schema':1,'status':'PENDING_INDEPENDENT_CURRENT_CONTROLS',
 'required_status':REQUIRED,'approved_scope':None,'approved_immutable_input_sha256':None,
 'approved_code_sha256':None,'native_acceptance':None,'author_is_not_current_independent_reviewer':True})
putj('FINALIZATION_CONTRACT.json',{'schema':1,'status':'DISABLED_PENDING_GENUINE_ROOT_CONTROL_REVIEW',
 'scope':scope,'actual_frozen_claim':seed['task'],'snapshot_is_not_a_live_lease_claim':True,
 'claim_recovery_requires_explicit_current_authority_amendment':True,'branch':seed['branch'],'workflow':seed['workflow'],
 'packet_root':seed['packet_root'],'required_control_status':REQUIRED,
 'control_descriptor_exact_keys':['file','sha256'],'source_review_still_required':False,
 'current_source_review':seed['genuine_source_review'],'root_source_authentication':'da16889f64d0022064cb48f349cc389137dac967',
 'current_control_review':None,'root_only_dispatch_and_intake':True,'current_workflow_is_inactive_packet_text':True,
 'future_preflight_required':True,'optional_local_project_preflight_executed':False,
 'no_proof_acceptance_from_data_checks':True,'approved_immutable_map_excludes_only':['INDEPENDENT_CONTROL_REVIEW.json'],
 'permitted_finalization':{'replace_exact_pending_review':True,'enable_gate':True,'clear_activation_blockers':True,
 'update_only_review_descriptor_and_review_file_pin':True,'copy_exact_WORKFLOW_to_dedicated_route':True,
 'source_runtime_resources_all_other_pins_unchanged':True,'root_live_same_owner_fence_recheck':True}})
putj('AUTHOR_INPUT_BINDINGS.json',{'schema':1,'actual_baseline_head':seed['baseline_active'],
 'baseline_rows_file':'BASELINE56_PRESERVATION.json','source_review_and_admission_grafts':state['grafts'],
 'fresh_whole_body_vs_exact_reuse':'Current local whole bytes are hash-joined to saved Git; unmaterialized baseline bodies retain their authenticated old SHA256 and actual Git row.',
 'historical_original56_bytes_not_reacquired':True,'new_source_unchanged':True})
binary=[n for n in sorted(rows) if (P/n).is_file() and n.endswith('.olean')]
assert binary==['accepted_custody/original/r64-fourteen-three-fifteenth-seventeenth-native/objects/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport.olean']
putj('CURRENT_BINARY_BINDINGS.json',{'schema':1,'files':[{k:rows[n][k] for k in ['path','mode','bytes','sha256','git_blob_sha1']} for n in binary],
 'source':'Whole saved original selected bytes; never a native reexecution','current_native_objects':[]})
for n in ['AUTHOR_DATA_CHECKER.js','AUTHOR_REPRODUCE_DATA.cjs']:
 if (ROOT/n).is_file():put(n,(ROOT/n).read_bytes())

# Deterministic source-to-source configuration inverses exclude recursive pin-map bytes.
config_names=['accepted_imports.json','ENDPOINTS.json','EXACT_SOURCE_CLOSURE.json','TARGET_CONTRACTS.json',
 'SOURCE_CURRENT_BINDINGS.json','DEPENDENCY_ADMISSION_RESOLUTION.json','ACTUAL_NATIVE_CLAIM.json']
config_groups=[]
for n in config_names:
 before=(P/'original56'/n).read_text()
 after=(P/n).read_text(); assert before!=after
 a=before.splitlines(True);b=after.splitlines(True);changes=[]
 for tag,i,j,k,l in difflib.SequenceMatcher(a=a,b=b,autojunk=False).get_opcodes():
  if tag!='equal':changes.append({'old_start_line':i,'old_end_line':j,'new_start_line':k,'new_end_line':l,
     'before':''.join(a[i:j]),'after':''.join(b[k:l])})
 def trans(lines,groups,reverse=False):
  out=lines[:]
  for g in reversed(groups):
   start=g['new_start_line'] if reverse else g['old_start_line'];end=g['new_end_line'] if reverse else g['old_end_line']
   prior=g['after'] if reverse else g['before'];new=g['before'] if reverse else g['after']
   assert ''.join(out[start:end])==prior;out[start:end]=new.splitlines(True)
  return ''.join(out)
 assert trans(a,changes)==after and trans(b,changes,True)==before
 config_groups.append({'path':n,'baseline_file':'original56/'+n,'before':fp(before.encode()),'after':fp(after.encode()),'changes':changes})
putj('CONFIG_DELTA.json',{'schema':1,'baseline_head':seed['baseline_active'],'groups':config_groups,
 'whole_forward_inverse_verified':True,'pin_map_transformation':'All exact original56 pins are retained under original56/; the new root pins bind all current files except themselves. Complete final pin-map projections are independently checked against actual Git rows.',
 'historical_configs_unchanged':True})

pins=copy.deepcopy(state['baseline_pins'])
pins.update(schema='p196-r64-seventeenth-normalization-native-v1',enabled=False,new_scope=scope,
 closure={'file':'accepted_imports.json','sha256':rows['accepted_imports.json']['sha256'],'expected_import_count':57},
 targets=[state['target']],control_review={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':rows['INDEPENDENT_CONTROL_REVIEW.json']['sha256']},
 native_task_fence=1,activation_blockers=['GENUINE_CURRENT_ROOT_CONTROL_REVIEW','ROOT_LIVE_SAME_OWNER_FENCE_CHECK','ROOT_ONLY_DISTINCT_ROUTE_FINALIZATION'],
 proposed_branch=seed['branch'],proposed_workflow=seed['workflow'],source_authorities=state['source_authorities'],
 current_source_commits=[seed['repaired_source']],current_source_review_commits=[seed['genuine_source_review']],
 current_source_context_commit=seed['repaired_source'],current_source_review_commit=seed['genuine_source_review'],
 accepted57_root_acceptance_commit=seed['accepted_prefix'],accepted_three_fifteenth_custody_commit='b12865accda83f91cac2cdaa06e65a5f2dc1d9c2',
 original_accepted56_bootstrap=seed['baseline_active'],root_current_source_authentication='da16889f64d0022064cb48f349cc389137dac967')
pins['files']={}
putj('gate_pins.json',pins)
projection_before={k:v for k,v in state['baseline_pins'].items() if k not in ['files','control_review']}
projection_after={k:v for k,v in pins.items() if k not in ['files','control_review']}
putj('PIN_SCOPE_DELTA.json',{'schema':1,'excluded_exact_fields':['files','control_review'],
 'before':projection_before,'after':projection_after,'before_fp':fp(jb(projection_before)),
 'after_fp':fp(jb(projection_after)),'original_full_pins_file':'original56/gate_pins.json',
 'current_files_rule':'All exact actual current files except gate_pins.json; unchanged historical original56 entries included.',
 'control_descriptor_rule':'Exactly file and sha256, bound to current pending/genuine report bytes.'})
if not(P/'AUTHOR_DATA_CHECKS.json').is_file():putj('AUTHOR_DATA_CHECKS.json',{'schema':1,'status':'AUTHOR_CHECKS_NOT_EXECUTED_YET','checks':[]})
for n in ['BODY_BINDINGS.json','CONTROL_REVIEW_REQUIREMENTS.json','AUTHOR_DATA_INPUT_RECIPE.json','PACKET_MANIFEST.json']:
 if not(P/n).is_file():putj(n,{'schema':1,'status':'SEAL_PREPARATION'})
capture()
requirements={'schema':1,'required_status':REQUIRED,'approved_scope':scope,'limits':state['baseline_pins']['limits'],
 'current_claim':seed['task'],'current_file_count':len(rows),'pin_count':len(rows)-1,'immutable_approval_count':len(rows)-2,
 'immutable_approval_excludes_only':['INDEPENDENT_CONTROL_REVIEW.json'],'approved_handoff_file':'ACCEPTED57_HANDOFF.json',
 'descriptor_exact_keys':{'control_review':['file','sha256'],'closure':['file','sha256','expected_import_count']},
 'code_files':code,'approved_code_sha256':{n:rows[n]['sha256'] for n in code},'source_authorities':state['source_authorities'],
 'controller_inverse_groups':8,'workflow_inverse_groups':7,'config_inverse_groups':len(config_groups),
 'whole_native_body_bytes':3921,'whole_native_body_sha256':'cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4',
 'baseline_complete_body_count':2813,'current_target_native_approval':False,
 'required_review_fields':['schema','status','approved_scope','approved_limits','approved_code_sha256','approved_immutable_input_sha256','approved_workflow_sha256','approved_input_handoff_sha256'],
 'reviewer_must_read_whole_current_code_and_real_authority_schemas':True,
 'author_data_recipe':'AUTHOR_DATA_INPUT_RECIPE.json','review_obligations':[
 'Exact failed b496 baseline, all 56 accepted records/providers unchanged and original3921 native/resource guards.',
 'Genuine 92a9 first-only admission from failed aggregate; restored original object and actual permission-only mode420.',
 'Genuine bb5b repaired full17/14/five source and whole da168 Root authentication, exact all source and audit bytes.',
 'Strict current task/fence1 and root-only future active review, immutable maps and dedicated unlaunched route.',
 'One new target, same-object compile/replay/full audit, stop first failure and preserve all original evidence.',
 'All reversible DATA transformations and exact current 58/95/5 graph; no old successful stage rerun.'],
 'current_independent_reviewer':'Root','current_gate_author':'Cap','prior_role_disclosure':'PRIOR_FAILURE_AND_ROLE_DISCLOSURE.json'}
putj('CONTROL_REVIEW_REQUIREMENTS.json',requirements)
excluded=['gate_pins.json','AUTHOR_DATA_CHECKS.json','BODY_BINDINGS.json','PACKET_MANIFEST.json','AUTHOR_DATA_INPUT_RECIPE.json']
bodyrows=[{k:r[k] for k in ['path','mode','bytes','sha256','git_blob_sha1']} for n,r in sorted(rows.items()) if n not in excluded]
putj('BODY_BINDINGS.json',{'schema':1,'rows':bodyrows,'excluded_recursive_seals':excluded,'complete_current_file_count':len(rows)})
putj('PACKET_MANIFEST.json',{'schema':1,'status':'DISABLED_CURRENT57_SOURCE_CONTROL_PACKET','scope':scope,
 'total_files':len(rows),'pins':len(rows)-1,'immutable_approval_count':len(rows)-2,'code_files':len(code),
 'original56_exact_reuses':2813,'grafts':[{k:v for k,v in g.items() if k!='rows'} for g in state['grafts']],
 'current_sources_and_audits_unchanged':True,'runtime_and_helpers_unchanged':True,
 'new_target_status':'PASS_UNCOMPILED','source_closure':{'nodes':58,'project_edges':95,'standard_edges':5},
 'early_code_commit':'382ae357d97a50db978900eaa23644c7019a5ce2','expected_parent':'382ae357d97a50db978900eaa23644c7019a5ce2',
 'whole_source_control_readback_required':True,'current_independent_control_approval':None,
 'original_native_actions_by_author':0,'root_only_finalization':True})
# Recipe order is explicit and reproducible. Historical binary bodies remain exact Git reuses.
paths=['gate_pins.json']+sorted(n for n in rows if (P/n).is_file() and n not in binary+['gate_pins.json','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json'])
for n in paths:(P/n).read_bytes().decode('utf-8')
putj('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'paths':paths,'self_file':'AUTHOR_DATA_INPUT_RECIPE.json',
 'files_insertion_order':'paths exactly, then self_file','binary_paths':binary,
 'actual_rows':'Every actual current Git leaf with path/mode/bytes/sha256/git_blob_sha1; sorted lexicographically by path.',
 'entrypoint':'verifySeventeenth57Gate({files,rows,binary},H)','H':'fingerprint UTF-8 text, bytePin whole bytes, canon, buildGitTree',
 'permitted_execution':'Only the published pure DATA checker; never controller/helper/Lean/AST/model.',
 'unchanged_unmaterialized_original56_files':'Exact authenticated actual Git rows; historical whole-read coverage stays qualified.'})
capture()
pins['files']={n:r['sha256'] for n,r in sorted(rows.items()) if n!='gate_pins.json'}
pins['control_review']={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pins['files']['INDEPENDENT_CONTROL_REVIEW.json']}
putj('gate_pins.json',pins)
output=[{k:r[k] for k in ['path','mode','bytes','sha256','git_blob_sha1']} for n,r in sorted(rows.items())]
(ROOT/'CURRENT_GIT_ROWS.json').write_bytes(jb(output))
(ROOT/'CURRENT_LOCAL_FILE_MAP.json').write_bytes(jb({n:{**r,'local':str(P/n)} for n,r in sorted(rows.items()) if(P/n).is_file()}))
print(json.dumps({'rows':len(rows),'pins':len(pins['files']),'immutable':len(rows)-2,'code':len(code),'text_recipe':len(paths)+1,
 'binary':len(binary),'controller':rows['run_gate.py'],'workflow':rows['WORKFLOW.yml'],'sealed':True}))
