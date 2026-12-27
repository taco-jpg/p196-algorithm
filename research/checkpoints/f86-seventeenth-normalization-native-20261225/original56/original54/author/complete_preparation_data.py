"""Prepare inert metadata from retained exact bodies. Never run project programs."""
from pathlib import Path
import json,hashlib,copy,shutil

R=Path('/home/agent/uniform_three_zero_cut54_gate_0001');P=R/'packet'
B=Path('/home/agent/uniform_four_fifteenth53_gate_0001/packet')
C=Path('/workspace/scratch/f86b97150128/current-recovery/fourteen-three-zero-cut')
def J(n):return json.loads((P/n).read_text())
def fp(raw):
 b=raw.encode() if isinstance(raw,str) else raw
 return {'mode':'100644','bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def put(n,v):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True)
 p.write_text(v if isinstance(v,str) else json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def exactcopy(a,n):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==a.read_bytes()
 else:shutil.copyfile(a,p)
scope={'accepted_inputs':54,'new_modules':2,'new_endpoints':2,'native_stages':6}
claim=J('ACTUAL_NATIVE_CLAIM.json')['task'];oldpins=J('original51/gate_pins.json')
original=J('original51/accepted_imports.json');manifest=J('accepted_imports.json')
component=J('THREE_ACCEPTED_COMPONENTS.json');targets=J('SELECTED_TARGETS.json')
receipt=component['root_acceptance'];ctx=J('source_context/CURRENT_SOURCE_CLOSURE.json')
draft=J('DRAFT_CONTROL_INPUTS.json')
exactcopy(B/'BASELINE51_PRESERVATION.json','BASELINE51_PRESERVATION.json')
preservation=J('BASELINE51_PRESERVATION.json')
assert len(preservation['files'])==2392
local_count=0;missing=[]
for row in preservation['files']:
 p=P/row['current_path']
 if p.exists():
  assert fp(p.read_bytes())=={k:row[k] for k in ['mode','bytes','sha256','git_blob_sha1']}
  local_count+=1
 else:missing.append(row)
assert local_count==2388 and len(missing)==4
put('BASELINE_CONTRACT.json',{
 'schema':1,'baseline_commit':'cfda06fa3779c6067bacbcefa00816abbfbdb824',
 'baseline_root':'research/checkpoints/f86-fourteen-fourth-pruning-fifth-native-20261225',
 'baseline_packet_tree':'08972354fc6233d505e7478869e0ecee3512d046',
 'current_prefix':'original51','current_complete_Git_body_count':2392,
 'current_locally_present_whole_body_count':2388,'historical_export_omissions':missing,
 'whole_original_tree_reused':True,'original_genuine_controls':{
  'commit':'c5a1edaa9073f523e9641d1d86bb25c5cff72d50',
  'file':'original51/INDEPENDENT_CONTROL_REVIEW.json',
  **fp((P/'original51/INDEPENDENT_CONTROL_REVIEW.json').read_bytes())},
 'current_scope':scope,'current_source_review':None,'current_control_review':None,
 'actual_native_original':'52013113350/160819869876/attempt1',
 'current_targets_have_never_run':True,
 'qualified_author_template_reuse':{
  'commit':'f379a7083db425d3fb9b78fed4ae48238c77914f',
  'role':'Author-only reuse of the original51 wrapper and full f2127 admission guard; its independent controls were pending at this draft freeze. This is not current approval.',
  'whole_inverse_baseline':'cfda06fa3779c6067bacbcefa00816abbfbdb824'}})
put('ACCEPTED54_HANDOFF.json',{
 'schema':1,'status':'GENUINE_ACCEPTED54_INPUT_BINDING',
 'original51_manifest_sha256':fp((P/'original51/accepted_imports.json').read_bytes())['sha256'],
 'accepted54_manifest_sha256':fp((P/'accepted_imports.json').read_bytes())['sha256'],
 'root_three_acceptance_commit':'f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3',
 'original51_records_and_providers_unchanged':True,'new_consumers_accepted':False,
 'new_scope':scope,'original_receipt_counts':{'accepted_modules':3,'accepted_endpoints':3},
 'selected_original_three':component['selected_modules'],
 'all_original_accepted_stages_restore_only':True})
put('DEPENDENCY_ADMISSION_RESOLUTION.json',{
 'schema':1,'status':'EXPLICIT_THREE_NATIVE_ADMISSION_TWO_NEW_SOURCE_ONLY',
 'current_native_admission':component['receipt_provider'],
 'current_accepted_rows':component['rows'],'current_target_modules':[t['module'] for t in targets],
 'historical_source_freeze_labels_unchanged':True,'native_acceptance_of_new_targets':None,
 'current_source_review':None,'genuine_receipt_counts':{'accepted_modules':3,'accepted_endpoints':3},
 'selected_dependency_count':3,
 'mode_qualification':{'full_original_POSIX_mode':33188,'separate_original_permission_mode':420,'Git_mode':'100644','both_original_fields_preserved':True},
 'qualified_external_generic_review':{
  'index_file':'authority/GENERIC_INDEPENDENT_INDEX.json',
  'review_file':'authority/GENERIC_INDEPENDENT_REVIEW.json',
  'checks_file':'authority/GENERIC_INDEPENDENT_CHECKS.json',
  'genuine_status':'PASS_SOURCE_REVIEW_WITH_KNOWN_FAILED_IMPORTED_DEPENDENCY',
  'unchanged_generic_blob':'65c2c085d655f63545e42b883d2e317446b351ed',
  'original_consumer_argument_count':18,'current_specialized_argument_count':17,
  'original_failed_consumer_dependency_in_current_graph':False,
  'does_not_supply_current_per_target_approval':True},
 'all_source_native_status':'Both targets uncompiled; source review and actual native acceptance are distinct.'})
binding_rows=[]
for directory,prefix,commit,root in [
 ('audit-corrected-source','source_current','82c2649cc94a021cc34a76c3a9a6e56c414fdda9','research/checkpoints/f86-fourteen-three-zero-cut-complete-source-20261225'),
 ('source-context','source_context','71e55aad60f3b8c26dd03ad7d1184a0469f1d754','research/checkpoints/f86-fourteen-three-zero-cut-source-context-20261225')]:
 pub=json.loads((C/directory/'PUBLICATION.json').read_text())
 for n,g in sorted(pub['blobs'].items()):
  f=fp((P/prefix/n).read_bytes());assert f['git_blob_sha1']==g
  binding_rows.append({'current_path':prefix+'/'+n,'commit':commit,'path':root+'/'+n,**f})
for n in ['GENERIC_INDEPENDENT_INDEX.json','GENERIC_INDEPENDENT_REVIEW.json','GENERIC_INDEPENDENT_CHECKS.json']:
 binding_rows.append({'current_path':'authority/'+n,'provider_kind':'complete_immutable_git_blob','native_or_current_per_target_approval':False,**fp((P/'authority'/n).read_bytes())})
assert len(binding_rows)==21
put('SOURCE_CURRENT_BINDINGS.json',{
 'schema':1,'source_candidate':'82c2649cc94a021cc34a76c3a9a6e56c414fdda9',
 'source_context':'71e55aad60f3b8c26dd03ad7d1184a0469f1d754',
 'source_candidate_bodies':12,'current_context_bodies':6,'external_qualified_review_bodies':3,
 'current_source_review':None,'historical_source_metadata_unchanged':True,'files':binding_rows})
put('CURRENT_ENDPOINT_CONTRACT.json',{
 'schema':1,'status':'EXACT_SOURCE_AND_LITERAL_AUDIT_CONTRACTS_PENDING_CURRENT_REVIEW',
 'scope':scope,'source_candidate':'82c2649cc94a021cc34a76c3a9a6e56c414fdda9',
 'source_context':'71e55aad60f3b8c26dd03ad7d1184a0469f1d754',
 'targets':J('ENDPOINTS.json')['endpoints'],'total_explicit_arguments':33,
 'actual_original_contracts':{'GenericMirrorTail':{'arguments':16,'proof_premises':11,'conclusion_implications':0},'ThreeZeroCut':{'arguments':17,'proof_premises':14,'conclusion_implications':5}},
 'type_extraction':'Preserve exact UTF-8 text including the initial newline; count individual names in grouped binders.',
 'current_source_review':None,'native_acceptance':None})
put('OUTPUT_AND_PRESERVATION_POLICY.json',{
 'schema':1,'scope':scope,'new_target_order':[t['module'] for t in targets],
 'stage_order':['compile','official_replay','imported_audit'],
 'maximum_new_native_launches':6,'stop_at_first_failed_target_or_stage':True,
 'already_accepted_inputs_restore_only':54,'old_source_compilations':0,'old_replays':0,
 'keep_all_completed_target_objects_and_receipts_for_separate_original_admission':True,
 'partial_success_is_not_automatic_admission':True,
 'postcheck_after_each_process':'All54 accepted source/object/link/mode records, original runtime5151 and every preceding successful new object remain unchanged.',
 'exact_new_objects':draft['new_object_paths'],'exact_projection':draft['exact_output_projection'],
 'generic_short_axiom_print_alias_is_explicit':True,
 'resources':oldpins['limits'],'outer_job_minutes':150,
 'original_unknown_fields_preserved':['original_compiler_binary_sha256','original_full_std_inventory','trace_sha256','canonical_replay_key'],
 'prior_original_log_transport_failure_preserved':receipt['original_run']['log_outcome'],
 'execution_performed_by_author':0})
put('FINALIZATION_CONTRACT.json',{
 'schema':1,'status':'INACTIVE_UNFINALIZED_PENDING_GENUINE_CURRENT_SOURCE_REVIEW',
 'scope':scope,'actual_frozen_claim':claim,'live_claim_is_not_inferred':True,
 'branch':draft['branch'],'workflow':draft['workflow'],'packet_root':draft['root'],
 'required_control_status':draft['required_control_status'],'control_descriptor_exact_keys':['file','sha256'],
 'source_review_still_required':True,'current_source_review':None,'current_control_review':None,
 'author_early_snapshot':'0fafa4203a031e1d54277b34cd7ce1995a1ec11a',
 'necessary_unfinished_author_steps':['Bind genuine current source-review schema and complete companion bodies; do not derive it from the qualified external combined review.','Replace all explicit draft fail-closed sentinels with exact genuine source guards and preserve the early snapshot.','Seal complete immutable maps and disabled pins; run only the pure DATA verifier.','Obtain a genuinely independent current controls review, then Root alone authenticates the live lease, route, finalization and activation.'],
 'no_approval_or_execution_authorized_by_this_file':True})
put('INDEPENDENT_CONTROL_REVIEW.json',{
 'schema':1,'status':'PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW',
 'candidate':None,'approved_scope':None,'approved_limits':None,'approved_code_sha256':None,
 'approved_immutable_input_sha256':None,'approved_workflow_sha256':None,'approved_input_handoff_sha256':None,
 'current_source_review_pending':True,'native_approval':False})
put('READINESS.json',{
 'schema':1,'status':'NOT_READY_SOURCE_REVIEW_PENDING','scope':scope,'enabled':False,
 'complete_accepted54_dependency_admission':True,
 'exact_full16_and_full17_source_audit_contracts':True,
 'current_genuine_source_review':False,'current_genuine_control_review':False,
 'final_native_ready_candidate':False,'future_Root_owned_only':True,
 'native_invocations':0,'provider_acquisitions':0,'ref_mutations':0})
put('AUTHOR_PREPARATION_HISTORY.json',{
 'schema':1,'early_control_commit':'0fafa4203a031e1d54277b34cd7ce1995a1ec11a',
 'early_control_parent':'71e55aad60f3b8c26dd03ad7d1184a0469f1d754',
 'early_whole_readbacks':10,'early_exact_additions':10,
 'early_packet_tree':'13a6e3ba38bb57f9a3bfe75e54aac0b3f64a3f10',
 'author_only_observations':[
  {'kind':'read_only_optional_filename_miss','path':'prior53/FINALIZATION.json','actual_path':'prior53/FINALIZATION_CONTRACT.json','effect':'No source/control mutation; corrected filename used.'},
  {'kind':'display_only_selector_error','body':'external generic review','effect':'All three complete bodies were already retained and authenticated; no provider retry or source change.'},
  {'kind':'tool_result_truncated','file':'build_inactive_draft.py','effect':'The complete local18415-byte author builder was inspected before its sole DATA execution; no native code was run.'}],
 'current_scope':scope,'source_current_approval':None,
 'no_unknown_tool_action_credited':True,'proof_or_model_execution':0})
put('README.md','# Inactive 54-input, two-target author preparation\n\nThe exact 51 original inputs plus all three genuinely admitted Fourth, Pruning and Fifth components restore only. The two new targets are the unchanged Foundation-only full16 generic and the full17/14/five ThreeZeroCut specialization, in that order. Each future target requires compilation, official replay of the same object and its complete literal audit. Every successful earlier object is preserved if a later stage fails.\n\nThis is an unfinalized author work product. Current independent source review is pending. The genuine external combined generic/original18 review is preserved with its qualification; it is not relabeled as current per-target approval. The controller contains explicit fail-closed draft guards, no active pins are installed, and no controller, helper, AST, Lean, model, provider or ref action has occurred.\n\nThe genuine f1 claim is an issuance snapshot, not a current-live assertion. Root alone checks renewed ownership and controls activation after source and control review.\n')
for n in ['prepare_inputs.py','build_inactive_draft.py','complete_preparation_data.py']:
 exactcopy(R/n,'author/'+n)
assert manifest['imports'][:51]==original['imports'] and manifest['providers']==original['providers'] and manifest['records']==original['records']
assert [r['module'] for r in component['rows']]==[t['module'] for t in receipt['targets']]
assert [t['module'] for t in targets]==[t['module'] for t in ctx['targets']]
print(json.dumps({'status':'INACTIVE_PREPARATION_DATA_COMPLETE','scope':scope,'source_and_context_and_qualified_authority_bodies':len(binding_rows),'original_complete_Git_bodies':2392,'original_local_complete_bodies':local_count,'exact_missing_binary_history':len(missing),'source_review':'PENDING','native_execution':0}))
