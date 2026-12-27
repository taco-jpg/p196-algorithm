"""Seal disabled current metadata with ordinary byte hashes; no project code runs."""
from pathlib import Path
import json,hashlib,copy,shutil
R=Path('/home/agent/uniform_three_zero_cut54_gate_0001');P=R/'packet'
def J(n):return json.loads((P/n).read_text())
def fp(b):return {'mode':'100644','bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def ident(n):return fp((P/n).read_bytes())
def put(n,v):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);raw=(v if isinstance(v,str) else json.dumps(v,indent=2,ensure_ascii=False)+'\n').encode();tmp=p.with_name(p.name+'.author-tmp');tmp.write_bytes(raw);tmp.replace(p)
scope={'accepted_inputs':54,'new_modules':2,'new_endpoints':2,'native_stages':6}
claim=J('ACTUAL_NATIVE_CLAIM.json')['task'];draft=J('DRAFT_CONTROL_INPUTS.json')
authorities=J('SOURCE_REVIEW_AUTHORITIES.json');old=J('original51/gate_pins.json');C=copy.deepcopy(old);C.pop('files')
current_review=authorities['current_review'];baseline=J('BASELINE_CONTRACT.json')
code=draft['code_files'];omitted=baseline['historical_export_omissions']
assert len(omitted)==4 and len(code)==6
C.update(schema='p196-r64-fourteen-three-zero-cut-native-v1',enabled=False,new_scope=scope,
 closure={'file':'accepted_imports.json','sha256':ident('accepted_imports.json')['sha256'],'expected_import_count':54},
 targets=J('SELECTED_TARGETS.json'),control_review={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':ident('INDEPENDENT_CONTROL_REVIEW.json')['sha256']},
 native_task_fence=1,activation_blockers=['Genuine current independent control review','Root finalization/live claim and unused route verification'],
 proposed_branch='research/f86-fourteen-three-zero-cut-native-20261225',
 proposed_workflow='.github/workflows/research-f86-fourteen-three-zero-cut-native-20261225.yml',
 source_authorities=authorities['authorities'],current_source_commits=['82c2649cc94a021cc34a76c3a9a6e56c414fdda9'],
 current_source_context_commit='71e55aad60f3b8c26dd03ad7d1184a0469f1d754',
 current_source_review_commit='51bed36f2cf291672eae2a2e5a7cc9bea2bc8aa2',
 prior_native_bootstrap='cfda06fa3779c6067bacbcefa00816abbfbdb824',
 accepted54_root_acceptance_commit='f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3',
 accepted_fourth_pruning_fifth_custody_commit='995217f497f6863b875322cf1db2f0be5c6da6e3',
 original_accepted51_bootstrap={'commit':'cfda06fa3779c6067bacbcefa00816abbfbdb824','root':'research/checkpoints/f86-fourteen-fourth-pruning-fifth-native-20261225','packet_tree':'08972354fc6233d505e7478869e0ecee3512d046'})
put('ACTUAL_GIT_INPUTS.json',{
 'schema':1,'baseline':json.loads(Path('/home/agent/uniform_four_fifteenth53_gate_0001/packet/ACTUAL_GIT_INPUTS.json').read_text())['baseline'],
 'current_preparation':json.loads((R/'PREPARATION_GIT.json').read_text()),
 'genuine_current_source_review':json.loads((R/'CURRENT_REVIEW_GIT.json').read_text()),
 'source_context_commit':'71e55aad60f3b8c26dd03ad7d1184a0469f1d754',
 'selected_source_commit':'82c2649cc94a021cc34a76c3a9a6e56c414fdda9',
 'qualification':'Complete raw Git body/mode identities and immutable source authorities; the four original export omissions are not claimed as freshly read binary bodies.'})
final=J('FINALIZATION_CONTRACT.json')
final.update(status='PENDING_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW',root_only_dispatch_and_intake=True,
 required_status=draft['required_control_status'],current_claim_snapshot=claim,snapshot_is_not_a_live_lease_claim=True,
 claim_recovery_requires_explicit_current_authority_amendment=True,current_workflow_is_inactive_packet_text=True,
 future_preflight_required=True,optional_local_project_preflight_executed=False,no_proof_acceptance_from_data_checks=True,
 approved_immutable_map_excludes_only='INDEPENDENT_CONTROL_REVIEW.json')
final['permitted_finalization']=[
 'Replace only INDEPENDENT_CONTROL_REVIEW.json with the genuine complete current controls review and update that file hash and the exact review descriptor in gate_pins.json.',
 'Set enabled true and clear activation_blockers only after Root verifies current same-owned fence1, unused route and the complete immutable/code approval map. Copy WORKFLOW.yml byte-for-byte to the active workflow only through Root finalization.',
 'Root alone performs the single new owned activation and acquires original evidence; no accepted dependency is compiled or replayed.']
put('FINALIZATION_CONTRACT.json',final)
ready=J('READINESS.json');ready.update(status='DISABLED_AUTHOR_COMPLETE_PENDING_INDEPENDENT_CONTROL_REVIEW',enabled=False,
 current_genuine_source_review=True,current_genuine_control_review=False,current_source_review=current_review,
 source_status='PASS_UNCOMPILED_GENUINE_PER_TARGET_SOURCE_REVIEWS',current_input_status='GENUINE_ACCEPTED54',
 current_independent_control_review=None,new_target_native_acceptance=None,native_acceptance=None,
 current_claim_snapshot=claim,claim_live_check_deferred_to_root=True,
 later_repository_provider_availability='UNKNOWN_NOT_PROBED_BY_AUTHOR',old_runtime_and_helpers_unchanged=True)
put('READINESS.json',ready)
policy=J('OUTPUT_AND_PRESERVATION_POLICY.json');policy.update(
 old_objects_omitted_only_from_future_export=[{'packet_path':q['current_path'],**{k:q[k] for k in ['mode','bytes','sha256','git_blob_sha1']}} for q in omitted],
 old_packet_files_still_required_at_checkout_and_preflight=2392,post_seal_console_optional_to_archive=True,
 new_original_log_acquisitions=0,new_original_artifact_acquisitions=0)
# This file existed in the unfinalized packet, so retain its exact earlier bytes.
prior_policy=P/'history/unfinalized54/OUTPUT_AND_PRESERVATION_POLICY.json';prior_policy.parent.mkdir(parents=True,exist_ok=True)
if not prior_policy.exists():shutil.copyfile(P/'OUTPUT_AND_PRESERVATION_POLICY.json',prior_policy)
put('OUTPUT_AND_PRESERVATION_POLICY.json',policy)
readme=(P/'README.md').read_text()
section='''\n## Pure DATA reproduction\n\nRun `node AUTHOR_REPRODUCE_DATA.cjs /absolute/path/to/packet /absolute/path/to/report.json`. The wrapper reads only `AUTHOR_DATA_INPUT_RECIPE.json`, evaluates only `AUTHOR_HASH_HELPERS.js` and `AUTHOR_DATA_CHECKER.js`, and calls `verifyThreeZeroCut54Gate(files,{fingerprint,canon})`. Project/controller/helper source is read only as text. Compare the complete report to `AUTHOR_DATA_CHECKS.json`. No native checker or proof process is invoked.\n'''
if section not in readme:put('README.md',readme+section)
groups=[];oldconfig={k:v for k,v in old.items() if k!='files'}
for k in sorted(set(oldconfig)|set(C)):
 if k not in oldconfig or k not in C or oldconfig.get(k)!=C.get(k):groups.append({'key':k,'had_before':k in oldconfig,'had_after':k in C,'before':oldconfig.get(k),'after':C.get(k)})
put('CONFIG_DELTA.json',{'schema':1,'before_file':'original51/gate_pins.json','after_file':'gate_pins.json','excluded_map_key':'files','groups':groups,'full_inverse_required':True})
put('CURRENT_GATE_PROVENANCE.json',{
 'schema':1,'status':'AUTHOR_COMPLETE_DISABLED_NO_NATIVE_ACCEPTANCE','scope':scope,
 'original_native_baseline':'cfda06fa3779c6067bacbcefa00816abbfbdb824',
 'original_baseline_genuine_controls':'c5a1edaa9073f523e9641d1d86bb25c5cff72d50',
 'frozen_preparation':'cfc7f7b912fa93b53f3491ec7897a7e7712e807e','frozen_preparation_readback':'53aead3fa397bf2a66408b6045f98833499bedf5',
 'current_source_review':current_review,'current_control_review':None,
 'generic_owner':179,'generic_execution_delegation_event':9935,'specialized_source_author':64,'current_controls_author':'root/uniform_gluing',
 'current_controls_reviewer':'root/cap_continuation','reviewer_prior_current_source_review_role_disclosed':True,
 'qualified_external_review_retained':'authority/GENERIC_INDEPENDENT_REVIEW.json',
 'current_source_types':'Distinct generic16/11/0 and actual17/14/five; exact initial LF and review telescope delimiter space preserved.',
 'native_or_proof_or_helper_or_AST_or_model_execution':0,'original_endpoint_requests':0,'refs_changed':0})
for n in ['bind_current_review.py','build_final_checker.py','finalize_gate_metadata.py']:
 put('author/'+n,(R/n).read_text())
# Preserve every overridden cfc7 body with a complete mapping; no generic hash alias is accepted.
retained=J('UNFINALIZED54_RETENTION.json');prior=J('PREPARATION_BODY_BINDINGS.json')['rows'];moved={r['original_path']:r for r in retained['current_changed_original_copies']}
omitted_by_path={q['current_path']:q for q in omitted}
for row in prior:
 path=P/row['path']
 if not path.exists() and row['path'] in omitted_by_path:
  assert all(row[k]==omitted_by_path[row['path']][k] for k in ['mode','bytes','sha256','git_blob_sha1'])
  continue
 if path.exists() and ident(row['path'])=={k:row[k] for k in ['mode','bytes','sha256','git_blob_sha1']}:continue
 alt='history/unfinalized54/'+row['path'];assert (P/alt).exists(),row['path']
 assert ident(alt)=={k:row[k] for k in ['mode','bytes','sha256','git_blob_sha1']},row['path']
 moved[row['path']]={'original_path':row['path'],'current_path':alt,**{k:row[k] for k in ['mode','bytes','sha256','git_blob_sha1']}}
retained['current_changed_original_copies']=[moved[k] for k in sorted(moved)];put('UNFINALIZED54_RETENTION.json',retained)
if not (P/'AUTHOR_DATA_CHECKS.json').exists():put('AUTHOR_DATA_CHECKS.json',{'schema':1,'status':'NOT_YET_EXECUTED'})
for n in ['CONTROL_REVIEW_REQUIREMENTS.json','BODY_BINDINGS.json','SOURCE_MANIFEST.json','AUTHOR_DATA_INPUT_RECIPE.json']:
 if not (P/n).exists():put(n,{})
put('gate_pins.json',C)
paths=sorted(x.relative_to(P).as_posix() for x in P.rglob('*') if x.is_file())
assert not any('TRANSFER_PRIVATE' in n or n.endswith('.author-tmp') for n in paths)
needed=[n for n in paths if not n.startswith(('original51/','history/')) and n!='AUTHOR_DATA_CHECKS.json']
needed+=['original51/'+n for n in ['gate_pins.json','INDEPENDENT_CONTROL_REVIEW.json','run_gate.py','WORKFLOW.yml','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','runtime_manifest.json','accepted_imports.json','original50/run_gate.py']]
needed+=['history/unfinalized54/run_gate.py']
recipe=['gate_pins.json']+sorted(set(needed)-{'gate_pins.json'})
put('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'entrypoint':'verifyThreeZeroCut54Gate(files,H)','H':['fingerprint','canon'],'evaluate_only':['AUTHOR_HASH_HELPERS.js','AUTHOR_DATA_CHECKER.js'],'runner':'AUTHOR_REPRODUCE_DATA.cjs','paths':recipe,'ordering':'gate_pins first, then exact lexicographic paths','native_or_helper_execution':False,'old_binary_bodies_required_by_DATA_recipe':False,'expected_report':'AUTHOR_DATA_CHECKS.json','expected_report_is_not_checker_input':True})
total=len(paths)+len(omitted)
put('CONTROL_REVIEW_REQUIREMENTS.json',{
 'schema':1,'required_status':draft['required_control_status'],'approved_scope':scope,'limits':C['limits'],'current_claim':claim,
 'current_file_count':total,'pin_count':total-1,'immutable_approval_count':total-2,'immutable_approval_excludes_only':'INDEPENDENT_CONTROL_REVIEW.json',
 'approved_handoff_file':'ACCEPTED54_HANDOFF.json','descriptor_exact_keys':['file','sha256'],
 'code_files':code,'approved_code_sha256':{n:ident(n)['sha256'] for n in code},'source_authorities':authorities['authorities'],
 'controller_inverse_groups':len(J('CONTROLLER_DELTA.json')['groups']),'workflow_inverse_groups':len(J('WORKFLOW_DELTA.json')['groups']),
 'config_inverse_groups':len(groups),'source_binding_inverse_groups':len(J('CURRENT_SOURCE_REVIEW_BINDING_DELTA.json')['groups']),
 'whole_native_body_bytes':3921,'whole_native_body_sha256':'cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4',
 'baseline_complete_body_count':2392,'baseline_fresh_saved_archive_read_count':2388,
 'baseline_four_binary_reuse_qualification':'The exact original51 Git tree retains all four old objects omitted from the historical sealed export. They are not claimed as fresh local whole-body reads. Future checkout/preflight still requires every original file.',
 'current_source_and_context_and_qualified_authority_bodies':21,'current_genuine_source_review_bodies':12,
 'current_target_native_approval':None,
 'required_review_fields':['schema','status','candidate','approved_scope','approved_limits','approved_code_sha256','approved_immutable_input_sha256','approved_workflow_sha256','approved_input_handoff_sha256'],
 'reviewer_must_read_whole_current_code_and_real_authority_schemas':True,
 'prior_roles':'Uniform authors current controls. Cap genuinely reviewed current source and independently reviews these distinct controls; both roles are disclosed. Generic source author179 and actual specialization authorRoot64 remain distinct.'})
excluded=['SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json'];rows=[]
for n in paths:
 if n not in excluded:rows.append({'path':n,**ident(n)})
for q in omitted:rows.append({'path':q['current_path'],**{k:q[k] for k in ['mode','bytes','sha256','git_blob_sha1']}})
rows.sort(key=lambda r:r['path']);assert len(rows)==total-3 and len({r['path'] for r in rows})==len(rows)
maps={'schema':1,'status':'COMPLETE_CURRENT_BODY_BINDINGS','excluded':excluded,'rows':rows,'current_total_files':total,'coverage_qualification':'Four exact original binary identities are retained through the complete original51 Git tree; no whole local read of those omitted files is claimed.'}
put('BODY_BINDINGS.json',maps);put('SOURCE_MANIFEST.json',maps)
C['files']={r['path']:r['sha256'] for r in rows}
for n in excluded[:2]:C['files'][n]=ident(n)['sha256']
C['files']=dict(sorted(C['files'].items()));put('gate_pins.json',C)
full=rows+[{'path':n,**ident(n)} for n in excluded];full.sort(key=lambda r:r['path'])
(R/'FINAL_MAP.json').write_text(json.dumps(full,indent=2,ensure_ascii=False)+'\n')
summary={'files':total,'pins':len(C['files']),'immutable':len(C['files'])-1,'code':len(code),'recipe_paths':len(recipe),
 'groups':[len(J('CONTROLLER_DELTA.json')['groups']),len(J('WORKFLOW_DELTA.json')['groups']),len(groups)],
 'source_binding_groups':len(J('CURRENT_SOURCE_REVIEW_BINDING_DELTA.json')['groups']),
 'original_local_binary_omissions':len(omitted),'scope':scope,'current_claim_fence':claim['fence'],'enabled':False}
(R/'FINAL_BUILD_COUNTS.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary))
