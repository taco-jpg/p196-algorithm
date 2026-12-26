"""Construct only the current pure DATA verifier from the retained preparation verifier."""
from pathlib import Path
R=Path('/home/agent/uniform_three_zero_cut54_gate_0001');P=R/'packet'
s=(P/'PREPARATION_DATA_CHECKER.js').read_text()
def replace(a,b):
 global s
 assert s.count(a)==1,(a[:100],s.count(a));s=s.replace(a,b)
replace('function verifyThreeZeroCut54Preparation(files,H) {','function verifyThreeZeroCut54Gate(files,H) {')
replace(" const policy=json('OUTPUT_AND_PRESERVATION_POLICY.json');"," const policy=json('OUTPUT_AND_PRESERVATION_POLICY.json');\n const pins=json('gate_pins.json'),requirements=json('CONTROL_REVIEW_REQUIREMENTS.json'),sourceAuthorities=json('SOURCE_REVIEW_AUTHORITIES.json');")
replace(" check('pending_inactive_author_status',preparation.status==='INACTIVE_DATA_PREPARATION_PENDING_CURRENT_SOURCE_REVIEW'&&draft.status==='INACTIVE_UNFINALIZED_SOURCE_REVIEW_PENDING'&&ready.enabled===false&&ready.final_native_ready_candidate===false);"," check('disabled_current_author_scope',pins.enabled===false&&ready.status==='DISABLED_AUTHOR_COMPLETE_PENDING_INDEPENDENT_CONTROL_REVIEW'&&ready.enabled===false&&same(pins.new_scope,scope)&&ready.current_genuine_source_review===true&&ready.current_genuine_control_review===false);\n check('historical_preparation_pending_labels_preserved',preparation.status==='INACTIVE_DATA_PREPARATION_PENDING_CURRENT_SOURCE_REVIEW'&&draft.status==='INACTIVE_UNFINALIZED_SOURCE_REVIEW_PENDING');")
replace(" check('no_synthesized_current_source_review',preparation.current_source_review===null&&draft.current_source_authorities===null&&bindings.current_source_review===null&&resolution.current_source_review===null);"," check('genuine_current_source_review_bound',bindings.current_source_review.commit==='51bed36f2cf291672eae2a2e5a7cc9bea2bc8aa2'&&same(bindings.current_source_review,resolution.current_source_review)&&same(bindings.current_source_review,sourceAuthorities.current_review)&&same(pins.source_authorities,sourceAuthorities.authorities));")
replace(" check('fail_closed_before_helper_import',code.includes('CURRENT_SOURCE_REVIEW_COMPLETE = False')&&code.includes('EXACT_SOURCE_AUTHORITIES = {}')&&code.indexOf('\"Current source review is pending; draft cannot execute\"')<code.indexOf('helper, restore = load_helper(packet'));"," check('genuine_source_controls_required_before_launch',code.includes('CURRENT_SOURCE_REVIEW_COMPLETE = True')&&!code.includes('EXACT_SOURCE_AUTHORITIES = {}')&&code.indexOf('review.get(\"status\") == \"PASS_FOURTEEN_THREE_ZERO_CUT54_SOURCE_CONTROL_REVIEW_INACTIVE\"')<code.indexOf('helper, restore = load_helper(packet')); ")
replace(" check('remaining_review_guard_is_explicit',code.includes('need(False, \"Pending actual current source-review binding; author work product remains disabled\")'));"," check('draft_source_stop_replaced_by_real_receipt_guards',!code.includes('need(False, \"Pending actual current source-review binding')&&code.includes('source_review[\"public_telescope\"] == {')&&code.includes('source_review[\"candidate\"][\"selected_source_commit\"] == authority[\"selected_source_commit\"]'));")
replace("check('all_current_source_body_bindings',bindings.source_candidate===sourceCommit&&bindings.source_context===contextCommit&&bindings.files.length===21&&bindings.source_candidate_bodies===12&&bindings.current_context_bodies===6&&bindings.external_qualified_review_bodies===3);","check('all_current_source_body_bindings',bindings.source_candidate===sourceCommit&&bindings.source_context===contextCommit&&bindings.files.length===33&&bindings.source_candidate_bodies===12&&bindings.current_context_bodies===6&&bindings.external_qualified_review_bodies===3&&bindings.complete_review_additions===12);")
block=''' const currentPair=json('source_review/INDEPENDENT_SOURCE_REVIEW.json');
 const currentBindings=json('source_review/INDEPENDENT_BINDINGS.json');
 const currentData=json('source_review/INDEPENDENT_DATA_CHECKS.json');
 const currentSchemas=json('source_review/REVIEW_SCHEMA_CHECKS.json');
 const authorities=sourceAuthorities.authorities;
 check('actual_current_source_context_candidate',currentPair.schema===1&&currentPair.status==='PASS_UNCOMPILED'&&currentPair.candidate.commit===contextCommit&&currentPair.candidate.selected_source_commit===sourceCommit&&same(currentPair.candidate,currentBindings.candidate)&&same(currentPair.exact_source_scope,{new_modules:2,endpoints:2}));
 check('complete_genuine_pair_report',currentData.status==='PASS_CURRENT54_TWO_SOURCE_DATA_REVIEW_UNCOMPILED'&&currentData.check_count===689&&currentData.failed===0&&currentData.checks.length===689&&currentSchemas.status==='PASS_REVIEW_SCHEMA'&&currentSchemas.check_count===20&&currentSchemas.failed===0&&currentPair.native_acceptance===null);
 check('genuine_pair_accepted_graph_boundary',same(currentBindings.accepted_records,context.accepted_records)&&same(currentBindings.selected_graph,context.graph)&&same(currentBindings.topological_order,context.topological_order)&&currentPair.current_pair_context.accepted_inputs===54&&currentPair.current_pair_context.total_nodes===56&&currentPair.current_pair_context.project_edges===93&&currentPair.current_pair_context.standard_edges===5);
 check('genuine_pair_whole_context_identity',same(currentPair.current_pair_context.source_closure,{bytes:109828,sha256:'9b78ccff8f014ebe200d7466ae33f40bb5d95b7c52dfa4e31693e6b94d1e8281',git_blob_sha1:'9661d1d7b03d6a0220fac148865704672ea6a941'}));
 for(let i=0;i<2;i++){
  const t=targets[i],e=endpoints.endpoints[i],a=authorities[t.module],r=json(a.file);
  check('genuine_per_target_identity:'+t.label,a.review_commit==='51bed36f2cf291672eae2a2e5a7cc9bea2bc8aa2'&&a.candidate_commit===contextCommit&&a.selected_source_commit===sourceCommit&&r.schema===1&&r.status==='PASS_UNCOMPILED'&&r.module===t.module&&r.endpoint===e.endpoint&&same(r.candidate,currentPair.candidate)&&same(r.exact_source_scope,{new_modules:1,endpoints:1}));
  check('whole_genuine_per_target_report:'+t.label,pin(a.file).bytes===a.bytes&&pin(a.file).sha256===a.sha256&&pin(a.file).git_blob_sha1===a.git_blob_sha1&&pin(a.bindings_file).bytes===a.bindings_bytes&&pin(a.bindings_file).sha256===a.bindings_sha256&&pin(a.bindings_file).git_blob_sha1===a.bindings_git_blob_sha1);
  check('genuine_complete_exact_types:'+t.label,r.complete_source_type===e.literal_type&&r.full_type===e.literal_type&&r.complete_literal_audit_type===e.audit_literal_type&&r.full_literal_type===e.audit_literal_type);
  check('genuine_nested_telescope_schema:'+t.label,same(r.public_telescope,{original_binders:e.explicit_arguments,original_premises:e.proof_premises,conclusion_implications:e.conclusion_implications,text:e.public_telescope+' '})&&r.original_binders===e.explicit_arguments&&r.original_premises===e.proof_premises&&r.original_conclusion_implications===e.conclusion_implications);
  check('genuine_source_is_uncompiled:'+t.label,r.static_verification.check_count===689&&r.static_verification.failed===0&&r.static_verification.exact_native_scope_approved===false&&r.native_acceptance===null&&r.new_object===null&&same(r.current_pair_context,currentPair.current_pair_context));
  for(const role of ['source','audit']){
   const q=pin(t[role+'_file']);check('genuine_selected_bytes:'+t.label+':'+role,same(r[role],{file:t[role+'_file'].split('/').at(-1),bytes:q.bytes,sha256:q.sha256,git_blob_sha1:q.git_blob_sha1,mode:'100644',selected_commit:sourceCommit}));
  }
  check('genuine_prior_generic_qualification_retained:'+t.label,r.qualifications.prior_combined_generic_review.blob==='27edb8612aa9e6896ab2b0ec86d7556f6573decf'&&r.qualifications.prior_combined_generic_review.status==='PASS_SOURCE_REVIEW_WITH_KNOWN_FAILED_IMPORTED_DEPENDENCY'&&r.qualifications.prior_combined_generic_review.not_relabelled===true&&r.qualifications.accepted_dependency_evidence.three_original_admission===admittedCommit&&r.qualifications.accepted_dependency_evidence.accepted_count===54&&r.qualifications.compiler_not_run===true);
  check('genuine_generic_delegation:'+t.label,same(r.qualifications.generic_execution_ownership,{historical_owner:179,delegation_event:9935,current_delegated_owner:64,new_execution_observed_by_review:false}));
 }
 for(const [prefix,key]of[['source_current/','current_source_bodies'],['source_context/','current_context_bodies']]){
  const expected=Object.fromEntries(bindings.files.filter(r=>r.current_path.startsWith(prefix)).map(r=>{const path=r.current_path.slice(prefix.length);return[path,{path,mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1}];}));
  check('genuine_complete_source_body_map:'+prefix,same(expected,Object.fromEntries(currentBindings[key].map(r=>[r.path,r]))));
 }
 inverse('CURRENT_SOURCE_REVIEW_BINDING_DELTA.json','history/unfinalized54/run_gate.py','run_gate.py',5);
 const config=json('CONFIG_DELTA.json');const nonfiles=x=>Object.fromEntries(Object.entries(x).filter(([k])=>k!=='files'));
 let forward=JSON.parse(JSON.stringify(nonfiles(oldpins)));
 for(const g of config.groups){check('config_before:'+g.key,(Object.hasOwn(forward,g.key)===g.had_before)&&(!g.had_before||same(forward[g.key],g.before)));if(g.had_after)forward[g.key]=g.after;else delete forward[g.key];}
 check('full_config_forward',same(forward,nonfiles(pins)));
 for(const g of [...config.groups].reverse()){check('config_after:'+g.key,Object.hasOwn(forward,g.key)===g.had_after&&(!g.had_after||same(forward[g.key],g.after)));if(g.had_before)forward[g.key]=g.before;else delete forward[g.key];}
 check('full_config_inverse',same(forward,nonfiles(oldpins)));
 check('operative_pin_descriptor',same(pins.control_review,{file:'INDEPENDENT_CONTROL_REVIEW.json',sha256:pin('INDEPENDENT_CONTROL_REVIEW.json').sha256})&&same(pins.closure,{file:'accepted_imports.json',sha256:pin('accepted_imports.json').sha256,expected_import_count:54})&&same(pins.targets,targets)&&same(pins.runtime,oldpins.runtime)&&same(pins.limits,oldpins.limits)&&pins.native_task_fence===1);
 check('strict_current_review_requirements',requirements.required_status==='PASS_FOURTEEN_THREE_ZERO_CUT54_SOURCE_CONTROL_REVIEW_INACTIVE'&&same(requirements.approved_scope,scope)&&same(requirements.limits,pins.limits)&&same(requirements.current_claim,claim)&&same(requirements.descriptor_exact_keys,['file','sha256'])&&same(requirements.code_files,draft.code_files)&&same(requirements.source_authorities,authorities)&&requirements.controller_inverse_groups===9&&requirements.workflow_inverse_groups===8&&requirements.config_inverse_groups===config.groups.length&&requirements.source_binding_inverse_groups===5);
 for(const n of draft.code_files)check('current_approved_code_pin:'+n,requirements.approved_code_sha256[n]===pin(n).sha256&&pins.files[n]===pin(n).sha256);
 check('current_complete_count_relationship',requirements.current_file_count===Object.keys(pins.files).length+1&&requirements.pin_count===Object.keys(pins.files).length&&requirements.immutable_approval_count===Object.keys(pins.files).length-1&&requirements.immutable_approval_excludes_only==='INDEPENDENT_CONTROL_REVIEW.json'&&requirements.approved_handoff_file==='ACCEPTED54_HANDOFF.json');
 const bodyMap=json('BODY_BINDINGS.json'),manifestMap=json('SOURCE_MANIFEST.json');
 check('complete_body_manifests',same(bodyMap,manifestMap)&&same(bodyMap.excluded,['SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json'])&&bodyMap.rows.length===requirements.current_file_count-3&&bodyMap.current_total_files===requirements.current_file_count);
 const currentRows=new Map(bodyMap.rows.map(r=>[r.path,r]));
 check('current_body_row_uniqueness',currentRows.size===bodyMap.rows.length);
 for(const r of bodyMap.rows)check('complete_current_pin_row:'+r.path,pins.files[r.path]===r.sha256&&r.mode==='100644'&&Number.isInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1));
 for(const n of ['BODY_BINDINGS.json','SOURCE_MANIFEST.json'])check('current_map_self_exclusion_pin:'+n,pins.files[n]===pin(n).sha256);
 const expectedPaths=new Set([...bodyMap.rows.map(r=>r.path),'BODY_BINDINGS.json','SOURCE_MANIFEST.json']);
 check('no_missing_or_extra_pin_paths',expectedPaths.size===Object.keys(pins.files).length&&Object.keys(pins.files).every(n=>expectedPaths.has(n)));
 for(const [n,text]of Object.entries(files)){
  if(n==='gate_pins.json')continue;const q=H.fingerprint(text);check('whole_current_recipe_body:'+n,pins.files[n]===q.sha256&&(!currentRows.has(n)||same({mode:currentRows.get(n).mode,bytes:currentRows.get(n).bytes,sha256:currentRows.get(n).sha256,git_blob_sha1:currentRows.get(n).git_blob_sha1},q)));
 }
 const retained=json('UNFINALIZED54_RETENTION.json'),priorMap=json('PREPARATION_BODY_BINDINGS.json');
 check('historical_unfinalized_packet_identity',retained.baseline_commit==='cfc7f7b912fa93b53f3491ec7897a7e7712e807e'&&retained.baseline_packet_tree==='72dc31a2d94676afae13619b25223682d0cd2e1b'&&retained.baseline_complete_files===2482&&retained.historical_pending_labels_preserved===true);
 const moved=new Map(retained.current_changed_original_copies.map(r=>[r.original_path,r]));
 for(const r of priorMap.rows){
  const loc=moved.get(r.path)?.current_path||r.path,cur=currentRows.get(loc);check('retained_preparation_identity:'+r.path,cur&&cur.mode===r.mode&&cur.bytes===r.bytes&&cur.sha256===r.sha256&&cur.git_blob_sha1===r.git_blob_sha1);
 }
 check('early_source_context_preservation',files['source_current/GenericMirrorTail.lean.txt']===files[targets[0].source_file]&&targets[0].source_sha256==='c9fb3f11c44770355391ca44e8cf1d347863e483b44052a9901a4d864b669f09'&&targets[1].source_sha256==='52780be4faa6559f03a07d714a83daf8f73b8de88bdb69d360232d21a7ce4782');
 check('finalization_remains_root_only',finalization.status==='PENDING_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW'&&finalization.root_only_dispatch_and_intake===true&&finalization.claim_recovery_requires_explicit_current_authority_amendment===true&&ready.current_independent_control_review===null&&ready.current_source_review.commit==='51bed36f2cf291672eae2a2e5a7cc9bea2bc8aa2'&&ready.later_repository_provider_availability==='UNKNOWN_NOT_PROBED_BY_AUTHOR');
'''
replace(' const failed=checks.filter(r=>!r.pass);',block+' const failed=checks.filter(r=>!r.pass);')
replace("status:failed.length?'FAIL_AUTHOR_THREE_ZERO_CUT54_PREPARATION_DATA':'PASS_AUTHOR_THREE_ZERO_CUT54_PREPARATION_DATA_ONLY'","status:failed.length?'FAIL_AUTHOR_THREE_ZERO_CUT54_DATA':'PASS_AUTHOR_THREE_ZERO_CUT54_DATA_ONLY'")
replace("current_source_review:'PENDING',current_controls:'PENDING'","current_source_review:'GENUINE_PASS_UNCOMPILED_51bed36f',current_controls:'PENDING'")
(P/'AUTHOR_DATA_CHECKER.js').write_text(s)
runner=(P/'PREPARATION_REPRODUCE_DATA.cjs').read_text().replace('PREPARATION_DATA_INPUT_RECIPE.json','AUTHOR_DATA_INPUT_RECIPE.json').replace('PREPARATION_DATA_CHECKER.js','AUTHOR_DATA_CHECKER.js').replace('verifyThreeZeroCut54Preparation(files,{fingerprint,canon})','verifyThreeZeroCut54Gate(files,{fingerprint,canon})').replace('AUTHOR_PREPARATION_CHECKER_EXCEPTION','AUTHOR_CURRENT_CHECKER_EXCEPTION')
(P/'AUTHOR_REPRODUCE_DATA.cjs').write_text(runner)
print('Current DATA verifier constructed; no verifier or project code executed by this builder.')
