function buildRemaining19Restoration() {
 const H=eval("("+load("semantic_hashing_source")+")")();
 const clone=x=>JSON.parse(JSON.stringify(x)),canonical=v=>Array.isArray(v)?"["+v.map(canonical).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}":JSON.stringify(v);
 const checks=[],ck=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw Error(id)},same=(a,b)=>canonical(a)===canonical(b);
 const baseline=load("semantic_remaining19_original_restoration"),contract=load("semantic_remaining19_contract"),projection=load("semantic_remaining19_projection_artifact"),recent=load("semantic_remaining19_recent_api"),hist=load("semantic_remaining19_history"),fourteen=load("semantic_remaining19_original14_rows");
 const b=baseline.value,c=contract.value,api=recent.value,p=projection.value;
 const n=clone(b);
 n.schema=c.restoration_schema;n.status=c.restoration_status;n.ready=false;
 n.source_checkpoint=c.source_checkpoint.commit;
 n.source_checkpoint_note="CP189 is the fixed base only. All nineteen selected source texts and current metadata must be staged and bound separately; no source presence at the base is assumed.";
 n.source_checkpoint_role="BASE_ONLY";
 n.source_checkpoint_provenance={base_checkpoint:c.source_checkpoint.commit,base_tree:c.source_checkpoint.tree,role:"BASE_ONLY",source_presence_at_base:"NOT_ASSERTED",
   authority:{runtime_contract:contract.pin,source_import_print_projection:projection.pin,repair_peer:c.repair_peer},
   separately_pinned_sources:c.current_subjects.map(s=>s.source),
   separately_pinned_source_reviews:[...b.source_reviews,c.repair_peer],
   retained_prior_base_provenance:b.source_checkpoint_provenance};
 n.baseline_restoration=baseline.pin;
 n.source_packet={source_import_print_projection:projection.pin,runtime_contract:contract.pin,repair_source_indices:c.repair_source_indices,
   observed_repair_handoff:load("semantic_through27_repair_handoff").pin,blocked_repair_handoff:load("semantic_through36_repair_handoff").pin,
   repair_peer:c.repair_peer,original_native33_result:load("semantic_through27_native_result").pin,
   original_custody:c.original_custody,original_publication:c.original_publication,source_reviews:[...b.source_reviews,c.repair_peer],
   scope:"EXACT_REMAINING_NINETEEN_THROUGH36_SUBJECTS",
   review_scope:"Reuse the closed original source/math/API reviews and exact six-plus-six proof-only repair peer; no mathematical source or finite predicate is reexecuted.",
   previous_source_packet:b.source_packet,subject_history:hist.pin,recent_originals_api:recent.pin};
 n.scope=clone(c.scope);n.subjects=clone(c.current_subjects);
 n.original_objects=[...clone(b.original_objects),...clone(fourteen.value.rows)];
 n.source_reviews=[...clone(b.source_reviews),clone(c.repair_peer)];
 n.required_synthetic_cases=c.required_synthetic_cases;
 n.recent_originals_api=recent.pin;n.selected_recent_modules=clone(api.selected_modules);
 n.recent_originals=clone(api.original_objects);n.prior_recent_verifications=clone(api.batches);
 n.recent_metadata_bindings=clone(api.metadata_bindings);n.subject_history=clone(hist.value);
 n.stage_needs={...clone(b.stage_needs),
   current_sources:n.subjects.map(s=>s.stored_source),current_source_count:19,
   required_gate_metadata:["RESTORATION.json","OFFICIAL_AUTHENTICATION_BASIS.json","SUBJECT_HISTORY.json","RECENT_ORIGINALS_API.json",
     ...Object.keys(b.std2_metadata_bindings),...Object.keys(api.metadata_bindings)],
   single_shared_import_root:{originals:167,new_destinations:19,total:186},
   compile_order:n.subjects.map(s=>s.module),new_source_axiom_commands:185,required_synthetic_cases:38,
   controller_workflow_configuration_and_fixture_scope:"SEPARATE_RUNTIME_CONTROLS_AND_FIXED38_FIXTURES_PENDING_FULL_EXECUTABLE_PEER",
   candidate_readiness_and_root_activation:"PENDING_NOT_AUTHORIZED_BY_THIS_METADATA",
   branch:c.branch,workflow:c.workflow,owned_prefix:c.owned_prefix,
   selected_recent_modules:clone(api.selected_modules),recent_originals_api:recent.pin,recent_metadata_bindings:clone(api.metadata_bindings),
   subject_history:hist.pin,planned_current_source_first_invocations:13,planned_observed_failure_repair_invocations:6,
   planned_qualification_gap_reverifications:0,
   bounded_native33_gzip_and_raw_verification_required_before_installation:true,
   original14_custody:c.original_custody,original14_publication:c.original_publication};
 n.history={complete_predecessor_restoration:baseline.pin,predecessor_source_checkpoint:b.source_checkpoint,
   complete_previous_history:b.history,previous_source_packet:b.source_packet,previous_source_checkpoint_provenance:b.source_checkpoint_provenance,
   previous_subjects:b.subjects,previous_qualification:b.qualification,previous_stage_needs:b.stage_needs,previous_method:b.method,
   previous_recent_originals_api:b.recent_originals_api,previous_subject_history:b.subject_history,
   original_native33_result:load("semantic_through27_native_result").pin,original_authentication:fourteen.value.authentication,
   original14_restoration_projection:fourteen.pin,original_custody:c.original_custody,original_publication:c.original_publication,
   full_prior_official_and_basis_preserved:true,previous153_original_records_preserved_without_modification:true,
   all14_successful_source_bytes_preserved:true,old_native195_qualifications_preserved_in_original_subject_histories:true,
   failed_sorryAx_diagnostics:"Retained as rejected original failure evidence only; no failed object is installed.",
   shorter4238:"Consumed outcome remains UNOBSERVED; no attempt or result is read and no retry is requested."};
 n.method={inventory_projection:"Nineteen full current headers and185 exact shared-namespace print names; unchanged186-node graph; exact104 foundation plus49 prior other originals plus14 Native33 originals.",
   mathematical_source_review:"Closed source/math/API peers and exact6+6 proof-only repair peer reused; no Lean, finite classifier, recurrence or prior extraction executed.",
   original_identity_policy:"All153 predecessor records remain byte-for-value exact. Fourteen exact original rows are appended from the published Native33 custody, with bounded gzip decode/raw verification still mandatory before installation.",
   recent_identity_policy:"The exact24-row recent API retains all old10 rows and appends14 Native33 rows; all23 pinned metadata JSONs and six old Std2 filenames must be staged for authentication.",
   subject_history_policy:"Six observed compile failures, six separately source-inferred blocked repairs and seven unchanged blocked sources remain exact. Only the first six had original failed processes; no blocked invocation is fabricated.",
   controller_inspection:"No controller or fixture invoked; executable gate and immutable activation remain Runtime/root duties.",original_payload_work:"NONE"};
 n.qualification={current_verification:"All19 current sources are uninvoked in this successor scope: six repairs after observed failures, six source-inferred blocked amendments, seven unchanged blocked sources.",
   original_objects:"All167 retained records preserve exact source/object/transport/process/axiom/cost/qualification fields. The14 new originals are published, but raw decode/install verification remains pending.",
   foundation_bundle:"Full104 selected records and complete archive/inner/locator/limits remain unchanged.",
   historical_authentication:"Full prior_official, official basis, historical official selectors, old Std2 API/selector, qualified Forward and limits remain exact.",
   no_authentication_reclassification:true,
   native195:"No recovered Native195 object is adopted. The three historical global-receipt-gap subjects are now separately passed Native33 originals, retaining their full earlier histories and new exact original provenance.",
   separate_native_scopes:"Native47, Fresh code3 and all other mathematical/source cohorts remain outside this19-subject scope.",
   mathematical_limit:"No missing provider certificate, global cap result or P196 verdict is supplied by this metadata.",
   old_subject_history:"All predecessor histories, qualifications,33 subject records and complete old recent API bindings remain retained.",
   original_shorter4238:"Consumed; outcome UNOBSERVED. Neither its attempt nor results were accessed, and no retry was requested.",ready:false};
 n.execution={metadata_projection_method:"Pure JSON, full source-header and exact immutable pin comparisons only.",compiler_invocations:0,subject_invocations:0,controller_invocations:0,fixture_invocations:0,original_object_payload_reads:0,original_archive_opens:0,original_artifact_requests:0,transition_or_census_evaluations:0,host_probes:0,ref_actions:0};
 for(const field of c.preserved_fields)ck("exact preserved "+field,same(n[field],b[field]));
 ck("all104 selected original records exact",same(n.foundation_bundle.selected,b.foundation_bundle.selected));
 ck("all49 previous other original records exact",same(n.original_objects.slice(0,49),b.original_objects));
 ck("all14 append records exact",same(n.original_objects.slice(49),fourteen.value.rows));
 ck("imports exact all186",same(n.imports,b.imports));
 ck("external imports exact",same(n.external,b.external));
 ck("subject contract exact",same(n.subjects,c.current_subjects));
 ck("history API exact",same(n.subject_history,hist.value));
 ck("recent API all24 exact",same(n.recent_originals,api.original_objects));
 ck("all23 recent metadata bindings exact",same(n.recent_metadata_bindings,api.metadata_bindings));
 ck("Std2 metadata exact",same(n.std2_metadata_bindings,b.std2_metadata_bindings));
 ck("all fixed scope exact",same(n.scope,c.scope));
 ck("ready false",n.ready===false);
 ck("fixed38 fixtures",n.required_synthetic_cases===38&&n.stage_needs.required_synthetic_cases===38);
 ck("flat source reviews",n.source_reviews.every(x=>Object.keys(x).sort().join(",")==="bytes,git_blob,sha256"));
 ck("stage filenames unique",new Set(n.stage_needs.required_gate_metadata).size===n.stage_needs.required_gate_metadata.length);
 const text=JSON.stringify(n,null,2)+"\n",pin=H.pin(text);
 const operations=[];
 for(const key of new Set([...Object.keys(b),...Object.keys(n)])){
  const oldPresent=Object.prototype.hasOwnProperty.call(b,key),newPresent=Object.prototype.hasOwnProperty.call(n,key);
  if(oldPresent!==newPresent||!same(b[key],n[key]))operations.push({path:[key],old_present:oldPresent,new_present:newPresent,old:oldPresent?b[key]:null,new:newPresent?n[key]:null});
 }
 const restored=clone(n);
 for(const op of operations){ck("inverse current "+op.path[0],same(restored[op.path[0]],op.new));if(op.old_present)restored[op.path[0]]=clone(op.old);else delete restored[op.path[0]];}
 ck("whole inverse values",same(restored,b));
 ck("whole inverse original bytes",JSON.stringify(restored,null,2)+"\n"===baseline.text);
 const forward=clone(b);for(const op of operations){if(op.new_present)forward[op.path[0]]=clone(op.new);else delete forward[op.path[0]];}
 ck("whole forward bytes",JSON.stringify(forward,null,2)+"\n"===text);
 const inverse={schema:"p196-through36-remaining19-whole-restoration-inverse-v1",baseline:baseline.pin,current:pin,operations,whole_forward_and_inverse:true,original153_records_unchanged:true,imports_unchanged:true,limits_unchanged:true};
 store("semantic_remaining19_restoration_artifact",{text,pin,value:n});
 store("semantic_remaining19_restoration_inverse",{text:JSON.stringify(inverse,null,2)+"\n",pin:H.pin(JSON.stringify(inverse,null,2)+"\n"),value:inverse});
 store("semantic_remaining19_restoration_checks",{schema:"p196-through36-remaining19-restoration-comparison-v1",checks,counts:{checks:checks.length,operations:operations.length,failures:0},subject_or_payload_invocations:0});
 return{pin,counts:n.scope,operations:operations.length,checks:checks.length};
}
