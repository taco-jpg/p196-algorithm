function buildConditional13Restoration() {
 const H=eval("("+load("semantic_hashing_source")+")")();
 const clone=x=>JSON.parse(JSON.stringify(x));
 const canonical=v=>Array.isArray(v)?"["+v.map(canonical).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}":JSON.stringify(v);
 const same=(a,b)=>canonical(a)===canonical(b),checks=[],ck=(id,v)=>{checks.push({id,pass:!!v});if(!v)throw Error(id)};
 const B=load("semantic_conditional13_baseline"),C=load("semantic_conditional13_contract"),P=load("semantic_conditional13_projection"),A=load("semantic_conditional13_recent_api"),S=load("semantic_conditional13_history");
 const b=B.value,c=C.value,p=P.value,a=A.value,h=S.value;
 ck("contract baseline pin",same(c.restoration_baseline,B.pin));
 ck("contract projection pin",same(c.current_projection,P.pin));
 ck("contract current API pin",same(c.recent_originals_api,A.pin));
 ck("contract history pin",same(c.subject_history,S.pin));
 ck("13 complete subject rows",same(c.current_subjects,p.subjects)&&c.current_subjects.length===13);
 ck("same source order",same(c.current_subjects.map(r=>r.module),p.new_source_build_order));
 ck("old foundation104 exact",same(p.foundation_original_records,b.foundation_bundle.selected));
 ck("old other49 exact",same(p.other_original_records,b.original_objects));
 const original9=p.native33_original_records;
 ck("nine selected Native33 rows",original9.length===9);
 for(const r of original9){
  ck("current API complete Native33 row "+r.module,same(r,a.original_objects.find(s=>s.module===r.module)));
  ck("Native33 raw verification remains mandatory "+r.module,r.bounded_gzip_and_raw_verification_required===true&&r.raw_verification_completed===false);
 }
 const oldRows=[...b.foundation_bundle.selected,...b.original_objects],oldNames=new Set(oldRows.map(r=>r.module));
 for(const r of oldRows)ck("old import list exact "+r.module,same(p.imports[r.module],b.imports[r.module]));
 for(const r of original9)ck("new original source import exact "+r.module,same(p.imports[r.module],p.native33_original_import_lists[r.module]));
 for(const r of b.recent_originals)ck("old recent row exact "+r.module,same(a.original_objects.find(s=>s.module===r.module),r));
 for(const [filename,pin]of Object.entries(b.recent_metadata_bindings))ck("old recent metadata "+filename,same(a.metadata_bindings[filename],pin));
 ck("19 recent objects",a.original_objects.length===19&&a.selected_modules.length===19);
 ck("23 recent metadata files",Object.keys(a.metadata_bindings).length===23);
 ck("published current custody binding",a.metadata_bindings["RECENT_NATIVE33_PUBLICATION.json"].git_blob==="37120035b1b6b6e283c243fb7440551d983f9b4e");
 ck("all13 first invocations",h.counts.current_source_first_invocations===13&&h.counts.observed_failure_repair_invocations===0);
 ck("nine preventive four unchanged",h.counts.source_inferred_preventive_amendments===9&&h.counts.unchanged_never_invoked_sources===4);
 let printCount=0;
 const subjectNames=new Set(c.current_subjects.map(r=>r.module)),allNames=new Set([...oldNames,...original9.map(r=>r.module),...subjectNames]);
 for(const r of c.current_subjects){
  const full=load("semantic_conditional13_source_"+r.source.git_blob);
  ck("source bytes "+r.module,same(full.pin,r.source));
  const imports=[...full.text.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),commands=[...full.text.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>"#print axioms "+m[1]);
  ck("source header "+r.module,same(imports,r.imports));
  ck("source print literals "+r.module,same(commands,r.source_print_commands));
  ck("source-bound qualified names "+r.module,same(r.axiom_commands,r.printed_declarations)&&same(r.planned_fully_qualified_print_commands,r.printed_declarations.map(n=>"#print axioms "+n)));
  ck("current source not previously invoked "+r.module,r.current_verification_status==="NOT_INVOKED");
  ck("source import projection "+r.module,same(imports,p.imports[r.module]));
  ck("new original disjointness "+r.module,!oldNames.has(r.module)&&!original9.some(s=>s.module===r.module));
  printCount+=r.axiom_commands.length;
 }
 ck("78 exact source prints",printCount===78);
 ck("175 graph nodes",Object.keys(p.imports).length===175&&allNames.size===175);
 for(const [name,imports]of Object.entries(p.imports)){
  ck("graph node retained "+name,allNames.has(name));
  for(const dep of imports)ck("known dependency "+name+" -> "+dep,allNames.has(dep)||p.external.includes(dep));
 }
 const n=clone(b);
 n.schema=c.restoration_schema;n.status=c.restoration_status;n.ready=false;
 n.source_checkpoint=c.source_checkpoint.commit;
 n.source_checkpoint_note="CP189 is the fixed base only. All thirteen selected source texts and current metadata must be staged and bound separately; source presence at the base is not asserted.";
 n.source_checkpoint_role="BASE_ONLY";
 n.source_checkpoint_provenance={base_checkpoint:c.source_checkpoint.commit,base_tree:c.source_checkpoint.tree,role:"BASE_ONLY",source_presence_at_base:"NOT_ASSERTED",
  authority:{runtime_contract:C.pin,source_import_print_projection:P.pin,closed_source_peer:c.source_review},
  separately_pinned_sources:c.current_subjects.map(s=>s.source),separately_pinned_source_reviews:[...b.source_reviews,c.source_review],
  retained_prior_base_provenance:b.source_checkpoint_provenance};
 n.baseline_restoration=B.pin;
 n.source_packet={source_import_print_projection:P.pin,projection_handoff:c.projection_handoff,runtime_contract:C.pin,
  source_index:p.source_index,mathematical_source_peer:p.mathematical_source_peer,source_amendment_index:p.source_amendment_index,closed_source_peer:c.source_review,
  scope:"EXACT_THIRTEEN_CONDITIONAL_THROUGH45_SUBJECTS",
  conditional_proof_scope:p.conditional_proof_scope,
  source_reviews:[...b.source_reviews,c.source_review],previous_source_packet:b.source_packet,
  subject_history:S.pin,recent_originals_api:A.pin,
  prior_projection_custody_snapshot:p.native33_custody_status,
  current_native33_custody_publication:a.metadata_bindings["RECENT_NATIVE33_PUBLICATION.json"],
  review_scope:"Reuse closed source/math/API and nine preventive proof-only amendment reviews. Exact current source headers, import joins and printed names checked without Lean or finite reevaluation."};
 n.scope=clone(c.scope);n.subjects=clone(c.current_subjects);
 n.imports=clone(p.imports);n.external=clone(p.external);
 n.original_objects=[...clone(b.original_objects),...clone(original9)];
 n.source_reviews=[...clone(b.source_reviews),clone(c.source_review)];
 n.required_synthetic_cases=c.required_synthetic_cases;
 n.recent_originals_api=A.pin;n.selected_recent_modules=clone(a.selected_modules);n.recent_originals=clone(a.original_objects);
 n.prior_recent_verifications=clone(a.batches);n.recent_metadata_bindings=clone(a.metadata_bindings);n.subject_history=clone(h);
 n.stage_needs={...clone(b.stage_needs),current_sources:n.subjects.map(r=>r.stored_source),current_source_count:13,
  required_gate_metadata:["RESTORATION.json","OFFICIAL_AUTHENTICATION_BASIS.json","SUBJECT_HISTORY.json","RECENT_ORIGINALS_API.json",...Object.keys(b.std2_metadata_bindings),...Object.keys(a.metadata_bindings)],
  single_shared_import_root:{originals:162,new_destinations:13,total:175},compile_order:n.subjects.map(r=>r.module),new_source_axiom_commands:78,required_synthetic_cases:38,
  controller_workflow_configuration_and_fixture_scope:"SEPARATE_RUNTIME_CONTROLS_AND_FIXED38_FIXTURES_PENDING_FULL_EXECUTABLE_PEER",
  candidate_readiness_and_root_activation:"PENDING_NOT_AUTHORIZED_BY_THIS_METADATA",
  branch:c.branch,workflow:c.workflow,owned_prefix:c.owned_prefix,
  selected_recent_modules:clone(a.selected_modules),recent_originals_api:A.pin,recent_metadata_bindings:clone(a.metadata_bindings),subject_history:S.pin,
  planned_current_source_first_invocations:13,planned_observed_failure_repair_invocations:0,planned_qualification_gap_reverifications:0,
  bounded_native33_gzip_and_raw_verification_required_before_installation:true,
  native33_selected_originals:original9.map(r=>r.module),
  current_native33_custody_publication:a.metadata_bindings["RECENT_NATIVE33_PUBLICATION.json"]};
 n.history={complete_predecessor_restoration:B.pin,predecessor_source_checkpoint:b.source_checkpoint,complete_previous_history:b.history,
  previous_source_packet:b.source_packet,previous_source_checkpoint_provenance:b.source_checkpoint_provenance,previous_subjects:b.subjects,
  previous_qualification:b.qualification,previous_stage_needs:b.stage_needs,previous_method:b.method,
  previous_recent_originals_api:b.recent_originals_api,previous_subject_history:b.subject_history,
  original_native33_result:a.metadata_bindings["RECENT_NATIVE33_RESULT.json"],original_native33_authentication:a.metadata_bindings["RECENT_NATIVE33_AUTH.json"],
  retained_projection:P.pin,complete_prior_projection_custody_snapshot:p.native33_custody_status,prior_projection_receipt_basis:p.native33_receipt_basis,
  current_published_custody:a.metadata_bindings["RECENT_NATIVE33_PUBLICATION.json"],current_complete_subject_history:S.pin,
  full_prior_official_and_basis_preserved:true,all153_previous_original_records_and_import_lists_preserved:true,
  nine_preventive_amendments:"SOURCE_INFERRED_PREVENTIVE_ONLY. None of these thirteen current sources had an original failed invocation.",
  excluded_native33_failures:"Retained in full original result/history; no failed object or sorryAx output is adopted.",
  shorter4238:"Consumed outcome remains UNOBSERVED. No attempt/result read or retry."};
 n.method={inventory_projection:"Exact thirteen-source headers and78 shared-namespace printed names;175-node graph with104 unchanged foundation,49 unchanged prior other originals and9 exact Native33 originals.",
  mathematical_source_review:"Existing closed source/math/API and preventive-amendment peers reused; no source, predicate, classifier or earlier extraction executed.",
  original_identity_policy:"All153 baseline original records and their import lists remain byte-for-value exact. Only the selected9 published Native33 original records are appended; bounded gzip/raw verification remains mandatory before installation.",
  recent_identity_policy:"Exact19-row API: ten retained recent originals plus selected9 Native33. All23 pinned recent metadata JSONs and six unchanged Std2 files must be staged.",
  subject_history_policy:"Thirteen first invocations: nine source-inferred preventive amendments and four unchanged never-invoked sources. No preventive amendment is labeled an observed compile failure.",
  controller_inspection:"No controller, fixture, host or native action. Runtime/root retain executable gate and activation duties.",original_payload_work:"NONE"};
 n.qualification={current_verification:"All13 subjects are NOT_INVOKED;9 preventive amendments and4 unchanged sources. No observed-failure repair invocation in this scope.",
  original_objects:"All162 retained records preserve complete source/object/transport/process/axiom/cost/toolchain/qualification fields. Selected9 Native33 custody is published; raw decode/install verification remains pending.",
  foundation_bundle:"Complete104 selected records, original archive/locator/limits unchanged.",
  historical_authentication:"Full prior_official, official basis, official selectors, prior Std2 API/selector, qualified Forward and limits remain exact.",
  no_authentication_reclassification:true,
  native195:"No recovered Native195 object is adopted. Native33 selected originals retain all earlier qualified histories and their separate complete Native33 original provenance.",
  separate_native_scopes:"Native19 f2744, Native47 and Fresh mathematical families remain unchanged and outside this13-subject scope.",
  mathematical_limit:"This metadata supplies no missing provider instance, global cap conclusion or P196 verdict.",
  old_subject_history:"All predecessor33 histories, old qualification, complete recent records and original failed/blocked evidence remain retained.",
  original_shorter4238:"Consumed; outcome UNOBSERVED; no attempt/result access or retry.",ready:false};
 n.execution={metadata_projection_method:"Pure JSON/source-header/immutable-pin comparisons only.",compiler_invocations:0,subject_invocations:0,controller_invocations:0,fixture_invocations:0,original_object_payload_reads:0,original_archive_opens:0,original_artifact_requests:0,transition_or_census_evaluations:0,host_probes:0,ref_actions:0};
 const preserved=["repository","foundation_bundle","prior_official","official_success_authentication_basis","qualified_forward_original","limits","selected_official_modules","prior_std2_verification","selected_std2_modules","std2_metadata_bindings"];
 for(const field of preserved)ck("complete unchanged baseline field "+field,same(n[field],b[field]));
 ck("old49 object records exact",same(n.original_objects.slice(0,49),b.original_objects));
 ck("exact9 append rows",same(n.original_objects.slice(49),original9));
 ck("whole13 subject records exact",same(n.subjects,c.current_subjects));
 ck("fixed current scope exact",same(n.scope,c.scope));
 ck("current full history exact",same(n.subject_history,h));
 ck("flat source-review pins",n.source_reviews.every(r=>Object.keys(r).sort().join(",")==="bytes,git_blob,sha256"));
 ck("stage metadata names unique",new Set(n.stage_needs.required_gate_metadata).size===n.stage_needs.required_gate_metadata.length);
 ck("fixed38 pending fixtures",n.required_synthetic_cases===38&&n.stage_needs.required_synthetic_cases===38&&n.ready===false);
 const rendered=JSON.stringify(n,null,2)+"\n",pin=H.pin(rendered),operations=[];
 for(const key of new Set([...Object.keys(b),...Object.keys(n)])){
  const op=Object.prototype.hasOwnProperty.call(b,key),np=Object.prototype.hasOwnProperty.call(n,key);
  if(op!==np||!same(b[key],n[key]))operations.push({path:[key],old_present:op,new_present:np,old:op?b[key]:null,new:np?n[key]:null});
 }
 const reverse=clone(n);for(const op of operations){ck("inverse current "+op.path[0],same(reverse[op.path[0]],op.new));if(op.old_present)reverse[op.path[0]]=clone(op.old);else delete reverse[op.path[0]];}
 ck("whole inverse exact original bytes",JSON.stringify(reverse,null,2)+"\n"===B.text);
 const forward=clone(b);for(const op of operations){if(op.new_present)forward[op.path[0]]=clone(op.new);else delete forward[op.path[0]];}
 ck("whole forward exact new bytes",JSON.stringify(forward,null,2)+"\n"===rendered);
 const inverse={schema:"p196-through45-conditional13-whole-restoration-inverse-v1",baseline:B.pin,current:pin,contract:C.pin,projection:P.pin,operations,whole_forward_and_inverse:true,preserved_complete_fields:preserved,old153_records_and_imports_unchanged:true};
 const it=JSON.stringify(inverse,null,2)+"\n",comparison={schema:"p196-through45-conditional13-restoration-comparison-v1",baseline:B.pin,current:pin,contract:C.pin,projection:P.pin,recent_api:A.pin,subject_history:S.pin,
 checks,counts:{checks:checks.length,whole_inverse_operations:operations.length,failures:0,subjects:13,foundation:104,old_other:49,native33:9,graph_nodes:175,source_prints:78},no_payload_or_subject_invocation:true};
 const ct=JSON.stringify(comparison,null,2)+"\n";
 store("semantic_conditional13_restoration_artifact",{text:rendered,pin,value:n});
 store("semantic_conditional13_restoration_inverse",{text:it,pin:H.pin(it),value:inverse});
 store("semantic_conditional13_restoration_comparison",{text:ct,pin:H.pin(ct),value:comparison});
 return{pin,inverse:H.pin(it),comparison:H.pin(ct),checks:checks.length,operations:operations.length,scope:n.scope};
}
