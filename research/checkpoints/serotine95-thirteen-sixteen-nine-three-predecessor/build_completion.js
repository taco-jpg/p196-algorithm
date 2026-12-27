function buildCompositionDocuments(I,R,H){
 const json=v=>JSON.stringify(v,null,2)+"\n",pin=r=>Object.fromEntries(["commit","path","bytes","sha256","git_blob","complete"].filter(k=>r[k]!==undefined).map(k=>[k,r[k]]));
 const module=I.identity.module,endpoint=module+"."+I.identity.endpoint,api=R.api,sourceOrigin=I.source.commit;
 const files={};
 files["API_BINDINGS.json"]=json({
  schema:"p196-thirteen-sixteen-nine-three-predecessor-api-v2",module,
  source_origin:sourceOrigin,audit_origin:sourceOrigin,source:pin(I.source),audit:pin(I.audit),
  publication_kind:I.identity.publication_kind,combined_source_checkpoint:sourceOrigin,standalone_pair_commit:null,publication_self_identity_unbound:false,
  endpoints:[api],full_public_types:{[endpoint]:api.raw_public_type.trim()},full_expanded_types:{[endpoint]:api.raw_audit_type.trim()},
  raw_public_types:{[endpoint]:api.raw_public_type},raw_expanded_types:{[endpoint]:api.raw_audit_type},
  explicit_argument_counts:{[endpoint]:api.arguments.length},argument_order:{[endpoint]:api.arguments},
  full_expanded_audit_matches_public_type_byte_for_byte:true,raw_public_and_audit_byte_identical:true,
  raw_type_bytes:H(api.raw_public_type).bytes,trimmed_type_bytes:H(api.raw_public_type.trim()).bytes,
  imports:["P196.Foundations.LychrelDigitSums",...I.providers.map(p=>p.module)],
  standalone_namespace_open:"DecimalDigits FoldedDecimal Lychrel196",strict_options:{autoImplicit:false,async:false},
  native_acceptance:false,independent_review_published:false
 });
 const providers=I.providers.map(p=>({
  id:p.id,module:p.module,endpoint:p.endpoint,source:pin(p.source),audit:pin(p.audit),genuine_report:pin(p.review),
  genuine_final:p.genuine_final,actual_final_metadata:p.final_metadata,final_receipt:pin(p.final_receipt),
  full_caller_order:["k","W","d","hk","hcanon","hW","h0","h1","h2"],actual_call:p.call,
  native_acceptance:false,portable_objects_ready:false,
  final_qualification:p.id==="six_eighteen"?"a322 is the actual qualified receiving carrier for the unchanged prepared689 receipt. No separate receipt-only descendant of7f820 is invented.":"The recorded actual final metadata and complete receipt identify current genuine source-review custody."
 }));
 files["PROVIDER_BINDINGS.json"]=json({
  schema:"p196-source-composition-provider-bindings-v2",providers,
  public_interfaces:R.provider_interfaces,composite_public_interface:api,
  foundation:{source:pin(I.foundation),inspected_public_interfaces:I.foundation_interfaces,actual_path:I.foundation_origin_path},
  first_edge_audit_path:I.first_audit_origin_path,actual_source_and_report_path_bindings:I.path_bindings,
  current_three_nine_four_genuine:{report:pin(I.providers.find(p=>p.id==="three_nine_four").review),final:I.providers.find(p=>p.id==="three_nine_four").genuine_final},
  historical_qualification:"The original checkpoint's null394 review and incomplete first-audit path claim are preserved in AUTHOR_COMPLETION_DELTA.json and the immutable1c025 history. Current full report/receipt and actual immutable paths close those documentary gaps. No source edit or native acceptance is inferred.",
  native_provider_dependencies_pending:I.providers.map(p=>p.module),portable_provider_objects_ready:false,source_author:I.source_author,shared_outline:I.shared_mathematical_outline
 });
 const transport=I.providers.flatMap(p=>p.returned_rows.flatMap(row=>row.fields.map((f,n)=>({
  provider:p.id,endpoint:p.endpoint,provider_row:row.source_row,returned_row:row.target_row,
  provider_clock:row.source_clock,returned_clock:row.target_clock,field:f.field,source_field_literal:f.literal,
  proof_binding:row.proofs[n],normalization:row.normalization
 }))));
 files["SAME_HISTORY_DERIVATION.json"]=json({
  schema:"p196-thirteen-sixteen-nine-three-edge-derivation-v1",
  current_row:{clock:"k",width:"W",prefix:[13,16,9],positive_clock:true,minimum_width:4},
  returned_rows:I.returned_rows,returned_row_field_count:24,
  provider_field_transports:transport,provider_field_transport_count:40,
  common_bit:{name:"z",bound:"z <= 1",arms:[0,1],discarded_arms:[]},
  public_clock_argument:{foundation_interfaces:I.foundation_interfaces.map(f=>f.fqn),width_identification:"decimalLength uniqueness gives W=Q at the same current actual clock",inequalities:["6 <= W","2*Q <= k+7","W=Q"],consequence:"5 <= k",positive_earlier_clocks:["0 < k-1","0 < k-2","0 < k-3"],orbit_evaluation:false},
  explicit_time_equalities:["(k-1)-1=k-2","(k-1)-2=k-3","(k-2)-1=k-3"],
  zero_arm:{providers:["thirteen","residual"],prefixes:[[6,18,4],[3,9,2],[1,9,11]],final_width:"7 <= W",global_exclusion:false},
  one_arm:{providers:["thirteen","six_eighteen","three_nine_four"],prefixes:[[6,18,9],[3,9,4],[1,9,12]],final_width:"7 <= W from SixEighteenNine",three_nine_four_unchanged_width:"5 <= W and W != 6; its width5 case remains",global_exclusion:false},
  retained_redundant_guard:"W=6 -> z=0",row_substitution:false,all_column_join_targets:["d","r","s"],width_binder_preserved:true
 });
 files["PUBLIC_INTERFACE_INSPECTION.json"]=json({
  schema:"p196-public-composition-interface-inspection-v1",
  own:api,providers:R.provider_interfaces,foundation:I.foundation_interfaces,
  source_only_inspection:true,source_body_reexecution:false,private_scalar_proofs_copied:0,
  statement:"All four provider applications retain their nine actual-row callers. The two Foundation APIs are used directly to derive the earlier positive clocks."
 });
 const publicText=api.source_declaration,start=I.source.content.indexOf(publicText);
 if(start<0||I.source.content.indexOf(publicText,start+1)>=0)throw Error("public assembly boundary");
 const preamble=I.source.content.slice(0,start),suffix=I.source.content.slice(start+publicText.length);
 files["SOURCE_ASSEMBLY.json"]=json({
  schema:"p196-public-composition-source-assembly-v1",
  source_origin:sourceOrigin,source_pin:pin(I.source),preamble,complete_public_declaration:publicText,suffix,
  assembled_source_matches:preamble+publicText+suffix===I.source.content,
  copied_private_declarations:[],public_applications:I.providers.map(p=>({endpoint:p.endpoint,complete_call:p.call})),
  literal_audit:pin(I.audit),no_source_revision:true
 });
 files["SOURCE_PUBLICATION.json"]=json({
  schema:"p196-thirteen-sixteen-nine-source-publication-v1",
  actual_combined_source_checkpoint:I.ancestry.source_core,source:pin(I.source),audit:pin(I.audit),standalone_pair_commit:null,
  initial_nine_file_publication:I.initial_checkpoint.returned_read_pins,initial_exact_added_paths:I.initial_checkpoint.exact_added_paths,
  actual_provider_review_paths:I.ancestry.provider_review_paths,actual_metadata:I.metadata,
  planned_documentary_parents:I.ancestry.planned_documentary_parents,
  documentary_receiving_commit:null,self_identity_instruction:"The actual immutable documentary commit and exact parent vector must be authenticated after publication; no planned commit is represented as already published.",
  historical_status:"Initial1c025 remains the incomplete author checkpoint with26 measured preliminary checks. This later author packet completes its documentation without changing source/audit bytes.",
  source_importer_path_gap_resolved:true,first_audit_path:I.first_audit_origin_path
 });
 files["PROVIDER_OBJECT_STATUS.json"]=json({
  schema:"p196-source-composition-provider-object-status-v1",
  source_api_reviews_complete:true,providers:providers.map(p=>({module:p.module,source_origin:p.source.commit,genuine_report_origin:p.genuine_report.commit,genuine_final:p.genuine_final,native_accepted:false,portable_object_ready:false})),
  composite_native_accepted:false,current_native_cohort_selected:false,
  foundation:"Existing public Foundation source/API reused; no accepted proof or object was rebuilt.",
  custody_authority:"Root alone owns any future native/original/binary/intake operation.",
  accepted_proof_replay:0
 });
 files["AUTHOR_SCOPE.json"]=json({
  schema:"p196-thirteen-sixteen-nine-composition-author-scope-v1",source_author:"Incoming",shared_outline:"Root",
  independent_reviewer:"R134",independent_review_result:null,
  source_snapshot:sourceOrigin,audit_snapshot:sourceOrigin,source_unchanged:true,audit_unchanged:true,
  full_endpoints:1,explicit_callers:9,raw_type_bytes:2121,trimmed_type_bytes:2115,
  current_static_checks:R.checks_passed,current_static_failures:R.checks_failed,historical_preliminary_checks:26,historical_counts_accumulated:false,
  public_provider_reuse:true,new_private_scalar_proofs:0,new_scalar_census:0,
  native_acceptance:false,lean_parse_verified:false,portable_provider_objects_ready:false,
  excluded_from_current_five:true,original196_status:"UNDECIDED",operations:I.operations
 });
 files["CHECKPOINT.json"]=json({
  schema:"p196-thirteen-sixteen-nine-three-predecessor-complete-author-checkpoint-v2",
  status:"AUTHOR_STATIC_COMPLETE_GENUINE_NATIVE_PENDING",
  source_origin:sourceOrigin,audit_origin:sourceOrigin,source:pin(I.source),audit:pin(I.audit),
  source_publication_kind:I.identity.publication_kind,source_author:"Incoming",shared_outline:"Root",
  initial_checkpoint_status:"INCOMPLETE_AUTHOR_CHECKPOINT_NATIVE_AND_GENUINE_PENDING",
  historical_preliminary_checks:{passed:26,failed:0,stored_separately:"HISTORICAL_AUTHOR_CHECKS.json",accumulated:false},
  current_checks:{passed:R.checks_passed,failed:R.checks_failed,program:"check_source_packet.js",inputs:"AUTHOR_INPUTS_MANIFEST.json",reproducer:"reproduce.mjs"},
  current_provider_genuine_review_final_ids:I.providers.map(p=>p.genuine_final),
  required_remaining_work:["Publish the independent current source/API review.","Any separate native selection must first resolve actual provider-object custody without rebuilding accepted proofs."],
  previous_PROVIDER_INPUTS_json:"The original immutable input snapshot is retained unchanged as historical material; AUTHOR_INPUTS_MANIFEST.json selects the complete current inputs.",
  full_public_endpoints:1,explicit_callers:9,raw_type_bytes:2121,trimmed_type_bytes:2115,
  native_acceptance:false,portable_provider_objects_ready:false,current_five_unchanged:true,operations:I.operations
 });
 files["AUTHOR_CHECKS.json"]=json(R);
 files["HISTORICAL_AUTHOR_CHECKS.json"]=I.initial_checkpoint.files["AUTHOR_CHECKS.json"];
 files["HISTORICAL_CHECKPOINT.json"]=I.initial_checkpoint.files["CHECKPOINT.json"];
 files["ARGUMENT.md"]=I.completion_argument;
 files["CHECKER_QUALIFICATION.json"]=json({
  schema:"p196-thirteen-sixteen-nine-author-checker-qualification-v1",
  source_and_audit_changes:0,current_checker_first_execution:{passed:R.checks_passed,failed:R.checks_failed},
  historical_preliminary_result:{passed:26,failed:0,qualification:"Different incomplete checkpoint; not accumulated into current results."},
  authoring_tool_events:I.authoring_qualifications,
  checker_scope:"Complete UTF-8 digest checks, full public/audit interfaces, exact public applications, actual provider source/report/final bindings,24 final row fields,40 provider field transports, clock/width rewrite guards, and source-only operation boundaries.",
  not_claimed:["Lean parser or elaborator success","Native source acceptance","Independent review approval","Portable compiled provider custody","A global196 obstruction"]
 });
 const changed=["API_BINDINGS.json","PROVIDER_BINDINGS.json","CHECKPOINT.json","AUTHOR_CHECKS.json","ARGUMENT.md"];
 files["AUTHOR_COMPLETION_DELTA.json"]=json({
  schema:"p196-thirteen-sixteen-nine-author-completion-delta-v1",
  source_core:sourceOrigin,source_audit_unchanged:true,
  frames:changed.map(path=>({path,before_pin:H(I.initial_checkpoint.files[path]),after_pin:H(files[path]),complete_before:I.initial_checkpoint.files[path],complete_after:files[path]})),
  qualifications:["All five complete documentary frames are invertible by exact whole-text replacement.","Null source/audit origins are bound to the actual combined core; no standalone source pair is invented.","All four provider interfaces and current394 genuine custody replace the historical pending/incomplete mappings.","Source/audit and initial PROVIDER_INPUTS/BOUNDED_OWNERSHIP files remain byte-identical."]
 });
 return files;
}