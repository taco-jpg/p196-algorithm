function build(I) {
 const pin = id => I.files[id].pin;
 const T = JSON.parse(I.files.template.raw);
 const F = JSON.parse(I.files.copyAuthority.raw);
 const ZA = JSON.parse(I.files.zeroRayAdmission.raw);
 const OA = JSON.parse(I.files.oneRayAdmission.raw);
 const zmod = "P196.Direct196Nongrowth.GrowingMatchedNineZeroRay";
 const omod = "P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay";
 const zp = ZA.accepted_modules[zmod];
 const norm = p => ({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.computed_git_blob});
 const modules = I.targets.map(x=>({...x,source:{...x.source,raw:I.files[x.source_file].raw},audit:{...x.audit,raw:I.files[x.audit_file].raw}}));
 const contexts = [
  {...T.context[0],source_reference_file:"foundationSource",current_carrier:null,current_copy_receipt:null,current_object_path:null},
  {module:zmod,source:pin("zeroRaySource"),source_reference_file:"zeroRaySource",accepted_object:norm(zp.object),
   admission:pin("zeroRayAdmission"),independent_native_review:pin("zeroRayNativePeer"),scoped_projection:pin("zeroRayNativeProjection"),
   endpoint:zp.endpoints[0],full_arguments:14,completed_stages:zp.completed_stages,
   observed_axioms:zp.full_imported_audit_observed_axioms,
   scope_qualification:"Only this exact accepted standalone module is selected. The enclosing full177 attempt remains failed at stage10; all historical costs and the other admitted prefix modules remain unchanged and outside this import closure.",
   current_carrier:null,current_copy_receipt:null,current_object_path:null,
   policy:"Copy only the exact previously accepted source and object from the authenticated existing carrier; no accepted-source compile, accepted-object replay or accepted imported audit."},
  {module:omod,source:pin("oneRaySource"),source_reference_file:"oneRaySource",accepted_object:norm(OA.new_object_records[omod]),
   admission:pin("oneRayAdmission"),independent_native_review:norm(OA.independent_review),
   endpoint:OA.full_endpoints.find(s=>s.startsWith(omod+".")),full_arguments:14,
   observed_axioms:OA.observed_axioms[omod],original_acceptance_qualification:OA.qualification,
   scope_qualification:"Select only the exact GrowingMatchedNineFiniteRay module from the earlier admitted High/Ray28 pair. No other accepted module is added to the current compilation closure. Historical current-object/carrier claims are preserved as reported; this handoff does not fetch or independently rehash the binary object.",
   current_carrier:null,current_copy_receipt:null,current_object_path:null,
   policy:"Copy only the exact previously accepted source and object from the authenticated existing carrier; no accepted-source compile, accepted-object replay or accepted imported audit."}
 ];
 const reviews = [
  {module:modules[0].module,checks:430,findings:20,report:pin("shiftPeerReport"),reproduction:pin("shiftPeerReproduction"),
   original_review_arities:[13,30],selected_arities:[13],scope:"Select the full13 core from the closed13+30 source review. The consumer30 is excluded from this native proposal.",status:"PASS_SOURCE_ONLY_UNCOMPILED"},
  {module:modules[1].module,checks:258,findings:16,report:pin("strongReport"),reproduction:pin("strongPeerReproduction"),
   reused_first_peer:{checks:175,findings:14,report:pin("strongFirstReport"),reproduction:pin("strongFirstPeer")},
   selected_arities:[14,14],scope:"Select both unchanged14 declarations; the additive stronger14 review reuses the closed original14 review.",status:"PASS_SOURCE_ONLY_UNCOMPILED"},
  {module:modules[2].module,checks:207,findings:14,report:pin("oneReport"),reproduction:pin("onePeer"),selected_arities:[9],
   scope:"Exact Foundation-only full9 source, complete full9 audit and eight saved affine certificates were independently reviewed by388; no new mathematical review is performed here.",status:"PASS_SOURCE_ONLY_UNCOMPILED"}
 ].map(x=>({...x,peer_replayed_here:false,source_edits_here:0,audit_edits_here:0}));
 const authors = [
  {module:modules[0].module,checks:292,findings:16,report:pin("shiftAuthorReport"),reproduction:pin("shiftAuthorReproduction"),
   original_author_arities:[13,30],selected_arities:[13]},
  {module:modules[1].module,checks:51,report:pin("strongAuthorReport"),reproduction:pin("strongAuthor"),
   selected_arities:[14,14],original14_author_reproduction:JSON.parse(I.files.strongFirstPeer.raw).author_reproduction},
  {module:modules[2].module,checks:79,findings:12,report:pin("oneAuthorReport"),reproduction:pin("oneAuthor"),selected_arities:[9]}
 ].map(x=>({...x,author_replayed_here:false}));
 const histories = [
  {module:modules[0].module,history:pin("shiftHistory"),scope_reduction:pin("shiftReduction"),
   summary:"Preserve the original uncompiled19 core and author checker repairs; select the reduced13 core. Neither the original19 core nor the consumer30 is a compilation target."},
  {module:modules[1].module,whole_parent_inverse:pin("strongInverse"),peer_history:pin("strongPeerHistory"),
   summary:"The original14 public theorem remains literal. The saved linear certificate decomposition failure and its narrower sequential correction are preserved in the author/peer reproductions. Source/audit corrections zero."},
  {module:modules[2].module,history:JSON.parse(I.files.onePeer.raw).files.find(x=>x.path==="HISTORY.json"),
   summary:"Source/audit and independent review completed without correction; no ray is applied in this Foundation-only module."}
 ];
 const stages=modules.flatMap((m,i)=>[
  {ordinal:3*i+1,id:String(3*i+1).padStart(2,"0")+"-compile",module:m.module,kind:"FRESH_SOURCE_COMPILE",input_source:m.source.git_blob,source_path:m.source_path,result_object:null,execution:null},
  {ordinal:3*i+2,id:String(3*i+2).padStart(2,"0")+"-replay",module:m.module,kind:"SAME_NEW_OBJECT_KERNEL_REPLAY",input_object_from_stage:3*i+1,object:null,execution:null},
  {ordinal:3*i+3,id:String(3*i+3).padStart(2,"0")+"-audit",module:m.module,kind:"COMPLETE_IMPORTED_TYPE_AND_AXIOM_AUDIT",input_audit:m.audit.git_blob,audit_path:m.audit_path,full_arguments:m.full_publics.map(p=>p.argument_count),source_object_from_stage:3*i+1,execution:null}
 ]);
 const archive={schema:"p196-minimal-ray-callers-source-archive-v1",status:"INACTIVE_SOURCE_ONLY",
  format:"UTF-8 literal file records with byte/SHA256/Git identities; no executable archive or runner",
  files:modules.flatMap(m=>[
   {path:m.source_path,role:"SELECTED_FRESH_SOURCE",pin:m.source,raw:I.files[m.source_file].raw},
   {path:m.audit_path,role:"SELECTED_IMPORTED_AUDIT",pin:m.audit,raw:I.files[m.audit_file].raw}
  ]).map(f=>({...f,pin:{bytes:f.pin.bytes,sha256:f.pin.sha256,git_blob:f.pin.git_blob}})),
  accepted_context_source_references:contexts.map(c=>({module:c.module,role:"COPY_ONLY_ACCEPTED_CONTEXT_NOT_A_FRESH_STAGE",pin:c.source,raw:I.files[c.source_reference_file].raw,accepted_object:c.accepted_object})),
  binary_objects_embedded:false,native:0};
 const endpoints={schema:"p196-minimal-ray-callers-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module_count:3,public_count:4,full_arities:[13,14,14,9],full_argument_total:50,
  modules:modules.map(m=>({module:m.module,source:{...m.source,raw:undefined},audit:{...m.audit,raw:undefined},full_publics:m.full_publics,axiom_queries:m.axiom_queries}))};
 const handoff={schema:"p196-minimal-ray-callers-inactive-native-handoff-v1",
  status:"INACTIVE_SOURCE_ONLY_NO_NEW_EXECUTION_AUTHORITY",repository:"taco-jpg/p196-algorithm",preparer:387,requested_by:370,proposed_owner:365,
  modules,scope:{new_modules:3,public_endpoints:4,full_arguments:[13,14,14,9],explicit_arguments:50,maximum_fresh_stages:9,
   stage_policy:T.scope.stage_policy,proposed_stages:stages,
   excluded:["GrowingMatchedTwoFourZeroRay/full19 historical draft","SevenFourForwardContinuation/Support240","seven-four full30 composition","all giant actual24 adapters","subsumed Root45 module","all accepted-context proof reruns"],
   source_side_axiom_queries:2,complete_imported_axiom_queries:4,
   query_qualification:"The exact stronger28 source has no source-side #print axioms commands. Its unchanged imported audit fully applies and queries both14 endpoints. All four selected public endpoints are fully applied and queried by the selected audits."},
  independent:reviews,author:authors,context:contexts,runtime_identity:T.runtime_identity,
  source_owner_commit:null,source_owner_notice:"Exact source-owner byte identities are frozen above. Root370/owner365 must bind the current source checkpoint and existing authority; no old current32 checkpoint is retargeted.",
  native_bindings:{activation:null,task:null,claim:null,run:null,job:null,attempt:null,control:null,selected_cpu:null,current_source_paths:null,current_audit_paths:null,installed_context_copy_receipts:null,installed_runtime_receipt:null,target_objects:null,original_results:null,current_costs:null,remaining_budgets:null},
  existing_queue:{status:"UNBOUND_REQUIRES_EXISTING_OWNER365_REGISTRY_RECONCILIATION",preparation_duplicate_check:I.duplicate_check,collision_policy:T.existing_queue.collision_policy},
  accounting:{preparer_native:0,accepted_dependency_native:0,new_execution_authority:false,new_execution_identity:false,old_mathematical_suites_replayed:0,author_builders_replayed:0,prior_attempts_and_costs:"UNBOUND: preserve every existing365 queue record, failed attempt, debit and actual remaining scope. No cost or quota reset is granted."},
  previous_copy_only_route:{handoff:pin("template"),reproduction:pin("templateRepro"),scope:"Format and exact Foundation/runtime copy authority only; current32 target and its execution scope are not copied or retargeted."},
  preserved_source_history:histories,authority_files:{foundation_copy:{...pin("copyAuthority"),raw:I.files.copyAuthority.raw},runtime_descriptor:{...pin("runtimeDescriptor"),raw:I.files.runtimeDescriptor.raw}},
  delivery:{route:"Root370 relay to existing owner365",preparer_session:"LOST_NOT_REJOINED",new_session_created:false,current_execution_selected:false},
  whole_P196:"UNDECIDED",actual196_occurrence:false};
 return {archive,endpoints,handoff};
}