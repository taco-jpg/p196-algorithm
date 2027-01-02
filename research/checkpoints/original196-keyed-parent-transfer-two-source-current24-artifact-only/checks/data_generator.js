
function buildData(I,H) {
 const J=n=>JSON.parse(I[n].text), pin=n=>I[n].identity,clone=x=>JSON.parse(JSON.stringify(x));
 const oldP=J("original_providers"),oldC=J("original_catalog"),oldM=J("basis_manifest"),r=J("Bad_receipt"),a=J("Bad_corrected_adoption"),t=J("Bad_transport"),ph=J("Bad_physical"),rec=J("Bad_reconstruction"),auth=J("original_authority");
 const sourceIDs=["b87bf2295d6699bb25c02b38ec8797bf7e65a0c7","aecf4ae822a0ea138b69edf5a200a7fd7faf906f"];
 const evidence={original_receipt:pin("Bad_receipt"),Root_adoption:pin("Bad_corrected_adoption"),metadata_peer:pin("Bad_metadata_peer"),original_manifest:pin("basis_manifest"),original_source_catalog:pin("original_catalog"),original_provider_catalog:pin("original_providers"),original_actual_authority:pin("original_authority"),terminal_summary:pin("original_summary"),terminal_metadata:pin("terminal_metadata")};
 const physical={transport:pin("Bad_transport"),reconstruction:pin("Bad_reconstruction"),physical_readback:pin("Bad_physical"),descriptor:pin("Bad_descriptor")};
 const execution={run:rec.run,job:rec.job,head:rec.head,controller:t.controller,manifest:t.manifest,chunk_count:t.chunk_count,frames:rec.frames,payload_path:ph.readback_arguments.path,payload_commit:ph.readback_arguments.ref};
 const bad={module:r.module,source:r.source,object:r.object,imports:r.imports,transport:{kind:"BOUNDED_ZLIB_GIT",descriptor:pin("Bad_descriptor"),payload:t.compressed_payload,maximum_decoded_bytes:r.object.bytes+1},
   status:"EXACT_ORIGINAL_THREE_GATE_PASS_WITH_CORRECTED_AUDIT_METADATA_PHYSICAL_COPY",qualified_receipt:pin("Bad_receipt"),root_adoption:pin("Bad_corrected_adoption"),
   original_controller_status:r.status,original_receipt_unchanged:true,original_run:String(a.run),original_job:a.job,original_head:a.head,original_target_index:2,original_entry_kind:"FRESH_ORIGINAL_FIRST_COMPILATION",
   ordered_audits:oldC.sources[1].exact_ordered_audit_names,ordered_imported_audits:a.corrected_expected_names,
   imported_full_type_names:oldC.sources[1].full_imported_type_assertions.map(x=>x.name),imported_full_type_driver:oldC.sources[1].imported_audit_source_identity,
   original_manifest:pin("basis_manifest"),original_source_catalog:pin("original_catalog"),original_provider_catalog:pin("original_providers"),original_actual_authority:pin("original_authority"),original_summary:pin("original_summary"),
   original_binding:auth.rendered.files[1].content_identity,original_binding_commit:r.original_entry.commit,
   physical_copy_available:true,qualification:{original_receipt:pin("Bad_receipt"),Root_adoption:pin("Bad_corrected_adoption"),metadata_peer:pin("Bad_metadata_peer"),transport_receipt:pin("Bad_transport"),root_reconstruction:pin("Bad_reconstruction"),physical_readback:pin("Bad_physical"),descriptor:pin("Bad_descriptor")},
   compiler_invocations_in_current_context:0,checker_replays_in_current_context:0};
 const P=clone(oldP);P.schema="P196_KEYED_PARENT_TRANSFER_CURRENT24_EXACT_COPY_CONTEXT_V1";P.status="INERT_EXACT_24_REQUIRED_COPIES_NATIVE_PENDING";
 P.compiled_proof_providers=[...oldP.compiled_proof_providers.slice(0,-1),bad];
 const all=[...P.accepted_pairs,...P.compiled_proof_providers];
 P.topological_order=all.map(x=>x.module);P.project_edges=all.flatMap(x=>x.imports.filter(y=>y!=="Std").map(y=>({module:x.module,dependency:y})));
 P.source_bytes=all.reduce((s,x)=>s+x.source.bytes,0);P.object_bytes=all.reduce((s,x)=>s+x.object.bytes,0);
 P.current_union_order_map=[...oldP.current_union_order_map.slice(0,-1),{current_index:24,module:bad.module,source:bad.source,object:bad.object,origin:"ORIGINAL_BAD_SINGLETON_SEPARATE_CORRECTED_EVIDENCE_ACCEPTANCE_AND_BOUNDED_ZLIB_PHYSICAL_COPY"}];
 delete P.accepted_safe_ancestry_copy_authority;
 P.accepted_bad_singleton_copy_authority={row:bad,original_evidence:evidence,physical_evidence:physical,physical_execution:execution};
 P.accepted_bad_physical_pins=[physical];
 P.transport_policy.current24_raw_Git_objects=all.filter(x=>x.transport.kind==="RAW_GIT").length;
 P.transport_policy.current24_bounded_zlib_objects=all.filter(x=>x.transport.kind==="BOUNDED_ZLIB_GIT").length;
 P.transport_policy.current24_selected_copy_count=24;P.transport_policy.current24_no_unused_copies=true;
 P.qualification="The original12 canonical rows and first11 compiled rows remain byte-literal. Replace only the original SafeAncestry copy with the exact BadSingleton object. Its unchanged original receipt records an expected-name audit metadata rejection; the separate Root evidence adoption validates the same successful compiler, same-object checker and literal full-type imported driver. The completed bounded-zlib physical transport is separate and gives no new proof credit. No accepted source or checker is replayed.";
 const b=clone(oldC.sources[3]);b.full_topological_sequence=1;b.original_catalog_sequence=4;b.entry_kind="ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION";
 b.predecessor={kind:"FIRST_ORIGINAL_ZERO_ENTRY_CONTINUATION",original_run:String(a.run),original_job:a.job,original_head:a.head,original_target_index:4,original_status:"UNENTERED_BLOCKED",original_native_entries:0,original_entry:null,original_global_path:auth.rendered.files[3].path,original_binding:auth.rendered.files[3].content_identity,original_binding_commit:auth.original_successes[3].full_creation_commit.sha,original_summary:pin("original_summary"),original_custody:pin("b87_custody"),parent_now_copied:{module:bad.module,source:bad.source,object:bad.object,original_receipt:pin("Bad_receipt"),separate_corrected_adoption:pin("Bad_corrected_adoption")},historical_source_basis:oldC.sources[3].predecessor};
 const module="P196.OriginalCountObserver.QuietGapGuardedParentTransfer",source=I.aecf_source.text,driver=I.aecf_driver.text;
 const audits=[...source.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(x=>x[1]);
 const declarations=[...source.matchAll(/^(def|theorem) (\w+)([\s\S]*?) :=/gm)];
 if(declarations.length!==4)throw Error("exact four aecf public declaration headers");
 const types=declarations.map(x=>({name:module+"."+x[2],header:x[0].slice(0,-3),kind:x[1]==="def"?"COMPLETE_DEFINITION_ASSERTION_IN_LITERAL_DRIVER":"COMPLETE_PUBLIC_TYPE_EXAMPLE_IN_LITERAL_DRIVER"}));
 const driverAudit=[...driver.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(x=>x[1]);
 if(JSON.stringify(audits)!==JSON.stringify(driverAudit)||audits.length!==3)throw Error("aecf full qualified actual audit names");
 const q={module,relative_source:module.replaceAll(".","/")+".lean",source_identity:pin("aecf_source"),full_source_utf8:source,imports:[b.module],
 exact_ordered_audit_names:audits,exact_ordered_imported_audit_names:driverAudit,expected_audit_count:3,expected_imported_audit_count:3,
 audit_bindings:audits.map(n=>({declaration_visibility:"public",user_qualified_name:n,qualified_name:n,source_directive:"#print axioms "+n,type_check_command:"#check @"+n,literal_typed_driver:pin("aecf_driver")})),
 literal_audit_directives:audits.map(n=>"#print axioms "+n),imported_api_bindings:[],imported_type_check_names:[],imported_audit_source_utf8:driver,imported_audit_source_identity:pin("aecf_driver"),
 audit_template_qualification:"EXACT_REVIEWED_COMPLETE_TYPED_DRIVER",verification_scope:"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS",
 proof_claim:"Conditional guarded-parent transfer. GuardedParentSingleton and the finite uniqueness premise remain explicit; this module does not establish that premise, literal196 reachability, or original196 all-time safety.",
 predecessor:null,original_catalog_sequence:null,full_topological_sequence:2,native_entries_at_preparation:0,entry_kind:"FRESH_ORIGINAL_FIRST_COMPILATION",
 source_review:{status:"CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING",peer:pin("aecf_peer"),complete_api:pin("aecf_api"),index:pin("aecf_index"),source:pin("aecf_source"),driver:pin("aecf_driver")},
 data_only:false,full_imported_type_assertions:types,diagnostics:{source:pin("aecf_source"),lines:[],positions:[]}};
 const sources=[b,q],edges=[{consumer_index:2,provider_index:1,module:b.module,source:b.source_identity,required_status:"REQUIRE_FULL_PASS"}];
 const C={schema:"P196_KEYED_PARENT_TRANSFER_CURRENT24_CATALOG_V1",status:"INERT_TWO_ORIGINAL_SOURCES_NATIVE_PENDING",source_count:2,sources,copied_context_count:24,actual_selected_required_union:24,retained_unused_providers:0,total_union_after_all_selected_PASS:26,accepted_closure_roots:[bad.module],
 audit_vector:[5,3],ordered_inline_audits:sources.flatMap(x=>x.exact_ordered_audit_names),ordered_imported_audits:sources.flatMap(x=>x.exact_ordered_imported_audit_names),selected_target_dependencies:edges,exact_project_imports:sources.map(x=>({module:x.module,imports:x.imports})),p196_impossibility_claims:0,qualification:"Original b87 target4 remains unchanged and unentered; current target1 is its first create-only continuation with exact copied BadSingleton parent. Fresh target2 consumes only actual same-run target1 FULL PASS and preserved carriers. b832 remains held and excluded; no recursive continuation, accepted replay, or unconditional finite singleton claim.",full_imported_type_vector:[6,4]};
 return {providers:P,catalog:C,bad,evidence,physical,execution,edges,scope:{prefix:"research/checkpoints/original196-keyed-parent-transfer-two-source-current24-artifact-only",stem:"original196-keyed-parent-transfer-two-source-current24-artifact-only",owner:8302706624,claim:"ORIGINAL196_KEYED_PARENT_TRANSFER_TWO_CURRENT24_HOSTED_RESERVED",job:"Original196 keyed parent transfer two current24 artifact-only",admission_schema:"FFBA_ROOT_KEYED_PARENT_TRANSFER_CURRENT24_ADMISSIONS_V1",admission_begin:"<!-- FFBA_ROOT_KEYED_PARENT_TRANSFER_CURRENT24_ADMISSIONS_V1 -->",admission_end:"<!-- /FFBA_ROOT_KEYED_PARENT_TRANSFER_CURRENT24_ADMISSIONS_V1 -->",sourceIDs}};
}
