function verifyCurrentDepthFourFullPeer(k) {
  const H=eval(load("rootHashModuleCode")+";({describe})"),eq=eval("("+load("rootTypedEqualFn")+")"),a=load(k+"RootActualReview"),r=load(k+"PeerActualReview"),c=load(k+"PeerActualConsumer"),h=load(k+"PeerActualHandoff"),p=load(k+"Plan"),d=load(k+"Decoded"),m=load(k+"CompleteCustodyManifest"),cp=load(k+"CompleteCustodyPublicationResult"),co=load(k+"CompleteCustodyPublicationOptions"),di=load(k+"DecoderInvocation");
  const pin=s=>H.describe(s),checks=[],ck=(id,observed,expected)=>checks.push({id,pass:eq(observed,expected),observed,expected});
  const expected={
    reviewed_commit:cp.commit,reviewed_root_tree:cp.tree,reviewed_owned_tree:a.complete_custody.owned_tree,reviewed_parent:co.parent,reviewed_prefix:co.prefix,
    module:a.module,source:a.source,source_commit:p.source_boundary.commit,source_API_commit:p.Root_source_API.commit,source_API_sha256:p.Root_source_API.sha256,object:a.object,
    object_custody_path:co.prefix+"/raw_exports/file_0005.raw",source_snapshot_custody_path:co.prefix+"/raw_exports/file_0007.raw",
    operations_commit:a.operations.commit,operations_tree:a.operations.tree,Root_operations_commit:a.Root_operations,independent_operations_review_commit:load(k+"PeerHandoff").main.commit,
    metadata_finalizer_amendment_commit:load(k+"FinalizerAmendmentPublicationResult").commit,metadata_finalizer_amendment_review_commit:"5bfd34a3f4fe503249a4539ee8c5f3c7b1e32ac7",
    candidate:a.actual.candidate,candidate_tree:load(k+"CandidateReadbackResult").root_tree,run:a.actual.run,job:a.actual.job,attempt:a.actual.attempt,event:a.actual.event,actual_environment:load(k+"ActualEnvironment"),
    original:a.original,original_custody_commit:a.original_custody.commit,original_custody_tree:a.original_custody.tree,observer_receipt:pin(load(k+"ObserverReceiptRaw")),
    postcustody_review_commit:load(k+"PeerPostCustodyHandoff").main.commit,postcustody_review_sha256:pin(load(k+"PeerPostCustodyReviewRaw")).sha256,
    Root_postcustody_commit:di.preentry_publication,compile_reservation_commit:load(k+"ExecutionReservationCommit"),decoder_reservation_commit:di.Root_reservation_commit,
    decoder_source:di.source,decoder_entrypoint:di.entrypoint,decoder_argument_count:di.argument_count,final_binding:di.binding,
    complete_decoded_custody_commit:cp.commit,complete_decoded_custody_tree:cp.tree,complete_custody_manifest:pin(load(k+"CompleteCustodyManifestRaw")),decoded_complete:pin(load(k+"DecodedRaw")),
    exported_files:m.exported_files,unique_export_bodies:m.unique_export_bodies,frames:m.frames,complete_raw_bytes:d.raw_bytes_preserved,
    expected_context:a.expected_context,context_field_count:Object.keys(a.expected_context).length,
    source_compilations:1,compiler_returncode:a.compiler.returncode,compiler_wall_seconds:a.compiler.wall_seconds,compiler_max_rss_kib:a.compiler.max_rss_kib,
    same_object_kernel_calls:1,same_object_kernel_returncode:a.kernel.returncode,same_object_kernel_seconds:a.kernel.seconds,
    fresh_axiom_audit_calls:1,fresh_axiom_audit_returncode:a.axiom_audit.returncode,fresh_axiom_audit_seconds:a.axiom_audit.seconds,
    ordered_endpoints:a.ordered_endpoints,ordered_axiom_rows:a.ordered_axioms,endpoint_count:a.ordered_endpoints.length,endpoint_namespace_prefix:a.namespace,
    endpoint_namespace_count:new Set(a.ordered_endpoints.map(x=>x.split(".").slice(0,-1).join("."))).size,
    standard_axioms_observed:a.standard_axioms_observed,axiom_free:false,resources:p.resources,accepted_dependency_modules:a.accepted_imports.length,total_closure:Object.keys(a.closure).length,
    accepted_imports:a.accepted_imports,complete_closure:a.closure,pending_full_dependency_modules:p.pending_full_dependency_modules,
    restoration_protected_paths:a.protections.restoration,source_installation_protected_paths:52,compiler_protected_paths:a.protections.compiler,official_protected_paths:a.protections.official,
    all_protected_bytes_unchanged:true,original_invocations:m.original_requests,observer_invocations:di.bounded_observer_calls_total,decoder_invocations:m.decoder_invocations,all_current_intakes_closed:m.original_and_decoder_permanently_closed,
    archive_invocations:di.archive_calls,old_import_compilations:0,old_import_kernel_replays:0,automatic_retry:di.automatic_retry,
    compiled:true,source_only:a.source_only,independent_FULL_pass:true,Root_FULL_accepted:false,object_ready_for_Root_adoption:true,
    proof_scope:a.proof_scope,concrete_graph_rank_and_factorization_certified:false,original196_resolved:false,P196:a.P196,
    reviewer_original_body_reads:0,reviewer_original_provider_calls:0,reviewer_observer_calls:0,reviewer_protocol_decoder_calls:0,reviewer_compiler_calls:0,reviewer_kernel_calls:0,reviewer_finite_predicate_calls:0,reviewer_ref_mutations:0,all_current_fields_pass:true
  };
  ck("expected_field_count",Object.keys(expected).length,103);ck("peer_schema",r.schema,h.required_review_schema);ck("peer_status",r.status,h.required_review_status);ck("consumer_schema",c.required_review_schema,h.required_review_schema);ck("consumer_status",c.required_review_status,h.required_review_status);
  ck("consumer_field_set",Object.keys(c.required_review_fields).sort(),Object.keys(expected).sort());ck("peer_field_set",Object.keys(r.reviewed_fields).sort(),Object.keys(expected).sort());
  for(const [field,value]of Object.entries(expected)){ck("peer/"+field,r[field],value);ck("reviewed_fields/"+field,r.reviewed_fields[field],value);ck("consumer/"+field,c.required_review_fields[field],value);}
  ck("Root_actual_status",a.status,"PASS_ROOT_CURRENT_ACTUAL_PENDING_INDEPENDENT_FULL");ck("Root_actual_checks",a.checks,212);
  ck("current_peer_readback",load(k+"RootPeerActualReadbackResult").status,"PASS");ck("complete_custody_readback",load(k+"CompleteCustodyReadbackResult").status,"PASS");ck("no_peer_findings",r.unresolved_findings,[]);
  const z=load(k+"PeerObjectRestoration");ck("source_restoration",z.source,a.source);ck("object_restoration",z.object,a.object);ck("restoration_endpoints",z.ordered_endpoints,a.ordered_endpoints);ck("restoration_axioms",z.ordered_axiom_rows,a.ordered_axioms);
  ck("standard_axiom_sets",a.ordered_axioms.every(x=>x.axioms.every(t=>["propext","Quot.sound","Classical.choice"].includes(t))),true);
  ck("distinct_postcustody_adoption",load(k+"RootPostCustodyPublicationResult").commit,"1c9a6f47a7f7a7eb9c3da1684220d65f213d1290");
  return {expected,checks,status:checks.every(x=>x.pass)?"PASS":"FAIL",failed:checks.filter(x=>!x.pass)};
}
