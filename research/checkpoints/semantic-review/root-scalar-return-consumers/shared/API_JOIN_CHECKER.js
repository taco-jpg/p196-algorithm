
function checkRootScalarReturnConsumerAPI(A,I,H){
 const checks=[],findings=[];function ck(name,ok){checks.push({name,passed:!!ok});if(!ok)findings.push({name});}
 ck("API.whole_identity",H.equal(H.textPin(A.raw),A.pin));const a=JSON.parse(A.raw),w=I.documents,p=k=>JSON.parse(w[k].raw),T=p("TYPES"),D=p("DECLS"),C=p("CLOSURE"),K=p("CONTRACTS");
 ck("API.module",a.subject.module===I.module);ck("API.source_pin",H.equal(a.subject.source,w.SOURCE.pin));ck("API.driver_pin",H.equal(a.subject.driver,w.DRIVER.pin));
 ck("API.full_source",a.full_source_utf8===w.SOURCE.raw&&a.subject.full_source_utf8===w.SOURCE.raw);ck("API.full_driver",a.subject.full_driver_utf8===w.DRIVER.raw&&a.complete_public_type_driver.full_driver_utf8===w.DRIVER.raw);
 ck("API.complete_declarations",H.equal(a.complete_declarations,w.DECLS.pin)&&H.equal(a.own_declarations,D.declarations));
 ck("API.complete_types",H.equal(a.full_type_packet,w.TYPES.pin)&&H.equal(a.public_types,T.types)&&H.equal(a.complete_public_type_driver.types,T.types));
 ck("API.audits",H.equal(a.ordered_axiom_audits,T.ordered_qualified_audits)&&H.equal(a.complete_public_type_driver.audits,T.ordered_qualified_audits)&&H.equal(a.driver_axiom_commands,T.driver_axiom_commands)&&H.equal(a.source_axiom_commands,T.source_axiom_commands));
 ck("API.contracts",H.equal(a.used_defining_contracts.document,w.CONTRACTS.pin)&&H.equal(a.direct_defining_contracts,K.contracts));
 ck("API.SDK",H.equal(a.standard_library_contracts.document,w.SDK.pin));
 ck("API.closure",H.equal(a.dependency_closure,w.CLOSURE.pin));
 ck("API.qualification",H.equal(a.current_qualification,w.QUALIFICATION.pin));
 ck("API.current_authority",H.equal(a.current_authority,C.current_authority));
 ck("API.pending_parents",H.equal(a.parents,C.reviewed_pending_parents));
 ck("API.direct_parent_sources",a.direct_parents.every(d=>H.equal(d.source,C.nodes.find(n=>n.module===d.module)?.source)));
 ck("API.WORK",H.equal(a.WORK,w.WORK.pin)&&H.equal(a.source_packet,w.WORK.pin)&&H.equal(a.whole_addition,w.WORK.pin));
 ck("API.private_reuse",H.equal(a.literal_reuse,K.literal_private_reuse));
 ck("API.history_whole_originals",H.equal(a.history.original_source,w.SOURCE.pin)&&H.equal(a.history.original_driver,w.DRIVER.pin)&&H.equal(a.history.original_work,w.ORIGINAL_WORK.pin));
 ck("API.no_source_driver_changes",a.history.source_changes===0&&a.history.driver_changes===0&&a.history.measured_compiler_failure===false);
 ck("API.retained_distinct_body_review",H.equal(a.retained_body_review.review,w.BODY_PEER.pin)&&a.retained_body_review.reviewer==="frontier_audit");
 ck("API.authorship",a.authorship.source==="Root"&&a.authorship.driver==="Root"&&a.authorship.packaging==="semantic_review");
 ck("API.static_entry",a.static_checks.entry==="checkRootScalarReturnConsumer(I,H)");
 ck("API.public_count",a.counts.full_public_types===T.types.length&&a.counts.axiom_audits===T.types.length);
 ck("API.declaration_count",a.counts.declarations===D.declarations.length);
 ck("API.byte_counts",a.counts.source_bytes===w.SOURCE.pin.bytes&&a.counts.driver_bytes===w.DRIVER.pin.bytes);
 ck("API.closure_counts",a.counts.qualified_parents===C.counts.qualified&&a.counts.pending_parents===C.counts.pending);
 ck("API.no_native_claim",a.native_invocations===0&&a.source_compiler_invocations===0&&a.imported_driver_invocations===0&&a.ref_mutations===0&&a.original_endpoint_requests===0);
 ck("API.distinct_review_pending",a.distinct_peer===null);
 for(const t of T.types){const row=a.proof_interfaces.find(p=>p.name===t.qualified_name);ck("API.proof_interface."+t.name,row?.full_statement===t.complete_source_type&&row?.full_imported_type===t.complete_imported_type);}
 return {schema:"ROOT_SCALAR_RETURN_CONSUMER_FINAL_API_JOIN_V1",status:findings.length?"FINDINGS":"CLOSED_STATIC_API_JOIN_PENDING_DISTINCT_REVIEW_AND_NATIVE",subject:{module:I.module,source:w.SOURCE.pin,driver:w.DRIVER.pin,API:A.pin},comparison_count:checks.length,findings,checks,native_invocations:0,scope:"Exact current API joins over the immutable full input; no source elaboration or theorem qualification."};
}
