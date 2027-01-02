
function checkNative46MathRepairAPI(A,I,H){
 const checks=[],findings=[];function eq(n,a,b){const pass=H.equal(a,b);checks.push({name:n,pass});if(!pass)findings.push(n);}
 const C=Object.fromEntries(Object.entries(I.current_components).map(([k,w])=>[k,JSON.parse(w.raw)])),P=Object.fromEntries(Object.entries(I.current_components).map(([k,w])=>[k,w.pin]));
 eq("subject",A.subject,{module:I.module,source:I.source.pin,driver:I.driver.pin});
 eq("status",A.status,"SOURCE_ONLY_UNCOMPILED");eq("source",A.source,I.source.pin);eq("driver",A.driver,I.driver.pin);
 eq("full_source",A.full_source_utf8,I.source.raw);eq("full_driver",A.complete_public_type_driver.full_driver_utf8,I.driver.raw);
 eq("driver_source",A.complete_public_type_driver.source,I.driver.pin);
 eq("decl_document",A.complete_declarations.document,P.DECLS);eq("decl_rows",A.complete_declarations.complete_declarations,C.DECLS.declarations);eq("own_decls",A.own_declarations,C.DECLS.declarations);
 eq("public_types",A.public_types,C.TYPES.types);eq("driver_types",A.complete_public_type_driver.types,C.TYPES.types);eq("type_document",A.full_type_packet,P.TYPES);
 eq("public_headers",A.public_headers,C.TYPES.types.map(t=>({name:t.name,qualified_name:t.qualified_name,complete_source_header:t.complete_source_header})));
 const audits=C.TYPES.types.map(t=>t.qualified_name);
 for(const k of ["ordered_axiom_audits","ordered_source_axiom_audits","ordered_type_axiom_audits"])eq(k,A[k],audits);
 eq("driver_audits",A.complete_public_type_driver.ordered_axiom_audits,audits);
 eq("contract_document",A.used_defining_contracts.document,P.CONTRACTS);eq("contract_rows",A.used_defining_contracts.complete_contracts,C.CONTRACTS.contracts);
 eq("SDK_document",A.standard_library_contracts.document,P.SDK);eq("SDK_rows",A.standard_library_contracts.complete_contracts,C.SDK.contracts);eq("SDK_generated",A.standard_library_contracts.generated_declaration_bindings,C.SDK.generated_declaration_bindings);
 eq("closure",A.dependency_closure,P.CLOSURE);eq("qualification",A.current_qualification,P.QUALIFICATION);eq("authority",A.current_authority,C.CLOSURE.current_authority);eq("pending_parents",A.parents,C.CLOSURE.reviewed_pending_parents);
 eq("reuse",A.literal_reuse,P.REUSE);eq("work",A.WORK,P.WORK);eq("source_packet",A.source_packet,P.WORK);
 eq("original_source",A.measured_repair.original_source,I.old_source.pin);eq("original_API",A.measured_repair.original_API,I.old_API.pin);
 eq("original_stdout",A.measured_repair.original_stdout,I.evidence.stdout.pin);eq("original_receipt",A.measured_repair.original_receipt,I.evidence.receipt.pin);
 eq("source_inverse",A.measured_repair.whole_source_inverse,I.evidence.source_inverse.pin);eq("evidence_binding",A.measured_repair.evidence_binding,P.BINDING);
 eq("two_regions",A.measured_repair.changed_regions,2);eq("public_header_changes",A.measured_repair.public_header_changes,0);eq("driver_changes",A.measured_repair.driver_changes,0);
 eq("metadata_inverse_index",A.history.complete_metadata_inverse_index,I.metadata_inverse_index.pin);
 eq("retained_peer",A.retained_whole_source_type_API_peer,I.evidence.prior_peer.pin);eq("body_peer",A.distinct_measured_source_type_peer,I.evidence.body_peer.pin);
 eq("current_peer_pending",A.distinct_current_API_peer.status,"PENDING_ADDITIVE_DISTINCT_CURRENT_API_JOIN");eq("current_peer_null",A.distinct_current_API_peer.record,null);
 eq("static_entry",A.static_checks.entry,"checkNative46MathRepair(I,H)");eq("static_input",A.static_checks.input,H.textPin(JSON.stringify(I,null,2)+"\n"));
 eq("static_findings",A.static_checks.findings,[]);
 eq("types_count",A.counts.public_types,2);eq("source_audits_count",A.counts.source_axiom_audits,2);eq("driver_audits_count",A.counts.imported_type_axiom_audits,2);
 for(const k of ["native_invocations","source_compiler_invocations","imported_driver_invocations","original_endpoint_requests","ref_mutations"])eq("zero."+k,A[k],0);
 eq("findings_empty",A.findings,[]);
 return {schema:"NATIVE46_MATH_REPAIR_COMPLETE_API_JOIN_V1",subject:A.subject,API:H.textPin(JSON.stringify(A,null,2)+"\n"),status:findings.length?"FINDINGS":"PASS",comparison_count:checks.length,checks,findings,native_invocations:0,source_compiler_invocations:0};
}
