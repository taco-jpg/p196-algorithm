function checkSingleStockDigitsFinalAPI(I,A,raw,refs,H){
 const checks=[],ck=(name,ok)=>checks.push({name,ok:ok===true}),eq=H.equal;
 ck("API.whole_identity",eq(H.textPin(raw),refs.API)&&eq(JSON.parse(raw),A));
 ck("API.subject_module",A.subject.module===I.subject.module&&A.subject.namespace===I.subject.namespace);
 ck("API.source",eq(A.subject.source,I.source.pin)&&A.subject.full_source_utf8===I.source.raw);
 ck("API.driver",eq(A.subject.driver,I.driver.pin)&&A.subject.full_driver_utf8===I.driver.raw);
 const ptrs={complete_declarations:["DECLARATIONS","document"],full_type_packet:["TYPES"],used_defining_contracts:["CONTRACTS","document"],direct_defining_contracts:["CONTRACTS","document"],standard_library_contracts:["SDK","document"],dependency_closure:["CLOSURE"],current_qualification:["QUALIFICATION"],whole_addition:["ADDITION"],literal_reuse:["REUSE"],WORK:["WORK"],whole_body_review:["BODY_REVIEW"]};
 for(const[k,p]of Object.entries(ptrs))ck("API.document."+k,eq(p.length===2?A[k][p[1]]:A[k],I.document_pins[p[0]]));
 ck("API.all_declarations",eq(A.own_declarations,I.docs.DECLARATIONS.declarations));
 ck("API.full_public_types",eq(A.public_types,I.docs.TYPES.types));
 ck("API.complete_driver_record",eq(A.complete_public_type_driver,{source:I.driver.pin,full_driver_utf8:I.driver.raw,types:I.docs.TYPES.types,audits:I.docs.TYPES.ordered_axiom_audits}));
 ck("API.ordered_audits",eq(A.ordered_axiom_audits,I.docs.TYPES.ordered_axiom_audits)&&eq(A.source_axiom_commands,I.docs.TYPES.ordered_axiom_audits.map(x=>"#print axioms "+x)));
 ck("API.authority",eq(A.current_authority,I.authority));
 ck("API.parent_exact",eq(A.parents,I.docs.CLOSURE.reviewed_pending_parents)&&A.parents.length===1);
 ck("API.Root_working_packet",eq(A.source_packet,I.working_packet.pin));
 ck("API.checker_identity",eq(A.static_checks.checker,refs.checker)&&A.static_checks.entrypoint==="checkScalarSingleStockDigitsPreventive(I,O,H)");
 ck("API.inputs_identity",eq(A.static_checks.inputs,refs.inputs)&&eq(A.static_checks.input_parts,refs.parts));
 ck("API.checks_identity",eq(A.static_checks.checks,refs.checks)&&A.static_checks.comparisons===1106&&A.static_checks.findings.length===0);
 ck("API.public_body_header",A.proof_interfaces.public_header===I.docs.DECLARATIONS.declarations.at(-1).full_header);
 ck("API.complete_counts",eq(A.counts,{declarations:13,private_declarations:12,public_declarations:1,structures:0,structure_fields:0,full_public_types:1,axiom_audits:1,project_contracts:29,whole_project_suppliers:7,SDK_contracts:60,whole_SDK_sources:12,generated_SDK_bindings:14,literal_private_adapters:9,new_private_helpers:3,qualified_parents:41,pending_parents:1,own:1,closure_modules:43,source_bytes:13738,driver_bytes:1172}));
 ck("API.author_reviewer_separation",A.authorship.source_author==="root"&&A.authorship.packet_author==="semantic_review"&&I.docs.BODY_REVIEW.author==="Root"&&I.docs.BODY_REVIEW.reviewer==="semantic_review");
 ck("API.source_only",A.status==="SOURCE_ONLY_UNCOMPILED_REVIEW_PACKET_COMPLETE"&&A.native_invocations===0&&A.source_compiler_invocations===0&&A.imported_driver_invocations===0&&A.original_endpoint_requests===0&&A.grid_evaluations===0&&A.ref_mutations===0);
 ck("API.scope_four_digit_tuples",eq(A.mathematical_scope.digits_q6,[7,6,6,5])&&eq(A.mathematical_scope.digits_q12,[2,3,3,4])&&A.mathematical_scope.width.includes("full-coefficient width"));
 ck("API.no_findings",A.findings.length===0&&I.docs.BODY_REVIEW.findings.length===0);
 return{schema:"P196_SCALAR_SINGLE_STOCK_DIGITS_FINAL_API_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),scope:"Complete immutable API/document/full-type/current-authority joins only; no Lean or native execution."};
}