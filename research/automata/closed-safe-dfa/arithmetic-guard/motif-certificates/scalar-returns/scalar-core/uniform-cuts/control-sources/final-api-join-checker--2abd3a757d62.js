function checkUniform41FinalAPI(I,O,A,Old,V,H){
 const C=[],eq=(name,a,b)=>C.push({name,ok:H.equal(a,b)});
 eq("subject",A.subject,Old.subject);eq("source_literal",A.subject.full_source_utf8,Old.subject.full_source_utf8);eq("driver_literal",A.subject.full_driver_utf8,Old.subject.full_driver_utf8);
 for(const k of ["complete_declarations","own_declarations","public_types","full_type_packet","complete_public_type_driver","ordered_axiom_audits","source_axiom_commands","standard_library_contracts","whole_addition","whole_body_review","mathematical_scope","proof_interfaces","open_obligations","counts","authorship"])eq("literal."+k,A[k],Old[k]);
 eq("contracts_locator",A.used_defining_contracts,{...Old.used_defining_contracts,document:I.document_pins.CONTRACTS});eq("direct_contracts_locator",A.direct_defining_contracts,{...Old.direct_defining_contracts,document:I.document_pins.CONTRACTS});
 for(const [k,p] of [["dependency_closure","CLOSURE"],["current_qualification","QUALIFICATION"],["literal_reuse","REUSE"],["WORK","WORK"]])eq("doc."+k,A[k],I.document_pins[p]);
 eq("source_packet",A.source_packet,I.working_packet.pin);eq("historical_authority",A.current_authority,I.authority);
 eq("historical_whole_peer",A.distinct_peer.historical_peer,V.oldPeer);eq("oldAPIhistory",A.history.previous_API,V.oldAPI);
 eq("exact_source_inverse_absent",A.history.source_edits,[]);
 const cp=I.docs.QUALIFICATION.pending_imports.find(p=>p.module==="P196.OriginalMotifScalarCoreMiddlePacket"),ap=A.parents.find(p=>p.module===cp.module);
 for(const k of ["source","driver","API","peer"])eq("current_middle."+k,ap[k],cp[k]);
 eq("core_parent_literal",A.parents[0],Old.parents[0]);
 eq("static_checker",A.static_checks.checker,V.checker);eq("static_checks",A.static_checks.checks,V.checks);eq("static_count",A.static_checks.comparisons,1124);
 eq("current_input",A.static_checks.inputs,V.inputs);eq("old_input",A.static_checks.previous_inputs,V.oldInputs);
 eq("metadata_inverse",A.whole_metadata_inverse,V.metadataInverse);eq("metadata_inverse_parts",A.whole_metadata_inverse_parts,V.metadataInverseParts);
 eq("allsevenownheaders",I.docs.DECLARATIONS.declarations.map(x=>x.full_header),O.docs.DECLARATIONS.declarations.map(x=>x.full_header));
 eq("allsevenownbodies",I.docs.DECLARATIONS.declarations.map(x=>x.full_declaration),O.docs.DECLARATIONS.declarations.map(x=>x.full_declaration));
 eq("two_types",A.public_types.length,2);eq("two_audits",A.ordered_axiom_audits.length,2);
 for(const k of ["native_invocations","source_compiler_invocations","imported_driver_invocations","grid_evaluations","original_endpoint_requests","ref_mutations"])eq("execution."+k,A[k],0);
 return {schema:"P196_UNIFORM41_FINAL_API_JOIN_V1",subject:{module:I.subject.module,source:I.source.pin,driver:I.driver.pin,API:H.textPin(JSON.stringify(A,null,2)+"\n")},comparisons:C.length,checks:C,findings:C.filter(x=>!x.ok),metadata_only:true};
}