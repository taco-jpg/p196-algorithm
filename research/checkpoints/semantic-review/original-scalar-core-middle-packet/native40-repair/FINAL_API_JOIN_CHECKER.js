function checkMiddle40FinalAPI(I,A,M,H){
 const checks=[],ck=(name,ok)=>checks.push({name,ok:!!ok}),eq=(n,a,b)=>ck(n,H.equal(a,b));
 const P=I.document_pins,T=I.docs.TYPES;
 eq("subject.module",A.subject.module,I.subject.module);eq("subject.source",A.subject.source,I.subject.source);eq("subject.driver",A.subject.driver,I.subject.driver);
 eq("whole_source",A.subject.full_source_utf8,I.source.full_utf8);eq("whole_driver",A.subject.full_driver_utf8,I.driver.full_utf8);
 eq("own_declarations",A.own_declarations,I.docs.DECLARATIONS.declarations);eq("public_types",A.public_types,T.types);eq("driver_types",A.complete_public_type_driver.types,T.types);
 eq("driver_complete_bytes",A.complete_public_type_driver.full_driver_utf8,I.driver.full_utf8);eq("driver_pin",A.complete_public_type_driver.source,I.driver.pin);
 eq("ordered_audits",A.ordered_axiom_audits,T.ordered_axiom_audits);eq("driver_audits",A.complete_public_type_driver.audits,T.ordered_axiom_audits);
 eq("declarations_pointer",A.complete_declarations,{document:P.DECLARATIONS,path:"declarations"});eq("type_pointer",A.full_type_packet,P.TYPES);
 for(const [field,key]of [["dependency_closure","CLOSURE"],["current_qualification","QUALIFICATION"],["whole_addition","ADDITION"],["literal_reuse","REUSE"],["WORK","WORK"]])eq("pointer."+field,A[field],P[key]);
 eq("used_contracts",A.used_defining_contracts,{document:P.CONTRACTS,path:"contracts"});eq("direct_contracts",A.direct_defining_contracts,A.used_defining_contracts);eq("SDK",A.standard_library_contracts,{document:P.SDK,path:"contracts"});
 eq("current_authority",A.current_authority,I.authority);eq("current_source_packet",A.source_packet,I.working_packet.pin);
 eq("type_count",A.counts.full_public_types,3);eq("audit_count",A.counts.axiom_audits,3);eq("source_bytes",A.counts.source_bytes,I.source.pin.bytes);
 eq("driver_bytes",A.counts.driver_bytes,I.driver.pin.bytes);eq("SDK_contract_count",A.counts.SDK_contracts,I.docs.SDK.contracts.length);
 eq("qualified_count",A.counts.qualified_parents,40);eq("pending_count",A.counts.pending_parents,1);
 eq("native40_source_inverse",A.measured_repair.source_inverse,I.repair.inverse.pin);eq("native40_diagnostic",A.measured_repair.measured_stdout,I.repair.diagnostic.pin);
 eq("changed_private_names",A.measured_repair.changed_private_names,I.repair.changed_private_names);
 eq("previous_complete_peer",A.history.previous_complete_peer,I.repair.previous_Root_peer.pin);eq("old_source_status",A.history.original_source_status,"NATIVE40_SOURCE_REJECTED");eq("current_source_status",A.history.current_source_status,"FRESH_SOURCE_NOT_INVOKED");
 eq("static_count",A.static_checks.comparisons,1756);eq("static_entry",A.static_checks.entrypoint,"checkScalarCoreMiddlePacket40Repair(I,H)");
 eq("inverse_index.source",M.subject.source,I.subject.source);eq("inverse_index.driver",M.subject.driver,I.subject.driver);eq("inverse_index.count",M.count,12);
 for(const [name,pin]of Object.entries(P)){const row=M.documents.find(x=>x.name===name);ck("inverse_row."+name,!!row);if(row)eq("inverse_after."+name,row.after,pin);}
 eq("inverse_API_after",M.documents.find(x=>x.name==="API").after,H.textPin(JSON.stringify(A,null,2)+"\n"));
 eq("source_invocations",A.source_compiler_invocations,0);eq("driver_invocations",A.imported_driver_invocations,0);eq("native_invocations",A.native_invocations,0);eq("findings",A.findings,[]);
 return {schema:"P196_MIDDLE40_FINAL_API_JOIN_V1",subject:{module:I.subject.module,source:I.subject.source,driver:I.subject.driver,API:H.textPin(JSON.stringify(A,null,2)+"\n")},comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),execution:{Lean:0,native:0,original_endpoint:0}};
}
