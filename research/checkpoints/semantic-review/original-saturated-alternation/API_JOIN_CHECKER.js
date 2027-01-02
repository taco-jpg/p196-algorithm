function joinSaturatedAlternationAPI(I,H){
 const checks=[],findings=[],eq=(name,a,b)=>{const pass=H.equal(a,b);checks.push({name,pass});if(!pass)findings.push({name,pass});};
 const A=JSON.parse(I.API.raw),D=JSON.parse(I.declarations.raw),T=JSON.parse(I.types.raw),C=JSON.parse(I.contracts.raw),S=JSON.parse(I.SDK.raw),L=JSON.parse(I.closure.raw);
 for(const[k,w]of Object.entries(I))if(w?.pin&&typeof w.raw==="string")eq("whole."+k,H.textPin(w.raw),w.pin);
 eq("source",A.subject.source,I.source.pin);eq("driver",A.subject.driver,I.driver.pin);eq("full_source",A.full_source_utf8,I.source.raw);eq("full_driver",A.complete_public_type_driver.full_driver_utf8,I.driver.raw);
 eq("declarations.pin",A.complete_declarations,I.declarations.pin);eq("declarations.full",A.own_declarations,D.declarations);eq("types.pin",A.full_type_packet,I.types.pin);eq("types.full",A.public_types,T.types);eq("types.driver",A.complete_public_type_driver.types,T.types);
 eq("audits",A.ordered_axiom_audits,T.ordered_audits);eq("contracts.pin",A.used_defining_contracts.packet,I.contracts.pin);eq("contracts.full",A.used_defining_contracts.contracts,C.contracts);eq("contracts.direct",A.direct_defining_contracts,C.contracts);
 eq("SDK.pin",A.standard_library_contracts.packet,I.SDK.pin);eq("SDK.full",A.standard_library_contracts.contracts,S.contracts);eq("SDK.generated",A.standard_library_contracts.generated_declaration_bindings,S.generated_declaration_bindings);
 eq("closure",A.dependency_closure,I.closure.pin);eq("qualification",A.current_qualification,I.qualification.pin);eq("authority",A.current_authority,L.current_authority);eq("reuse",A.literal_reuse,I.reuse.pin);eq("work",A.WORK,I.work.pin);
 eq("static.checker",A.static_checks.checker,I.checker.pin);eq("static.checks",A.static_checks.checks,I.checks.pin);eq("static.parts",A.static_checks.input_parts,I.parts.pin);eq("static.inputmap",A.static_checks.input_map,I.inputmap.pin);
 eq("static.count",A.static_checks.comparisons,JSON.parse(I.checks.raw).comparisons);eq("static.findings",JSON.parse(I.checks.raw).findings,[]);eq("own_review_pending",A.distinct_peer,null);
 for(const k of["native_invocations","source_compiler_invocations","imported_driver_invocations","grid_evaluations","original_endpoint_requests","ref_mutations"])eq("zero."+k,A[k],0);
 return{schema:"P196_SATURATED_ALTERNATION_FINAL_API_JOIN_V1",status:findings.length?"FINDINGS":"PASS",comparisons:checks.length,findings,checks,native_invocations:0};
}