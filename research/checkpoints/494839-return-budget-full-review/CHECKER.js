function checkBudgetFinalAPIJoin(W,I,H){
 const A=JSON.parse(W.raw),D=I.documents,read=k=>JSON.parse(D[k].raw),checks=[];
 const ck=(name,ok)=>{checks.push({name,ok:!!ok});};
 const eq=(name,a,b)=>ck(name,H.equal(a,b));
 eq("whole final API",H.textPin(W.raw),W.pin);
 for(const[k,w]of Object.entries(D))eq("whole packet document "+k,H.textPin(w.raw),w.pin);
 const C=read("CONTRACTS"),S=read("SDK"),Q=read("QUALIFICATION"),T=read("TYPES"),B=read("DECLS"),L=read("CLOSURE");
 eq("subject source",A.subject.source,D.SOURCE.pin);eq("subject driver",A.subject.driver,D.DRIVER.pin);
 eq("subject full source",A.subject.full_source_utf8,D.SOURCE.raw);eq("top full source",A.full_source_utf8,D.SOURCE.raw);eq("subject full driver",A.subject.full_driver_utf8,D.DRIVER.raw);
 for(const[a,k]of [["complete_declarations","DECLS"],["full_type_packet","TYPES"],["dependency_closure","CLOSURE"],["current_qualification","QUALIFICATION"],["source_packet","WORK"],["WORK","WORK"],["whole_addition","WORK"]])eq("component "+a,A[a],D[k].pin);
 eq("all complete declarations",A.own_declarations,B.declarations);
 eq("all complete public types",A.public_types,T.types);
 eq("complete driver pin",A.complete_public_type_driver.source,D.DRIVER.pin);
 eq("complete driver body",A.complete_public_type_driver.full_driver_utf8,D.DRIVER.raw);
 eq("complete driver types",A.complete_public_type_driver.types,T.types);
 eq("complete driver audits",A.complete_public_type_driver.audits,T.ordered_qualified_audits);
 eq("ordered API audits",A.ordered_axiom_audits,T.ordered_qualified_audits);
 eq("source audit commands",A.source_axiom_commands,T.source_axiom_commands);
 eq("driver audit commands",A.driver_axiom_commands,T.driver_axiom_commands);
 eq("all defining contracts",A.direct_defining_contracts,C.contracts);
 eq("project contract pointer",A.used_defining_contracts,{document:D.CONTRACTS.pin,path:["contracts"]});
 eq("SDK contract pointer",A.standard_library_contracts,{document:D.SDK.pin,path:["contracts"]});
 eq("literal private reuse",A.literal_reuse,C.literal_private_reuse);
 for(const[k,role]of [["providers","PROVIDERS"],["current","CURRENT"],["adoption","ADOPTION"],["ratification","RATIFICATION"]])eq("current authority "+k,A.current_authority[k],D[role].pin);
 for(const[k,role]of [["original_source","ORIGINAL_SOURCE"],["original_driver","ORIGINAL_DRIVER"],["driver_inverse","DRIVER_INVERSE"],["source_inverse","SOURCE_INVERSE"]])if(D[role])eq("history "+k,A.history[k],D[role].pin);
 for(const row of B.declarations){eq("declaration source "+row.name,row.source,D.SOURCE.pin);eq("declaration full bytes "+row.name,D.SOURCE.raw.slice(row.source_start_utf16,row.source_end_utf16),row.full_declaration);eq("declaration identity "+row.name,H.textPin(row.full_declaration),row.declaration_identity);eq("header identity "+row.name,H.textPin(row.full_header),row.header_identity);}
 for(const row of T.types){eq("type source "+row.name,row.source,D.SOURCE.pin);eq("complete source type pin "+row.name,H.textPin(row.complete_source_type),row.source_type_identity);eq("complete imported type pin "+row.name,H.textPin(row.complete_imported_type),row.type_identity);eq("complete imported example pin "+row.name,H.textPin(row.complete_imported_example),row.example_identity);}
 const pairs={declarations:B.declarations.length,private_declarations:B.declarations.filter(r=>r.private).length,public_declarations:B.declarations.filter(r=>!r.private).length,full_public_types:T.types.length,axiom_audits:T.ordered_qualified_audits.length,project_contracts:C.contracts.length,whole_project_suppliers:C.whole_sources.length,SDK_contracts:S.contracts.length,whole_SDK_sources:S.whole_sources.length,generated_SDK_bindings:S.generated_declaration_bindings.length,literal_private_donors:C.literal_private_reuse.length,qualified_parents:Q.qualified_suppliers.length,pending_parents:Q.pending_suppliers.length,own:1,closure_modules:L.nodes.length,source_bytes:D.SOURCE.pin.bytes,driver_bytes:D.DRIVER.pin.bytes};
 for(const[k,v]of Object.entries(pairs))eq("API exact count "+k,A.counts[k],v);
 for(const k of ["native_invocations","source_compiler_invocations","imported_driver_invocations","grid_evaluations","original_endpoint_requests","ref_mutations"])eq("no execution "+k,A[k],0);
 eq("final API findings",A.findings,[]);
 return {schema:"P196_ROOT_BUDGET_FINAL_API_JOIN_V1",subject:{source:D.SOURCE.pin,driver:D.DRIVER.pin,API:W.pin},comparisons:checks.length,checks,findings:checks.filter(c=>!c.ok),execution:{source:0,driver:0,native:0}};
}