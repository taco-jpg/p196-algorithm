function(I,H){
 const checks=[],ck=(b,label)=>checks.push({label,ok:!!b}),eq=H.equal,pin=H.textPin;
 const A=JSON.parse(I.API.raw),B=JSON.parse(I.prior_API.raw),D=JSON.parse(I.declarations.raw),T=JSON.parse(I.types.raw),C=JSON.parse(I.contracts.raw),S=JSON.parse(I.SDK.raw),G=JSON.parse(I.closure.raw),Q=JSON.parse(I.qualification.raw),V=JSON.parse(I.API_inverse.raw),R=JSON.parse(I.core_review.raw),K=JSON.parse(I.metadata_checks.raw);
 for(const [name,x] of Object.entries(I))if(x&&typeof x.raw==="string"&&x.pin)ck(eq(pin(x.raw),x.pin),"complete bytes "+name);
 ck(eq(A.subject.source,I.source.pin),"subject source");ck(eq(A.subject.driver,I.driver.pin),"subject driver");
 ck(A.subject.full_source_utf8===I.source.raw,"whole API source");ck(A.subject.full_driver_utf8===I.driver.raw,"whole API driver");
 ck(eq(A.own_declarations,D.declarations),"all own declarations");ck(eq(A.public_types,T.types),"all complete types");
 ck(eq(A.full_type_packet,I.types.pin),"type packet");ck(eq(A.complete_declarations,{document:I.declarations.pin,path:["declarations"]}),"declaration locator");
 ck(eq(A.used_defining_contracts,{document:I.contracts.pin,path:["contracts"]}),"project locator");ck(eq(A.direct_defining_contracts,C.contracts),"all inline project contracts");
 ck(eq(A.standard_library_contracts,{document:I.SDK.pin,path:["contracts"]}),"SDK locator");ck(S.contracts.length===39,"39 SDK contracts");
 ck(eq(A.dependency_closure,{document:I.closure.pin,path:["nodes"]}),"closure locator");ck(G.nodes.length===36,"36 graph nodes");
 ck(eq(A.current_qualification,{document:I.qualification.pin,path:["qualified_parent_rows"]}),"qualification locator");ck(Q.qualified_parent_rows.length===35,"35 parent rows");
 ck(eq(A.current_authority,Q.current_authority),"authority exact");ck(eq(A.current_authority,G.current_authority),"graph authority exact");
 ck(eq(A.public_types.map(x=>x.complete_source_type),B.public_types.map(x=>x.complete_source_type)),"all public types unchanged");
 ck(A.subject.full_driver_utf8===B.subject.full_driver_utf8,"driver literal");
 ck(eq(A.ordered_axiom_audits,B.ordered_axiom_audits),"ordered audits literal");ck(eq(A.source_axiom_commands,A.ordered_axiom_audits.map(n=>"#print axioms "+n)),"source commands");
 ck(eq(A.mathematical_scope,B.mathematical_scope),"mathematical scope literal");ck(eq(A.proof_interfaces,B.proof_interfaces),"proof interfaces literal");ck(eq(A.open_obligations,B.open_obligations),"open obligations literal");
 ck(V.full_before_utf8===I.prior_API.raw&&V.full_after_utf8===I.API.raw,"whole API inverse strings");ck(eq(V.before,I.prior_API.pin)&&eq(V.after,I.API.pin),"whole API inverse pins");
 ck(eq(A.narrow_source_type_review,I.core_review.pin),"core review");ck(R.findings.length===0,"core findings empty");ck(R.comparisons===69,"69 core comparisons");
 ck(eq(A.static_checks.checks,I.metadata_checks.pin),"metadata checks pin");ck(K.findings.length===0&&K.comparisons===1125,"1125 metadata comparisons");
 ck(A.findings.length===0,"API findings empty");ck(A.counts.full_public_types===1&&A.counts.axiom_audits===1,"one type and audit");
 ck(A.counts.declarations===26&&A.counts.private_declarations===25,"26 declarations");ck(A.counts.source_bytes===I.source.pin.bytes&&A.counts.driver_bytes===I.driver.pin.bytes,"byte counts");
 ck(A.source_history.predecessor_status==="ACTUAL_NATIVE30_SOURCE_REJECTED","measured predecessor status");ck(A.source_history.current_source_status==="FRESH_SOURCE_ONLY_UNCOMPILED","fresh source status");
 ck(["native_invocations","source_compiler_invocations","imported_driver_invocations","grid_evaluations","original_endpoint_requests","ref_mutations"].every(k=>A[k]===0),"no execution or mutation");
 return {schema:"P196_RIGHTALIAS_FINAL_API_JOIN_v1",subject:{source:I.source.pin,driver:I.driver.pin,API:I.API.pin},comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),execution:"Pure immutable-byte and exact-locator comparison only; no Lean or native invocation."};
}
