function checkCurrentMeasuredRepairAPIJoin(A,I,B,R,H){
 const checks=[],ck=(name,ok)=>checks.push({name,ok:ok===true}),eq=(name,x,y)=>ck(name,H.equal(x,y));
 const S=I.source.full_utf8,D=I.driver.full_utf8,N=I.docs,dp=I.document_pins;
 const parsed=H.contractDeclarations(S),audits=s=>[...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);
 eq("API.source.whole",A.subject.source,H.textPin(S));eq("API.driver.whole",A.subject.driver,H.textPin(D));
 eq("API.source.literal",A.subject.full_source_utf8,S);eq("API.driver.literal",A.subject.full_driver_utf8,D);
 eq("API.module",A.subject.module,I.subject.module);
 eq("bounded.subject.source",B.subject.source,A.subject.source);eq("bounded.subject.driver",B.subject.driver,A.subject.driver);
 eq("bounded.findings",B.findings,[]);eq("author.findings",R.findings,[]);eq("API.findings",A.findings,[]);
 eq("author.comparisons",R.comparisons,A.static_checks.comparisons);
 const refs={DECLARATIONS:A.complete_declarations.document,TYPES:A.full_type_packet,CONTRACTS:A.used_defining_contracts.document,SDK:A.standard_library_contracts.document,CLOSURE:A.dependency_closure,QUALIFICATION:A.current_qualification,REUSE:A.literal_reuse,ADDITION:A.whole_addition,WORK:A.WORK};
 for(const [k,p]of Object.entries(refs)){
  eq("API.document."+k,p,dp[k]);eq("whole_document."+k,H.textPin(JSON.stringify(N[k],null,2)+"\n"),p);
 }
 eq("API.direct_contracts",A.direct_defining_contracts.document,dp.CONTRACTS);
 eq("API.own_declarations",A.own_declarations,N.DECLARATIONS.declarations);
 eq("API.public_types",A.public_types,N.TYPES.types);
 eq("API.driver.type_copy",A.complete_public_type_driver.types,N.TYPES.types);
 eq("API.driver.literal_copy",A.complete_public_type_driver.full_driver_utf8,D);
 eq("API.driver.identity_copy",A.complete_public_type_driver.source,A.subject.driver);
 eq("API.audits.source",A.ordered_axiom_audits,audits(S));
 eq("API.audits.driver",A.ordered_axiom_audits,audits(D));
 eq("API.audits.type_packet",A.ordered_axiom_audits,N.TYPES.ordered_axiom_audits);
 eq("API.audits.commands",A.source_axiom_commands,A.ordered_axiom_audits.map(n=>"#print axioms "+n));
 eq("API.type_count",A.counts.full_public_types,A.public_types.length);eq("API.audit_count",A.counts.axiom_audits,A.ordered_axiom_audits.length);
 for(const t of A.public_types){
  const d=parsed.find(x=>x.name===t.name),n="public."+t.name;
  ck(n+".exists",!!d&&!d.private);eq(n+".source",t.source,A.subject.source);
  eq(n+".full_header",t.complete_source_type,d.full_header);
  eq(n+".driver_example",D.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  eq(n+".example_identity",H.textPin(t.complete_imported_example),t.example_identity);
  eq(n+".type_identity",H.textPin(t.complete_imported_type),t.type_identity);
  if(t.source_start_utf16!==undefined){
   eq(n+".header_extent",S.slice(t.source_start_utf16,t.source_end_utf16),t.complete_source_type);
   eq(n+".header_byte_start",H.utf8(S.slice(0,t.source_start_utf16)).length,t.source_start_byte);
   eq(n+".header_byte_end",H.utf8(S.slice(0,t.source_end_utf16)).length,t.source_end_byte);
  }
 }
 eq("API.authority.closure",A.current_authority,N.CLOSURE.current_authority);
 eq("API.authority.qualification",A.current_authority,N.QUALIFICATION.current_authority);
 eq("API.qualified_count",A.counts.qualified_parents,N.QUALIFICATION.qualified_imports.length);
 eq("API.pending_count",A.counts.pending_parents,N.QUALIFICATION.pending_imports.length);
 eq("API.parent_list",A.parents,N.QUALIFICATION.pending_imports);
 eq("API.own_source",N.QUALIFICATION.own.source,A.subject.source);
 eq("API.own_object",N.QUALIFICATION.own.object,null);
 for(const n of ["native_invocations","source_compiler_invocations","imported_driver_invocations","grid_evaluations","original_endpoint_requests","ref_mutations"])eq("scope."+n,A[n],0);
 ck("scope.pending_native",A.status==="COMPLETE_SOURCE_AND_IMPORTED_PUBLIC_TYPE_PACKET_NATIVE_PENDING");
 return{schema:"P196_DISTINCT_CURRENT_REPAIR_API_JOIN_V1",subject:{module:A.subject.module,source:A.subject.source,driver:A.subject.driver},comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),execution:{native_invocations:0,compiler_invocations:0,original_endpoint_requests:0}};
}
