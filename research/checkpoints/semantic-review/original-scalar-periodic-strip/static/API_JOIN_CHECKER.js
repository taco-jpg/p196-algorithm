function assemblePeriodicStripAPI(I,F) {
 const A=JSON.parse(I.declarations.raw),T=JSON.parse(I.types.raw),C=JSON.parse(I.contracts.raw),L=JSON.parse(I.closure.raw),Q=JSON.parse(I.qualification.raw),R=JSON.parse(I.reuse.raw),K=JSON.parse(I.SDK.raw),checks=JSON.parse(F.checks.raw);
 const allReviews=F.parent_review_join?JSON.parse(F.parent_review_join.raw).current_parent_bindings:[];
 const parents=L.nodes.filter(n=>L.edges.some(e=>e.from===I.module&&e.to===n.module)).map(n=>n.status==="ACTUAL233_QUALIFIED"?{module:n.module,source:n.source,provider_index:n.provider_index,object:n.object,status:n.status}:{...n.pending_review,...(allReviews.find(r=>r.module===n.module)||{})});
 return {schema:"P196_COMPLETE_SOURCE_TYPE_API_V1",status:"SOURCE_ONLY_COMPLETE_CONTRACT_PACKET_PENDING_EXTERNAL_PARENT_API_REVIEW_AND_NATIVE",subject:{module:I.module,namespace:I.module,source:I.source.pin,driver:I.driver.pin},module:I.module,namespace:I.module,source:I.source.pin,driver:I.driver.pin,full_source_utf8:I.source.raw,complete_declarations:I.declarations.pin,own_declarations:A.declarations,public_types:T.types,full_type_packet:I.types.pin,complete_public_type_driver:{pin:I.driver.pin,full_source_utf8:I.driver.raw,types:T.types,source_axiom_commands:T.source_axiom_commands,driver_axiom_commands:T.driver_axiom_commands},ordered_axiom_audits:T.ordered_axiom_audits,source_axiom_commands:T.source_axiom_commands,driver_axiom_commands:T.driver_axiom_commands,used_defining_contracts:{pin:I.contracts.pin,complete_contracts:C.contracts},direct_defining_contracts:C.contracts,standard_library_contracts:{pin:I.SDK.pin,...K},dependency_closure:{pin:I.closure.pin,...L},current_authority:I.authority,current_qualification:{pin:I.qualification.pin,...Q},current_parent_review_join:F.parent_review_join?{pin:F.parent_review_join.pin,...JSON.parse(F.parent_review_join.raw)}:null,parents,direct_parents:parents,literal_reuse:{pin:I.reuse.pin,...R},source_packet:I.WORK.pin,WORK:I.WORK.pin,authorship:{Lean_source:I.source_author,API_packager:"/root/semantic_review",distinct_body_reviewer:I.body_peer?I.body_reviewer:null,body_peer:I.body_peer?.pin||null},mathematical_scope:I.scope,open_obligations:["Native Lean source and complete imported-driver verification remain pending.","Every pending mathematical parent retains its own exact source/type/API status; no source-only result is admitted by this packet."],counts:{declarations:A.declarations.length,private_declarations:A.counts.private,public_types:T.types.length,ordered_axiom_audits:T.ordered_axiom_audits.length,project_contracts:C.contracts.length,SDK_contracts:K.counts.contracts,official_owners:K.counts.official_owners,generated_bindings:K.counts.generated_bindings,qualified_project_imports:L.counts.qualified_imports,pending_project_imports:L.counts.pending_imports},static_checks:{checker:F.checker.pin,entry:"checkPeriodicStripPacket(I,H)",builder:F.builder.pin,helper:F.helper,input:F.input,input_parts:F.input_parts.pin,input_map:F.input_map.pin,checks:F.checks.pin,comparisons:checks.comparisons,findings:checks.findings},distinct_peer:{body:I.body_peer?.pin||null,full_API:null},history:I.source_history||[],native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0,grid_evaluations:0,original_endpoint_requests:0,ref_mutations:0,findings:[]};
}


function assemblePeriodicStripAPIWithExternal(I,F,E,H) {
 const API=assemblePeriodicStripAPI(I,F);
 API.open_obligations.push("CommonDepth ecdb and the Root deletion-only SynchronizedStrip f835 candidate have exact source/driver contracts here but no closed parent API or native qualification. Their external owner retains source/API research.");
 API.pending_external_owner_interfaces=E.map(z=>({
  module:z.module,source:z.source.pin,driver:z.driver.pin,
  full_source_utf8:z.source.raw,full_driver_utf8:z.driver.raw,
  public_declarations:H.contractDeclarations(z.source.raw).filter(c=>!c.private).map(c=>({...c,full_header:c.full_declaration.slice(0,c.full_declaration.indexOf(" := by"))})),
  API:null,peer:null,native_status:"UNCOMPILED_PENDING_OWNER_REVIEW",
  ...(z.original_source?{candidate_only:true,original_source:z.original_source.pin,root_deletion_inverse:z.inverse.pin}:{})
 }));
 API.counts.pending_external_parent_API_reviews=2;
 return API;
}
function checkPeriodicStripAPI(I,A,F,E,H) {
 const checks=[],findings=[],eq=(name,a,b)=>{const r={name,pass:H.equal(a,b)};checks.push(r);if(!r.pass)findings.push(r);};
 eq("API.whole",H.textPin(A.raw),A.pin);
 const expected=assemblePeriodicStripAPIWithExternal(I,F,E,H),actual=JSON.parse(A.raw);
 eq("API.exact_key_set",Object.keys(actual),Object.keys(expected));
 for(const k of Object.keys(expected))eq("API.complete."+k,actual[k],expected[k]);
 for(const t of actual.public_types){eq("API.type_source."+t.name,t.source,I.source.pin);eq("API.type_driver."+t.name,t.driver_example.constant,t.qualified_name);}
 eq("API.SDK_whole",actual.standard_library_contracts.pin,I.SDK.pin);
 eq("API.closure",actual.dependency_closure.pin,I.closure.pin);
 for(const z of E){
  const p=I.pending_parent_metadata.find(p=>p.module===z.module);
  eq("external."+z.module+".source_whole",H.textPin(z.source.raw),z.source.pin);
  eq("external."+z.module+".driver_whole",H.textPin(z.driver.raw),z.driver.pin);
  eq("external."+z.module+".source_parent",z.source.pin,p.source);
  eq("external."+z.module+".driver_parent",z.driver.pin,p.driver);
  eq("external."+z.module+".API_pending",p.API,null);
  eq("external."+z.module+".peer_pending",p.peer,null);
  if(z.original_source){
   eq("external.inverse.whole",H.textPin(z.inverse.raw),z.inverse.pin);
   eq("external.original.whole",H.textPin(z.original_source.raw),z.original_source.pin);
   const d=JSON.parse(z.inverse.raw),r=d.replacement;
   eq("external.inverse.original_pin",d.original,z.original_source.pin);
   eq("external.inverse.current_pin",d.candidate,z.source.pin);
   eq("external.inverse.exact_before",z.original_source.raw.slice(r.offset,r.offset+r.before.length),r.before);
   eq("external.inverse.forward",z.original_source.raw.slice(0,r.offset)+r.after+z.original_source.raw.slice(r.offset+r.before.length),z.source.raw);
   eq("external.inverse.reverse",z.source.raw.slice(0,r.offset)+r.before+z.source.raw.slice(r.offset+r.after.length),z.original_source.raw);
  }
 }
 return {schema:"P196_PERIODIC_STRIP_COMPLETE_API_JOIN_V1",status:findings.length?"FINDINGS":"PASS_STATIC_ONLY",subject:{module:I.module,source:I.source.pin,driver:I.driver.pin,API:A.pin},comparisons:checks.length,checks,findings,native_invocations:0,source_changes:0,driver_changes:0};
}
