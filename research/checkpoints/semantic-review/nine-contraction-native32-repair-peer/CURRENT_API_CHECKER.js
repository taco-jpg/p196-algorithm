function(I,H){
 const rows=[],check=(b,label)=>rows.push({label,ok:!!b}),eq=H.equal;
 const A=I.API,N=I.authorInputs,O=I.priorInputs,D=N.docs;
 const sp=N.subject.source,dp=N.subject.driver;
 const subject={module:N.subject.module,source:sp,driver:dp,API:I.API_pin};
 check(eq(H.textPin(N.source),sp),"fresh whole source matches independently read source");
 check(eq(H.textPin(N.driver),dp),"complete unchanged driver identity");
 check(eq(sp,I.coreSource)&&eq(dp,I.coreDriver),"current subject matches closed repair core");
 check(eq(A.subject.source,sp)&&eq(A.subject.driver,dp),"API exact source/driver");
 check(A.subject.full_source_utf8===N.source&&A.subject.full_driver_utf8===N.driver,"API complete literal texts");
 check(eq(A.own_declarations,D.DECLARATIONS.declarations),"API every complete declaration");
 check(eq(A.public_types,D.TYPES.types),"API every complete imported type");
 check(eq(A.complete_public_type_driver,dp),"API complete driver pin");
 check(eq(A.ordered_axiom_audits,D.TYPES.types.map(t=>t.axiom_audit)),"API exact ordered audit names");
 check(eq(A.source_axiom_commands,[...N.source.matchAll(/^#print axioms .+$/gm)].map(m=>m[0])),"API exact source audit commands");
 const mapping={DECLARATIONS:"complete_declarations",TYPES:"full_type_packet",CONTRACTS:"used_defining_contracts",SDK:"standard_library_contracts",CLOSURE:"dependency_closure",QUALIFICATION:"current_qualification",REUSE:"literal_reuse",ADDITION:"whole_addition",SOURCE_PACKET:"source_packet"};
 for(const [n,k]of Object.entries(mapping)){
  const pin=A[k]?.document||A[k];
  check(eq(H.textPin(JSON.stringify(D[n],null,2)+"\n"),pin),"whole API component "+n);
 }
 check(eq(A.static_checks.checker,I.authorChecker)&&eq(A.static_checks.inputs,I.authorInputsPin)&&eq(A.static_checks.checks,I.authorChecksPin),"exact saved author checker/input/result");
 check(eq(I.authorRerun,I.authorChecks),"author pure static rerun byte-identical");
 check(I.authorRerun.comparisons===1821&&I.authorRerun.findings.length===0,"1821 complete author checks clear");
 check(N.driver===O.driver,"entire prior driver literal");
 check(D.DECLARATIONS.declarations.length===O.docs.DECLARATIONS.declarations.length,"declaration cardinality fixed");
 for(const d of D.DECLARATIONS.declarations){
  const old=O.docs.DECLARATIONS.declarations.find(x=>x.name===d.name);
  check(!!old&&d.full_header===old.full_header,"header literal "+d.name);
  if(d.name!=="flat_target_value_bound")check(!!old&&d.full_declaration===old.full_declaration,"other body literal "+d.name);
 }
 for(let i=0;i<D.TYPES.types.length;i++){
  const n=D.TYPES.types[i],o=O.docs.TYPES.types[i];
  for(const k of ["complete_source_type","complete_imported_type","complete_imported_example","type_identity","example_identity","axiom_audit"])
   check(eq(n[k],o[k]),"public type "+i+" literal "+k);
 }
 for(const kind of ["CONTRACTS","SDK"]){
  check(D[kind].contracts.length===O.docs[kind].contracts.length,kind+" count retained");
  D[kind].contracts.forEach((r,i)=>{
   const old=O.docs[kind].contracts[i];
   check(eq([r.qualified_name,r.source,r.full_header,r.full_declaration,r.header_identity,r.declaration_identity],
       [old.qualified_name,old.source,old.full_header,old.full_declaration,old.header_identity,old.declaration_identity]),kind+" exact defining text "+i);
  });
 }
 check(eq(N.providers,I.providers),"current provider table exactly adopted189");
 check(eq(A.current_authority,I.authority)&&eq(D.CLOSURE.current_authority,I.authority),"API and closure exact adopted189 authorities");
 const qualified=D.CLOSURE.nodes.filter(n=>n.status==="QUALIFIED_SOURCE_AND_IMPORTED_TYPE_PROVIDER");
 check(qualified.length===43,"all43 imported sources qualified");
 check(D.CLOSURE.nodes.length===44,"43 imports plus fresh own source");
 check(D.CLOSURE.nodes.filter(n=>n.status==="PENDING_REVIEWED_PARENT").length===0,"no unqualified imported parent");
 for(const n of qualified){
  const p=I.providers.providers.find(p=>p.module===n.module);
  const old=O.docs.CLOSURE.nodes.find(p=>p.module===n.module);
  check(!!p&&eq(p.source,n.source)&&eq(p.object,n.object),"actual189 source/object "+n.module);
  check(!!old&&n.full_source_utf8===old.full_source_utf8&&eq(n.source,old.source)&&eq(n.object,old.object),"retained imported bytes/object "+n.module);
 }
 const own=D.CLOSURE.nodes.find(n=>n.module===N.subject.module);
 check(!!own&&eq(own.source,sp)&&own.full_source_utf8===N.source&&own.object===null,"fresh own source has no admission");
 check(eq(A.source_inverse,I.inversePin)&&eq(N.source_inverse,I.inverse),"current full one-block inverse");
 check(eq(A.prior_API,I.priorAPI),"literal historical rejected API");
 check(eq(A.measured_prior_rejection.diagnostic,I.diagnosticPin),"current exact measured diagnostic");
 check(I.history.full_diagnostic_utf8===I.diagnostic,"whole measured diagnostic retained");
 check(I.sourceReceipt.status==="REJECTED"&&I.qualifiedReceipt.status==="REJECTED","original source remains rejected");
 check(eq(A.measured_prior_rejection.source_receipt,I.sourceReceiptPin)&&eq(A.measured_prior_rejection.qualified_receipt,I.qualifiedReceiptPin),"exact immutable rejection receipts");
 check(A.status.startsWith("SOURCE_ONLY_UNCOMPILED"),"fresh API remains source-only");
 check(A.native_invocations===0&&A.source_compiler_invocations===0&&A.imported_driver_invocations===0,"no repair execution claimed");
 check(A.findings.length===0,"author findings empty");
 return {schema:"P196.NineProductiveContraction.Native32IndependentAPIJoins.v1",subject,comparisons:rows.length,checks:rows,findings:rows.filter(r=>!r.ok),scope:"Pure exact current API/type/source/dependency joins, reusing the prior complete mathematical review and measured one-line core. No Lean execution."};
}