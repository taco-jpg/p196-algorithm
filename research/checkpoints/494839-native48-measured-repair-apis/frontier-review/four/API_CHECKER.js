function checkMeasuredRepairCurrentAPI(I,P,H){
 const checks=[],test=(name,v)=>checks.push({name,pass:!!v}),eq=(name,a,b)=>test(name,H.equal(a,b));
 const A=JSON.parse(I.API.raw),O=JSON.parse(I.old_API.raw),D=JSON.parse(I.declarations.raw),T=JSON.parse(I.types.raw);
 const C=JSON.parse(I.contracts.raw),K=JSON.parse(I.SDK.raw),L=JSON.parse(I.closure.raw),Q=JSON.parse(I.qualification.raw),B=JSON.parse(I.providers.raw);
 const subject={module:A.subject.module,source:I.source.pin,driver:I.driver.pin,API:I.API.pin},G=subject.module.includes("ReturnedScalarGrowth");
 eq("primary subject",P.subject,subject);
 for(const [field,key]of Object.entries({declarations:"declarations",full_types:"types",contracts:"contracts",SDK:"SDK",closure:"closure",qualification:"qualification",working_packet:"work"}))
  eq("primary component "+field,P[field],I[key].pin);
 eq("actual233 providers pin",I.providers.pin.git_blob,"1a48a0d4651e4b3e0bfe5e5f832c462839f112ae");
 eq("actual233 current pin",I.current.pin.git_blob,"92b8207df04ecebcdb76162b21f6ea06bb3efe41");
 eq("authority ratification",A.current_authority.ratification.git_blob,"f5671515130b47ad2b98ce4219812b7a290f8832");
 eq("uncompiled own qualification",Q.own.object,null);
 eq("no inherited object",L.nodes.find(n=>n.module===subject.module).object,null);
 eq("old API retained",P.retained_original_API,I.old_API.pin);
 eq("old full peer retained",P.retained_original_full_peer,G?A.history.prior_complete_API_peer:A.history.prior_complete_API_peer||A.distinct_peer.prior_full_API);
 eq("retained repair core",P.source_type_core,I.core_peer.pin);
 eq("literal public count",A.public_types.length,O.public_types.length);
 for(let i=0;i<A.public_types.length;i++){
  const t=A.public_types[i],o=O.public_types[i];
  for(const k of ["name","qualified_name","complete_imported_type","complete_imported_example","axiom_audit"])
   eq("public "+i+" literal "+k,t[k],o[k]);
  const h=t.complete_source_header||t.complete_source_type;
  test("public "+i+" complete header",D.declarations.some(d=>d.name===t.name&&d.full_header===h));
  test("public "+i+" driver example exists",I.driver.raw.includes(t.complete_imported_example));
 }
 for(const owner of K.whole_sources){
  eq("SDK whole "+owner.module,H.textPin(owner.full_source_utf8),owner.source);
  test("SDK official release "+owner.module,/^https:\/\/(?:raw\.githubusercontent\.com\/leanprover\/lean4\/v4\.19\.0\/src\/|github\.com\/leanprover\/lean4\/blob\/v4\.19\.0\/src\/)/.test(owner.official_url||""));
 }
 for(const [i,c]of K.contracts.entries()){
  test("SDK full declaration "+i,c.full_declaration.startsWith(c.full_header));
  eq("SDK recorded visibility "+i,c.private,/\bprivate\b/.test(c.full_header));
  test("SDK exact owner "+i,K.whole_sources.some(w=>w.module===c.module&&H.equal(w.source,c.source)));
 }
 const generated=G?K.generated_declaration_bindings:A.generated_SDK_bindings;
 for(const [i,g]of generated.entries()){
  const ix=g.contract_index??g.owner_contract_index;
  if(ix!==undefined){
   const c=K.contracts[ix];test("generated owner exists "+i,!!c);
   eq("generated owner name "+i,g.owner??g.parent,c.qualified_name);
   eq("generated owner source "+i,g.source,c.source);
   if(g.owner_header)eq("generated full owner header "+i,g.owner_header,c.full_header);
  }else if(g.kind==="OWN_STRUCTURE_DERIVING_DECIDABLE_EQ"){
   eq("generated current structure source "+i,g.source,I.source.pin);
   const d=D.declarations.find(d=>d.name===g.structure);eq("generated current full structure "+i,g.complete_structure,d.full_declaration);
   const c=K.contracts[g.official_handler_contract_index];eq("generated official handler "+i,g.official_handler_source,c.source);
  }
 }
 for(const [i,c]of C.contracts.entries()){
  const n=L.nodes.find(n=>n.module===c.module);
  test("project owner exists "+i,!!n);if(!n)continue;
  eq("project owner source "+i,c.source,n.source);
  eq("project whole literal "+i,n.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  if(c.current_qualification?.status==="QUALIFIED_ACTUAL233"){
   const q=c.current_qualification,r=B.providers[q.provider_index];
   eq("project actual row source "+i,q.source,r.source);eq("project actual row object "+i,q.object,r.object);
  }
 }
 if(G){
  const t=A.public_types[0].complete_source_type;
  eq("all six result lets",(t.match(/\blet\s/g)||[]).length,6);
  test("original gain retained",t.includes("if hj : j < p then (e j hj).added else 0"));
  test("wrapped next original overflow retained",t.includes("(e ((j+1) % p) (Nat.mod_lt (j+1) hp)).overflow"));
  test("exact gain equation retained",t.includes("budgetSum grow p = 2 * budgetSum originalGain p"));
  const v=C.contracts.find(c=>c.qualified_name==="P196.OriginalArithmeticGuard.V");
  test("V callable public imported",!!v&&!v.private&&v.full_header==="def V (w : Word) : Nat");
  eq("V actual source",v.source.git_blob,"fc28b55eeba930a908f10acdf017c1641eb97929");
  eq("only pending parent",Q.pending_imports.map(x=>x.module),["P196.OriginalMotifReturnedScalarBoundary"]);
  eq("pending pass distinguished",Q.pending_imports[0].status,"REVIEWED_PARENT_NATIVE48_FULL_PASS_PENDING_ADOPTION");
  eq("pending exact current parent",Q.pending_imports[0].source.git_blob,"e8c0d47630daa2583f6698d85def705554ab5e6a");
 }else{
  eq("no pending imports",Q.pending_imports,[]);
  eq("actual Foundation source",Q.qualified_imports[0].source.git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
 }
 return{schema:"P196_NATIVE48_REPAIR_INDEPENDENT_CURRENT_API_JOIN_V1",subject,comparisons:checks.length,checks,findings:checks.filter(x=>!x.pass),
  source_body_rereview:false,actual_invocations:0,historical_authority:233};
}

