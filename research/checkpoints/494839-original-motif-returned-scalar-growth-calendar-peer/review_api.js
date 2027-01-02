function reviewGrowthCalendarAPI(A,J,S,D,B,Map,Append,H){
 const checks=[],ck=(name,x)=>checks.push({name,ok:!!x}),eq=(name,x,y)=>ck(name,H.equal(x,y));
 const docs=Object.fromEntries(Object.entries(J.documents).map(([k,v])=>[k,JSON.parse(v.full_raw)]));
 const source=H.contractDeclarations(S.raw)[0],fullHeader=source.full_declaration.slice(0,source.full_declaration.indexOf(" := by\n")),ty=H.typeFromHeader(fullHeader);
 eq("source subject identity",A.subject.source,S.pin);eq("driver subject identity",A.subject.driver,D.pin);
 eq("top-level source",A.source,S.pin);eq("top-level driver",A.driver,D.pin);
 eq("complete source UTF8",A.full_source_utf8,S.raw);eq("complete driver UTF8",A.complete_public_type_driver.full_utf8,D.raw);
 eq("driver wrapper identity",A.complete_public_type_driver.source,D.pin);
 eq("retained whole body source",B.subject.source,S.pin);eq("retained whole body driver",B.subject.driver,D.pin);
 ck("one public header and type",A.public_headers.length===1&&A.public_types.length===1);
 eq("independently delimited six-let header",A.public_headers[0],fullHeader);
 ck("six let definitions retained",(fullHeader.match(/^\s+let /gm)||[]).length===6);
 const t=A.public_types[0],decl=docs.DECLARATIONS.declarations[0];
 eq("type current source",t.source,S.pin);eq("complete source header",t.complete_source_header,fullHeader);
 eq("complete quantified type",t.complete_source_type,ty);eq("imported type",t.complete_imported_type,ty);
 eq("type matches physical imported example",D.raw.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
 eq("driver example complete quantified text",t.complete_imported_example,"example : "+ty+" :=\n  @"+t.qualified_name);
 eq("source declaration starts exactly at type extent",t.source_start_utf16,source.source_start_utf16);
 eq("source type span retains complete declaring body",t.source_end_utf16,source.source_end_utf16);
 eq("header slice independently checked",S.raw.slice(t.source_start_utf16,t.source_start_utf16+fullHeader.length),fullHeader);
 eq("source start byte",t.source_start_byte,H.utf8(S.raw.slice(0,t.source_start_utf16)).length);
 eq("source end byte",t.source_end_byte,H.utf8(S.raw.slice(0,t.source_end_utf16)).length);
 eq("driver start byte",t.driver_start_byte,H.utf8(D.raw.slice(0,t.driver_start_utf16)).length);
 eq("driver end byte",t.driver_end_byte,H.utf8(D.raw.slice(0,t.driver_end_utf16)).length);
 const audit=x=>[...x.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 eq("source and driver audit",audit(S.raw),audit(D.raw));
 eq("API ordered source audit",A.ordered_source_axiom_audits,audit(S.raw));
 eq("API ordered imported audit",A.ordered_type_axiom_audits,audit(D.raw));
 eq("API declarations document",A.declarations.document,J.documents.DECLARATIONS.pin);
 eq("complete API declarations",A.declarations.complete_declarations,docs.DECLARATIONS.declarations);
 eq("API type document",A.full_public_types,J.documents.TYPES.pin);
 eq("API complete type rows",A.public_types,docs.TYPES.types);
 eq("API driver type rows",A.complete_public_type_driver.types,docs.TYPES.types);
 eq("API contracts document",A.used_defining_contracts.document,J.documents.CONTRACTS.pin);
 eq("API complete project contracts",A.used_defining_contracts.contracts,docs.CONTRACTS.contracts);
 eq("API SDK document",A.standard_library_contracts.document,J.documents.SDK.pin);
 eq("API SDK complete contracts",A.standard_library_contracts.contracts,docs.SDK.contracts);
 eq("API dependency closure",A.dependency_closure.document,J.documents.CLOSURE.pin);
 eq("API qualification",A.current_qualification,J.documents.QUALIFICATION.pin);
 eq("API exact current authority",A.current_authority,Object.fromEntries(Object.entries(J.authority).map(([k,v])=>[k,v.pin])));
 eq("API budget parent adjunct",A.budget_parent_additive_qualification,J.budget_parent_join.pin);
 ck("two direct parent modules",A.direct_parents.length===2&&A.direct_parents[0].module==="P196.OriginalMotifReturnedScalarBoundary"&&A.direct_parents[1].module==="P196.OriginalMotifCalendarGrowthBudget");
 for(let i=0;i<J.parents.length;i++){
  const p=J.parents[i],q=A.direct_parents[i],pa=JSON.parse(p.API.full_raw),pp=JSON.parse(p.peer.full_raw);
  eq("direct parent source "+i,q.source,pa.source);eq("direct parent driver "+i,q.driver,pa.driver);
  eq("direct parent API "+i,q.API,p.API.pin);eq("direct parent peer "+i,q.peer,p.peer.pin);eq("direct parent closure "+i,q.closure,p.closure.pin);
  eq("parent peer exact source "+i,pp.subject.source,q.source);eq("parent peer exact driver "+i,pp.subject.driver,q.driver);eq("parent peer exact API "+i,pp.subject.API,q.API);
  ck("parent closed without native credit "+i,/^CLOSED_.*PENDING_NATIVE$/.test(pp.status)&&pp.findings.length===0);
 }
 const providers=JSON.parse(J.authority.providers.full_raw).providers;
 for(const n of docs.CLOSURE.nodes.filter(n=>n.status==="QUALIFIED_ACTUAL214")){
  const i=providers.findIndex(p=>p.module===n.module),p=providers[i];
  eq("independent module lookup "+n.module,n.qualification.provider_index,i);
  eq("independent actual source "+n.module,n.source,p.source);
  eq("independent actual object "+n.module,n.object,p.object);
 }
 const expected={
 "P196.OriginalMotifDecimalWidth":["1962a661de5d6403ce3a3c8f8b95d523757a2185","67ce8d0fc40efddb748c0421fcae7e213b35cc9b","7b57c21e7785661450d6e45032ca42a5dd4c4f9f"],
 "P196.OriginalMotifScalarCoreFixedCaps":["5dbbd4b43e354a555ba60890b475c2a294361fa7","459b4a51b7da52e1b3640c35071c378badcc76e4","83183009ec88e345cbedbfe536e9c5fe67465e0b"],
 "P196.OriginalMotifScalarBoundaryLift":["dd9a5e101828909ff95218234558820ae2a14875","b1e0f828802211fa87f2d8f986d9f319bf99c28e","a9947d9a795970e43378668b86453b409d554d37"],
 "P196.OriginalMotifScalarBoundaryForward":["2c0b0a9ffca7151ea1762760186e5f8a1e6227ff","e65f72b138eb8a6d33455e8fdd92915816fa3280","06f6f09036eda607441660bb7dc86f072b2f4e20"],
 "P196.OriginalMotifScalarCoreBoundary":["4124dabcf46427c04039a8e42ca4f3c0e142d28c","200d56a00f3be209bcdbf5da8f4b13ac3d3563b4","a6b86feb6c64bb120f89b271ca85934733e33a95"],
 "P196.OriginalMotifReturnedScalarBoundary":["01db5afaa86848a2531adb81089a489d315bd370","0e85eeccbedc15f6599bee0ee5ed7c96bd7dc603","f992047cc8ab2e487787206c3f51f6e7c87cb4a6"],
 "P196.OriginalMotifReturnSeam":["43b4116f7e40b3951b145f1c28d956af74e39825","a9bdb344a4838a2a115f037695723c7244d60fa7","598c5f04f4c553e8ab38f5b73ba753e2b0460f52"],
 "P196.OriginalMotifCalendarGrowthBudget":["c589c95e56a330a7ffcd3d97efebaeeb28fb16d2","95adb31f22c5a942bad5af430ed8f17d6ba2214c","a12a064cc7a32dd2623c90ad00a76f6634157069"]
 };
 for(const [name,v]of Object.entries(expected)){
  const n=docs.CLOSURE.nodes.find(n=>n.module===name);
  eq("reviewed pending source "+name,n.source.git_blob,v[0]);eq("reviewed pending API "+name,n.source_API.git_blob,v[1]);eq("reviewed pending peer "+name,n.source_peer.git_blob,v[2]);
  ck("pending object absent "+name,n.object===null);
 }
 const budgetHeader=docs.CONTRACTS.contracts.find(c=>c.name==="returned_calendar_growth_budget").full_header;
 ck("full original copy-gain factor",budgetHeader.endsWith("budgetSum grow p = 2 * ((f 0).motif.length * budgetSum gain p)"));
 const returnedHeader=docs.CONTRACTS.contracts.find(c=>c.name==="returned_scalar_core_legal_calendar_with_growth").full_header;
 ck("stronger returned header retains next-overflow clause",returnedHeader.includes("grow j = (e ((j+1) % p) (Nat.mod_lt (j+1) hp)).overflow"));
 ck("public total uses original gain",fullHeader.includes("budgetSum grow p = 2 * budgetSum originalGain p"));
 eq("author source/type core binding",A.distinct_peer.source_type_core.git_blob,"0ac0893a7be319646a999b7a94ce86c0b54e78e7");
 ck("current execution counters zero",Object.values(A.execution).every(x=>x===0));
 ck("correct import counts",A.counts.qualified_imports===44&&A.counts.pending_imports===8&&A.counts.dependency_nodes===53);
 ck("no copied private proof",A.counts.private_adapters===0);
 return {schema:"GROWTH_CALENDAR_DISTINCT_COMPLETE_API_JOINS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),source_type_math_topics:8,scope:"Independent API/current owner/provenance joins over the exact saved source and complete author input; no Lean execution."};
}