function checkStrictRightPeer(D,H){
 const checks=[],ck=(label,matched)=>checks.push({label,matched:!!matched});
 const eq=H.equal,byte=s=>H.utf8(s).length,at=(v,p)=>p.reduce((x,k)=>x?.[k],v);
 const A=D.api.data,S=D.source.raw,T=D.driver.raw,C=D.closure.data,P=D.project.data,K=D.sdk.data,R=D.reuse.data,M=D.math.data;
 for(const[k,w]of Object.entries(D)){ck("whole immutable wrapper "+k,eq(H.textPin(w.raw),w.pin));if(w.data!==undefined)ck("whole JSON parse "+k,eq(JSON.parse(w.raw),w.data));}
 const subject={source:D.source.pin,driver:D.driver.pin,API:D.api.pin};
 ck("exact API source and driver",eq(A.subject.source,subject.source)&&eq(A.subject.driver,subject.driver));
 ck("whole source and driver retained",A.subject.full_source_utf8===S&&A.subject.full_driver_utf8===T);
 ck("one original module",A.subject.module==="P196.OriginalMotifStrictRightResource"&&A.subject.namespace===A.subject.module);
 const bindings=[["complete_declarations","declarations"],["full_type_packet","types"],["used_defining_contracts","project"],["standard_library_contracts","sdk"],["dependency_closure","closure"],["literal_reuse","reuse"],["source_packet","source_packet"]];
 for(const[a,d]of bindings)ck("API document "+a,eq(A[a]?.document||A[a],D[d].pin));
 ck("complete own declarations retained",eq(A.own_declarations,D.declarations.data.declarations));
 ck("complete public types retained",eq(A.public_types,D.types.data.types));
 ck("all defining contracts retained",eq(A.direct_defining_contracts,P.contracts));
 ck("complete driver packet source",eq(A.complete_public_type_driver.source,D.driver.pin)&&A.complete_public_type_driver.full_driver_utf8===T);
 ck("complete imported type packet",eq(A.complete_public_type_driver.types,D.types.data.types));
 ck("one exact audit sequence",eq(A.ordered_axiom_audits,D.types.data.ordered_axiom_audits)&&eq(A.complete_public_type_driver.audits,A.ordered_axiom_audits));
 const ah=Function(D.helper.raw+";return {utf8,textPin,equal,maskLean,contractDeclarations,typeFromHeader};")();
 const sm=ah.maskLean(S),tm=ah.maskLean(T);
 const decls=ah.contractDeclarations(S),publicDecls=decls.filter(x=>!x.private);
 ck("eight declarations seven private",decls.length===8&&publicDecls.length===1&&decls.filter(x=>x.private).length===7);
 ck("zero structure or axiom extension",!/\b(?:structure|axiom|constant)\s/.test(sm));
 ck("no forbidden source proof token",!/\b(?:sorry|admit|native_decide)\b/.test(sm));
 ck("no forbidden imported driver proof token",!/\b(?:sorry|admit|native_decide)\b/.test(tm));
 ck("direct qualified WidthBudget import",eq([...sm.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),["P196.OriginalMotifWidthBudget"]));
 ck("driver imports only own module",eq([...tm.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),[A.subject.module]));
 ck("one imported example",([...tm.matchAll(/^example\b/gm)]).length===1);
 for(const row of D.declarations.data.declarations){
  const parsed=decls.find(x=>x.name===row.name);
  ck("whole parsed own declaration "+row.name,!!parsed&&parsed.full_declaration===row.full_declaration&&parsed.full_header===row.full_header);
  ck("own source extent "+row.name,S.slice(row.source_start_utf16,row.source_end_utf16)===row.full_declaration);
  ck("own UTF8 extent "+row.name,byte(S.slice(0,row.source_start_utf16))===row.source_start_byte&&byte(S.slice(0,row.source_end_utf16))===row.source_end_byte);
  ck("own full declaration/header hashes "+row.name,eq(H.textPin(row.full_declaration),row.declaration_identity)&&eq(H.textPin(row.full_header),row.header_identity));
 }
 const types=D.types.data.types;
 ck("one complete public type",types.length===1&&types[0].name==="returned_right_resource_increases");
 for(const row of types){
  const own=D.declarations.data.declarations.find(x=>x.name===row.name);
  ck("public header exact own declaration "+row.name,row.complete_source_type===own.full_header);
  ck("full quantified type with no omitted binders "+row.name,row.complete_imported_type===ah.typeFromHeader(own.full_header));
  ck("complete source header extent "+row.name,S.slice(row.source_start_utf16,row.source_end_utf16)===row.complete_source_type);
  ck("complete imported example extent "+row.name,T.slice(row.driver_start_utf16,row.driver_end_utf16)===row.complete_imported_example);
  ck("example contains full quantified type and theorem",row.complete_imported_example==="example : "+row.complete_imported_type+" :=\n  "+row.qualified_name);
  ck("complete type and example hashes",eq(H.textPin(row.complete_imported_type),row.type_identity)&&eq(H.textPin(row.complete_imported_example),row.example_identity));
 }
 const expectedType="∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)\n    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))\n    (hreturn : f p = f 0) (hmotif : (f 0).motif ≠ [])\n    (K : Nat → Nat) (hKreturn : K p = K 0),\n    ∃ j, ∃ hj : j < p,\n      K j < (e j hj).rightAdded + K (j+1)";
 ck("independent literal expected public type",types[0].complete_imported_type===expectedType);
 const audit=[A.subject.module+".returned_right_resource_increases"];
 ck("exact source audit commands",eq([...S.matchAll(/^#print axioms\s+(\S+)$/gm)].map(x=>x[1]),audit));
 ck("exact driver audit commands",eq([...T.matchAll(/^#print axioms\s+(\S+)$/gm)].map(x=>x[1]),audit));
 const auth={providers:D.providers.pin,current:D.current.pin,adoption:D.adoption.pin,ratification:D.ratification.pin};
 ck("exact current180 authority",eq(A.current_authority,auth)&&eq(P.current_authority,auth)&&eq(C.current_authority,auth));
 ck("180 provider rows and current1108",D.providers.data.providers.length===180&&D.current.data.count===1108);
 ck("own source remains absent from accepted providers",!D.providers.data.providers.some(x=>eq(x.source,D.source.pin)));
 ck("own source remains unconsumed",!D.current.data.excluded_source_ids.includes(D.source.pin.git_blob));
 ck("no pending imported source",A.parents.length===0&&C.counts.pending_parents===0);
 const providerByModule=new Map(D.providers.data.providers.map((x,i)=>[x.module,{row:x,index:i}]));
 const byModule=new Map(C.nodes.map(n=>[n.module,n]));
 ck("all closure modules unique",byModule.size===29);
 ck("closure counts exact",C.nodes.length===29&&C.counts.qualified_providers===28&&C.counts.own_pending===1);
 ck("exact closure root",C.root===A.subject.module);
 ck("topological list complete unique",C.topological_order.length===29&&new Set(C.topological_order).size===29&&C.topological_order.every(x=>byModule.has(x)));
 for(const n of C.nodes){
  ck("whole closure source "+n.module,eq(H.textPin(n.full_source_utf8),n.source));
  ck("closure import text "+n.module,eq([...ah.maskLean(n.full_source_utf8).matchAll(/^import\s+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/)),n.imports));
  if(n.module===A.subject.module){ck("own closure remains source-only",n.full_source_utf8===S&&n.object===null&&n.status==="SOURCE_ONLY_UNCOMPILED");continue;}
  const p=providerByModule.get(n.module);
  ck("qualified literal source/object "+n.module,!!p&&eq(n.source,p.row.source)&&eq(n.object,p.row.object));
  ck("whole original qualified scope "+n.module,!!p&&eq(n.qualification.complete_original_scope,p.row));
  ck("qualified authority and exact index "+n.module,!!p&&eq(n.qualification.authority,D.providers.pin)&&eq(n.qualification.path,["providers",p.index]));
 }
 const expectedEdges=[],standardEdges=[];
 for(const n of C.nodes)for(const imp of n.imports){(byModule.has(imp)?expectedEdges:standardEdges).push({from:n.module,to:imp});if(byModule.has(imp))ck("topological import "+n.module+" -> "+imp,C.topological_order.indexOf(imp)<C.topological_order.indexOf(n.module));}
 const sort=x=>x.map(y=>y.from+" -> "+y.to).sort();
 ck("all project edges exact",eq(sort(C.edges),sort(expectedEdges)));
 ck("all standard edges exact",eq(sort(C.standard_edges),sort(standardEdges)));
 const contractLists=[["project",P],["SDK",K]];
 for(const[label,doc]of contractLists){
  const whole=new Map(doc.whole_sources.map(x=>[x.source.git_blob,x]));
  ck(label+" all whole suppliers unique",whole.size===doc.whole_sources.length);
  for(const w of doc.whole_sources){ck(label+" complete immutable supplier "+w.module,eq(H.textPin(w.full_source_utf8),w.source));if(label==="project"){const p=providerByModule.get(w.module);ck("whole supplier exact current scope "+w.module,!!p&&eq(w.qualification.complete_original_scope,p.row)&&eq(w.qualification.authority,D.providers.pin));}}
  for(const c of doc.contracts){
   const w=whole.get(c.source.git_blob),s=w?.full_source_utf8||"";
   ck(label+" exact owner module "+c.qualified_name,!!w&&w.module===c.module&&eq(c.source,w.source));
   ck(label+" full defining declaration "+c.qualified_name,s.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
   ck(label+" whole header and body hashes "+c.qualified_name,c.full_declaration.startsWith(c.full_header)&&eq(H.textPin(c.full_header),c.header_identity)&&eq(H.textPin(c.full_declaration),c.declaration_identity));
   ck(label+" exact UTF8 extents "+c.qualified_name,byte(s.slice(0,c.source_start_utf16))===c.source_start_byte&&byte(s.slice(0,c.source_end_utf16))===c.source_end_byte);
   if(label==="project"){const q=c.current_qualification,p=providerByModule.get(c.module);ck("contract exact qualified source scope "+c.qualified_name,!!p&&eq(q.authority,D.providers.pin)&&eq(q.path,["providers",p.index])&&eq(q.complete_original_scope,p.row)&&eq(p.row.source,c.source));}
   else ck("SDK exact versioned owner "+c.qualified_name,/^https:\/\/(?:raw\.githubusercontent\.com\/leanprover\/lean4\/v4\.19\.0\/src\/|github\.com\/leanprover\/lean4\/blob\/v4\.19\.0\/src\/)/.test(c.official_url)&&c.private!==true&&!/\bprivate\b/.test(c.full_header));
  }
 }
 ck("20 full project contracts seven suppliers",P.contracts.length===20&&P.whole_sources.length===7);
 ck("39 full SDK contracts twelve whole sources",K.contracts.length===39&&K.whole_sources.length===12);
 ck("SDK routes literal inherited verified metadata",eq(K.default_import_route,D.donor_sdk.data.default_import_route)&&eq(K.availability_routes,D.donor_sdk.data.availability_routes)&&eq(K.inherited_Omega_SDK,D.donor_sdk.data.inherited_Omega_SDK));
 for(const w of K.default_import_route.whole_route_sources)ck("whole official import route "+w.module,eq(H.textPin(w.full_source_utf8),w.source));
 ck("seven literal private reuse rows",R.records.length===7&&eq(R.donor,D.donor.pin));
 const diagnosticLines=[...D.diagnostic.raw.matchAll(/\.lean:(\d+):\d+: error:/g)].map(x=>Number(x[1]));
 ck("all original donor error lines explicitly bound",eq([...new Set(diagnosticLines)],M.diagnostic_boundary.error_lines)&&eq(M.diagnostic_boundary.saved_donor_diagnostic,D.diagnostic.pin)&&M.diagnostic_boundary.donor_native_credit_used===false);
 for(const r of R.records){
  ck("literal donor and own adapter "+r.declaration,D.donor.raw.slice(r.donor_start_utf16,r.donor_end_utf16)===r.full_declaration&&S.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck("whole adapter identity "+r.declaration,eq(H.textPin(r.full_declaration),r.identity)&&eq(r.donor_source,D.donor.pin));
  const start=D.donor.raw.slice(0,r.donor_start_utf16).split("\n").length,end=D.donor.raw.slice(0,r.donor_end_utf16).split("\n").length;
  ck("actual donor errors outside reused adapter "+r.declaration,diagnosticLines.every(n=>n<start||n>end));
 }
 ck("unqualified donor is not imported or used as provider",!C.nodes.some(n=>n.module==="P196.OriginalMotifSixTwelveRightAlias")&&!P.contracts.some(c=>eq(c.source,D.donor.pin)));
 ck("eight independent mathematical topics clear",M.topic_count===8&&M.topics.length===8&&M.topics.every(t=>t.result==="CLEAR_SOURCE_ONLY")&&M.findings.length===0);
 ck("mathematical peer exact subject",eq(M.subject,subject));
 for(const topic of M.topics){
  for(const e of topic.evidence||[]){const r=D.declarations.data.declarations.find(x=>x.name===e.name);ck("mathematical own evidence "+topic.topic+" / "+e.name,!!r&&eq(e.source,D.source.pin)&&e.start_utf16===r.source_start_utf16&&e.end_utf16===r.source_end_utf16&&eq(e.declaration_identity,r.declaration_identity));}
  for(const c of topic.contracts||[]){const r=P.contracts[c.index];ck("mathematical defining contract "+topic.topic+" / "+c.name,!!r&&c.name===r.qualified_name&&eq(c.source,r.source)&&eq(c.declaration_identity,r.declaration_identity));}
 }
 const expectedCounts={declarations:8,private_declarations:7,public_declarations:1,structures:0,structure_fields:0,full_public_types:1,axiom_audits:1,project_contracts:20,whole_project_suppliers:7,SDK_contracts:39,whole_SDK_sources:12,literal_private_reuse:7,qualified_parents:28,pending_parents:0,own:1,closure_modules:29,source_bytes:7445,driver_bytes:801};
 ck("exact full packet counts",eq(A.counts,expectedCounts));
 ck("source options retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>S.includes(x)));
 ck("API historical author pending-peer marker retained",A.status==="SOURCE_ONLY_UNCOMPILED_DISTINCT_PEER_PENDING"&&A.native_invocations===0&&A.source_compiler_invocations===0&&A.imported_driver_invocations===0&&A.original_endpoint_requests===0);
 ck("exact author checker pin",eq(A.static_checks.checker,D.author_checker.pin)&&eq(A.static_checks.inputs,D.author_inputs.pin)&&eq(A.static_checks.checks,D.author_checks.pin));
 const input=D.author_inputs.data;
 const authorD={};for(const k of Object.keys(input.documents))authorD[k]=D[k]||D["author_"+k];
 const authorResult=Function("I","H",D.author_checker.raw)({manifest:input,documents:Object.fromEntries(Object.entries(authorD).filter(([k,w])=>w?.data!==undefined).map(([k,w])=>[k,w.data])),raws:Object.fromEntries(Object.entries(authorD).map(([k,w])=>[k,w?.raw]))},ah);
 ck("whole author597 rerun exact",authorResult.comparisons===597&&authorResult.findings.length===0&&eq(H.textPin(JSON.stringify(authorResult,null,2)+"\n"),D.author_checks.pin));
 return{schema:"P196_STRICT_RIGHT_RESOURCE_DISTINCT_SOURCE_TYPE_CHECKS_V1",status:checks.every(x=>x.matched)?"CLOSED_STATIC_SOURCE_TYPE_API_CHECKS":"FINDINGS",subject,comparisons:checks.length,findings:checks.filter(x=>!x.matched),checks,retained_author_comparisons:597,mathematical_topics:8,counts:expectedCounts,execution:{source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,actual_observer_invocations:0,actual_adopter_invocations:0,original_endpoint_requests:0,provider_rereads:0,ref_actions:0,finite_table_enumerations:0}};
}