export function reviewPeriodicSafety(I,H){
 const out=[]; const ok=(name,pass,detail)=>out.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(name,a,b)=>ok(name,H.equal(a,b));
 const pin=(name,raw,p)=>eq(name,H.textPin(raw),p);
 const j=(n)=>JSON.parse(I.raw[n]); const norm=s=>s.replace(/\s+/g," ").trim();
 const source=I.raw.source,driver=I.raw.driver,A=j("api"),D=j("declarations"),T=j("types"),C=j("contracts"),S=j("std_contracts"),G=j("closure"),V=j("inverse"),X=j("index"),M=j("map"),P=j("append"),F=j("handoff"),Q=j("actual77"),AD=j("adoption37"),U=j("current980");
 for(const [name,raw] of Object.entries(I.raw))pin("input."+name,raw,I.pins[name]);
 eq("source.authority",A.subject.source,I.pins.source);eq("driver.authority",A.subject.driver,I.pins.driver);
 eq("api.whole_source",A.whole_source_utf8,source);eq("api.whole_driver",A.complete_public_type_driver.full_source_utf8,driver);
 eq("api.own_declarations",A.own_declarations,D.declarations);eq("api.public_types",A.public_types,T.public_types);
 eq("api.declarations.reference",A.declaration_document,I.pins.declarations);eq("api.types.reference",A.public_type_document,I.pins.types);
 eq("api.contracts.reference",A.direct_defining_contracts.reference,I.pins.contracts);eq("api.contracts.rows",A.direct_defining_contracts.contracts,C.contracts);
 eq("api.contracts.count",A.direct_defining_contracts.count,40);eq("api.suppliers",A.whole_supplier_sources,C.whole_suppliers);
 eq("api.std.reference",A.standard_library_reuse.reference,I.pins.std_contracts);eq("api.std.rows",A.standard_library_reuse.contracts,S.contracts);
 eq("api.std.release",A.standard_library_reuse.release,S.release);eq("std.release",S.release,"Lean 4.19.0");
 const {reference,...embeddedGraph}=A.complete_source_closure;
 eq("api.closure.reference",reference,I.pins.closure);eq("api.closure.full",embeddedGraph,G);
 eq("api.inverse.reference",A.whole_addition_inverse,I.pins.inverse);
 eq("api.source.count",D.declarations.length,10);eq("api.public.count",T.public_types.length,7);
 eq("api.audit.count",T.ordered_audits.length,6);eq("api.contract.count",C.contracts.length,40);
 eq("api.supplier.count",C.whole_suppliers.length,12);eq("api.std.count",S.contracts.length,11);
 eq("counts.declarations",D.counts,{all:10,private:3,public:7});
 eq("counts.types",T.counts,{public_types:7,ordered_audits:6});
 const expectedNames=["badControl","all_expand_iff","all_coefficientWord_iff","all_half_center_iff","realizes_bad_iff","actual_cycle_bad_periodic","actual_cycle_safe_iff_finite","actual_cycle_finite_control_safe_tail","original_periodic_tail_isLychrel","decimal196_of_periodic_tail"];
 eq("all.names",D.declarations.map(x=>x.name),expectedNames);
 eq("source.lexical_declarations",[...source.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),expectedNames);
 ok("source.no_admitted_proof",!/\b(sorry|admit|axiom|native_decide)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 const di=new Map(D.declarations.map(x=>[x.name,x]));
 for(const [k,r] of D.declarations.entries()){
   const pre="decl."+k+"."+r.name;
   eq(pre+".source",r.source,I.pins.source);eq(pre+".extent",source.slice(r.start_utf16,r.end_utf16),r.complete_declaration);
   pin(pre+".body_pin",r.complete_declaration,r.declaration_identity);pin(pre+".header_pin",r.complete_header,r.header_identity);
   ok(pre+".header_prefix",r.complete_declaration.startsWith(r.complete_header));
   eq(pre+".visibility",r.visibility,r.private?"private":"public");
   eq(pre+".qualified",r.qualified_name,A.subject.namespace+"."+r.name);
   if(k)ok(pre+".nonoverlap",D.declarations[k-1].end_utf16<=r.start_utf16);
 }
 eq("types.whole_driver",T.full_driver_utf8,driver);ok("types.lexical_scope",driver.startsWith(T.lexical_scope));
 eq("types.api_lexical_scope",A.complete_public_type_driver.lexical_scope,T.lexical_scope);
 eq("types.public_order",T.public_types.map(x=>x.qualified_name),A.public_type_order);
 eq("types.exact_public",T.public_types.map(x=>x.name),D.declarations.filter(x=>!x.private).map(x=>x.name));
 const sourceAudits=[...source.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(x=>x[1]);
 const driverAudits=[...driver.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(x=>x[1]);
 ok("audit.source.namespace",source.includes("namespace "+A.subject.namespace)&&source.trimEnd().endsWith("end "+A.subject.namespace));eq("audit.source",sourceAudits.map(x=>x.includes(".")?x:A.subject.namespace+"."+x),T.ordered_audits);eq("audit.driver",driverAudits,T.ordered_audits);eq("audit.api",A.ordered_audits,T.ordered_audits);
 for(const [k,r]of T.public_types.entries()){
   const pre="type."+k+"."+r.name,o=di.get(r.name);
   eq(pre+".source",r.source,I.pins.source);eq(pre+".driver",r.driver,I.pins.driver);
   eq(pre+".header",r.complete_header,o.complete_header);eq(pre+".header_pin",r.header_identity,o.header_identity);
   eq(pre+".source_start",r.source_start_utf16,o.start_utf16);eq(pre+".source_end",r.source_end_utf16,o.end_utf16);
   eq(pre+".example_extent",driver.slice(r.driver_start_utf16,r.driver_end_utf16),r.full_example);
   eq(pre+".example_alias",r.full_imported_example,r.full_example);pin(pre+".example_pin",r.full_example,r.example_identity);
   const tail=o.complete_header.replace(/^(?:def|theorem) [A-Za-z0-9_]+\s*/,"");
   eq(pre+".full_type",r.full_type,tail);eq(pre+".complete_type",r.complete_type,tail);
   if(k>0){
     eq(pre+".example_header",norm(r.full_example.slice(0,r.full_example.indexOf(":=")).replace(/^example\s*/,"")),norm(tail));
     ok(pre+".qualified_application",r.full_example.slice(r.full_example.indexOf(":=")+2).includes(r.qualified_name));
   } else ok(pre+".definition_test",r.full_example.includes("badControl c =")&&r.full_example.trim().endsWith(":= rfl"));
 }
 const providers=Q.providers,qp=new Map(providers.map((r,i)=>[r.module,{r,i}]));
 eq("authority.provider_count",providers.length,77);
 eq("authority.actual77",A.current_authority.actual77,I.pins.actual77);
 eq("authority.adoption",A.current_authority.adoption,I.pins.adoption37);
 eq("authority.current980",A.current_authority.current980,I.pins.current980);
 eq("authority.excluded_count",U.excluded_source_ids.length,980);
 eq("authority.api_count",A.current_authority.consumed_source_count,U.excluded_source_ids.length);
 eq("authority.api_object_bytes",A.current_authority.object_bytes,providers.reduce((n,r)=>n+r.object.bytes,0));
 eq("authority.graph",G.current_authority,A.current_authority);eq("authority.contracts",C.current_authority,A.current_authority);
 for(const [k,w]of C.whole_suppliers.entries()){
   const pre="supplier."+k+"."+w.module,p=qp.get(w.module);
   ok(pre+".exists",!!p);pin(pre+".whole",w.complete_source_utf8,w.source);
   eq(pre+".source",w.source,p?.r.source);eq(pre+".qualification",w.qualification,{document:I.pins.actual77,path:["providers",p?.i]});
 }
 const ws=new Map(C.whole_suppliers.map(r=>[r.module,r]));
 for(const [k,r]of C.contracts.entries()){
   const pre="contract."+k+"."+r.qualified_name,w=ws.get(r.module),p=qp.get(r.module);
   ok(pre+".supplier",!!w);eq(pre+".source",r.source,w?.source);
   eq(pre+".extent",w?.complete_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
   ok(pre+".header_prefix",r.full_declaration.startsWith(r.full_header));
   pin(pre+".body_pin",r.full_declaration,r.declaration_identity);pin(pre+".header_pin",r.full_header,r.header_identity);
   eq(pre+".current_qualification",r.current_qualification,{document:I.pins.actual77,path:["providers",p?.i]});
   eq(pre+".qualified_name",r.qualified_name,r.namespace+"."+r.name);
 }
 const stdBy=new Map(S.whole_sources.map(w=>[w.source.git_blob,w]));
 eq("std.whole.count",S.whole_sources.length,5);
 for(const [k,w]of S.whole_sources.entries()){
   pin("std.whole."+k,w.complete_source_utf8,w.source);
   ok("std.url."+k,w.url.startsWith("https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/src/"));
 }
 for(const [k,r]of S.contracts.entries()){
   const w=stdBy.get(r.source.git_blob),pre="std.contract."+k+"."+r.qualified_name;
   ok(pre+".supplier",!!w);eq(pre+".source",r.source,w?.source);eq(pre+".url",r.url,w?.url);
   eq(pre+".extent",w?.complete_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
   ok(pre+".header_prefix",r.full_declaration.startsWith(r.full_header));eq(pre+".name",r.qualified_name,r.namespace+"."+r.name);
 }
 const gm=new Map(G.modules.map(r=>[r.module,r])),order=new Map(G.topological_order.map((r,i)=>[r,i]));
 eq("graph.counts",G.counts,{edges:102,modules:72,own_uncompiled:1,pending_parent_sources:0,qualified_parents:71});
 eq("graph.unique",gm.size,72);eq("graph.order",G.topological_order,G.modules.map(r=>r.module));eq("graph.root",G.root,A.subject.module);
 for(const [k,r]of G.modules.entries()){
   const pre="graph.module."+k+"."+r.module,p=qp.get(r.module);
   if(r.module===G.root){
     eq(pre+".source",r.source,I.pins.source);eq(pre+".imports",r.imports,[...source.matchAll(/^import ([^\r\n]+)$/gm)].map(x=>x[1]));
     eq(pre+".pending",r.status,"OWN_SOURCE_AND_DRIVER_NATIVE_PENDING");eq(pre+".native_claim",r.native_claim,false);
   } else {
     ok(pre+".provider_exists",!!p);eq(pre+".source",r.source,p?.r.source);eq(pre+".object",r.object,p?.r.object);
     eq(pre+".imports",r.imports,p?.r.imports);eq(pre+".scope",r.original_scope_record,p?.r);
     eq(pre+".qualification",r.qualification,{document:I.pins.actual77,path:["providers",p?.i]});
     eq(pre+".status",r.status,"QUALIFIED_ORIGINAL_PROVIDER_EXACT_SCOPE_REUSED");
   }
   for(const dep of r.imports)if(dep!=="Std")ok(pre+".order."+dep,gm.has(dep)&&order.get(dep)<order.get(r.module));
 }
 const edges=G.modules.flatMap(r=>r.imports.filter(x=>x!=="Std").map(to=>({from:r.module,to})));
 eq("graph.edges",G.edges,edges);eq("graph.standard",G.standard_imports,["Std"]);
 const parent=qp.get(A.current_parent_binding.module);
 eq("parent.source",A.current_parent_binding.source,parent?.r.source);
 eq("parent.qualification",A.current_parent_binding.current_qualification,{document:I.pins.actual77,path:["providers",parent?.i]});
 eq("parent.status",A.current_parent_binding.native_status,"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS");
 ok("parent.exact_direct_import",G.modules.at(-1).imports.includes(A.current_parent_binding.module));
 eq("inverse.existing_definitions",V.existing_definitions_modified,0);eq("inverse.existing_edits",V.existing_project_source_edits,0);
 eq("inverse.roles",V.documents.map(x=>x.role),["source","driver"]);
 for(const r of V.documents){
   pin("inverse."+r.role+".after",r.after,r.after_pin);pin("inverse."+r.role+".before",r.before,r.before_pin);
   eq("inverse."+r.role+".empty",r.before,"");eq("inverse."+r.role+".body",r.after,I.raw[r.role]);eq("inverse."+r.role+".pin",r.after_pin,I.pins[r.role]);
 }
 for(const [key,name]of [["API","api"],["closure","closure"],["contracts","contracts"],["declarations","declarations"],["full_types","types"],["standard_contracts","std_contracts"],["whole_addition_inverse","inverse"]])eq("index."+key,X[key],I.pins[name]);
 eq("index.subject",X.subject,A.subject);eq("index.authority",X.current_authority,A.current_authority);eq("index.counts",X.counts,A.counts);
 eq("handoff.subject",F.subject,A.subject);eq("handoff.API",F.API,I.pins.api);eq("handoff.INDEX",F.INDEX,I.pins.index);eq("handoff.MAP",F.MAP,I.pins.map);
 eq("append.base",P.base_map,I.pins.map);
 const placements=M.files.concat(P.files);eq("delivery.placements",placements.length,20);eq("delivery.unique_paths",new Set(placements.map(r=>r.path)).size,20);
 for(const [k,r]of placements.entries()){const raw=I.delivery[r.pin.git_blob];ok("delivery."+k+".available",typeof raw==="string");if(typeof raw==="string")pin("delivery."+k+".exact",raw,r.pin);ok("delivery."+k+".root",r.path.startsWith(M.root+"/"));}
 const basis=Object.fromEntries(C.contracts.map(r=>[r.qualified_name,r.full_declaration]));
 ok("semantic.original_badword",basis["FoldedDecimal.BadWord"].includes("(∀ i, i < L → q i ≤ 9) ∨")&&basis["FoldedDecimal.BadWord"].includes("q 0 = 11"));
 ok("semantic.original_conjecture",basis["Lychrel196.Decimal196Conjecture"].includes("IsLychrel 196"));
 ok("semantic.reduced_positive",basis["PaperThreeRun.Reduced"].replace(/\s+/g,"").includes("0<m"));
 ok("semantic.supplied_n",di.get("actual_cycle_bad_periodic").complete_declaration.includes("hNonnegative n hStart"));
 ok("semantic.prefix_inclusive",di.get("original_periodic_tail_isLychrel").complete_header.includes("j ≤ n"));
 ok("semantic.positive_period",di.get("decimal196_of_periodic_tail").complete_header.includes("(hp : 0 < p)"));
 ok("semantic.full_candidate_return",di.get("decimal196_of_periodic_tail").complete_header.includes("iterate profileSuccessor p c = c"));
 ok("semantic.all_shifts_explicit",di.get("decimal196_of_periodic_tail").complete_header.includes("∀ i : Nat, 0 ≤ cycleStockShift c p i"));
 ok("semantic.finite_tests_explicit",di.get("decimal196_of_periodic_tail").complete_header.includes("(hFinite : ∀ r : Nat, r < p →"));
 const authorResult=JSON.parse(I.delivery[X.author_checks.git_blob]),authorReadback=JSON.parse(I.delivery[F.READBACK.git_blob]);
 eq("author.check_count",authorResult.comparisons,1051);eq("author.findings",authorResult.findings,[]);eq("author.status",authorResult.status,"ALL_STATIC_CHECKS_PASS");
 eq("author.readback_count",authorReadback.count,M.files.length);eq("author.readback_mismatches",authorReadback.mismatches,0);eq("author.readback_map",authorReadback.map,I.pins.map);
 ok("own.unconsumed",!U.excluded_source_ids.includes(I.pins.source.git_blob));eq("authority.unique_consumed",new Set(U.excluded_source_ids).size,980);
 for(const [k,name]of ["pump_survey","delete_survey"].entries()){
   const r=A.DFA_obligation.existing_results[k],raw=I.raw[name],at=raw.indexOf("theorem "+r.public_endpoint),end=raw.indexOf(":= by",at),header=raw.slice(at,end);
   eq("survey."+k+".source",r.source_git_blob,I.pins[name].git_blob);ok("survey."+k+".public_endpoint",at>=0&&end>at);
   ok("survey."+k+".acceptance",header.includes("M.accepts"));ok("survey."+k+".no_orbit_or_bad_conclusion",!/\b(BadWord|orbit|IsLychrel)\b/.test(header));
 }
 eq("native.pending",A.status,"COMPLETE_SOURCE_DRIVER_API_STATIC_CLOSED_NATIVE_PENDING");eq("native.execution",Object.values(A.execution).reduce((x,y)=>x+y,0),0);
 return {schema:"P196_PERIODIC_SAFETY_DISTINCT_STATIC_CHECKS_V1",subject:{...A.subject,API:I.pins.api},comparisons:out.length,findings:out.filter(x=>!x.pass),checks:out,execution:{Lean:0,source:0,driver:0,provider:0,native:0,original_endpoints:0,refs:0}};
}