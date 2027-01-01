function checkActualStockCycle(X,H){
const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,v)=>checks.push({name,pass:!!v}),pin=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
const A=X.api,S=X.source,D=X.driver,C=X.closure,G=X.graph,provided=new Map(X.qualified.providers.map(r=>[r.module,r]));
eq("API exact source",A.whole_source_utf8,S);eq("API exact driver",A.complete_public_type_driver.whole_utf8,D);
eq("Complete source pin",H.textPin(S),A.subject.source);eq("Complete driver pin",H.textPin(D),A.subject.driver);
eq("Eight declaration rows",A.own_declarations.length,8);eq("Four type rows",A.public_types.length,4);
eq("Declaration document",A.own_declarations,X.declarations.rows);eq("Type document",A.public_types,X.types.rows);
eq("Contract document",A.direct_defining_contracts.contracts,X.contracts.contracts);
const ca={...A.complete_source_closure};delete ca.reference;eq("Whole embedded closure",ca,C);
for(const [j,d]of A.own_declarations.entries()){
eq("Declaration source "+j,pin(d.source),A.subject.source);eq("Complete declaration extent "+j,S.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
eq("Complete header extent "+j,S.slice(d.source_header_start_utf16,d.source_header_end_utf16),d.full_header);
eq("Header hash "+j,H.textPin(d.full_header),d.header_identity);eq("Declaration hash "+j,H.textPin(d.full_declaration),d.declaration_identity);
}
for(const [j,t]of A.public_types.entries()){
const d=t.api_declaration_locator.reduce((v,k)=>v?.[k],A);
eq("Type source "+j,t.source,A.subject.source);eq("Type driver "+j,t.driver,A.subject.driver);eq("Full type header "+j,t.full_header,d?.full_header);
eq("Full public type "+j,t.full_type,d?.full_type);eq("Expected example extent "+j,D.slice(t.driver_start_utf16,t.driver_end_utf16),t.full_imported_example);
eq("Example hash "+j,H.textPin(t.full_imported_example),t.example_identity);eq("Full type hash "+j,H.textPin(t.full_type),t.type_identity);
eq("Source extent metadata "+j,[t.source_start_utf16,t.source_end_utf16],[d?.source_start_utf16,d?.source_end_utf16]);
}
const pubs=A.own_declarations.filter(r=>r.visibility==="public"),audit=s=>[...s.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]);
eq("Four public theorem names",pubs.length,4);eq("Source audit order",audit(S),pubs.map(r=>r.name));eq("Driver audit order",audit(D),pubs.map(r=>r.qualified_name));
eq("46 complete defining contracts",X.contracts.contracts.length,46);
eq("21 full supplier texts",A.whole_supplier_sources.length,21);
for(const [j,r]of A.whole_supplier_sources.entries())eq("Whole supplier identity "+j,H.textPin(X.suppliers[r.module]),r.source);
for(const [j,c]of X.contracts.contracts.entries()){
const raw=X.suppliers[c.module];ok("Contract supplier exists "+j,typeof raw==="string");eq("Contract source identity "+j,H.textPin(raw),pin(c.source));
eq("Complete contract slice "+j,raw.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
eq("Contract header hash "+j,H.textPin(c.full_header),c.header_identity);eq("Contract declaration hash "+j,H.textPin(c.full_declaration),c.declaration_identity);
}
for(const r of A.literal_private_adapter_copies)for(const n of r.private_copies){const d=A.own_declarations.find(x=>x.name===n);ok("Literal accepted private adapter "+n,X.suppliers[r.module].includes(d.full_declaration));}
eq("70-module closure",C.modules.length,70);eq("Exact counts",C.counts,{modules:70,qualified_providers:54,pending_parent_sources:15,own_uncompiled:1});
eq("Current graph pin",C.current_graph,X.graphPin);eq("Current root API graph",A.current_authority.current_graph,X.graphPin);
eq("Graph native authority",G.prior54,X.qualifiedPin);
eq("Current adoption pin",C.actual33,X.adoptionPin);eq("Current955 pin",C.current955,X.contextPin);
eq("API current adoption",A.current_authority.adoption33,X.adoptionPin);eq("API current955",A.current_authority.current955,X.contextPin);
const graph=new Map(G.modules.map(r=>[r.module,r])),order=new Map(C.topological_order.map((n,j)=>[n,j]));
eq("Unique module names",order.size,70);eq("Order equals rows",C.topological_order,C.modules.map(r=>r.module));
let qualified=0,pending=0;
for(const [j,r]of C.modules.entries()){
 eq("Exact current graph row "+j,r,graph.get(r.module));
 for(const n of r.imports)if(n.startsWith("P196."))ok("Dependency precedes "+r.module+" -> "+n,order.has(n)&&order.get(n)<j);
 if(r.object){qualified++;const p=provided.get(r.module);ok("Qualified provider exists "+j,!!p);eq("Qualified source "+j,pin(r.source),pin(p?.source));eq("Qualified object "+j,pin(r.object),pin(p?.object));eq("Qualified imports "+j,r.imports,p?.imports);}
 else{pending++;ok("Pending source is not admitted "+j,!provided.has(r.module));}
}
eq("Exact qualified/pending counts",[qualified,pending],[54,16]);
eq("Own closure source",C.modules.find(r=>r.module===A.subject.module)?.source,A.subject.source);
eq("Fresh Positive parent",C.modules.find(r=>r.module==="P196.CarrySwitchPositiveStockCycle")?.source.git_blob,"ed27aca152100b091f579897b89829ec5ab30f08");
eq("Fresh Tail parent",C.modules.find(r=>r.module==="P196.CarrySwitchOriginalNondepletingTail")?.source.git_blob,"f3cf77e285dc76b858d42feb5bf78d1884af8e70");
eq("Original33 no admissions",X.adoption.source_and_type_admissions,[]);eq("Original33 provider count",X.adoption.provider_count_after_admission,54);
eq("Original33 whole source rejections",X.adoption.rejected_sources.length,2);eq("Original33 uninvoked",X.adoption.uninvoked.length,12);
eq("Current955 count",X.context.count,955);eq("Current955 exclusions",X.context.excluded_source_ids.length,955);
ok("Fresh own source remains unconsumed",!X.context.excluded_source_ids.includes(A.subject.source.git_blob));
ok("Fresh repaired parents remain unconsumed",["ed27aca152100b091f579897b89829ec5ab30f08","f3cf77e285dc76b858d42feb5bf78d1884af8e70"].every(p=>!X.context.excluded_source_ids.includes(p)));
ok("Measured old identities remain consumed",["bd1a06e0a2f86fadf7fe0e1e3bef18bf79d63fd9","913b5d54dfd46b01336dd6d8f87e377c71264c57"].every(p=>X.context.excluded_source_ids.includes(p)));
ok("Public premises do not add GreatestActual or hLow",pubs.every(r=>!r.full_header.includes("GreatestActual")&&!r.full_header.includes("hLow")));
return{schema:"P196_ACTUAL_STOCK_CYCLE_RUNTIME_API_CLOSURE_CHECKS_V1",status:checks.every(c=>c.pass)?"PASS":"FINDINGS",comparisons:checks.length,checks,findings:checks.filter(c=>!c.pass),execution:{source_provider_native_or_type_invocations:0,original_endpoint_requests:0,ref_changes:0}};
}
