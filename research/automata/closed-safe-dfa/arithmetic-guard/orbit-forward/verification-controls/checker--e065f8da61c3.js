function checkOrbitForward(S,H){
 const checks=[];const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(!pass?{detail}:{} )}),eq=(n,a,b)=>add(n,H.canonical(a)===H.canonical(b),{actual:a,expected:b});
 const raw=pin=>S.texts[pin.git_blob],doc=pin=>JSON.parse(raw(pin)),at=(o,path)=>path.reduce((v,k)=>v?.[k],o);
 const A=doc(S.roles.API),I=doc(S.roles.INDEX),M=doc(S.roles.MAP),AP=doc(S.roles.APPEND),B=doc(S.roles["body.peer"]),CP=doc(S.roles["cluster.peer"]),CA=doc(S.roles["cluster.API"]),Q=doc(S.roles["authority.actual59"]),G=doc(S.roles["authority.root_current_graph"]),CTX=doc(S.roles["authority.current962"]);
 const C=doc(A.complete_source_closure.document),D=doc(A.direct_defining_contracts.document),W=doc(A.whole_supplier_sources.document),DD=doc(A.declaration_document),T=doc(A.public_type_document),INV=doc(A.whole_addition_inverse),SRC=raw(A.subject.source),DRIVER=raw(A.subject.driver);
 for(const [role,pin] of Object.entries(S.roles))eq("whole immutable input "+role,H.textPin(raw(pin)),pin);
 eq("source literal",A.whole_source_utf8,SRC);eq("driver literal",A.complete_public_type_driver.whole_driver_utf8,DRIVER);
 eq("own source unchanged from body peer",A.subject.source,B.subject.source);eq("own driver unchanged from body peer",A.subject.driver,B.subject.driver);
 eq("retained body status",B.status,"BODY_AND_TWO_FULL_DRIVER_TYPES_REVIEWED_CURRENT_API_PENDING");eq("retained body findings",B.findings,[]);
 eq("root source packet subject",doc(A.Root_source_packet).subject.source,A.subject.source);
 eq("API/INDEX subject",I.subject,A.subject);eq("INDEX API",I.API,S.roles.API);eq("INDEX counts",I.counts,A.counts);
 eq("decl document exact declarations",DD.declarations,A.own_declarations);eq("type document exact rows",T.public_types,A.public_types);
 eq("type document driver",T.whole_driver_utf8,DRIVER);eq("type and API audit order",T.ordered_audits,A.ordered_audits);
 eq("source driver byte counts",[A.counts.source_bytes,A.counts.driver_bytes],[A.subject.source.bytes,A.subject.driver.bytes]);
 eq("own declaration/type/audit counts",[A.own_declarations.length,A.public_types.length,A.ordered_audits.length],[2,2,2]);
 const expectedNames=["orbit_cluster_successor","orbit_cluster_forward_iterates"];
 eq("own declaration order",A.own_declarations.map(d=>d.name),expectedNames);
 eq("public name order",A.public_type_order,expectedNames.map(n=>A.subject.namespace+"."+n));
 for(let i=0;i<2;i++){
  const d=A.own_declarations[i],t=A.public_types[i],label=d.name;
  eq(label+" owner source",d.source,A.subject.source);eq(label+" namespace",d.qualified_name,A.subject.namespace+"."+d.name);
  eq(label+" complete source span",SRC.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  eq(label+" header digest",H.textPin(d.full_header),d.header_identity);eq(label+" declaration digest",H.textPin(d.full_declaration),d.declaration_identity);
  eq(label+" UTF8 start",H.textPin(SRC.slice(0,d.source_start_utf16)).bytes,d.source_start_byte);eq(label+" UTF8 end",H.textPin(SRC.slice(0,d.source_end_utf16)).bytes,d.source_end_byte);
  eq(label+" full header",d.full_declaration.slice(0,d.full_declaration.indexOf(" := by")),d.full_header);
  eq(label+" public visibility",[d.kind,d.visibility,d.private],["theorem","public",false]);
  eq(label+" full type",d.full_header.replace("theorem "+d.name,"").trim(),d.full_type);
  eq(label+" public table owner",[t.source,t.driver],[A.subject.source,A.subject.driver]);
  eq(label+" table complete header",t.complete_source_header,d.full_header);eq(label+" table complete type",t.complete_source_type,d.full_type);
  eq(label+" table complete source extent",[t.source_declaration_start_utf16,t.source_declaration_end_utf16],[d.source_start_utf16,d.source_end_utf16]);
  eq(label+" full imported example span",DRIVER.slice(t.driver_example_start_utf16,t.driver_example_end_utf16),t.complete_imported_example);
  eq(label+" example digest",H.textPin(t.complete_imported_example),t.imported_example_identity);
  eq(label+" example UTF8 start",H.textPin(DRIVER.slice(0,t.driver_example_start_utf16)).bytes,t.driver_example_start_byte);
  eq(label+" example UTF8 end",H.textPin(DRIVER.slice(0,t.driver_example_end_utf16)).bytes,t.driver_example_end_byte);
  const cut=t.complete_imported_example.lastIndexOf(" :=");
  eq(label+" expected imported full type",t.complete_imported_example.slice(0,cut).replace(/^example\s*/,"").trim(),d.full_type);
  eq(label+" exact application",t.complete_imported_example.slice(cut+3).trim(),d.name+" "+d.explicit_arguments.join(" "));
  eq(label+" arguments complete",t.explicit_arguments,["q","L","threshold","ha","d","u","hCluster"]);
 }
 eq("driver lexical opens",DRIVER.slice(0,T.public_types[0].driver_example_start_utf16),T.driver_open_context);
 const audits=s=>[...s.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(x=>x[1]);
 eq("source audit labels",audits(SRC),expectedNames);eq("driver qualified audit labels",audits(DRIVER),A.ordered_audits);
 eq("complete driver audit labels",A.complete_public_type_driver.ordered_audits,A.ordered_audits);
 for(const role of ["source","driver"]){eq("addition "+role+" empty before",INV[role].before,"");eq("addition "+role+" full after",INV[role].after,role==="source"?SRC:DRIVER);eq("addition "+role+" identity",INV[role].after_identity,A.subject[role]);}
 eq("no source or driver amendment",INV.source_or_driver_amendments,0);
 eq("current authority in closure",C.current_authority,A.current_authority);
 eq("qualified pool counts",Q.counts,{providers:59,object_bytes:38932776});eq("current exclusions",CTX.count,962);
 add("own and cluster not previously consumed",![A.subject.source.git_blob,CA.subject.source.git_blob].some(x=>CTX.excluded_source_ids.includes(x)));
 eq("closure counts",[C.modules.length,C.modules.filter(m=>m.object).length,C.modules.filter(m=>!m.object).map(m=>m.module)],[54,52,["P196.CarrySwitchOriginalOrbitCluster",A.subject.module]]);
 eq("closure/API counts",[A.counts.complete_modules,A.counts.qualified_prior_modules,A.counts.pending_prior_modules,A.counts.own_source_only_modules],[54,52,1,1]);
 eq("qualified object sum",C.modules.filter(m=>m.object).reduce((n,m)=>n+m.object.bytes,0),37019584);
 eq("qualified source sum",C.modules.filter(m=>m.object).reduce((n,m)=>n+m.source.bytes,0),C.counts.qualified_source_bytes);
 eq("unique closure modules",new Set(C.modules.map(m=>m.module)).size,C.modules.length);
 eq("topological list covers closure",new Set(C.topological_order).size,C.modules.length);
 const byModule=new Map(C.modules.map(m=>[m.module,m])),pos=new Map(C.topological_order.map((m,i)=>[m,i]));
 const imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 for(const m of C.modules){
  const source=raw(m.source);eq(m.module+" source identity",H.textPin(source),m.source);
  eq(m.module+" literal import list",imports(source),m.imports);
  for(const im of m.imports){add(m.module+" dependency closure "+im,im==="Std"||byModule.has(im));add(m.module+" topological dependency "+im,im==="Std"||pos.get(im)<pos.get(m.module));}
  if(m.object){
   const loc=m.current_qualified_provider;const row=at(doc(loc.document),loc.path);
   eq(m.module+" current provider module",row.module,m.module);eq(m.module+" current provider source",row.source,m.source);eq(m.module+" current provider object",row.object,m.object);
   eq(m.module+" original imports unchanged",row.imports||row.retained_carrier?.imports,m.imports);
   eq(m.module+" exact graph source",at(doc(m.current_graph_locator.document),m.current_graph_locator.path).source,m.source);
   eq(m.module+" exact graph object",at(doc(m.current_graph_locator.document),m.current_graph_locator.path).object,m.object);
  }
 }
 const reachable=new Set();function visit(n){if(n==="Std"||reachable.has(n))return;reachable.add(n);for(const d of byModule.get(n)?.imports||[])visit(d);}visit(A.subject.module);eq("closure exact reachable module set",[...reachable].sort(),C.modules.map(m=>m.module).sort());
 eq("pending Cluster source",byModule.get(CA.subject.module).source,CA.subject.source);eq("closed Cluster subject API",CP.subject.API,S.roles["cluster.API"]);
 eq("closed Cluster subject source",CP.subject.source,CA.subject.source);eq("closed Cluster status",CP.status,"COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING");eq("closed Cluster findings",CP.findings,[]);
 eq("direct imports",A.direct_imports.map(x=>x.module),imports(SRC));
 for(const d of A.direct_imports){eq(d.module+" direct source",d.source,byModule.get(d.module).source);eq(d.module+" direct object",d.object,byModule.get(d.module).object);}
 eq("whole supplier count",W.suppliers.length,9);eq("contracts count",D.contracts.length,14);eq("contract source modules",D.source_modules,[...new Set(D.contracts.map(c=>c.module))]);
 for(const s of W.suppliers){
  eq(s.module+" supplier entire source",s.complete_source_utf8,raw(s.source));eq(s.module+" supplier full identity",H.textPin(s.complete_source_utf8),s.source);
  eq(s.module+" supplier closure source",s.source,byModule.get(s.module).source);eq(s.module+" supplier closure object",s.object,byModule.get(s.module).object);
  if(s.object)eq(s.module+" whole original qualified record",s.original_qualified_record,at(doc(s.qualification.document),s.qualification.path));
 }
 for(let i=0;i<D.contracts.length;i++){
  const c=D.contracts[i],source=raw(c.source),prior=at(doc(c.literal_contract_provenance.document),c.literal_contract_provenance.path),owner=at(doc(c.current_owner_locator.document),c.current_owner_locator.path),n=c.qualified_name;
  eq(n+" whole owner identity",H.textPin(source),c.source);
  eq(n+" exact full defining span",source.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  add(n+" header is declaration prefix",c.full_declaration.startsWith(c.full_header));
  eq(n+" header identity",H.textPin(c.full_header),c.header_identity);eq(n+" declaration identity",H.textPin(c.full_declaration),c.declaration_identity);
  eq(n+" prior complete header",c.full_header,prior.full_header);eq(n+" prior complete declaration",c.full_declaration,prior.full_declaration);
  eq(n+" exact prior source",c.source,prior.source);eq(n+" current owner source",c.source,owner.source);
  eq(n+" public visibility",c.visibility,"public");
 }
 const qualified=D.prior_body_metadata_qualification;eq("iterate metadata qualification mirrored",qualified,A.independent_body_peer.metadata_qualification);
 eq("iterate old body locator",qualified.path,["contracts",5,"complete_header"]);
 eq("iterate same underlying source",B.contracts[5].source,D.contracts[9].source);
 eq("iterate same source extent",B.contracts[5].source_extent_utf16,[D.contracts[9].source_start_utf16,D.contracts[9].source_end_utf16]);
 eq("iterate canonical corrected header",D.contracts[9].full_header,"def iterate {α : Type u} (F : α → α) : Nat → α → α");
 add("old truncated header explicitly superseded",B.contracts[5].complete_header!==D.contracts[9].full_header&&qualified.qualification.includes("truncated equation body"));
 eq("no original37 admission inferred",C.scope.actual37_admission_inferred,false);
 eq("only pending parent",C.scope.pending_parent_modules,[CA.subject.module]);eq("fixed37 excluded",A.fixed37_selection,"EXCLUDED");
 const AR=doc(A.author_static_checks.results);eq("author findings",AR.findings,[]);eq("author static comparisons",AR.comparisons,459);
 for(const row of [...M.files,...AP.files]){const pin=row.pin||{git_blob:row.git_blob,bytes:row.bytes,sha256:row.sha256};eq("full author readback "+row.path,H.textPin(raw(pin)),pin);add("inert source-only placement "+row.path,row.path.startsWith("research/checkpoints/494839-original-orbit-forward/")&&!row.path.endsWith("/ACTIVATE.json"));}
 eq("twenty author placements",M.files.length+AP.files.length,20);
 const findings=checks.filter(c=>!c.pass);return{schema:"P196_ORIGINAL_ORBIT_FORWARD_FINAL_PEER_CHECKS_V1",comparisons:checks.length,passed:checks.length-findings.length,findings,checks,retained_body_checks:60,body_header_metadata_qualification:qualified,execution:{Lean:0,native:0,source:0,driver:0,provider:0,original_endpoints:0,refs:0}};
}
