function checkLeastRankTailAPI(input,readText,identity){
const rows=[],ok=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const peq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256,raw=p=>readText(p.git_blob),doc=p=>JSON.parse(raw(p)),at=(x,path)=>path.reduce((v,k)=>v?.[k],x);
const A=doc(input.API),I=doc(input.INDEX),D=doc(input.declarations),T=doc(input.types),K=doc(input.contracts),C=doc(input.closure),PC=doc(input.parent_closure),OC=doc(input.old_closure),OK=doc(input.old_contracts),Q=doc(input.parent_qualification),P=doc(input.actual58),G=doc(input.current_graph),X=doc(input.current960),Z=doc(input.zero_entry35),R=doc(input.Root_packet),MC=doc(input.minimum_credit),SS=doc(input.suppliers),ADD=doc(input.addition),S=raw(input.source),V=raw(input.driver);
for(const[key,p]of Object.entries(input).filter(([k,p])=>p?.git_blob))ok("complete input identity "+key,peq(identity(raw(p)),p));
ok("API source/driver exact whole bytes",peq(A.subject.source,input.source)&&peq(A.subject.driver,input.driver)&&A.whole_source_utf8===S&&A.complete_public_type_driver===V&&peq(identity(A.complete_public_type_driver),input.driver));
ok("Root original source/driver ownership exact",peq(R.source,input.source)&&peq(R.driver,input.driver)&&peq(A.Root_source_packet,input.Root_packet));
ok("two own declarations one public type",A.own_declarations.length===2&&A.public_types.length===1&&A.ordered_audits.length===1&&A.counts.private_declarations===1);
ok("declaration/type documents literal",eq(D.declarations,A.own_declarations)&&eq(T.types,A.public_types)&&eq(T.ordered_audits,A.ordered_audits));
ok("exact current document identities",peq(A.declaration_document,input.declarations)&&peq(A.public_type_document,input.types)&&peq(A.direct_defining_contracts.document,input.contracts)&&peq(A.complete_source_closure.document,input.closure));
for(const d of A.own_declarations){
 const label="own "+d.name;
 ok(label+" full current source extent",peq(d.source,input.source)&&S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 ok(label+" exact header and body fingerprints",peq(identity(d.full_header),d.header_identity)&&peq(identity(d.full_declaration),d.declaration_identity));
 ok(label+" complete namespace and header",d.qualified_name===A.subject.namespace+"."+d.name&&d.full_declaration.startsWith(d.full_header+" := by"));
 const prefix=(d.visibility==="private"?"private ":"")+"theorem "+d.name;
 ok(label+" full explicit type",d.full_header.startsWith(prefix)&&d.full_header.slice(prefix.length).trim()===d.full_type);
}
const d=A.own_declarations.find(x=>x.visibility==="public"),t=A.public_types[0];
ok("public imported type owner and source header",peq(t.source,input.source)&&peq(t.driver,input.driver)&&t.qualified_name===d.qualified_name&&t.complete_source_header===d.full_header&&t.complete_source_type===d.full_type);
ok("public imported type current source extents",t.source_declaration_start_utf16===d.source_start_utf16&&t.source_declaration_end_utf16===d.source_end_utf16&&peq(t.source_header_identity,d.header_identity));
ok("complete imported example extent",V.slice(t.driver_example_start_utf16,t.driver_example_end_utf16)===t.complete_imported_example&&peq(identity(t.complete_imported_example),t.imported_example_identity));
ok("exact full imported example type",t.complete_imported_example.startsWith(d.full_header.replace("theorem "+d.name,"example")+" := by\n"));
ok("exact explicit imported application",t.complete_imported_example.split(" := by\n")[1].replace(/\s+/g," ").trim()==="exact "+d.qualified_name+" "+d.explicit_arguments.join(" ")&&eq(t.explicit_arguments,d.explicit_arguments));
ok("Root complete public header/body exact",R.full_public_header===d.full_header&&S.includes(R.full_public_header+R.full_public_body.trimEnd()));
const audit=s=>[...s.matchAll(/^#print axioms ([^\s]+)\s*$/gm)].map(m=>m[1].includes(".")?m[1]:A.subject.namespace+"."+m[1]);
ok("one exact ordered source and driver audit",eq(audit(S),A.ordered_audits)&&eq(audit(V),A.ordered_audits)&&eq(A.public_type_order,[d.qualified_name]));
const imports=s=>s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim());
ok("exact own direct imports",eq(imports(S),A.direct_imports)&&eq(imports(V),[A.subject.module]));
ok("minimum credit complete current helper",eq(MC.new_declaration,A.own_declarations.find(x=>x.visibility==="private")));
const md=MC.historical_supplier;
ok("minimum private donor exact whole source slice",raw(md.source).slice(md.source_start_utf16,md.source_end_utf16)===md.full_declaration&&md.visibility==="private"&&MC.literal_source_change===false);
ok("global minimum versus orbit minimum qualified",MC.scope.includes("orbit-minimum")&&R.reused_minimum_pattern.qualification.includes("whole actual family"));
for(const[key,p,text]of [["source",input.source,S],["driver",input.driver,V]]){
 ok("addition "+key+" full forward/inverse",ADD[key].before===""&&ADD[key].after===text&&peq(ADD[key].after_identity,p)&&peq(identity(ADD[key].after),p));
}
ok("all41 complete defining contracts",K.count===41&&K.contracts.length===41&&A.counts.direct_defining_contracts===41);
ok("all22 whole supplier owners",SS.count===22&&SS.suppliers.length===22&&new Set(K.contracts.map(k=>k.source.git_blob)).size===22);
const cm=new Map(C.modules.map(r=>[r.module,r]));
for(const s of SS.suppliers){
 const c=cm.get(s.module);
 ok("supplier whole text "+s.module,peq(identity(raw(s.source)),s.source)&&!!c&&peq(c.source,s.source));
 ok("supplier complete actual imports "+s.module,eq(imports(raw(s.source)),s.imports)&&eq(c.imports,s.project_imports_from_current_closure));
}
for(const [i,k]of K.contracts.entries()){
 const c=cm.get(k.module),owner=at(doc(k.current_owner_locator.document),k.current_owner_locator.path);
 ok("contract "+i+" full current extent",raw(k.source).slice(k.source_start_utf16,k.source_end_utf16)===k.full_declaration&&k.full_declaration.startsWith(k.full_header));
 ok("contract "+i+" both complete identities",peq(identity(k.full_header),k.header_identity)&&peq(identity(k.full_declaration),k.declaration_identity));
 ok("contract "+i+" exact namespace/source",k.qualified_name===k.namespace+"."+k.name&&!!c&&peq(c.source,k.source));
 ok("contract "+i+" dereferenced current owner",!!owner&&owner.module===k.module&&peq(owner.source,k.source));
}
ok("82 unique complete closure rows",C.modules.length===82&&new Set(C.modules.map(r=>r.module)).size===82&&eq(C.topological_order,C.modules.map(r=>r.module)));
ok("closure exact58/23/own split",C.modules.filter(r=>r.object).length===58&&C.modules.filter(r=>!r.object&&r.module!==A.subject.module).length===23&&C.counts.qualified_providers===58&&C.counts.pending_parent_sources===23);
ok("qualified object byte total unchanged",C.modules.reduce((n,r)=>n+(r.object?.bytes||0),0)===38653904&&P.providers.reduce((n,r)=>n+r.object.bytes,0)===38653904);
const order=new Map(C.topological_order.map((x,i)=>[x,i]));
for(const [i,r]of C.modules.entries()){
 ok("closure topological imports "+i,r.imports.every(m=>m==="Std"||order.has(m)&&order.get(m)<i));
 if(r.object){
  const p=P.providers.find(x=>x.module===r.module),loc=r.current_original34_pool;
  ok("qualified complete source/object/imports "+i,!!p&&peq(p.source,r.source)&&peq(p.object,r.object)&&eq(p.imports,r.imports));
  ok("qualified actual58 scope locator "+i,!!loc&&peq(loc.document,input.actual58)&&P.providers[loc.path[1]]?.module===r.module&&loc.scope_unchanged===true);
 }else ok("pending source has no admission "+i,r.object==null&&!X.excluded_source_ids.includes(r.source.git_blob));
 if(r.current_root_owner){
  const g=at(G,r.current_root_owner.path);
  ok("current Root graph locator "+i,peq(r.current_root_owner.document,input.current_graph)&&!!g&&g.module===r.module&&peq(g.source,r.source)&&eq(g.imports,r.imports));
 }
}
for(const old of PC.modules){
 const now=cm.get(old.module);
 const protectedFields=Object.keys(old).filter(k=>!["status","independent_review","current_source_peer"].includes(k));
 ok("inherited exact source/import/object/authority "+old.module,!!now&&protectedFields.every(k=>eq(old[k],now[k])));
}
ok("four explicit closure additions",eq(C.modules.filter(r=>!PC.modules.some(p=>p.module===r.module)).map(r=>r.module),["P196.CarrySwitchOriginalActualProfileControls","P196.CarrySwitchOriginalFiniteRenewal","P196.CarrySwitchOriginalActualTailAlternative",A.subject.module]));
ok("added current source imports literal",C.modules.filter(r=>!PC.modules.some(p=>p.module===r.module)).every(r=>eq(imports(raw(r.source)),r.imports)));
ok("own final row exact",C.modules.at(-1).module===A.subject.module&&peq(C.modules.at(-1).source,input.source)&&C.modules.at(-1).object===null);
ok("current minimum source unconsumed",X.count===960&&X.excluded_source_ids.length===960&&!X.excluded_source_ids.includes(input.source.git_blob));
ok("original35 retains zero entry and no new objects",Z.execution_facts.source_processes===0&&Z.execution_facts.provider_processes===0&&Z.execution_facts.imported_type_processes===0&&Z.execution_facts.new_object_admissions===0&&Z.source_result_partition_complete===false);
ok("original35 retains exact58/960",peq(Z.unchanged_qualified_pool,input.actual58)&&peq(Z.unchanged_consumption_context,input.current960));
ok("subject outside original35/36 fixed selection",!Z.unentered_selected_sources.some(r=>r.module===A.subject.module||r.source.git_blob===input.source.git_blob)&&R.status.includes("OUTSIDE_GUARD36"));
for(const b of A.current_parent_bindings){
 const pr=doc(b.independent_review.document),ps=at(pr,b.independent_review.source_path),pd=at(pr,b.independent_review.driver_path),pa=at(pr,b.independent_review.API_path);
 ok("closed direct parent "+b.module,peq(ps,b.source)&&peq(pd,b.driver)&&peq(pa,b.API)&&pr.status.includes("CLOSED")&&cm.get(b.module).object==null);
}
ok("closed Descent qualification references exact peer",peq(Q.independent_review.document,input.descent_peer)&&peq(Q.parent.source,A.current_parent_bindings[0].source)&&peq(Q.parent_API,A.current_parent_bindings[0].API));
ok("closed parent qualification current documents exact",peq(Q.current_metadata.closure,input.closure)&&peq(Q.current_metadata.contracts,input.contracts)&&peq(A.current_parent_peer_qualification,input.parent_qualification)&&peq(C.parent_peer_qualification.document,input.descent_peer)&&peq(K.parent_peer_qualification.document,input.descent_peer)&&eq(C.parent_peer_qualification.source_path,["subject","source"])&&eq(K.parent_peer_qualification.API_path,["subject","API"]));
const subject="P196.CarrySwitchOriginalActualContactDescent";
ok("parent peer metadata update preserves all source rows",OC.modules.length===C.modules.length&&OC.modules.every((old,i)=>{const now=C.modules[i];return Object.keys(old).filter(k=>!["independent_review","current_source_peer","historical_independent_review"].includes(k)).every(k=>eq(old[k],now[k]))&&(!eq(old,now)?old.module===subject:true);}));
ok("parent peer metadata update preserves all contract bytes",OK.contracts.length===K.contracts.length&&OK.contracts.every((old,i)=>Object.keys(old).filter(k=>!["current_source_peer","historical_current_source_peer"].includes(k)).every(k=>eq(old[k],K.contracts[i][k]))));
ok("parent peer history retained",peq(Q.historical_metadata.closure,input.old_closure)&&peq(Q.historical_metadata.contracts,input.old_contracts)&&Q.native_credit===0);
ok("INDEX current subject/API/counts exact",peq(I.API,input.API)&&peq(I.subject.source,input.source)&&peq(I.subject.driver,input.driver)&&eq(I.counts,A.counts));
ok("all author execution counters remain zero",Object.values(A.execution).every(x=>x===0));
return{schema:"P196_LEAST_RANK_TAIL_FRONTIER_API_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),rows,execution:{source:false,driver:false,native:false,original_endpoints:false,refs:false}};
}
