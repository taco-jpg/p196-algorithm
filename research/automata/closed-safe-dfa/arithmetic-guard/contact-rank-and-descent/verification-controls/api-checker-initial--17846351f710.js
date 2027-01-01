function checkActualDescentAPI(input,readText,identity){
const rows=[],ok=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const peq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
const raw=p=>readText(p.git_blob),doc=p=>JSON.parse(raw(p));
const A=doc(input.API),I=doc(input.INDEX),D=doc(input.declarations),T=doc(input.types),K=doc(input.contracts),C=doc(input.closure),PC=doc(input.parent_closure),Q=doc(input.parent_qualification),R=doc(input.parent_review),N=doc(input.namespace_correction),G=doc(input.current_graph),P=doc(input.actual58),X=doc(input.current960),Z=doc(input.original35_closure),S=raw(input.source),V=raw(input.driver),RP=doc(input.Root_packet);
for(const key of ["API","INDEX","source","driver","declarations","types","contracts","closure","parent_closure","parent_qualification","parent_review","namespace_correction","current_graph","actual58","current960","original35_closure","Root_packet"]){ok("whole identity: "+key,peq(identity(raw(input[key])),input[key]));}
ok("API source and complete text",peq(A.subject.source,input.source)&&A.whole_source_utf8===S);
ok("API driver and complete text",peq(A.subject.driver,input.driver)&&peq(A.complete_public_type_driver.pin,input.driver)&&A.complete_public_type_driver.whole_utf8===V);
ok("Root source packet exact",peq(RP.source,input.source)&&peq(RP.driver,input.driver)&&RP.whole_source_utf8===S&&RP.whole_driver_utf8===V);
ok("own declaration table literal",eq(D.declarations,A.own_declarations));
ok("full public type table literal",eq(T.types,A.public_types)&&eq(T.ordered_audits,A.ordered_audits)&&eq(T.public_type_order,A.public_type_order));
ok("declaration and type document pins",peq(A.declaration_document,input.declarations)&&peq(A.public_type_document,input.types));
ok("two declarations and two types",A.own_declarations.length===2&&A.public_types.length===2&&A.counts.private_declarations===0);
ok("Root packet current namespace correction",peq(RP.pre_native_namespace_correction,input.namespace_correction)&&peq(A.pre_native_namespace_correction,input.namespace_correction));
for(const [key,txt,p] of [["source",S,input.source],["driver",V,input.driver]]){
 const before=N[key+"_full_before"],after=N[key+"_full_after"];
 ok("namespace "+key+" before/after identities",peq(identity(before),N[key+"_before"])&&peq(identity(after),N[key+"_after"])&&peq(N[key+"_after"],p));
 ok("namespace "+key+" complete forward/reverse",before.split(N.before).length===2&&after.split(N.after).length===2&&before.replace(N.before,N.after)===txt&&after.replace(N.after,N.before)===before);
}
const opens=s=>s.split("\n").filter(x=>x.startsWith("open "));
const imports=s=>s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim());
const audit=s=>[...s.matchAll(/^#print axioms ([^\s]+)\s*$/gm)].map(m=>m[1].startsWith(A.subject.namespace+".")?m[1]:A.subject.namespace+"."+m[1]);
ok("lexical opens preserved in imported driver",eq(opens(S),opens(V)));
ok("exact source direct imports",eq(imports(S),A.direct_imports));
ok("driver imports current subject only",eq(imports(V),[A.subject.module]));
ok("whole namespace and nonimplicit context",S.includes("namespace "+A.subject.namespace+"\n")&&V.includes("namespace "+A.subject.driver_namespace+"\n")&&S.includes("set_option autoImplicit false")&&V.includes("set_option autoImplicit false"));
ok("ordered source audits",eq(audit(S),A.ordered_audits));
ok("ordered imported audits",eq(audit(V),A.ordered_audits));
ok("two public order",eq(A.public_type_order,A.own_declarations.map(d=>d.qualified_name))&&eq(A.ordered_audits,A.public_type_order));
for(let i=0;i<A.own_declarations.length;i++){
 const d=A.own_declarations[i],t=A.public_types[i],tag="declaration "+i;
 ok(tag+" complete current source extent",peq(d.source,input.source)&&S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 ok(tag+" whole declaration/header identities",peq(identity(d.full_declaration),d.declaration_identity)&&peq(identity(d.full_header),d.header_identity));
 ok(tag+" full header and public name",d.visibility==="public"&&d.kind==="theorem"&&d.qualified_name===A.subject.namespace+"."+d.name&&d.full_declaration.startsWith(d.full_header+" := by"));
 ok(tag+" complete source type",d.full_header.slice(("theorem "+d.name).length).trim()===d.full_type);
 ok(tag+" imported type source owner",peq(t.source,input.source)&&peq(t.driver,input.driver)&&t.qualified_name===d.qualified_name);
 ok(tag+" all source/type header fields",t.complete_source_header===d.full_header&&t.complete_source_type===d.full_type&&peq(t.source_header_identity,d.header_identity));
 ok(tag+" matching source extent",t.source_declaration_start_utf16===d.source_start_utf16&&t.source_declaration_end_utf16===d.source_end_utf16);
 ok(tag+" full imported example extent",V.slice(t.driver_example_start_utf16,t.driver_example_end_utf16)===t.complete_imported_example&&peq(identity(t.complete_imported_example),t.imported_example_identity));
 const expectedHeader=d.full_header.replace("theorem "+d.name,"example");
 ok(tag+" exact expected imported type",t.complete_imported_example.startsWith(expectedHeader+" := by\n"));
 const expectedBody="exact "+d.qualified_name+" "+d.explicit_arguments.join(" ");
 const actualBody=t.complete_imported_example.split(" := by\n")[1].replace(/\s+/g," ").trim();
 ok(tag+" explicit application and binders",actualBody===expectedBody&&eq(t.explicit_arguments,d.explicit_arguments));
}
const least=A.public_types[1].complete_source_type.replace(/\s+/g,"");
ok("global least-rank premise remains universal",least.includes("∀d:Candidate,ActualProfileqLthresholdd→")&&least.includes("candidateRankc≤candidateRankd"));
ok("least-rank scope qualification explicit",A.scope_limits.some(x=>x.includes("orbit minimality"))&&A.scope_limits.some(x=>x.toLowerCase().includes("no single infinite")));
ok("contract table exact count",K.contracts.length===35&&K.count===35&&A.direct_defining_contracts.count===35&&peq(A.direct_defining_contracts.document,input.contracts));
ok("supplier owner count",new Set(K.contracts.map(k=>k.source.git_blob)).size===21);
const cm=new Map(C.modules.map(x=>[x.module,x]));
for(const p of input.supplier_sources)ok("whole supplier "+p.git_blob,peq(identity(raw(p)),p));
for(let i=0;i<K.contracts.length;i++){
 const k=K.contracts[i],s=raw(k.source),c=cm.get(k.module),tag="contract "+i+" "+k.name;
 ok(tag+" exact complete current extent",s.slice(k.source_start_utf16,k.source_end_utf16)===k.full_declaration&&k.full_declaration.startsWith(k.full_header));
 ok(tag+" header/declaration identities",peq(identity(k.full_header),k.header_identity)&&peq(identity(k.full_declaration),k.declaration_identity));
 ok(tag+" current closure source identity",!!c&&peq(c.source,k.source)&&k.qualified_name===k.namespace+"."+k.name);
 if(k.current_owner_locator?.modules_index!==undefined){
  const g=G.modules[k.current_owner_locator.modules_index];
  ok(tag+" actual current graph owner",peq(k.current_owner_locator.document,input.current_graph)&&!!g&&g.module===k.module&&peq(g.source,k.source)&&(!k.current_owner_API||peq(g.author_API,k.current_owner_API)));
 }
}
ok("complete78 typed closure",C.modules.length===78&&C.counts.modules===78&&peq(A.complete_source_closure.document,input.closure)&&A.complete_source_closure.module_count===78);
ok("unique module/topological names",new Set(C.modules.map(x=>x.module)).size===78&&new Set(C.topological_order).size===78&&eq(C.topological_order,C.modules.map(x=>x.module)));
ok("exact inherited76 complete rows",eq(C.modules.slice(0,76),PC.modules.slice(0,76)));
ok("parent closure pin and previous own row",peq(C.parent_closure,input.parent_closure)&&eq(C.modules[76].historical_own_source_record,PC.modules[76]));
ok("parent owner reclassification only",C.modules[76].module===PC.root&&peq(C.modules[76].source,PC.modules[76].source)&&eq(C.modules[76].imports,PC.modules[76].imports)&&C.modules[76].object===null&&C.modules[76].native_credit===0);
ok("own closure row matches all imports",C.root===A.subject.module&&C.modules[77].module===A.subject.module&&peq(C.modules[77].source,input.source)&&C.modules[77].object===null&&eq(C.modules[77].imports,imports(S)));
ok("qualified and pending counts",C.modules.filter(x=>x.object).length===56&&C.modules.filter(x=>!x.object&&x.module!==C.root).length===21&&C.counts.qualified_providers===56&&C.counts.pending_parent_sources===21);
ok("necessary object bytes",C.modules.reduce((n,x)=>n+(x.object?.bytes||0),0)===38295352&&C.counts.necessary_object_bytes===38295352);
ok("entire qualified pool retained",P.providers.length===58&&C.counts.entire_available_pool===58&&P.providers.reduce((n,p)=>n+p.object.bytes,0)===38653904&&C.counts.entire_available_object_bytes===38653904);
const order=new Map(C.topological_order.map((x,i)=>[x,i]));
for(const [i,r] of C.modules.entries()){
 ok("closure imports precede owner "+i,r.imports.every(m=>m==="Std"||order.has(m)&&order.get(m)<i));
 if(r.object){
  const p=P.providers.find(p=>p.module===r.module),loc=r.current_original34_pool;
  ok("qualified source/object/import scope "+i,!!p&&peq(p.source,r.source)&&peq(p.object,r.object)&&eq(p.imports,r.imports));
  ok("qualified actual58 locator "+i,!!loc&&peq(loc.document,input.actual58)&&P.providers[loc.path?.[1]]?.module===r.module&&loc.scope_unchanged===true);
 }else ok("pending source unconsumed "+i,!X.excluded_source_ids.includes(r.source.git_blob)&&r.object===null);
}
ok("context remains960",X.count===960&&X.excluded_source_ids.length===960&&new Set(X.excluded_source_ids).size===960);
ok("latest zero-entry history no new credits",Z.status==="CLOSED_ORIGINAL35_PRE_ENTRY_FAILURE_ZERO_SOURCE_OR_TYPE_ENTRY"&&Z.source_result_partition_complete===false&&Z.execution_facts.source_processes===0&&Z.execution_facts.imported_type_processes===0&&Z.execution_facts.provider_processes===0&&Z.execution_facts.new_object_admissions===0&&Z.execution_facts.new_full_type_admissions===0);
ok("zero-entry preserves58 and960",peq(Z.unchanged_qualified_pool,input.actual58)&&peq(Z.unchanged_consumption_context,input.current960)&&eq(Z.execution_facts.consumed_source_ids,[]));
ok("current authority pins",peq(A.current_authority.actual58,input.actual58)&&peq(A.current_authority.current960,input.current960)&&peq(A.current_authority.current_root_source_graph,input.current_graph)&&peq(A.latest_original35_preentry_authority,input.original35_closure));
ok("own remains outside native selection",!Z.unentered_selected_sources.some(x=>x.module===A.subject.module||x.source.git_blob===input.source.git_blob)&&A.execution.outside_fixed_guard36===true&&A.execution.subject_object===null);
ok("closed parent source driver API",peq(R.subject.source,Q.parent.source)&&peq(R.subject.driver,Q.parent.driver)&&peq(R.subject.API,Q.parent.API)&&R.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING");
ok("current additive parent review exact",peq(Q.parent.review,input.parent_review)&&peq(A.current_parent_peer_qualification,input.parent_qualification)&&peq(A.current_parent_bindings.ActualContactApproach.independent_review.document,input.parent_review));
ok("historical pending marker expressly retained",C.modules[76].independent_review.status===Q.historical_snapshot.parent_review_marker&&peq(Q.historical_snapshot.closure,input.closure)&&peq(Q.historical_snapshot.contracts,input.contracts)&&Q.historical_snapshot.qualification.includes("without rewriting"));
ok("no parent or own native credit",C.modules[76].object===null&&C.modules[77].object===null&&Q.latest_native_boundary.new_admissions===0);
for(const [key,b] of Object.entries(A.current_parent_bindings)){
 if(key==="ActualContactApproach")continue;
 const g=G.modules[b.current_owner.modules_index],p=doc(b.current_source_peer);
 const sub=key==="ContactRank"?p.subjects[0]:p.subject;
 const api=key==="ContactCandidate"?sub.api:key==="ContactRank"?sub.API:key==="ContactForward"?p.api:p.API;
 ok("parent binding "+key,!!g&&peq(g.source,b.source)&&peq(g.author_API,b.API)&&peq(g.current_source_peer,b.current_source_peer));
 ok("parent review subject "+key,peq(sub.source,b.source)&&peq(api,b.API)&&p.status.includes("CLOSED"));
}
ok("INDEX exact all subjects and counts",peq(I.API,input.API)&&peq(I.subject.source,input.source)&&peq(I.subject.driver,input.driver)&&eq(I.counts,A.counts));
ok("INDEX complete document pins",peq(I.contracts,input.contracts)&&peq(I.closure,input.closure)&&peq(I.declarations,input.declarations)&&peq(I.full_types,input.types)&&peq(I.current_parent_qualification,input.parent_qualification)&&peq(I.current_parent_peer,input.parent_review));
ok("native and original endpoints remain absent",A.execution.native_execution===false&&A.execution.source_execution===false&&A.execution.provider_execution===false&&A.execution.imported_type_execution===false&&A.execution.observer_execution===false&&A.execution.original_endpoint_requests===0&&A.execution.ref_actions===0);
return{schema:"P196_ACTUAL_CONTACT_DESCENT_FRONTIER_API_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),rows,scope:"Pure immutable UTF8 source/API/type/contract/closure joins; existing body review retained; no native execution."};
}
