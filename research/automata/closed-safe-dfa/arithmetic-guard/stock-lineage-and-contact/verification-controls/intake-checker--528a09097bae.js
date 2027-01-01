async function reviewIntakeRange(start,end){
 const H=eval("(()=>{"+load("fa_hash_helper")+";return {textPin,canonical};})()");
 const f=eval("("+load("fa_fetch")+")"),eq=(a,b)=>H.canonical(a)===H.canonical(b),p3=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),at=(d,path)=>path.reduce((a,k)=>a?.[k],d);
 const m=load("fa_g32_manifest_doc"),bundle=load("fa_g32_source_bundle_doc"),types=load("fa_g32_public_types_doc"),g=load("fa_g32_graph_doc"),out=[];
 const imports=s=>s.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).trim().split(/\s+/));
 const literalAudits=s=>s.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14));
 const named=(cmd,name,ns)=>typeof cmd==="string"&&typeof name==="string"&&(cmd===name||cmd===(name.startsWith(ns+".")?name.slice(ns.length+1):name));
 for(let i=start;i<Math.min(end,m.build_order.length);i++){
   const t=m.build_order[i],row=bundle.rows[i],driver=t.public_type_audit,db=t.driver_authority,b=t.source_authority_binding,checks=[],refs=[];
   const ck=(name,pass,detail)=>checks.push({name:"target"+i+" "+name,pass:!!pass,...(!pass?{detail}:{} )});
   const reqs=[["api",t.author_api],["peer",t.independent_peer],["type_api",db.api],["driver_peer",db.independent_peer]];
   if(b.prior_whole_peer)reqs.push(["prior_peer",b.prior_whole_peer.document]);
   const ds={};const unique=new Map(reqs.map(([,pin])=>[pin.git_blob,pin]));
   const results=await Promise.allSettled([...unique.values()].map(async pin=>{const w=await f("Guard32 target"+i+" authority",pin.git_blob);refs.push(w.pin);ck("authority full identity "+pin.git_blob,eq(w.pin,p3(pin)));return {sha:pin.git_blob,doc:JSON.parse(w.raw)};}));
   const bySha=new Map();for(const r of results){if(r.status==="fulfilled")bySha.set(r.value.sha,r.value.doc);else ck("authority read",false,String(r.reason));}
   for(const [name,pin]of reqs)ds[name]=bySha.get(pin.git_blob);
   const source=row.full_source,dtext=row.full_driver,api=ds.api,type_api=ds.type_api;
   ck("source bytes identity",eq(H.textPin(source),p3(t.source)));ck("driver bytes identity",eq(H.textPin(dtext),p3(driver.source)));
   ck("bundle target identity",t.index===i&&t.new_subject_index===i&&row.index===i&&row.module===t.module&&eq(row.source,t.source)&&eq(row.driver,driver)&&row.role===t.role&&t.role==="new_guard_source");
   ck("source location",t.relative_source===t.module.replaceAll(".","/")+".lean");
   ck("source import list",eq(imports(source),t.imports));ck("source option lines",eq(source.split("\n").filter(x=>x.startsWith("set_option ")),t.options));
   ck("source literal audits",eq(literalAudits(source),t.literal_ordered_audits));
   ck("source qualified audit names",t.literal_ordered_audits.length===t.audits.length&&t.literal_ordered_audits.every((x,j)=>named(x,t.audits[j],t.audit_namespace)));
   ck("source API owner",eq(p3(at(api,b.api_source_path)),t.source));ck("source peer owner",eq(p3(at(ds.peer,b.peer_source_path)),t.source));ck("source peer status",ds.peer?.status===b.peer_status);
   if(b.prior_whole_peer){const hp=b.prior_whole_peer;ck("prior whole peer status",ds.prior_peer?.status===hp.status);ck("prior delta source join",eq(p3(at(ds.prior_peer,hp.source_path)),p3(at(ds.peer,b.delta_prior_source_path))));ck("prior whole driver",eq(p3(at(ds.prior_peer,hp.driver_path)),driver.source));}
   ck("driver peer pin",eq(p3(at(ds.driver_peer,db.peer_driver_path)),driver.source));ck("driver peer status",ds.driver_peer?.status===db.peer_status);ck("driver API pin",eq(p3(at(type_api,db.api_driver_path)),driver.source));
   ck("driver API full text",db.api_driver_text_path===null||at(type_api,db.api_driver_text_path)===dtext);
   ck("source reviews row",eq(m.source_reviews.subjects[i],{module:t.module,source:t.source,author_api:t.author_api,independent_peer:t.independent_peer,source_authority_binding:b,driver_authority:db}));
   ck("source-only status",t.status==="FRESH_NEW_SOURCE_UNCOMPILED"&&t.evidence_kind==="LEAN_THEOREM_AND_DEFINITION_SOURCE");
   ck("driver imports only current source",eq(imports(dtext),[t.module]));ck("driver relative path",driver.relative_source===driver.module.replaceAll(".","/")+".lean");
   ck("driver full examples count",(dtext.match(/^example\b/gm)||[]).length===driver.public_type_count&&driver.public_type_count===t.public_type_count);
   ck("driver qualified audits",eq(driver.audits,t.audits)&&eq(literalAudits(dtext),driver.literal_ordered_audits)&&driver.literal_ordered_audits.length===driver.audits.length&&driver.literal_ordered_audits.every((x,j)=>named(x,driver.audits[j],t.audit_namespace)));
   const all=at(api,t.type_authority.declarations_path)||[],decl=t.type_authority.public_predicate==="NOT_PRIVATE"?all.filter(x=>!x.private):all.filter(x=>x.visibility==="public");
   ck("public declaration schema",["NOT_PRIVATE","VISIBILITY_PUBLIC"].includes(t.type_authority.public_predicate));
   const contracts=types.rows.filter(x=>x.source_index===i),tm=types.modules[i];
   ck("module type owners",tm.source_index===i&&tm.module===t.module&&tm.namespace===t.audit_namespace&&eq(tm.source,t.source)&&eq(tm.driver,driver.source)&&eq(tm.api,t.author_api)&&eq(tm.type_api,db.api));
   ck("module audit names",eq(tm.source_literal_audits,t.literal_ordered_audits)&&eq(tm.driver_literal_audits,driver.literal_ordered_audits)&&eq(tm.ordered_qualified_audits,t.audits));
   ck("public declaration count",contracts.length===decl.length&&decl.length===tm.public_type_count&&tm.public_type_count===t.public_type_count);
   for(let j=0;j<contracts.length;j++){
     const c=contracts[j],d=decl[j],typed=at(type_api,c.type_contract_path),header=c.complete_source_header,ex=c.complete_imported_example,pre="type"+j+" ";
     ck(pre+"declaration path",eq(at(api,c.source_declaration_path),d));ck(pre+"complete declaration",d?.[c.source_declaration_text_key]===c.complete_source_declaration&&c.complete_source_declaration.startsWith(header)&&source.includes(c.complete_source_declaration));
     ck(pre+"name",d?.[c.source_declaration_name_key]===c.source_declaration_name);
     ck(pre+"owners",c.type_index===j&&c.module===t.module&&eq(c.source,t.source)&&eq(c.driver,driver.source)&&eq(c.api,t.author_api)&&eq(c.type_api,db.api));
     ck(pre+"full API header/type",typed?.[c.type_header_key]===header&&(typed?.full_type??typed?.complete_type??typed?.complete_source_type)===c.complete_source_type);
     ck(pre+"qualified declaration",(typed?.qualified_name??typed?.name)===c.qualified_name);
     ck(pre+"exact source span",source.slice(c.source_header_start_utf16,c.source_header_end_utf16)===header);
     ck(pre+"exact driver span",dtext.slice(c.driver_example_start_utf16,c.driver_example_end_utf16)===ex);
     ck(pre+"header identity",eq(H.textPin(header),p3(c.source_header_identity)));ck(pre+"example identity",eq(H.textPin(ex),p3(c.imported_example_identity)));
     ck(pre+"exact example name",ex.startsWith("example")&&(ex.includes(c.qualified_name)||(c.qualified_name===c.namespace+"."+c.source_declaration_name&&ex.includes(c.source_declaration_name))));
     const expected=typed?.imported_example??typed?.complete_imported_example??typed?.full_example??typed?.full_imported_example??("example :\n  ("+(typed?.full_type??typed?.complete_type??typed?.complete_source_type??"").replaceAll("\n","\n   ")+") :=\n  @"+c.qualified_name);
     ck(pre+"full imported example",expected===ex);
   }
   const seen=new Set(["Std","Lean",...g.providers.map(x=>x.module),...m.build_order.slice(0,i).map(x=>x.module)]);
   ck("all direct imports precede subject",!seen.has(t.module)&&t.imports.every(x=>seen.has(x)));
   const report={index:i,module:t.module,source:t.source,driver:driver.source,inputs:refs,comparisons:checks.length,checks,findings:checks.filter(x=>!x.pass)};
   store("fa_g32_intake_"+i,report);out.push({index:i,module:t.module,comparisons:checks.length,findings:report.findings});
   for(const pin of unique.values())store("fa_blob_"+pin.git_blob,null);
 }
 return out;
}
