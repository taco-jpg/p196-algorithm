function checkGuard35Intake(input,read,identity){
 const checks=[],norm=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(norm):Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])]))):v,same=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),pin=p=>p?({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}):null,doc=p=>JSON.parse(read(p.git_blob)),get=(o,p)=>p.reduce((v,k)=>v?.[k],o),pick=(o,ks)=>Object.fromEntries(ks.map(k=>[k,o[k]])),ck=(id,ok,detail)=>checks.push({id,ok:!!ok,...(!ok?{detail}: {})}),verify=(p,id)=>ck(id,same(identity(read(p.git_blob)),pin(p))),imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),names=s=>s.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14));
 function leanCode(text){let out="",i=0,depth=0,quoted=false,escaped=false;while(i<text.length){const c=text[i],pair=text.slice(i,i+2);if(depth){if(pair==="/-"){depth++;out+="  ";i+=2;}else if(pair==="-/"){depth--;out+="  ";i+=2;}else{out+=c==="\n"?"\n":" ";i++;}}else if(quoted){out+=c;i++;if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')quoted=false;}else if(pair==="--"){while(i<text.length&&text[i]!=="\n"){out+=" ";i++;}}else if(pair==="/-"){depth=1;out+="  ";i+=2;}else{out+=c;i++;if(c==='"')quoted=true;}}if(depth)throw Error("Unclosed Lean comment");return out;}
 const m=doc(input.manifest),a=doc(input.authority),s=doc(input.selection),g=doc(m.current_dependency_bindings),owner=doc(m.current_owner_qualification),bundle=doc(m.source_bundle),types=doc(m.public_types),rootTargets=doc(input.root_targets),targets=m.build_order,ctx=doc(m.current_consumption_context),pv=doc(input.actual58).providers,official=new Set(["Std","Lean"]);
 for(const [k,p]of Object.entries(input).filter(([,p])=>p?.git_blob))verify(p,"input."+k);
 ck("schemas",m.schema==="P196_ORIGINAL_GUARD35_NATIVE_MANIFEST_V1"&&s.schema==="P196_ORIGINAL_GUARD35_EXACT_SELECTION_V1"&&g.schema==="P196_ORIGINAL_GUARD35_EXACT_DEPENDENCIES_V1");
 ck("authority.disabled",a.status==="DISABLED_REVIEW_REQUIRED"&&a.execution_authorized===false);
 ck("manifest_authority",same(a.manifest,pin(input.manifest))&&same(a.selection,pin(input.selection)));
 ck("selection_exact",same(Object.fromEntries(Object.entries(s).filter(([k])=>!["schema","status"].includes(k))),Object.fromEntries(Object.entries(m).filter(([k])=>!["schema","selection"].includes(k)))));
 const sharedText=read(input.validate.git_blob).match(/    shared=\(([\s\S]*?)\)\n    require/)[1],shared=[...sharedText.matchAll(/"([^"]+)"/g)].map(x=>x[1]);
 for(const k of shared)ck("shared."+k,same(m[k],a[k]));
 const expected=JSON.parse(read(input.validate.git_blob).match(/    expected_counts=(\{[^\n]+\})/)[1]);ck("counts.literal",same(m.counts,expected)&&same(a.counts,expected));
 ck("counts.fixed",targets.length===19&&m.counts.restored_qualified_objects===58&&m.counts.native_qualified_objects===33&&m.counts.external_original_objects===25&&m.counts.restored_object_bytes===38653904&&m.counts.source_bytes===232165&&m.counts.driver_bytes===99038&&m.counts.new_public_types===75&&m.counts.total_source_ordered_axioms===61);
 ck("limits",same(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 const parent=doc(input.parent_manifest);ck("runtime.literal_parent",same(m.runtime,parent.runtime));ck("runtime.fixed",m.runtime.archive.sha256==="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"&&m.runtime.executable.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 for(const k of Object.keys(parent).filter(k=>k.endsWith("_helper")||k.endsWith("_descriptor")||k.endsWith("_retention")||k==="saved_carrier_catalog"||k==="guard23_snapshot"||k.endsWith("_consumption_snapshot")))ck("parent_binding.literal."+k,same(m[k],parent[k]));
 ck("no_replay_authority",a.dependency_cache_rebuild_authorized===false&&a.dependency_cache_source_ids.length===0&&a.source_invocations_per_identity_in_this_run===1&&a.automatic_retry_allowed===false&&a.separate_official_object_checker===false&&["root361_new_full_public_type_credit","restored_provider_compiler_invocations","prior_imported_type_audit_reexecutions","old_archive_downloads","old_original_endpoint_requests","historical_registry_or_ledger_writes","new_external_archive_acquisitions"].every(k=>a[k]===0));
 ck("source_ids",same(targets.map(t=>t.source.git_blob),a.source_ids)&&same(a.source_ids,a.new_guard_source_ids)&&new Set(a.source_ids).size===19&&a.source_ids.every(x=>!ctx.excluded_source_ids.includes(x)));
 ck("fixed_type_order",same(targets.map(t=>t.public_type_count),[5,3,2,2,3,3,6,16,8,3,1,3,3,1,4,4,3,3,2]));
 ck("fixed_audit_order",same(targets.map(t=>t.audits.length),[4,3,2,2,3,3,3,7,7,3,1,3,3,1,4,4,3,3,2]));
 const catalog=doc(m.saved_carrier_catalog),base=doc(m.prior_descriptor),expectedProviders=catalog.rows.map(p=>({...pick(p,["module","source","object","imports","kind"]),transport_kind:"SAVED_GIT_PROVIDER"}));
 for(const n of [25,26,27,28]){const p=doc(m["adopted_guard"+n+"_descriptor"]).provider;expectedProviders.push({...pick(p,["module","source","object","imports","kind"]),transport_kind:"ADOPTED_GUARD"+n+"_RAW_GIT_PROVIDER"});}
 for(const p of doc(m.saved_affine_descriptor).providers)expectedProviders.push({...pick(p,["module","source","object","imports","kind"]),transport_kind:"SEPARATELY_ADMITTED_AFFINE_RAW_GIT_PROVIDER"});
 for(const n of [30,31,32,34])for(const p of doc(m["adopted_guard"+n+"_descriptor"]).providers)expectedProviders.push({...pick(p,["module","source","object","imports","kind"]),transport_kind:"ADOPTED_GUARD"+n+"_RAW_GIT_PROVIDER"});
 ck("providers.exact_descriptor_union",same(g.providers,expectedProviders));
 ck("graph.counts",same(g.counts,{providers:58,native:33,external:25,saved_git_providers:58,first_carrier_providers:0,selected:19,modules:77,missing:0,cycles:0,unnecessary:0}));
 ck("graph.selected",same(g.selected,targets.map(t=>pick(t,["index","module","source","imports"]))));
 ck("owner.schema",owner.schema==="P196_GUARD35_CURRENT_SOURCE_OWNER_QUALIFICATION_V1"&&owner.status==="CURRENT_58_QUALIFIED_PLUS_19_UNCOMPILED_ALL_AFFINE_CARRIERS_AVAILABLE");
 ck("owner.provider_prefix",same(owner.current_owners.slice(0,58).map(r=>pick(r,["module","source","object","imports","kind","transport_kind"])),g.providers));
 ck("owner.selected_suffix",same(owner.current_owners.slice(58).map(r=>pick(r,["module","source","imports"])),targets.map(t=>pick(t,["module","source","imports"]))));
 ck("owner.no_credit",owner.current_owners.slice(0,58).every(r=>r.status==="QUALIFIED_ORIGINAL_SCOPE_COPIED_ONLY"&&r.new_full_type_credit===0)&&owner.current_owners.slice(58).every(r=>r.status==="SELECTED_SOURCE_ONLY_UNCOMPILED"&&r.object===null&&r.new_native_credit===0));
 const seen=new Set(official);for(const [i,r]of g.providers.entries()){const q=pv.find(x=>x.module===r.module);ck("provider."+i+".actual_source_object",!!q&&same(pin(q.source),pin(r.source))&&same(pin(q.object),pin(r.object)));ck("provider."+i+".imports_topology",!!q&&same(q.imports,r.imports)&&!seen.has(r.module)&&r.imports.every(x=>seen.has(x)));seen.add(r.module);}
 ck("bundle.counts",bundle.rows.length===19&&bundle.source_bytes===232165&&bundle.driver_bytes===99038&&types.modules.length===19&&types.rows.length===75&&same(types.counts,{sources:19,source_bytes:232165,driver_bytes:99038,public_types:75,ordered_audits:61}));
 ck("all_type_descriptors",same(m.public_type_audits_by_module,Object.fromEntries(targets.map(t=>[t.module,t.public_type_audit]))));
 for(const [i,t]of targets.entries()){
 const id="target."+i+".",raw=read(t.source.git_blob),driver=t.public_type_audit,d=read(driver.source.git_blob),row=bundle.rows[i],api=doc(t.author_api),peer=doc(t.independent_peer),bind=t.source_authority_binding,db=t.driver_authority,ta=doc(db.api),dp=doc(db.independent_peer),root=rootTargets[i];
 for(const [k,p]of Object.entries({source:t.source,driver:driver.source,API:t.author_api,peer:t.independent_peer,type_API:db.api,driver_peer:db.independent_peer}))verify(p,id+"identity."+k);
 ck(id+"Root_target",root.module===t.module&&same(pin(root.source),pin(t.source))&&same(pin(root.driver),pin(driver.source))&&root.public_types===t.public_type_count&&same(pin(root.API),pin(t.author_api))&&same(pin(root.peer),pin(t.independent_peer)));
 ck(id+"Root_imports_audits",same(root.imports,t.imports)&&same(root.ordered_audits,t.audits));
 ck(id+"bundle",row.index===t.index&&t.index===t.new_subject_index&&t.index===i&&row.role===t.role&&t.role==="new_guard_source"&&row.module===t.module&&same(row.source,t.source)&&row.full_source===raw&&same(row.driver,driver)&&row.full_driver===d);
 ck(id+"source_path",t.relative_source===t.module.replaceAll(".","/")+".lean");
 ck(id+"imports_topology",same(imports(raw),t.imports)&&!seen.has(t.module)&&t.imports.every(x=>seen.has(x)));
 ck(id+"options",same(raw.split("\n").filter(x=>x.startsWith("set_option ")),t.options));
 ck(id+"source_audits",same(names(raw),t.literal_ordered_audits)&&t.literal_ordered_audits.length===t.audits.length&&t.literal_ordered_audits.every((x,j)=>x===t.audits[j]||t.audit_namespace+"."+x===t.audits[j]));
 ck(id+"no_bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(leanCode(raw))&&!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(leanCode(d)));
 ck(id+"source_peer",same(pin(get(api,bind.api_source_path)),pin(t.source))&&same(pin(get(peer,bind.peer_source_path)),pin(t.source))&&peer.status===bind.peer_status);
 if(bind.prior_whole_peer){const hp=bind.prior_whole_peer,h=doc(hp.document);ck(id+"prior_whole_peer",h.status===hp.status&&same(pin(get(h,hp.source_path)),pin(get(peer,bind.delta_prior_source_path)))&&same(pin(get(h,hp.driver_path)),pin(driver.source)));}
 ck(id+"driver_peer",same(pin(get(dp,db.peer_driver_path)),pin(driver.source))&&dp.status===db.peer_status&&same(pin(get(ta,db.api_driver_path)),pin(driver.source))&&(db.api_driver_text_path===null||get(ta,db.api_driver_text_path)===d));
 ck(id+"source_review_record",same(m.source_reviews.subjects[i],{module:t.module,source:t.source,author_api:t.author_api,independent_peer:t.independent_peer,source_authority_binding:bind,driver_authority:db})&&t.status==="FRESH_NEW_SOURCE_UNCOMPILED"&&t.evidence_kind==="LEAN_THEOREM_AND_DEFINITION_SOURCE");
 ck(id+"driver_audits",same(names(d),driver.literal_ordered_audits)&&same(driver.audits,t.audits)&&driver.literal_ordered_audits.length===driver.audits.length&&driver.literal_ordered_audits.every((x,j)=>x===driver.audits[j]||t.audit_namespace+"."+x===driver.audits[j]));
 ck(id+"driver_import_examples",same(imports(d),[t.module])&&driver.relative_source===driver.module.replaceAll(".","/")+".lean"&&(d.match(/^example\b/gm)||[]).length===t.public_type_count);
 const all=get(api,t.type_authority.declarations_path),pred=t.type_authority.public_predicate;let declarations;
 if(pred==="NOT_PRIVATE")declarations=all.filter(x=>!x.private);
 else if(pred==="VISIBILITY_PUBLIC_UPPERCASE"){ck(id+"uppercase_schema",all.every(x=>["PUBLIC","PRIVATE"].includes(x.visibility))&&[0,16].includes(i));declarations=all.filter(x=>x.visibility==="PUBLIC");}
 else{ck(id+"lowercase_schema",pred==="VISIBILITY_PUBLIC");declarations=all.filter(x=>x.visibility==="public");}
 const rows=types.rows.filter(x=>x.source_index===i),tm=types.modules[i];
 ck(id+"type_module",tm.source_index===i&&tm.module===t.module&&tm.namespace===t.audit_namespace&&same(tm.source,t.source)&&same(tm.driver,driver.source)&&same(tm.api,t.author_api)&&same(tm.type_api,db.api)&&same(tm.source_literal_audits,t.literal_ordered_audits)&&same(tm.driver_literal_audits,driver.literal_ordered_audits)&&same(tm.ordered_qualified_audits,t.audits)&&rows.length===declarations.length&&rows.length===tm.public_type_count&&tm.public_type_count===t.public_type_count);
 for(const [j,c]of rows.entries()){
 const dec=declarations[j],typed=get(ta,c.type_contract_path),header=c.complete_source_header,example=c.complete_imported_example,tid=id+"type."+j+".";
 ck(tid+"exact_decl",same(get(api,c.source_declaration_path),dec)&&dec?.[c.source_declaration_text_key]===c.complete_source_declaration&&dec?.[c.source_declaration_name_key]===c.source_declaration_name&&c.complete_source_declaration.startsWith(header)&&raw.includes(c.complete_source_declaration));
 ck(tid+"identities",c.type_index===j&&c.module===t.module&&same(c.source,t.source)&&same(c.driver,driver.source)&&same(c.api,t.author_api)&&same(c.type_api,db.api));
 ck(tid+"full_type",typed?.[c.type_header_key]===header&&(typed?.full_type??typed?.complete_type??typed?.complete_source_type)===c.complete_source_type&&(typed?.qualified_name??typed?.name)===c.qualified_name);
 ck(tid+"exact_spans",raw.slice(c.source_header_start_utf16,c.source_header_end_utf16)===header&&d.slice(c.driver_example_start_utf16,c.driver_example_end_utf16)===example);
 ck(tid+"name_in_example",example.startsWith("example")&&(example.includes(c.qualified_name)||(c.qualified_name===c.namespace+"."+c.source_declaration_name&&example.includes(c.source_declaration_name))));
 ck(tid+"header_hash",same(identity(header),pin(c.source_header_identity)));ck(tid+"example_hash",same(identity(example),pin(c.imported_example_identity)));
 const bound=typed?.imported_example??typed?.complete_imported_example??typed?.full_example??typed?.full_imported_example??("example :\n  ("+(typed?.full_type??typed?.complete_type??typed?.complete_source_type).replaceAll("\n","\n   ")+") :=\n  @"+c.qualified_name);
 ck(tid+"whole_expected_example",example===bound);
 }
 seen.add(t.module);
 }
 const allRows=new Map([...g.providers,...g.selected].map(r=>[r.module,r])),reached=new Set();function visit(n){if(official.has(n)||reached.has(n))return;if(!allRows.has(n))throw Error("Missing import "+n);reached.add(n);for(const dep of allRows.get(n).imports)visit(dep);}for(const t of targets)visit(t.module);
 ck("necessary_whole77",reached.size===77&&allRows.size===77&&[...allRows.keys()].every(x=>reached.has(x)));
 ck("topological_order",same(g.module_order,[...g.providers,...targets].map(x=>x.module)));
 ck("source_driver_sums",targets.reduce((n,t)=>n+t.source.bytes,0)===232165&&targets.reduce((n,t)=>n+t.public_type_audit.source.bytes,0)===99038);
 return {schema:"P196_GUARD35_DISTINCT_INTAKE_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),execution:{source:0,driver:0,provider:0,controller:0,original_endpoint:0}};
}
