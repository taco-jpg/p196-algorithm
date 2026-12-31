function checkGuard13(C,H){
const rows=[],ck=(name,ok,detail=null)=>{rows.push({name,pass:!!ok,detail});if(!ok)throw Error(name);};
const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),j=k=>JSON.parse(C.raw[k]);
for(const[k,r]of Object.entries(C.raw))ck("whole identity "+k,H.equal(H.textPin(r),pin(C.pins[k])));
const m=j("manifest"),a=j("authority"),s=j("selection"),g=j("graph"),t=j("types"),o=j("overlay"),d=j("descriptor"),b=j("batch"),cache=j("cache"),inv=j("inventory"),acc=j("acceptance"),review=j("review");
ck("disabled authority",a.status==="DISABLED_PENDING_ROOT_FREEZE"&&a.execution_authorized===false);
ck("fixed task",m.task===a.task&&s.task===m.task&&m.task==="root494839-original-guard13");
ck("native limits",H.equal(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1})&&H.equal(a.limits,m.limits)&&H.equal(s.limits,m.limits));
for(const k of ["selection","counts","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_reviews","historical_guard10_computational_probe","current_parent_selection_overlay","guard10_restoration","guard11_restoration","guard12_restoration"])ck("authority "+k,H.equal(m[k],a[k]));
for(const k of ["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_bundle","public_types","source_reviews","current_parent_selection_overlay","guard10_restoration","guard11_restoration","guard12_restoration"])ck("selection "+k,H.equal(m[k],s[k]));
ck("43 actual providers",g.providers.length===43&&new Set(g.providers.map(x=>x.module)).size===43);
const actual=cache.restored_rows.concat(cache.verified_new_guard_objects.map(x=>({module:x.module,...x.fresh})));
g.providers.forEach((p,i)=>{ck("actual provider source "+i,H.equal(p.source,actual[i].source));ck("actual provider object "+i,H.equal(p.object,actual[i].object));ck("actual provider module "+i,p.module===actual[i].module);});
ck("copied byte total",g.providers.reduce((n,p)=>n+p.object.bytes,0)===37337464);
ck("root reviewed actual custody",review.counts.findings===0&&review.counts.comparisons===133);
ck("original six qualified",b.results.length===6&&b.results.every(x=>x.status==="PASS"&&x.usable_fresh_object===true)&&b.uninvoked.length===0);
ck("six original fresh objects",cache.verified_new_guard_objects.length===6);
ck("original successful type calls",b.imported_type_audit_results.length===6&&b.imported_type_audit_results.every(x=>x.status==="PASS"));
ck("original source-only calls counted",b.source_compiler_invocations===6&&b.restored_provider_compiler_invocations===0&&b.prior_fresh_objects_copied===37);
ck("original provider/state matching",d.original_run.run_id===b.run_id&&d.original_run.head===b.head&&H.equal(d.batch,C.pins.batch)&&H.equal(d.cache,C.pins.cache));
ck("inventory count and byte roles",inv.counts.raw_files===578&&inv.counts.raw_bytes===4154617&&inv.files.length===578);
const bypath=new Map(inv.files.map(x=>[x.path,x]));
for(const x of C.required){const z=bypath.get(x.path);ck("original member "+x.path,!!z&&z.git_blob===x.pin.git_blob&&z.bytes===x.pin.bytes&&z.sha256===x.pin.sha256);ck("original text read "+x.path,H.equal(H.textPin(C.members[x.pin.git_blob]),pin(x.pin)));}
d.rows.forEach((r,i)=>{const proof=JSON.parse(C.members[r.evidence.receipt.pin.git_blob]),q=JSON.parse(C.members[r.evidence.qualified_receipt.pin.git_blob]),type=JSON.parse(C.members[r.type_evidence.receipt.pin.git_blob]);ck("original six qualified row "+i,H.equal(q,b.results[i]));ck("source receipt "+i,H.equal(q.original,proof));ck("type receipt "+i,H.equal(q.imported_type_audit,type)&&H.equal(type,b.imported_type_audit_results[i]));ck("source/driver/object joins "+i,H.equal(proof.source,r.source)&&H.equal(proof.candidate_object,r.object)&&H.equal(type.source,r.type_descriptor.source));});
ck("retained six type custody",H.equal(m.prior_guard12_public_type_audits.map(x=>x.receipt),b.imported_type_audit_results));
ck("fixed five exact order",H.equal(m.build_order.map(x=>x.source.git_blob),C.expectedSources));
ck("five total bytes/types/audits",m.build_order.length===5&&m.build_order.reduce((n,x)=>n+x.source.bytes,0)===49733&&m.build_order.reduce((n,x)=>n+x.audits.length,0)===41&&m.build_order.reduce((n,x)=>n+x.public_type_count,0)===52);
const known=new Set(g.providers.map(x=>x.module)),selected=new Set(),edges=[],bundle=j("bundle").rows,resolve=(o,path)=>path.reduce((v,k)=>v[k],o);
for(const[xi,x]of m.build_order.entries()){
const raw=C.subjects[xi],driver=C.drivers[xi],api=C.apis[xi],peer=C.peers[xi];
ck("source bytes "+xi,H.equal(H.textPin(raw),pin(x.source)));ck("driver bytes "+xi,H.equal(H.textPin(driver),pin(x.public_type_audit.source)));
ck("full source carrier "+xi,bundle[xi].full_source===raw&&H.equal(bundle[xi].source,x.source));
ck("literal source imports "+xi,H.equal([...raw.matchAll(/^import ([A-Za-z0-9_.]+)/gm)].map(z=>z[1]),x.imports));
ck("options "+xi,H.equal(raw.split("\n").filter(z=>z.startsWith("set_option ")),x.options));
ck("ordered source commands "+xi,H.equal(raw.split("\n").filter(z=>z.startsWith("#print axioms ")),x.literal_ordered_audits));
ck("ordered imported audits "+xi,H.equal([...driver.matchAll(/^#print axioms (.+)$/gm)].map(z=>z[1]),x.audits));
ck("complete public type count "+xi,[...driver.matchAll(/^example\b/gm)].length===x.public_type_count&&t.new_modules[xi].rows.length===x.public_type_count);
ck("source/driver peer status "+xi,peer.status===x.source_authority_binding.peer_status&&peer.status===x.driver_authority.peer_status);
ck("exact source API/peer dictionaries "+xi,H.equal(resolve(api,x.source_authority_binding.api_source_path),x.source)&&H.equal(resolve(peer,x.source_authority_binding.peer_source_path),x.source));
ck("exact driver peer dictionary "+xi,H.equal(resolve(peer,x.driver_authority.peer_driver_path),x.public_type_audit.source));
ck("no bypass or eval "+xi,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(raw+driver));
ck("not an accepted source "+xi,!g.providers.some(p=>p.source.git_blob===x.source.git_blob));
for(const n of x.imports){ck("closed import "+xi+" "+n,known.has(n)||["Std","Lean"].includes(n));edges.push({from:x.module,to:n,kind:selected.has(n)?"EARLIER_SELECTED_NEW_SOURCE":"ACTUAL_QUALIFIED_PROVIDER"});}
known.add(x.module);selected.add(x.module);
}
ck("all seven import edges",H.equal(edges,g.selected_import_edges)&&edges.length===7&&known.size===48);
ck("actual parent overlay",H.equal(o.current_qualified_parents,g.providers.slice(-6))&&H.equal(o.root_accepted_six,d.root_acceptance)&&H.equal(o.original_guard12_batch,d.batch));
ck("new selected dependencies only",H.equal(o.current_selected_dependencies,edges.filter(x=>x.kind==="EARLIER_SELECTED_NEW_SOURCE")));
ck("359 retained types",t.core.rows.length+Object.keys(t).filter(k=>/^prior_guard\d+_passed_modules$/.test(k)).reduce((n,k)=>n+t[k].reduce((a,x)=>a+x.rows.length,0),0)===359);
ck("no previous type/source replay",a.prior_imported_type_audit_reexecutions===0&&a.restored_provider_compiler_invocations===0&&a.dependency_cache_rebuild_authorized===false);
ck("current main exact generation",wholeBlock(C.raw.controller,"def","main").includes('"origin":"ORIGINAL_GUARD13_SOURCE_BUILD"')&&!wholeBlock(C.raw.controller,"def","main").includes('"origin":"ORIGINAL_GUARD12_SOURCE_BUILD"'));
ck("historical helper generation retained",wholeBlock(C.raw.controller,"def","restore_original_guard12_passes").includes('"origin":"ORIGINAL_GUARD12_SOURCE_BUILD"'));
const names=[...C.raw.old_controller.matchAll(/^def (\w+)/gm)].map(x=>x[1]);for(const n of names.filter(n=>!["activation_guard","validate_inputs","main"].includes(n)))ck("literal retained function "+n,wholeBlock(C.raw.controller,"def",n)===wholeBlock(C.raw.old_controller,"def",n));
ck("literal SafeRedirect",wholeBlock(C.raw.controller,"class","SafeRedirect")===wholeBlock(C.raw.old_controller,"class","SafeRedirect"));
const ci=j("controller_inverse");let f=ci.before_text;for(const e of ci.operations){ck("controller forward region "+e.before_start_utf16,f.slice(e.before_start_utf16,e.before_start_utf16+e.before.length)===e.before);f=f.slice(0,e.before_start_utf16)+e.after+f.slice(e.before_start_utf16+e.before.length);}ck("complete forward controller",f===C.raw.controller);for(const e of [...ci.operations].reverse()){ck("controller reverse region "+e.after_start_utf16,f.slice(e.after_start_utf16,e.after_start_utf16+e.after.length)===e.after);f=f.slice(0,e.after_start_utf16)+e.before+f.slice(e.after_start_utf16+e.after.length);}ck("complete reverse controller",f===C.raw.old_controller);
ck("new restore before compiler",C.raw.controller.indexOf("ready,twelfth=restore_original_guard12_passes")<C.raw.controller.indexOf("    lean=install_runtime(m)",C.raw.controller.indexOf("def main():")));
ck("35 functions",([...C.raw.controller.matchAll(/^def (\w+)/gm)]).length===35);
const wp=/^          CONTROLLER_PIN=(.*)$/m.exec(C.raw.workflow);ck("workflow current controller",wp&&H.equal(JSON.parse(wp[1]),C.pins.controller));
ck("controller current manifest",H.equal(JSON.parse(/^MANIFEST_PIN=(.*)$/m.exec(C.raw.controller)[1]),C.pins.manifest));
ck("controller current authority",H.equal(JSON.parse(/^AUTHORITY_PIN=(.*)$/m.exec(C.raw.controller)[1]),C.pins.authority));
ck("disabled controller",C.raw.controller.includes('PLAN_STATUS="DISABLED_PENDING_ROOT_FREEZE"'));
ck("disabled template",j("template").status==="DISABLED_TEMPLATE_NOT_AN_ACTIVATION"&&H.equal(j("template").controller,C.pins.controller)&&H.equal(j("template").workflow,C.pins.workflow));
ck("inherited limits actual invoke",wholeBlock(C.raw.controller,"def","invoke_original_guard")===wholeBlock(C.raw.old_controller,"def","invoke_original_guard")&&wholeBlock(C.raw.controller,"def","import_type_audit")===wholeBlock(C.raw.old_controller,"def","import_type_audit"));
return{schema:"P196_ORIGINAL_GUARD13_AUTHOR_STATIC_CHECKS_V1",status:"PASS",comparisons:rows.length,findings:rows.filter(x=>!x.pass).length,checks:rows,controller_execution:0,source_execution:0,provider_execution:0,original_endpoint_requests:0};
}