function checkGuard32(T,H,codec){
 const checks=[],findings=[];
 const eq=(id,a,b)=>{const pass=H.equal(a,b);checks.push({id,pass});if(!pass)findings.push({id,expected:b,actual:a});};
 const ok=(id,value)=>eq(id,!!value,true);
 const J=k=>JSON.parse(T[k]),pin3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const m=J("manifest"),s=J("selection"),a=J("authority"),b=J("bundle"),ty=J("types"),g=J("graph"),o=J("owner"),iface=J("interface");
 const bm=J("base_manifest"),bb=J("base_bundle"),bt=J("base_types"),bg=J("base_graph"),bo=J("base_owner");
 const context=J("context"),adoption=J("adoption"),batch=J("batch"),inv=J("inventory"),custody=J("custody"),root=J("root_targets");
 const cp=J("copy_descriptor"),ci=J("copy_interface"),targets=m.build_order;
 const counts={restored_qualified_objects:50,native_qualified_objects:25,external_original_objects:25,restored_object_bytes:35332896,native_object_bytes:25439560,external_object_bytes:9893336,saved_git_objects:50,saved_git_object_bytes:35332896,saved_git_payload_bytes:26033273,first_carrier_objects:0,first_carrier_object_bytes:0,new_external_archive_acquisitions:0,external_new_full_public_type_credit:0,dependency_cache_sources:0,new_guard_sources:17,source_processes_max:17,source_bytes:224038,total_source_ordered_axioms:67,new_public_types:89,imported_type_audits_max:17,driver_bytes:89173,bounded_computational_sources:0,quarantined_objects:0,quarantined_type_audits:0,old_source_or_type_replays:0};
 eq("manifest.schema",m.schema,"P196_ORIGINAL_GUARD32_NATIVE_MANIFEST_V1");eq("authority.schema",a.schema,"P196_ORIGINAL_GUARD_FRESH_CACHE_AUTHORITY_V1");
 eq("authority.disabled",[a.status,a.execution_authorized],["DISABLED_REVIEW_REQUIRED",false]);eq("manifest.counts",m.counts,counts);
 eq("authority.counts",a.counts,counts);eq("interface.counts",iface.counts,counts);
 eq("selection.whole",Object.fromEntries(Object.entries(s).filter(([k])=>!["schema","status"].includes(k))),Object.fromEntries(Object.entries(m).filter(([k])=>!["schema","selection"].includes(k))));
 eq("selection.schema",s.schema,"P196_ORIGINAL_GUARD32_EXACT_SELECTION_V1");eq("selection.status",s.status,"FIXED_SEVENTEEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY");
 eq("manifest.selection",m.selection,H.textPin(T.selection));eq("authority.manifest",a.manifest,H.textPin(T.manifest));
 for(const k of Object.keys(a))if(Object.hasOwn(m,k)&&k!=="schema")eq("shared."+k,a[k],m[k]);
 eq("source.totals",[targets.length,targets.reduce((n,t)=>n+t.source.bytes,0),targets.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),targets.reduce((n,t)=>n+t.public_type_count,0),targets.reduce((n,t)=>n+t.audits.length,0)],[17,224038,89173,89,67]);
 eq("source.unique",new Set(targets.map(t=>t.source.git_blob)).size,17);eq("module.unique",new Set(targets.map(t=>t.module)).size,17);
 eq("authority.ids",a.source_ids,targets.map(t=>t.source.git_blob));eq("authority.newids",a.new_guard_source_ids,a.source_ids);
 eq("context.pin",m.current_consumption_context,H.textPin(T.context));eq("context.count",context.count,947);
 eq("context.prior",context.prior_context,bm.current_consumption_context);eq("context.prior_count",context.prior_count,945);
 eq("context.entered",context.entered_guard31,adoption.consumed);eq("context.entered_count",context.entered_guard31_count,2);
 eq("context.uninvoked",context.guard31_uninvoked,adoption.uninvoked);eq("context.uninvoked_count",context.guard31_uninvoked.length,12);
 eq("context.sorted",context.excluded_source_ids,[...J("previous_context").excluded_source_ids,...context.entered_guard31.map(r=>r.source.git_blob)].sort());
 eq("context.unique",new Set(context.excluded_source_ids).size,947);eq("target.exclusion",targets.filter(t=>context.excluded_source_ids.includes(t.source.git_blob)),[]);
 eq("adoption.status",adoption.status,"VERIFIED_ORIGINAL_PARTITION_ONE_SOURCE_AND_TYPE_ADMISSION");eq("adoption.findings",adoption.findings,[]);
 eq("adoption.admitted",adoption.source_and_type_admissions.map(r=>r.index),[0]);eq("batch.entered",batch.results.map(r=>r.index),[0,1]);
 eq("batch.status",batch.results.map(r=>r.status),["PASS","REJECTED"]);eq("batch.types",batch.imported_type_audit_results.map(r=>r.status),["PASS"]);
 eq("batch.uninvoked",batch.uninvoked.map(r=>r.index),Array.from({length:12},(_,i)=>i+2));
 eq("adoption.custody",adoption.custody,H.textPin(T.custody));eq("custody.inventory",custody.inventory,H.textPin(T.inventory));
 eq("custody.actual_run",[custody.run_id,custody.activation_commit],[batch.run_id,batch.head]);
 const members=new Map(inv.files.map(r=>[r.path,r.pin]));
 eq("inventory.batch",members.get("control_evidence/BATCH_RECEIPT.json"),H.textPin(T.batch));
 for(const [key,p] of Object.entries(ci.manifest_bindings))eq("copy.manifest."+key,m[key],p);
 eq("copy.unchanged_helper",T.controller.includes(T.copy_helper),true);
 eq("copy.result.scope",ci.result.expected.original_qualification_scope_unchanged,true);
 eq("copy.result.zero",[ci.result.expected.new_source_provider_or_type_invocations,ci.result.expected.new_external_archive_acquisitions],[0,0]);
 eq("copy.original31",cp.authorities.adoption,H.textPin(T.adoption));eq("copy.newprovider.count",cp.providers.length,1);
 eq("copy.newprovider.object",cp.providers[0].object,adoption.source_and_type_admissions[0].object);
 eq("providers.old49",g.providers.slice(0,49),bg.providers);eq("providers.total",g.providers.length,50);
 eq("providers.bytes",g.providers.reduce((n,r)=>n+r.object.bytes,0),35332896);
 eq("providers.native",g.providers.filter(r=>r.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS").length,25);
 eq("providers.external",g.providers.filter(r=>r.kind==="ROOT361_ORIGINAL_NAMED_AUDITS").length,25);
 const p=cp.providers[0];
 eq("providers.new",{...Object.fromEntries(["module","source","object","imports","kind"].map(k=>[k,p[k]])),transport_kind:"ADOPTED_GUARD31_RAW_GIT_PROVIDER"},g.providers[49]);
 eq("owner.old49",o.current_owners.slice(0,49),bo.current_owners.slice(0,49));
 eq("owner.total",o.current_owners.length,67);eq("owner.qualified",o.current_owners.slice(0,50).every(r=>r.status==="QUALIFIED_ORIGINAL_SCOPE_COPIED_ONLY"&&r.new_full_type_credit===0),true);
 eq("owner.pending",o.current_owners.slice(50).every(r=>r.status==="SELECTED_SOURCE_ONLY_UNCOMPILED"&&r.object===null&&r.new_native_credit===0),true);
 eq("graph.selected",g.selected,targets.map(t=>Object.fromEntries(["index","module","source","imports"].map(k=>[k,t[k]]))));
 const seen=new Set(["Std","Lean"]),all=[...g.providers,...g.selected],by=new Map(all.map(r=>[r.module,r]));
 for(const r of all){ok("topology."+r.module,!seen.has(r.module)&&r.imports.every(n=>seen.has(n)));seen.add(r.module);}
 const required=new Set();function visit(n){if(n==="Std"||n==="Lean"||required.has(n))return;const r=by.get(n);if(!r){findings.push({id:"missing."+n});return;}required.add(n);r.imports.forEach(visit);}targets.forEach(t=>visit(t.module));
 eq("graph.necessary",required.size,67);eq("graph.order",g.module_order,all.map(r=>r.module));
 eq("graph.counts",g.counts,{providers:50,native:25,external:25,saved_git_providers:50,first_carrier_providers:0,selected:17,modules:67,missing:0,cycles:0,unnecessary:0});
 eq("bundle.count",b.rows.length,17);eq("types.count",ty.rows.length,89);eq("type.modules",ty.modules.length,17);
 eq("types.counts",ty.counts,{sources:17,source_bytes:224038,driver_bytes:89173,public_types:89,ordered_audits:67});
 for(let i=0;i<targets.length;i++){
  const t=targets[i],br=b.rows[i],tm=ty.modules[i],source=br.full_source,driver=br.full_driver,rows=ty.rows.filter(r=>r.source_index===i);
  eq("target.index."+i,[t.index,t.new_subject_index,br.index,tm.source_index],[i,i,i,i]);
  eq("source.pin."+i,H.textPin(source),t.source);eq("driver.pin."+i,H.textPin(driver),t.public_type_audit.source);eq("driver.bundle."+i,br.driver,t.public_type_audit);
  eq("source.imports."+i,[...source.matchAll(/^import (.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/)),t.imports);
  eq("source.options."+i,source.split("\n").filter(x=>x.startsWith("set_option ")),t.options);
  eq("source.audits."+i,[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.literal_ordered_audits);
  eq("driver.audits."+i,[...driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.public_type_audit.literal_ordered_audits);
  ok("audit.strings."+i,t.audits.every(x=>typeof x==="string"));
  eq("audit.module."+i,tm.ordered_qualified_audits,t.audits);eq("audit.driver."+i,t.public_type_audit.audits,t.audits);
  eq("audit.manifest."+i,m.public_type_audits_by_module[t.module],t.public_type_audit);
  eq("examples.count."+i,[...driver.matchAll(/^example\b/gm)].length,t.public_type_count);eq("row.count."+i,rows.length,t.public_type_count);
  eq("review.subject."+i,m.source_reviews.subjects[i],Object.fromEntries(["module","source","author_api","independent_peer","source_authority_binding","driver_authority"].map(k=>[k,t[k]])));
  const rr=root.current[i];eq("root.source."+i,rr.source,t.source);eq("root.driver."+i,rr.driver,t.public_type_audit.source);eq("root.imports."+i,rr.imports,t.imports);eq("root.audits."+i,rr.ordered_audits,t.audits);eq("root.types."+i,rr.public_types,t.public_type_count);
  for(const r of rows){
   const id=i+"."+r.type_index;
   eq("type.owner."+id,[r.source,r.driver,r.api,r.type_api],[t.source,t.public_type_audit.source,t.author_api,t.driver_authority.api]);
   eq("type.header.span."+id,source.slice(r.source_header_start_utf16,r.source_header_end_utf16),r.complete_source_header);
   eq("type.header.pin."+id,H.textPin(r.complete_source_header),r.source_header_identity);
   ok("type.declaration."+id,source.includes(r.complete_source_declaration)&&r.complete_source_declaration.startsWith(r.complete_source_header));
   eq("type.example.span."+id,driver.slice(r.driver_example_start_utf16,r.driver_example_end_utf16),r.complete_imported_example);
   eq("type.example.pin."+id,H.textPin(r.complete_imported_example),r.imported_example_identity);
  }
 }
 for(let i=1;i<=12;i++){
  const old=i+1;eq("uninvoked.source."+i,targets[i].source,bm.build_order[old].source);
  eq("uninvoked.driver."+i,targets[i].public_type_audit,bm.build_order[old].public_type_audit);
  eq("uninvoked.sourcebytes."+i,b.rows[i].full_source,bb.rows[old].full_source);eq("uninvoked.driverbytes."+i,b.rows[i].full_driver,bb.rows[old].full_driver);
  eq("uninvoked.types."+i,ty.rows.filter(r=>r.source_index===i).map(r=>({...r,source_index:old})),bt.rows.filter(r=>r.source_index===old));
  eq("uninvoked.record."+i,context.guard31_uninvoked[i-1].source,targets[i].source);
 }
 for(const [label,index] of [["lineage",0],["rank",13],["forward",14],["positive",15],["descent",16]]){
  const api=J(label+"_api"),peer=J(label+"_peer"),t=targets[index],decls=api.own_declarations.filter(x=>x.visibility==="public");
  eq("new.api.source."+label,pin3(api.subject.source),t.source);eq("new.peer.source."+label,pin3(peer.subject.source),t.source);eq("new.peer.status."+label,peer.status,t.source_authority_binding.peer_status);
  eq("new.api.driver."+label,pin3(api.subject.driver),t.public_type_audit.source);eq("new.peer.driver."+label,pin3(peer.subject.driver),t.public_type_audit.source);
  eq("new.driver.text."+label,api.complete_public_type_driver.whole_utf8??api.complete_public_type_driver.text,b.rows[index].full_driver);
  eq("new.declaration.count."+label,decls.length,t.public_type_count);
  const rows=ty.rows.filter(r=>r.source_index===index);
  for(let j=0;j<rows.length;j++){const r=rows[j],at=p=>p.reduce((v,k)=>v[k],api),d=at(r.source_declaration_path),typed=at(r.type_contract_path);
   eq("new.declaration."+label+"."+j,d.full_declaration,r.complete_source_declaration);eq("new.header."+label+"."+j,typed[r.type_header_key],r.complete_source_header);
   eq("new.type."+label+"."+j,typed.full_type??typed.complete_type??typed.complete_source_type,r.complete_source_type);
   eq("new.example."+label+"."+j,typed.full_imported_example??typed.complete_imported_example??typed.full_example??typed.imported_example,r.complete_imported_example);
  }
 }
 function functionBody(text,name){const start=text.indexOf("def "+name+"(");if(start<0)return null;let end=text.indexOf("\ndef ",start+1);if(end<0)end=text.length;return text.slice(start,end).trimEnd();}
 for(const name of ["require","sha","blobsha","check","save","strings","transport_event","request","download","imports_of","install_runtime","audits","emit_cloud_files","api_json","get_blob","content_at","select_path","restore_saved38","restore_adopted_guard25","restore_adopted_guard26","restore_adopted_guard27","restore_adopted_guard28","restore_saved_affine","restore_adopted_guard30","invoke_original_guard","import_type_audit","install_fresh_object"]){
  eq("literal.function."+name,functionBody(T.controller,name),functionBody(T.base_controller,name));
 }
 const sourceLoop=x=>x.slice(x.indexOf("    results=[];uninvoked=[];type_results=[]"),x.indexOf("    dependency_calls="));
 eq("literal.source_type_loop",sourceLoop(T.main),sourceLoop(T.base_main).replaceAll("ORIGINAL_GUARD31_SOURCE_BUILD","ORIGINAL_GUARD32_SOURCE_BUILD"));
 const typeGate=x=>x.slice(x.indexOf("    for i,t in enumerate(targets):"),x.indexOf("    all_rows="));
 eq("literal.complete_type_gate",typeGate(T.validate),typeGate(T.base_validate));
 ok("disabled.controller",T.controller.includes('PLAN_STATUS="DISABLED_REVIEW_REQUIRED"'));ok("authority.guard",T.controller.includes('a["schema"]=="P196_ORIGINAL_GUARD_FRESH_CACHE_AUTHORITY_V1"'));
 for(const text of [T.controller,T.workflow])ok("current.temp."+checks.length,text.includes('"original-guard32-ACTIVATE.json"'));
 ok("uppercase.stage",T.controller.includes('CHECKPOINT_ROOT+"/CONTROLLER.py"'));ok("single.main.branch",T.workflow.includes("branches: [main]"));
 ok("workflow.exact.controller",T.workflow.includes("CONTROLLER_PIN="+JSON.stringify(H.textPin(T.controller))));
 ok("controller.exact.manifest",T.controller.includes("MANIFEST_PIN="+JSON.stringify(H.textPin(T.manifest))));
 ok("controller.exact.authority",T.controller.includes("AUTHORITY_PIN="+JSON.stringify(H.textPin(T.authority))));
 ok("validate.exact.counts",T.validate.includes("expected_counts="+JSON.stringify(counts)));
 ok("main.saved50",T.main.includes("adopted31=restore_adopted_guard31(m,imports,ready,restored)"));
 ok("main.newschema",T.main.includes('"P196_ORIGINAL_GUARD32_COMPLETE_BATCH_V1"')&&T.main.includes('"P196_ORIGINAL_GUARD32_FRESH_CACHE_V1"'));
 ok("finalizer.full.newcopy",T.finalizer.includes('"adopted_guard31_saved_objects":adopted31')&&T.finalizer.includes('adopted31 is not None and adopted31["complete"]'));
 ok("finalizer.old38",T.finalizer.includes('"scope":"PRIOR38_PROVIDER_PAYLOADS_ONLY"'));
 eq("interface.result.expected",iface.actual_result_contract.added31_result,ci.result.expected);
 eq("interface.omissions",[iface.actual_result_contract.omitted_prior_payloads,iface.actual_result_contract.omitted_prior_payload_bytes],[38,20377817]);
 eq("interface.emitted",[iface.actual_result_contract.fully_emitted_saved_objects,iface.actual_result_contract.fully_emitted_saved_object_bytes],[12,5655456]);
 const apply=codec.applyDelta;
 for(const label of ["manifest","selection","authority","bundle","types","graph","owner"]){
  const d=J(label+"_data_inverse"),before=T["base_"+label],after=T[label];
  eq("data.inverse.before."+label,H.textPin(before),d.before);eq("data.inverse.after."+label,H.textPin(after),d.after);
  eq("data.inverse.forward."+label,JSON.stringify(apply(JSON.parse(before),d.patch),null,2)+"\n",after);
  eq("data.inverse.reverse."+label,JSON.stringify(apply(JSON.parse(after),d.patch,true),null,2)+"\n",before);
 }
 for(const label of ["validate","main","finalizer","controller","workflow"]){
  const d=J(label+"_inverse");let f=d.whole_before_utf8,r=d.whole_after_utf8;
  for(const e of d.regions){eq("text.forward.region."+label+"."+checks.length,f.slice(e.start_utf16,e.start_utf16+e.before.length),e.before);f=f.slice(0,e.start_utf16)+e.after+f.slice(e.start_utf16+e.before.length);}
  for(const e of [...d.regions].reverse()){eq("text.reverse.region."+label+"."+checks.length,r.slice(e.start_utf16,e.start_utf16+e.after.length),e.after);r=r.slice(0,e.start_utf16)+e.before+r.slice(e.start_utf16+e.after.length);}
  eq("text.forward.whole."+label,f,T[label]);eq("text.reverse.whole."+label,r,T["base_"+label]);
  eq("text.before.pin."+label,H.textPin(T["base_"+label]),d.before);eq("text.after.pin."+label,H.textPin(T[label]),d.after);
 }
 return {schema:"P196_GUARD32_AUTHOR_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",comparisons:checks.length,findings,checks,execution:{controller:0,source:0,provider:0,type:0,original_endpoints:0,archives:0,refs:0}};
}
