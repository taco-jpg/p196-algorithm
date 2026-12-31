function(I,H){
 const rows=[],ck=(name,ok,detail)=>{rows.push({name,ok:!!ok,...(ok||detail===undefined?{}:{detail})});return ok;},eq=(name,a,b)=>ck(name,H.equal(a,b),{actual:a,expected:b});
 const pin3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const W=I.wrappers, J=k=>JSON.parse(W[k].raw), bag={...I.helper_bag,...I.current_bag},doc=p=>JSON.parse(bag[p.git_blob].raw),raw=p=>bag[p.git_blob].raw;
 for(const [name,w]of Object.entries(W))eq("identity."+name,H.textPin(w.raw),pin3(w.pin));
 for(const [sha,w]of Object.entries(I.current_bag)){eq("current_text.identity."+sha,H.textPin(w.raw),pin3(w.pin));eq("current_text.key."+sha,w.pin.git_blob,sha);}
 function inverse(tag,o,before,after){
  eq(tag+".before_text",o.before_text,before.raw);eq(tag+".after_text",o.after_text,after.raw);eq(tag+".before_pin",o.before,pin3(before.pin));eq(tag+".after_pin",o.after,pin3(after.pin));
  let f=before.raw;for(let i=0;i<o.operations.length;i++){let p=o.operations[i];eq(tag+".forward_region."+i,f.slice(p.before_start_utf16,p.before_start_utf16+p.before.length),p.before);f=f.slice(0,p.before_start_utf16)+p.after+f.slice(p.before_start_utf16+p.before.length);}eq(tag+".whole_forward",f,after.raw);
  let r=after.raw;for(let i=o.operations.length-1;i>=0;i--){let p=o.operations[i];eq(tag+".reverse_region."+i,r.slice(p.after_start_utf16,p.after_start_utf16+p.after.length),p.after);r=r.slice(0,p.after_start_utf16)+p.before+r.slice(p.after_start_utf16+p.after.length);}eq(tag+".whole_reverse",r,before.raw);
 }
 inverse("generation",J("inverse"),W.parent,W.controller);
 inverse("origin_correction",J("origin_inverse"),W.held_controller,W.controller);
 eq("origin.operation_count",J("origin_inverse").operations.length,1);
 const origin=J("origin_inverse").operations[0];eq("origin.before",origin.before,'"origin":"ORIGINAL_GUARD12_SOURCE_BUILD"');eq("origin.after",origin.after,'"origin":"ORIGINAL_GUARD13_SOURCE_BUILD"');
 function bodies(s){const a=[...s.matchAll(/^(?:def ([A-Za-z_]\w*)\(|class ([A-Za-z_]\w*)\b|if __name__)/gm)],out={};a.forEach((v,i)=>{if(v[1])out[v[1]]=s.slice(v.index,i+1<a.length?a[i+1].index:s.length).trimEnd();});return out;}
 const old=bodies(W.parent.raw),cur=bodies(W.controller.raw),frz=bodies(W.frozen_controller.raw),changed=["activation_guard","validate_inputs","main"];
 eq("functions.parent_count",Object.keys(old).length,34);eq("functions.current_count",Object.keys(cur).length,35);
 eq("functions.changed",Object.keys(old).filter(k=>old[k]!==cur[k]),changed);
 eq("functions.added",Object.keys(cur).filter(k=>!old[k]),["restore_original_guard12_passes"]);
 for(const name of Object.keys(old).filter(k=>!changed.includes(k)))eq("functions.literal."+name,cur[name],old[name]);
 for(const name of Object.keys(cur))eq("freeze.function."+name,frz[name],cur[name]);
 eq("restorer.embedded_literal",cur.restore_original_guard12_passes,W.helper.raw.trimEnd());
 ck("origin.new_main",cur.main.includes('"origin":"ORIGINAL_GUARD13_SOURCE_BUILD"')&&!cur.main.includes('"origin":"ORIGINAL_GUARD12_SOURCE_BUILD"'));
 ck("origin.original_helper",cur.restore_original_guard12_passes.includes('"ORIGINAL_GUARD12_SOURCE_BUILD"')&&!cur.restore_original_guard12_passes.includes('"ORIGINAL_GUARD13_SOURCE_BUILD"'));
 const clas=s=>s.slice(s.indexOf("class SafeRedirect"),s.indexOf("\ndef ",s.indexOf("class SafeRedirect"))).trimEnd();
 eq("class.SafeRedirect",clas(W.controller.raw),clas(W.parent.raw));eq("failure_tail",W.controller.raw.slice(W.controller.raw.indexOf('if __name__')),W.parent.raw.slice(W.parent.raw.indexOf('if __name__')));
 const m=J("manifest"),a=J("authority"),s=J("selection"),i=J("interface"),template=J("template"),d=J("descriptor"),pm=doc(d.original_manifest),cache=doc(d.cache),batch=doc(d.batch),types=doc(m.public_types),graph=doc(m.current_dependency_bindings),bundle=doc(m.source_bundle),overlay=doc(m.current_parent_selection_overlay);
 eq("manifest.schema",m.schema,"P196_ORIGINAL_GUARD13_NATIVE_MANIFEST_V1");eq("selection.schema",s.schema,"P196_ORIGINAL_GUARD13_EXACT_SELECTION_V1");
 eq("authority.disabled_status",a.status,"DISABLED_PENDING_ROOT_FREEZE");eq("authority.disabled",a.execution_authorized,false);
 const shared=["selection","counts","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_reviews","historical_guard10_computational_probe","current_parent_selection_overlay","guard10_restoration","guard11_restoration","guard12_restoration"];
 for(const k of shared)eq("authority.manifest."+k,a[k],m[k]);
 for(const k of ["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_bundle","public_types","source_reviews","current_parent_selection_overlay","guard10_restoration","guard11_restoration","guard12_restoration"])eq("selection.manifest."+k,s[k],m[k]);
 for(const k of Object.keys(pm).filter(k=>/^prior_|^historical_/.test(k)&&!["historical_guard11_parent_selection_overlay"].includes(k)))if(k in m)eq("historical.manifest."+k,m[k],pm[k]);
 for(const k of ["limits","runtime","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","guard10_restoration","guard11_restoration","historical_guard9_quarantined_public_type_audit","historical_guard10_computational_probe"])eq("parent.manifest."+k,m[k],pm[k]);
 eq("historical.current_parent_manifest",m.historical_guard12_manifest,d.original_manifest);
 eq("historical.parent_overlay",m.historical_guard12_parent_selection_overlay,pm.current_parent_selection_overlay);
 eq("current.restoration",m.guard12_restoration,pin3(W.descriptor.pin));
 eq("limits",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
 const totals={restored_fresh_objects:43,restored_object_bytes:37337464,restored_original_ordered_axioms:404,prior_imported_public_types:359,new_guard_sources:5,source_processes_max:5,new_guard_ordered_axioms:41,total_source_ordered_axioms:41,source_bytes:49733,imported_type_audits_max:5,new_public_types:52,prior_guard12_public_types:36,dependency_cache_sources:0,quarantined_original_objects:0,quarantined_imported_type_audits_max:0,quarantined_proof_source_recompilations:0,bounded_computational_sources:0,bounded_computational_eval_commands:0};
 for(const[k,v]of Object.entries(totals))eq("count."+k,m.counts[k],v);
 for(const[k,v]of Object.entries({dependency_cache_rebuild_authorized:false,source_invocations_per_identity_in_this_run:1,prior_fresh_objects_copied:43,restored_provider_compiler_invocations:0,historical_objects_copied:0,historical_registry_or_ledger_writes:0,automatic_retry_allowed:false,separate_official_object_checker:false,prior_imported_type_audit_reexecutions:0,quarantined_proof_source_recompilations:0}))eq("authority.scope."+k,a[k],v);
 eq("authority.source_ids",a.source_ids,m.build_order.map(x=>x.source.git_blob));eq("authority.new_source_ids",a.new_guard_source_ids,a.source_ids);eq("authority.no_dependency_ids",a.dependency_cache_source_ids,[]);
 eq("counts.source_sum",m.build_order.reduce((n,t)=>n+t.source.bytes,0),49733);eq("counts.audit_sum",m.build_order.reduce((n,t)=>n+t.audits.length,0),41);eq("counts.type_sum",m.build_order.reduce((n,t)=>n+t.public_type_count,0),52);
 const expectedProviders=[...cache.restored_rows.map(x=>({module:x.module,source:x.source,object:x.object,status:"PASS_COPIED_NO_REENTRY"})),...cache.verified_new_guard_objects.map(x=>({module:x.module,source:x.fresh.source,object:x.fresh.object,status:"PASS_COPIED_NO_REENTRY"}))];
 eq("graph.providers_identity_exact",graph.providers.map(({module,source,object})=>({module,source,object})),expectedProviders.map(({module,source,object})=>({module,source,object})));eq("graph.prior37_literal",graph.providers.slice(0,37),J("old_graph").providers);eq("graph.new6_literal",graph.providers.slice(37),overlay.current_qualified_parents);eq("graph.object_bytes",graph.providers.reduce((n,x)=>n+x.object.bytes,0),37337464);
 eq("graph.unique_modules",new Set(graph.providers.map(x=>x.module)).size,43);eq("graph.no_quarantine",graph.quarantined,[]);
 for(let n=0;n<43;n++){eq("graph.provider.source."+n,graph.providers[n].source,expectedProviders[n].source);eq("graph.provider.object."+n,graph.providers[n].object,expectedProviders[n].object);}
 const consumed=doc(m.current_consumption_context).consumed_source_ids;eq("ledger.count",consumed.length,803);eq("ledger.unique",new Set(consumed).size,803);
 const entered=new Set(consumed.concat(pm.build_order.map(x=>x.source.git_blob)));const seen=new Set(graph.providers.map(x=>x.module)),providerSources=new Set(graph.providers.map(x=>x.source.git_blob)),edges=[];
 eq("selection.subjects",m.build_order.length,5);eq("bundle.rows",bundle.rows.length,5);eq("types.rows",types.new_modules.map(x=>x.rows.length),[4,8,5,16,19]);eq("types.drivers",types.drivers,m.new_source_public_type_audits);
 for(let n=0;n<m.build_order.length;n++){
  const t=m.build_order[n],src=raw(t.source),driver=raw(t.public_type_audit.source),api=doc(t.author_api),peer=doc(t.independent_peer),at=(x,p)=>p.reduce((v,k)=>v[k],x),bind=t.source_authority_binding,review=m.source_reviews.subjects[n],tm=types.new_modules[n];
  eq("target.index."+n,t.index,n);eq("target.new_index."+n,t.new_subject_index,n);eq("target.relative_source."+n,t.relative_source,t.module.replaceAll(".","/")+".lean");
  ck("target.not_consumed."+n,!entered.has(t.source.git_blob));ck("target.not_provider."+n,!providerSources.has(t.source.git_blob));ck("target.unique_module."+n,!seen.has(t.module));
  eq("target.source_pin."+n,H.textPin(src),pin3(t.source));eq("target.source_bundle."+n,bundle.rows[n],{module:t.module,source:t.source,role:t.role,full_source:src});
  eq("target.imports."+n,src.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim()),t.imports);
  eq("target.options."+n,src.split("\n").filter(x=>x.startsWith("set_option ")),t.options);
  eq("target.audit_lines."+n,src.split("\n").filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits);
  eq("target.api_source."+n,at(api,bind.api_source_path),t.source);eq("target.peer_source."+n,at(peer,bind.peer_source_path),t.source);eq("target.peer_status."+n,peer.status,bind.peer_status);
  eq("target.review_binding."+n,review,{module:t.module,source:t.source,author_api:t.author_api,independent_peer:t.independent_peer,source_authority_binding:bind});
  eq("target.driver_peer."+n,at(doc(t.driver_authority.independent_peer),t.driver_authority.peer_driver_path),t.public_type_audit.source);
  eq("target.driver_peer_status."+n,doc(t.driver_authority.independent_peer).status,t.driver_authority.peer_status);
  eq("target.role."+n,t.role,"new_guard_source");eq("target.partition."+n,t.partition,"new_original_target_source");eq("target.status."+n,t.status,"FRESH_NEW_SOURCE_UNCOMPILED");eq("target.evidence_kind."+n,t.evidence_kind,"LEAN_THEOREM_AND_DEFINITION_SOURCE");
  for(const importName of t.imports){ck("target.ordered_import."+n+"."+importName,seen.has(importName));edges.push({from:t.module,to:importName,kind:graph.providers.some(p=>p.module===importName)?"ACTUAL_QUALIFIED_PROVIDER":"EARLIER_SELECTED_NEW_SOURCE"});}
  eq("types.module."+n,tm.module,t.module);eq("types.source."+n,tm.source,t.source);eq("types.descriptor."+n,t.public_type_audit,m.new_source_public_type_audits[n]);eq("types.map."+n,m.public_type_audits_by_module[t.module],t.public_type_audit);
  eq("types.driver_pin."+n,H.textPin(driver),pin3(t.public_type_audit.source));eq("types.driver_count."+n,[...driver.matchAll(/^example\b/gm)].length,t.public_type_count);eq("types.driver_audits."+n,driver.split("\n").filter(x=>x.startsWith("#print axioms ")),t.audits.map(x=>"#print axioms "+x));
  ck("types.noncomputable."+n,driver.includes("noncomputable section"));ck("types.no_bypass."+n,!/\b(sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(driver));ck("source.no_bypass."+n,!/\b(sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(src));
  for(let r=0;r<tm.rows.length;r++){
   const row=tm.rows[r],ad=row.author_declaration,head=ad.header||ad.full_header,whole=ad.complete_declaration||ad.full_declaration||ad.whole_declaration,start=ad.source_start_utf16??ad.start_utf16??ad.start,end=ad.source_end_utf16??ad.end_utf16??ad.end,label=n+"."+r;
   eq("type_row.module."+label,row.module,t.module);eq("type_row.kind."+label,row.kind,ad.kind);
   eq("type_row.name."+label,row.name,ad.qualified_name||ad.name);ck("type_row.example_literal."+label,driver.includes(row.example));
   ck("type_row.header_literal."+label,typeof head==="string"&&src.includes(head));ck("type_row.declaration_literal."+label,typeof whole==="string"&&src.includes(whole));
   eq("type_row.exact_start."+label,row.source_start_utf16,start);eq("type_row.position."+label,src.slice(start,end),whole);
   ck("type_row.author_api."+label,JSON.stringify(api).includes(JSON.stringify(ad)));
   if(ad.header_identity||ad.header_pin)eq("type_row.header_pin."+label,H.textPin(head),pin3(ad.header_identity||ad.header_pin));
   if(ad.declaration_identity||ad.declaration_pin)eq("type_row.declaration_pin."+label,H.textPin(whole),pin3(ad.declaration_identity||ad.declaration_pin));
  }
  seen.add(t.module);
 }
 eq("graph.all_edges",graph.selected_import_edges,edges);eq("overlay.selected_edges",overlay.current_selected_dependencies,edges.filter(x=>x.kind==="EARLIER_SELECTED_NEW_SOURCE"));
 eq("graph.counts",graph.counts,{providers:43,selected:5,modules:48,selected_import_edges:7,missing:0,cycles:0});
 eq("overlay.parent_manifest",overlay.original_guard12_manifest,d.original_manifest);eq("overlay.parent_batch",overlay.original_guard12_batch,d.batch);eq("overlay.parent_cache",overlay.original_guard12_cache,d.cache);
 for(let n=0;n<6;n++){const p=overlay.current_qualified_parents[n],r=d.rows[n];eq("overlay.parent_source."+n,p.source,r.source);eq("overlay.parent_object."+n,p.object,r.object);eq("overlay.parent_receipt."+n,p.receipt,r.evidence.receipt.pin);eq("overlay.parent_type_receipt."+n,p.imported_type_receipt,r.type_evidence.receipt.pin);eq("overlay.parent_admission."+n,p.admission,d.root_acceptance);}
 eq("prior12.types_evidence",m.prior_guard12_public_type_audits.map(x=>x.receipt),batch.imported_type_audit_results);
 const so=J("safe_overlay"),orig=W.safe_original_api.raw,resolved=raw(overlay.safe_pair_resolved_api),op=so.exact_text_inverse;
 eq("safe_overlay.before",orig.slice(op.before_start_utf16,op.before_start_utf16+op.before.length),op.before);
 eq("safe_overlay.forward",orig.slice(0,op.before_start_utf16)+op.after+orig.slice(op.before_start_utf16+op.before.length),resolved);
 eq("safe_overlay.reverse",resolved.slice(0,op.after_start_utf16)+op.before+resolved.slice(op.after_start_utf16+op.after.length),orig);
 eq("safe_overlay.pin",overlay.safe_pair_metadata_overlay,pin3(W.safe_overlay.pin));eq("safe_overlay.materialized",so.predicted_resolved_api,overlay.safe_pair_resolved_api);
 const fi=J("freeze_inverse");eq("freeze.count",fi.assignments.length,5);eq("freeze.interface",fi.interface,pin3(W.interface.pin));eq("freeze.manifest",fi.manifest,pin3(W.manifest.pin));eq("freeze.selection",fi.selection,pin3(W.selection.pin));
 for(const name of ["authority","controller","workflow"]){eq("freeze.before_text."+name,fi.before[name+"_text"],W[name].raw);eq("freeze.before_pin."+name,fi.before[name],pin3(W[name].pin));eq("freeze.after_text."+name,fi.after[name+"_text"],W["frozen_"+name].raw);eq("freeze.after_pin."+name,fi.after[name],pin3(W["frozen_"+name].pin));}
 let fa=JSON.parse(W.authority.raw);for(const op of fi.assignments.filter(x=>x.file==="authority")){eq("freeze.authority_before."+op.path.join("."),fa[op.path[0]],op.before);fa[op.path[0]]=op.after;}
 eq("freeze.authority_exact",fa,J("frozen_authority"));
 for(const name of ["controller","workflow"]){let x=W[name].raw;for(const op of fi.assignments.filter(x=>x.file===name)){eq("freeze.literal_occurrences."+name+"."+op.before.split("=")[0],x.split(op.before).length-1,1);x=x.replace(op.before,op.after);}eq("freeze.forward."+name,x,W["frozen_"+name].raw);for(const op of fi.assignments.filter(x=>x.file===name).reverse())x=x.replace(op.after,op.before);eq("freeze.reverse."+name,x,W[name].raw);}
 eq("freeze.authority_status",fa.status,"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE");eq("freeze.authorized",fa.execution_authorized,true);
 eq("interface.controller",i.controller,pin3(W.controller.pin));eq("interface.authority",i.authority,pin3(W.authority.pin));eq("interface.workflow",i.workflow,pin3(W.workflow.pin));eq("interface.manifest",i.manifest,pin3(W.manifest.pin));eq("interface.selection",i.selection,pin3(W.selection.pin));eq("interface.counts",i.counts,m.counts);
 eq("interface.freeze_count",i.root_freeze.exact_assignment_count,5);eq("interface.freeze_authority",i.root_freeze.authority_assignments,fi.assignments.filter(x=>x.file==="authority").map(({file,...x})=>x));
 for(const name of ["controller","authority","manifest","selection","workflow"])eq("template."+name,template[name],i[name]);
 ck("template.disabled",template.status.includes("DISABLED"));ck("template.no_stage",typeof template.stage_commit==="string"&& !/^[0-9a-f]{40}$/.test(template.stage_commit));
 ck("freeze.main_origin",frz.main.includes('"origin":"ORIGINAL_GUARD13_SOURCE_BUILD"'));
 return {schema:"P196_ORIGINAL_GUARD13_INDEPENDENT_CURRENT_CHECKS_V1",counts:{comparisons:rows.length,passed:rows.filter(x=>x.ok).length,findings:rows.filter(x=>!x.ok).length},checks:rows,execution:{controller:0,helper:0,lean:0,provider:0,original_endpoint:0}};
}
