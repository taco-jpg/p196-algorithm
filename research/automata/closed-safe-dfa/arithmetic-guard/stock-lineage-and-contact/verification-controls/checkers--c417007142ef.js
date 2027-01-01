// Pure static Guard34 peer predicates. No network, filesystem, controller, Lean, or workflow execution.
// hash is the pinned helper textPin; canonical is the pinned helper canonical.

export const checkTextDelta = function(x,hash,canonical){
 const out=[],eq=(a,b)=>canonical(a)===canonical(b),pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const add=(name,pass,detail)=>out.push({name,pass:!!pass,...(!pass?{detail}:{})});
 for(const [name,inv] of Object.entries(x.inverses)){
  const before=x.before[name],after=x.after[name];add(name+".before_whole",before===inv.before_utf8);add(name+".after_whole",after===inv.after_utf8);
  add(name+".before_hash",pinEq(hash(before),inv.before));add(name+".after_hash",pinEq(hash(after),inv.after));
  let cur=before;
  for(let j=0;j<inv.regions.length;j++){const r=inv.regions[j],at=r.start_utf16;add(name+".forward_region."+j,cur.slice(at,at+r.before.length)===r.before);cur=cur.slice(0,at)+r.after+cur.slice(at+r.before.length);}
  add(name+".forward_complete",cur===after);
  for(let j=inv.regions.length-1;j>=0;j--){const r=inv.regions[j],at=r.start_utf16;add(name+".reverse_region."+j,cur.slice(at,at+r.after.length)===r.after);cur=cur.slice(0,at)+r.before+cur.slice(at+r.after.length);}
  add(name+".reverse_complete",cur===before);
 }
 for(const name of ["validate","main","finalizer"]){add("placement."+name,x.after.controller.split(x.after[name]).length===2&&x.before.controller.split(x.before[name]).length===2);}
 const normalizeMain=s=>s.replaceAll("guard34","guard33").replaceAll("GUARD34","GUARD33").replaceAll('        "guard33_consumption_snapshot":m["guard33_consumption_snapshot"],\n',"");
 add("main.only_namespace_and_snapshot",normalizeMain(x.after.main)===x.before.main);
 add("main.failure_tail_literal",x.after.main.slice(x.after.main.indexOf('if __name__=="__main__":'))===x.before.main.slice(x.before.main.indexOf('if __name__=="__main__":')));
 add("finalizer.only_inventory_schema",x.after.finalizer.replace("P196_GUARD34_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1","P196_GUARD33_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1")===x.before.finalizer);
 const declared=x.inverses.controller.regions.filter(r=>r.label.startsWith("complete current")||r.label.startsWith("current retention")||r.label.startsWith("current namespace"));
 add("controller.three_complete_components",declared.length===3&&declared[0].after===x.after.validate&&declared[1].after===x.after.finalizer&&declared[2].after===x.after.main);
 const fnNames=s=>[...s.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)].map(m=>m[1]);
 add("controller.function_set_literal",eq(fnNames(x.before.controller),fnNames(x.after.controller)));
 const sections=s=>{const ms=[...s.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)],o={};for(let i=0;i<ms.length;i++){let e=i+1<ms.length?ms[i+1].index:s.indexOf('\nif __name__=="__main__":',ms[i].index);if(e<0)e=s.length;o[ms[i][1]]=s.slice(ms[i].index,e);}return o;};
 const a=sections(x.before.controller),b=sections(x.after.controller);
 for(const name of Object.keys(a)){if(["validate_inputs","main","finalize_prior_cloud_inventory","activation_guard"].includes(name))continue;add("literal_function."+name,a[name]===b[name]);}
 add("activation.only_current_temp_name",b.activation_guard.replaceAll("original-guard34-ACTIVATE.json","original-guard33-ACTIVATE.json")===a.activation_guard);
 add("activation.workflow_temp_join",x.after.workflow.includes('(root/"original-guard34-ACTIVATE.json").write_bytes(activation_raw)')&&b.activation_guard.includes('"original-guard34-ACTIVATE.json"'));
 add("activation.uppercase_stage_path",b.activation_guard.includes('CHECKPOINT_ROOT+"/CONTROLLER.py"'));
 add("workflow.only_permitted_generation",x.inverses.workflow.regions.length===13);
 return {schema:"P196_GUARD34_PEER_WHOLE_TEXT_INVERSE_CHECKS_V1",comparisons:out.length,findings:out.filter(r=>!r.pass),checks:out};
};

export const checkSourceAndTypes = function(x,hash,canonical){
 const rows=[],eq=(a,b)=>canonical(a)===canonical(b),pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const add=(name,pass,detail)=>rows.push({name:x.t.index+"."+x.t.module+"."+name,pass:!!pass,...(!pass?{detail}:{})});
 const at=(o,p)=>{for(const k of p)o=o[k];return o;};
 const t=x.t,b=x.bundle,text=b.full_source,driverText=b.full_driver,d=t.public_type_audit,ta=x.typeAPI,api=x.API,peer=x.peer,dp=x.driverPeer,db=t.driver_authority,sb=t.source_authority_binding;
 const lines=s=>s.split(/\r?\n/),imports=s=>[...s.matchAll(/^import\s+(.+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),audits=s=>lines(s).filter(v=>v.startsWith("#print axioms ")).map(v=>v.slice(14));
 const code=s=>{let out="",i=0,depth=0,quoted=false,escaped=false;while(i<s.length){const c=s[i],pair=s.slice(i,i+2);if(depth){if(pair==="/-"){depth++;out+="  ";i+=2;}else if(pair==="-/"){depth--;out+="  ";i+=2;}else{out+=c==="\n"?"\n":" ";i++;}}else if(quoted){out+=c;i++;if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')quoted=false;}else if(pair==="--"){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}}else if(pair==="/-"){depth=1;out+="  ";i+=2;}else{out+=c;i++;if(c==='"')quoted=true;}}if(depth)throw Error("unclosed comment");return out;};
 add("source_hash",pinEq(hash(text),t.source));add("driver_hash",pinEq(hash(driverText),d.source));
 add("bundle_identity",b.index===t.index&&b.module===t.module&&pinEq(b.source,t.source)&&eq(b.driver,d)&&b.role===t.role);
 add("paths",t.relative_source===t.module.replaceAll(".","/")+".lean"&&d.relative_source===d.module.replaceAll(".","/")+".lean");
 add("source_imports",eq(imports(text),t.imports));add("driver_import",eq(imports(driverText),[t.module]));
 add("options",eq(lines(text).filter(v=>v.startsWith("set_option ")),t.options));
 const nameMatch=(cmd,name)=>cmd===name||(name.startsWith(t.audit_namespace+".")&&cmd===name.slice(t.audit_namespace.length+1));
 add("source_audit_names",eq(audits(text),t.literal_ordered_audits)&&t.literal_ordered_audits.length===t.audits.length&&t.literal_ordered_audits.every((cmd,j)=>nameMatch(cmd,t.audits[j])));
 add("driver_audit_names",eq(audits(driverText),d.literal_ordered_audits)&&eq(d.audits,t.audits)&&d.literal_ordered_audits.length===d.audits.length&&d.literal_ordered_audits.every((cmd,j)=>nameMatch(cmd,d.audits[j])));
 add("forbidden_code_absent",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(code(text))&&!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(code(driverText)));
 add("source_API_peer_exact",pinEq(at(api,sb.api_source_path),t.source)&&pinEq(at(peer,sb.peer_source_path),t.source)&&peer.status===sb.peer_status);
 if(sb.prior_whole_peer){const hp=sb.prior_whole_peer,p=x.historicalPeer;add("whole_prior_plus_delta",p.status===hp.status&&pinEq(at(p,hp.source_path),at(peer,sb.delta_prior_source_path))&&pinEq(at(p,hp.driver_path),d.source));}
 add("driver_API_peer_exact",pinEq(at(dp,db.peer_driver_path),d.source)&&dp.status===db.peer_status&&pinEq(at(ta,db.api_driver_path),d.source)&&(db.api_driver_text_path===null||at(ta,db.api_driver_text_path)===driverText));
 add("source_status",t.status==="FRESH_NEW_SOURCE_UNCOMPILED"&&t.evidence_kind==="LEAN_THEOREM_AND_DEFINITION_SOURCE"&&t.role==="new_guard_source");
 add("source_review_row",eq(x.reviewRow,{module:t.module,source:t.source,author_api:t.author_api,independent_peer:t.independent_peer,source_authority_binding:sb,driver_authority:db}));
 const all=at(api,t.type_authority.declarations_path),pub=t.type_authority.public_predicate==="NOT_PRIVATE"?all.filter(v=>!v.private):all.filter(v=>v.visibility==="public"),tm=x.typeModule,cs=x.contracts;
 add("declaration_schema",["NOT_PRIVATE","VISIBILITY_PUBLIC"].includes(t.type_authority.public_predicate));
 add("complete_type_counts",pub.length===t.public_type_count&&cs.length===pub.length&&tm.public_type_count===pub.length&&d.public_type_count===pub.length&&(driverText.match(/^example\b/gm)||[]).length===pub.length);
 add("type_module_identity",tm.source_index===t.index&&tm.module===t.module&&tm.namespace===t.audit_namespace&&pinEq(tm.source,t.source)&&pinEq(tm.driver,d.source)&&pinEq(tm.api,t.author_api)&&pinEq(tm.type_api,db.api));
 add("type_module_audits",eq(tm.source_literal_audits,t.literal_ordered_audits)&&eq(tm.driver_literal_audits,d.literal_ordered_audits)&&eq(tm.ordered_qualified_audits,t.audits));
 for(let j=0;j<cs.length;j++){
  const c=cs[j],dec=pub[j],typed=at(ta,c.type_contract_path),header=c.complete_source_header,ex=c.complete_imported_example;
  add("type."+j+".declaration_binding",eq(at(api,c.source_declaration_path),dec)&&dec[c.source_declaration_text_key]===c.complete_source_declaration&&dec[c.source_declaration_name_key]===c.source_declaration_name&&c.complete_source_declaration.startsWith(header)&&text.includes(c.complete_source_declaration));
  add("type."+j+".owner_binding",c.type_index===j&&c.source_index===t.index&&c.module===t.module&&pinEq(c.source,t.source)&&pinEq(c.driver,d.source)&&pinEq(c.api,t.author_api)&&pinEq(c.type_api,db.api));
  add("type."+j+".full_type_binding",typed[c.type_header_key]===header&&(typed.full_type??typed.complete_type??typed.complete_source_type)===c.complete_source_type&&(typed.qualified_name??typed.name)===c.qualified_name);
  add("type."+j+".source_header_span",text.slice(c.source_header_start_utf16,c.source_header_end_utf16)===header&&pinEq(hash(header),c.source_header_identity));
  add("type."+j+".driver_example_span",driverText.slice(c.driver_example_start_utf16,c.driver_example_end_utf16)===ex&&ex.startsWith("example")&&pinEq(hash(ex),c.imported_example_identity));
  add("type."+j+".qualified_or_exact_relative_name",ex.includes(c.qualified_name)||(c.qualified_name===c.namespace+"."+c.source_declaration_name&&ex.includes(c.source_declaration_name)));
  const expected=typed.imported_example??typed.complete_imported_example??typed.full_example??typed.full_imported_example??"example :\n  ("+(typed.full_type??typed.complete_type??typed.complete_source_type).replaceAll("\n","\n   ")+") :=\n  @"+c.qualified_name;
  add("type."+j+".complete_example_literal",ex===expected);
 }
 return {comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows};
};

export const checkActual33Consumption = function(x,canonical){
 const rows=[],eq=(a,b)=>canonical(a)===canonical(b),p3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),add=(name,pass)=>rows.push({name,pass:!!pass});
 const c=x.context,p=x.previous,a=x.adoption,b=x.batch,s=x.snapshot,u=x.custody,inv=new Map(x.inventory.files.map(r=>[r.path,r.pin]));
 add("context.prior_pin",eq(c.prior_context,x.previousPin));
 add("context.schema_status",c.schema==="P196_CURRENT_ENTERED_SOURCE_UNION_AFTER_ORIGINAL33_V1"&&c.status==="CURRENT_AFTER_COMPLETE_ORIGINAL33_PARTITION");
 add("context.prior953",c.prior_count===953&&p.count===953&&p.excluded_source_ids.length===953&&new Set(p.excluded_source_ids).size===953);
 add("context.current955",c.count===955&&c.excluded_source_ids.length===955&&new Set(c.excluded_source_ids).size===955);
 add("context.exact_snapshot",eq(c.guard33_batch,s.batch)&&eq(c.guard33_adoption,s.adoption)&&eq(c.guard33_inventory,s.inventory)&&eq(c.guard33_observation,s.observation));
 add("adoption.observation_custody",eq(a.observer_result,s.observation)&&eq(a.custody,s.custody));
 add("adoption.zero_status",a.status==="VERIFIED_ORIGINAL_PARTITION_ZERO_SOURCE_OR_TYPE_ADMISSIONS"&&eq(a.source_and_type_admissions,[])&&a.original_pool_unchanged===true);
 add("adoption.zero_provider_change",a.original_provider_count===54&&a.provider_count_after_admission===54&&a.new_original_object_bytes===0&&a.findings===0);
 add("custody.actual_run",eq(u.inventory,s.inventory)&&u.run_id===b.run_id&&u.activation_commit===b.head);
 add("entered.exact_consumed",eq(c.entered_guard33,a.consumed)&&eq(c.entered_guard33.map(r=>r.index),[0,1])&&eq(b.results.map(r=>r.index),[0,1]));
 add("entered.source_pins",eq(c.entered_guard33.map(r=>r.source),b.results.map(r=>p3(r.source))));
 add("entered.two_rejections",b.results.every(r=>r.status==="REJECTED"&&r.original.status==="REJECTED"&&r.usable_fresh_object===false));
 add("entered.no_type_invocation",eq(b.imported_type_audit_results,[])&&b.imported_type_audit_compiler_invocations===0);
 add("entered.exact_count",c.entered_guard33_count===2&&c.entered_guard33.length===2);
 add("excluded.sorted_exact_union",eq(c.excluded_source_ids,[...p.excluded_source_ids,...c.entered_guard33.map(r=>r.source.git_blob)].sort()));
 add("uninvoked.original_exact",eq(c.guard33_uninvoked,a.uninvoked)&&eq(c.guard33_uninvoked.map(r=>r.index),Array.from({length:12},(_,i)=>i+2))&&eq(b.uninvoked.map(r=>r.index),Array.from({length:12},(_,i)=>i+2)));
 add("uninvoked.source_pins",eq(c.guard33_uninvoked.map(r=>r.source),b.uninvoked.map(r=>p3(r.source))));
 add("inventory.batch_cache",eq(inv.get("control_evidence/BATCH_RECEIPT.json"),s.batch)&&eq(inv.get("control_evidence/FRESH_CACHE_MANIFEST.json"),s.cache));
 for(const r of c.entered_guard33){const folder="source_"+r.index,m=x.scope[folder+"/SOURCE_CONSUMED.json"],st=x.scope[folder+"/PROCESS_STARTED.json"];
  add(folder+".marker_identity",eq(inv.get(folder+"/SOURCE_CONSUMED.json"),r.marker));
  add(folder+".source_identity",eq(p3(m.target.source),r.source)&&eq(p3(st.source),r.source));
  add(folder+".consumption_no_reentry",m.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&m.reentry_allowed===false&&r.reentry_allowed===false);
  add(folder+".actual_process",st.module===r.module&&st.new_guard_source_compiler_invocations===1&&st.dependency_cache_compiler_invocations===0);
 }
 for(let i=0;i<c.guard33_uninvoked.length;i++){const r=c.guard33_uninvoked[i],old=b.uninvoked[i],folder="source_"+r.index,got=x.scope[folder+"/UNINVOKED.json"];
  add(folder+".receipt_identity",eq(inv.get(folder+"/UNINVOKED.json"),r.evidence.uninvoked)&&eq(got,old));
  add(folder+".zero_entry",old.status==="EXPLICIT_UNINVOKED"&&r.status===old.status&&old.compiler_invocations===0&&old.blocked_imports.length>0&&!inv.has(folder+"/SOURCE_CONSUMED.json")&&!inv.has(folder+"/PROCESS_STARTED.json"));
  add(folder+".unchanged_selected_eligible",x.targets.some(t=>t.module===r.module&&eq(t.source,r.source))&&!c.excluded_source_ids.includes(r.source.git_blob));
 }
 add("selected.fresh19",x.targets.length===19&&x.targets.every(r=>!c.excluded_source_ids.includes(r.source.git_blob)));
 add("helper.no_adopted33",!x.controller.includes("def restore_adopted_guard33")&&!x.controller.includes("restore_adopted_guard33(m"));
 return {schema:"P196_GUARD34_ACTUAL33_CONSUMPTION_BOUNDARY_PEER_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows,scope:"Read-only joins of immutable saved original text; no original endpoint acquisition or observer execution."};
};

export const checkPrimaryData = function(x,hash,canonical){
 const rows=[],eq=(a,b)=>canonical(a)===canonical(b),pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256,add=(name,pass)=>rows.push({name,pass:!!pass}),drop=(o,ks)=>Object.fromEntries(Object.entries(o).filter(([k])=>!ks.includes(k)));
 const m=x.manifest,a=x.authority,s=x.selection,i=x.interface,t=m.build_order,expected=JSON.parse(x.validate.match(/    expected_counts=(\{.*\})/)[1]);
 for(const [n,z] of [["manifest",m],["authority",a],["selection",s],["interface",i]])add("counts."+n,eq(z.counts,expected));
 add("fixed_scope",expected.restored_qualified_objects===54&&expected.new_guard_sources===19&&expected.new_public_types===75&&expected.total_source_ordered_axioms===60&&expected.source_bytes===216161&&expected.driver_bytes===92556&&expected.restored_object_bytes===37465576);
 add("schemas",m.schema==="P196_ORIGINAL_GUARD34_NATIVE_MANIFEST_V1"&&s.schema==="P196_ORIGINAL_GUARD34_EXACT_SELECTION_V1"&&a.schema==="P196_ORIGINAL_GUARD_FRESH_CACHE_AUTHORITY_V1");
 add("disabled",a.status==="DISABLED_REVIEW_REQUIRED"&&a.execution_authorized===false&&x.template.stage_commit===null);
 add("task",m.task===a.task&&m.task===i.task&&m.task==="root494839-original-guard34");
 add("paths",m.checkpoint_root==="research/checkpoints/494839-original-guard34"&&m.workflow_path===".github/workflows/research-494839-original-guard34-once.yml"&&m.activation_path===m.checkpoint_root+"/ACTIVATE.json");
 add("primary_pins",pinEq(a.manifest,x.manifestPin)&&pinEq(m.selection,x.selectionPin)&&pinEq(a.selection,x.selectionPin));
 const sh=x.validate.match(/    shared=\(([\s\S]*?)\)\n    require\(all\(m\[k\]==a\[k\]/);
 for(const v of sh[1].matchAll(/"([^"]+)"/g))add("shared."+v[1],eq(m[v[1]],a[v[1]]));
 add("selection.complete",eq(drop(s,["schema","status"]),drop(m,["schema","selection"])));
 add("selection.status",s.status==="FIXED_NINETEEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY");
 for(const k of Object.keys(x.parentManifest).filter(k=>/^adopted_guard|^guard(?:23|24|25|26|27|28|29|30|31|32)_.*snapshot$|^saved_affine/.test(k)||["prior_descriptor","saved_carrier_catalog","restoration_helper","runtime","limits","global_qualification_policy"].includes(k)))add("literal_old_input."+k,eq(m[k],x.parentManifest[k]));
 add("limits",eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 add("current_context",pinEq(m.current_consumption_context,x.contextPin)&&x.context.count===955);
 add("selected.unique_disjoint",t.length===19&&new Set(t.map(r=>r.module)).size===19&&new Set(t.map(r=>r.source.git_blob)).size===19&&t.every(r=>!x.context.excluded_source_ids.includes(r.source.git_blob)));
 add("source_id_arrays",eq(a.source_ids,t.map(r=>r.source.git_blob))&&eq(a.new_guard_source_ids,a.source_ids));
 add("derived_totals",t.reduce((n,r)=>n+r.source.bytes,0)===216161&&t.reduce((n,r)=>n+r.public_type_audit.source.bytes,0)===92556&&t.reduce((n,r)=>n+r.public_type_count,0)===75&&t.reduce((n,r)=>n+r.audits.length,0)===60);
 add("all_type_descriptors",eq(m.public_type_audits_by_module,Object.fromEntries(t.map(r=>[r.module,r.public_type_audit]))));
 for(let n=0;n<t.length;n++){const r=t[n],q=x.rootTargets.targets[n];
  add("target."+n+".identities",q.index===n&&r.index===n&&r.new_subject_index===n&&q.module===r.module&&pinEq(q.source,r.source)&&pinEq(q.driver,r.public_type_audit.source));
  add("target."+n+".types_imports",q.public_types===r.public_type_count&&eq(q.ordered_audits,r.audits)&&eq(q.imports,r.imports));
  add("target."+n+".review_paths",pinEq(q.API,r.author_api)&&pinEq(q.peer,r.independent_peer)&&eq(q.source_authority_binding,r.source_authority_binding)&&eq(q.driver_authority,r.driver_authority));
 }
 for(const k of ["root361_new_full_public_type_credit","restored_provider_compiler_invocations","prior_imported_type_audit_reexecutions","old_archive_downloads","old_original_endpoint_requests","historical_registry_or_ledger_writes","new_external_archive_acquisitions"])add("zero."+k,a[k]===0);
 add("no_rebuild_retry",a.dependency_cache_rebuild_authorized===false&&eq(a.dependency_cache_source_ids,[])&&a.source_invocations_per_identity_in_this_run===1&&a.automatic_retry_allowed===false&&a.separate_official_object_checker===false);
 add("actual_tail_outside34",!t.some(r=>r.source.git_blob==="321875696986d4dd049ad97b193568d540f6a9e9"));
 return {schema:"P196_GUARD34_PRIMARY_DATA_BINDING_PEER_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows};
};

export const checkGraphScopes = function(x,canonical){
 const rows=[],eq=(a,b)=>canonical(a)===canonical(b),add=(name,pass)=>rows.push({name,pass:!!pass});
 const {graph:g,rootGraph:rg,owner:o,rootOwner:ro,current54:p,manifest:m,targets:t,parentOwner:po}=x;
 const map=a=>new Map(a.map(z=>[z.module,z])), gm=map([...g.providers,...g.selected]),rm=map(rg.modules),om=map(o.current_owners),rom=map(ro.current_owners),pm=map(p.providers),pom=map(po.current_owners),tm=map(t.targets);
 add("exact54-19-73-cardinality",g.providers.length===54&&g.selected.length===19&&gm.size===73&&rg.modules.length===73&&o.current_owners.length===73);
 add("zero-missing-cycle-unnecessary-fields",g.counts.missing===0&&g.counts.cycles===0&&g.counts.unnecessary===0);
 add("whole-root-module-order",eq(g.module_order,rg.topological_order)&&new Set(g.module_order).size===73);
 add("root-current-owner-link",eq(o.current_review_binding_projection.authority,x.rootOwnerPin));
 add("source-owner-metadata-only-credit",o.new_compiler_or_type_credit===0&&o.historical_documents_unchanged===true);
 let bytes=0,native=0,external=0;
 for(const a of g.providers){
  const p0=pm.get(a.module),r=rm.get(a.module),own=om.get(a.module),prior=pom.get(a.module),root=rom.get(a.module);
  add(a.module+":qualified-table-identity",p0&&eq(a.source,p0.source)&&eq(a.object,p0.object)&&eq(a.imports,p0.imports));
  add(a.module+":root-graph-identity",r&&eq(a.source,r.source)&&eq(a.object,r.object)&&eq(a.imports,r.imports));
  add(a.module+":whole-owner-scope-retained",own&&root&&prior&&eq(own,prior)&&eq(own,root));
  add(a.module+":no-new-type-credit",own.new_full_type_credit===0&&own.status==="QUALIFIED_ORIGINAL_SCOPE_COPIED_ONLY");
  bytes+=a.object.bytes;if(a.kind==="ROOT361_ORIGINAL_NAMED_AUDITS")external++;else native++;
 }
 add("actual54-object-total",bytes===37465576&&bytes===m.counts.restored_object_bytes&&bytes===p.counts.object_bytes);
 add("original-external25-scopes",external===25&&native===29);
 for(let i=0;i<g.selected.length;i++){
  const a=g.selected[i],z=m.build_order[i],r=rm.get(a.module),own=om.get(a.module),root=rom.get(a.module),t0=tm.get(a.module);
  add(a.module+":selected-order-source-imports",a.index===i&&a.module===z.module&&eq(a.source,z.source)&&eq(a.imports,z.imports));
  add(a.module+":root-target-source-driver",t0&&eq(z.source,t0.source)&&eq(z.public_type_audit.source,t0.driver)&&eq(z.imports,t0.imports));
  add(a.module+":root-graph-source-imports",r&&eq(a.source,r.source)&&eq(a.imports,r.imports)&&(r.object===null||(r.object===undefined&&r.status==="FRESH_SOURCE_ONLY_UNINVOKED")));
  add(a.module+":current-pending-owner-projection",own&&own.object===null&&own.new_native_credit===0&&own.status==="SELECTED_SOURCE_ONLY_UNCOMPILED"&&eq(own.source,a.source)&&eq(own.imports,a.imports));
  add(a.module+":root-reviewed-owner-source-imports",root&&eq(root.source,own.source)&&eq(root.imports,own.imports)&&root.object===null&&root.new_native_credit===0);
 }
 const pos=new Map(g.module_order.map((m,i)=>[m,i]));
 for(const [mod,a] of gm){
  add(mod+":all-project-imports-before-consumer",a.imports.filter(z=>z.startsWith("P196.")).every(dep=>gm.has(dep)&&pos.get(dep)<pos.get(mod)));
 }
 const reachable=new Set(),visit=n=>{if(reachable.has(n))return;reachable.add(n);for(const dep of gm.get(n).imports)if(dep.startsWith("P196."))visit(dep);};for(const a of g.selected)visit(a.module);
 add("entire73-is-necessary-selected-cone",reachable.size===73&&[...gm.keys()].every(n=>reachable.has(n)));
 add("physical-import-scopes-no-extra-source",!gm.has("P196.CarrySwitchOriginalActualNondepletingTail"));
 return {schema:"P196_FRONTIER_GUARD34_GRAPH_SCOPE_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows};
};

export const checkRootFreeze = function(x,hash,canonical){
 const rows=[],add=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>canonical(a)===canonical(b);
 const F=x.freeze,by=Object.fromEntries(F.files.map(z=>[z.name,z]));
 add("exact-five-permitted-fields",F.permitted_fields.length===5&&eq(F.permitted_fields.map(z=>[z.file,z.path?z.path.join("."):z.constant]),[["authority","status"],["authority","execution_authorized"],["controller","PLAN_STATUS"],["controller","AUTHORITY_PIN"],["workflow","CONTROLLER_PIN"]]));
 add("freeze-current-interface",eq(F.interface,x.interfacePin));
 add("freeze-unchanged-manifest-selection",eq(F.manifest,x.manifestPin)&&eq(F.selection,x.selectionPin));
 add("freeze-authority-current955",eq(F.current955,x.contextPin)&&eq(F.current_owner_qualification,x.ownerPin));
 for(const name of ["authority","controller","workflow"]){
  const q=by[name],a=x.before[name],b=x.after[name];
  add(name+":whole-before-byte-identity",q.whole_before===a.raw&&eq(hash(q.whole_before),q.before)&&eq(q.before,a.pin));
  add(name+":whole-after-byte-identity",q.whole_after===b.raw&&eq(hash(q.whole_after),q.after)&&eq(q.after,b.pin));
  let s=q.whole_before;
  for(let i=0;i<q.edits.length;i++){const e=q.edits[i];add(name+":edit"+i+":unique-before",s.split(e[0]).length===2);s=s.replace(e[0],e[1]);}
  add(name+":complete-forward",s===b.raw);
  for(const e of [...q.edits].reverse())s=s.replace(e[1],e[0]);
  add(name+":complete-reverse",s===a.raw&&eq(hash(s),q.inverse_restored));
 }
 const a=JSON.parse(x.before.authority.raw),af=JSON.parse(x.after.authority.raw);
 const expected=JSON.parse(JSON.stringify(a));expected.status="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE";expected.execution_authorized=true;
 add("authority-exact-two-semantic-fields",eq(expected,af));
 const ce=x.before.controller.raw.replace('PLAN_STATUS="DISABLED_REVIEW_REQUIRED"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace("AUTHORITY_PIN="+JSON.stringify(x.before.authority.pin),"AUTHORITY_PIN="+JSON.stringify(x.after.authority.pin));
 add("controller-exact-two-assignments",ce===x.after.controller.raw);
 const we=x.before.workflow.raw.replace("CONTROLLER_PIN="+JSON.stringify(x.before.controller.pin),"CONTROLLER_PIN="+JSON.stringify(x.after.controller.pin));
 add("workflow-exact-one-assignment",we===x.after.workflow.raw);
 add("frozen-authority-manifest-selection",eq(af.manifest,x.manifestPin)&&eq(af.selection,x.selectionPin));
 add("frozen-authority-source-counts",af.counts.new_guard_sources===19&&af.counts.new_public_types===75&&af.counts.total_source_ordered_axioms===60&&af.counts.restored_qualified_objects===54);
 const C=x.after.controller.raw,W=x.after.workflow.raw;
 add("active-temp-writer-reader",C.includes('original-guard34-ACTIVATE.json')&&W.includes('original-guard34-ACTIVATE.json')&&!C.includes('original-guard33-ACTIVATE.json')&&!W.includes('original-guard33-ACTIVATE.json'));
 add("active-uppercase-controller-stage-path",C.includes('"/CONTROLLER.py"')||C.includes('\"CONTROLLER.py\"'));
 add("exact-current-workflow-path",W.includes('research/checkpoints/494839-original-guard34/ACTIVATE.json'));
 add("bootstrap-current-controller-and-run-path",W.includes("CONTROLLER_PIN="+JSON.stringify(x.after.controller.pin))&&W.includes('run: python3 "$RUNNER_TEMP/original-guard34-controller.py"'));
 add("bootstrap-attempt-one-no-cancel",W.includes("if: github.run_attempt == 1")&&W.includes("cancel-in-progress: false"));
 add("evidence-always-and-full-output-root",W.includes("if: always()")&&W.includes("if-no-files-found: error")&&W.includes("path: ${{ runner.temp }}/p196-original-guard34-${{ github.run_id }}/"));
 add("freeze-no-execution",F.execution.source_provider_type_invocations===0&&F.execution.original_endpoint_requests===0);
 return {schema:"P196_FRONTIER_GUARD34_EXACT_FREEZE_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows};
};

export const checkFinalDelivery = function(x,hash,canonical){
 const rows=[],add=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>canonical(a)===canonical(b),P=z=>({git_blob:z.git_blob,bytes:z.bytes,sha256:z.sha256});
 const A=x.API,I=x.INDEX,M=x.MAP,ap=x.APPEND,H=x.HANDOFF,R=x.READBACK,files=[...M.files,...ap.files],paths=new Map(files.map(z=>[z.path,z]));
 add("delivery49-plus3-exact",M.files.length===49&&ap.files.length===3&&paths.size===52);
 add("no-activation-file-in-delivery",files.every(z=>!z.path.endsWith("/ACTIVATE.json")));
 for(const z of files){const w=x.textByHash[z.git_blob];add("full-readback:"+z.path,!!w&&eq(hash(w),P(z)));}
 for(const [k,p] of Object.entries(x.artifacts))add("API-artifact:"+k,eq(A.artifacts[k],p));
 add("API-current-interface",eq(A.interface,x.interfacePin));
 add("API-counts-exact-manifest",eq(A.counts,x.counts));
 add("INDEX-API",eq(I.API,x.APIPin));
 const pairs={INTERFACE:"interface",CONTROLLER:"controller",AUTHORITY:"authority",WORKFLOW:"workflow",MANIFEST:"manifest",SELECTION:"selection",TYPES:"types",SOURCE_BUNDLE:"bundle",CLOSURE:"graph",OWNER_QUALIFICATION:"owner",WHOLE_CONTROLLER_INVERSE:"controller_inverse",WHOLE_WORKFLOW_INVERSE:"workflow_inverse",WHOLE_DATA_INVERSE:"data_inverse"};
 for(const [k,n] of Object.entries(pairs))add("INDEX:"+k,eq(I[k],n==="interface"?x.interfacePin:x.artifacts[n]));
 add("INDEX-current-counts",eq(I.counts,x.counts));
 add("API-INDEX-freeze",eq(A.root_freeze.complete,x.freezePin)&&eq(I.ROOT_FREEZE,x.freezePin));
 add("HANDOFF-current-identity",eq(H.API,x.APIPin)&&eq(H.INDEX,x.INDEXPin)&&eq(H.MAP,x.MAPPin)&&eq(H.INTERFACE,x.interfacePin)&&eq(H.controller,x.artifacts.controller)&&eq(H.authority,x.artifacts.authority)&&eq(H.workflow,x.artifacts.workflow));
 const root=M.root;
 for(const [path,n] of [[root+"/CONTROLLER.py","controller"],[root+"/AUTHORITY.json","authority"],[root+"/MANIFEST.json","manifest"],[root+"/SELECTION.json","selection"],[x.workflowPath,"workflow"]])add("canonical-path:"+path,paths.has(path)&&eq(P(paths.get(path)),x.artifacts[n]));
 add("canonical-disabled-history-retained",files.some(z=>z.path===root+"/disabled/CONTROLLER.py")&&files.some(z=>z.path===root+"/disabled/AUTHORITY.json")&&files.some(z=>z.path===root+"/disabled/FULL_API.json"));
 add("no-active-source-installation",files.every(z=>!z.path.startsWith("lean/")));
 add("author-readback49-and-no-findings",R.files.length===49&&R.findings.length===0);
 for(const z of R.files){const q=paths.get(z.path);add("author-independent-readback-join:"+z.path,!!q&&z.full_utf8_readback===true&&eq(z.pin,P(q)));}
 add("author-static-2130-no-findings",A.static.comparisons===2130&&A.static.findings===0);
 add("author-freeze41-no-findings",A.root_freeze.author_comparisons===41&&A.root_freeze.findings===0);
 return {schema:"P196_FRONTIER_GUARD34_FINAL_DELIVERY_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows};
};

export const checkPublisher = function(x,hash,canonical){
 const rows=[],eq=(a,b)=>canonical(a)===canonical(b),pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const add=(name,pass)=>rows.push({name,pass:!!pass});
 const i=x.inverse,s=x.source;
 add("parent.whole_text",x.parent===i.whole_before);add("parent.whole_identity",pinEq(hash(x.parent),i.before));
 add("current.whole_text",s===i.whole_after);add("current.whole_identity",pinEq(hash(s),i.after)&&pinEq(hash(s),x.sourcePin));
 let forward=i.whole_before;for(const [a,b] of i.edits)forward=forward.split(a).join(b);
 let reverse=i.whole_after;for(const [a,b] of [...i.edits].reverse())reverse=reverse.split(b).join(a);
 add("inverse.forward_exact",forward===s);add("inverse.reverse_exact",reverse===x.parent&&pinEq(hash(reverse),i.inverse_restored));
 add("delta.exact_six_pairs",eq(i.edits,[["activateGuard33","activateGuard34"],["g33_","g34_"],["guard33","guard34"],["Guard33","Guard34"],["cp615","cp617"],["checkpoint615","checkpoint617"]]));
 for(const [a,b] of i.edits)add("delta.occurs."+a,x.parent.includes(a)&&s.includes(b));
 const parts=[
 ["holds",'load("g34_freeze_held")||load("g34_control_peer_required")'],
 ["peer",'!load("g34_final_control_peer_pin")'],
 ["stage",'load("cp617_stage_verification")?.status!=="ALL_PATHS_MATCH"'],
 ["single_success",'load("g34_activation_successful")'],
 ["unknown_confirmation",'head===load("g34_activation_candidate_commit")'],
 ["complete_parent",'const head=JSON.parse(rr.structuredContent.content).object.sha;'],
 ["five_control_paths",'[["controller",root+"/CONTROLLER.py",load("g34_frozen_controller_pin")],["authority",root+"/AUTHORITY.json",load("g34_frozen_authority_pin")],["manifest",root+"/MANIFEST.json",load("g34_manifest_pin")],["selection",root+"/SELECTION.json",load("g34_selection_pin")],["workflow",".github/workflows/research-494839-original-guard34-once.yml",load("g34_frozen_workflow_pin")]]'],
 ["parent_hashes",'const got=H.textPin(r.structuredContent.content);if(!H.equal(got,pin))throw Error("actual parent control mismatch "+name)'],
 ["activation_absent",'dir.some(f=>f.name==="ACTIVATE.json")'],
 ["actual_stage_parent",'stage_commit:head,automatic_retry_allowed:false'],
 ["sole_file_tree",'const e=[{path:root+"/ACTIVATE.json",mode:"100644",type:"blob",sha:ap.git_blob}]'],
 ["commit_parent",'parent_sha:head,tree_sha:tr.structuredContent.sha'],
 ["nonforced_expected_head",'expected_sha:head,sha:cm.structuredContent.sha,force:false'],
 ["attempt_record",'unpublished_commit:load("g34_activation_candidate_commit"),observed_head:head'],
 ["only_success_mark",'if(up.structuredContent?.success){store("g34_activation_successful",true)']
 ];
 for(const [name,fragment] of parts)add("preserved_policy."+name,s.includes(fragment));
 add("inert_definition_only",s.trimStart().startsWith("async function activateGuard34(){")&&s.trimEnd().endsWith("}")&&s.match(/activateGuard34\(/g)?.length===1);
 add("old_active_generation_absent",!s.includes("g33_")&&!s.includes("guard33")&&!s.includes("cp615"));
 return{schema:"P196_GUARD34_ACTIVATION_PUBLISHER_NARROW_PEER_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows,execution:{publisher:0,native:0,original_endpoint:0,refs:0,source:0,static_text_only:true}};
};

export const checkDataInverse = function(x,hash,canonical,applyDelta){const rows=[],add=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>canonical(a)===canonical(b); for(const d of x.documents){const p=d.inverse,b=d.beforeRaw,a=d.afterRaw;add(d.name+'.before_pin',eq(hash(b),p.before));add(d.name+'.after_pin',eq(hash(a),p.after));add(d.name+'.forward_exact',JSON.stringify(applyDelta(JSON.parse(b),p.patch,false),null,2)+'\n'===a);add(d.name+'.reverse_exact',JSON.stringify(applyDelta(JSON.parse(a),p.patch,true),null,2)+'\n'===b);add(d.name+'.codec',eq(p.codec,x.codecPin));}return{comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows};};
