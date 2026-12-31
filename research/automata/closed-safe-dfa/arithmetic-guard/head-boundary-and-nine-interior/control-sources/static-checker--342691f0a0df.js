function checkGuard17(input,H){
 const checks=[];const test=(name,value)=>checks.push({name,pass:!!value}),eq=(name,a,b)=>test(name,H.equal(a,b));
 const raw=k=>input[k].raw,j=k=>JSON.parse(raw(k)),pin=k=>input[k].pin;
 for(const [k,v]of Object.entries(input)){const p=H.textPin(v.raw);test("identity:"+k,p.git_blob===v.pin.git_blob&&p.bytes===v.pin.bytes&&p.sha256===v.pin.sha256);}
 const m=j("manifest"),s=j("selection"),a=j("authority"),g=j("graph"),o=j("overlay"),types=j("types"),bundle=j("source_bundle"),d=j("descriptor"),ad=j("adoption"),b=j("batch"),cache=j("cache"),oldm=j("old_manifest"),oldg=j("old_graph"),oldt=j("old_types"),f=j("frozen_authority");
 const targets=m.build_order;
 eq("fixed_source_ids",targets.map(t=>t.source.git_blob),["db377e0c539072552762e0097999e7c4fcc61195","463d41dc674779651673820f64467294d971abb2","3f50eefb0ee6ec155b0896aaabc3105c2bd7bfaa","3ae25a2bb1270f6f20c86a34420d2ffe2f00513d"]);
 eq("fixed_source_types",targets.map(t=>t.public_type_count),[11,7,24,19]);eq("fixed_source_audits",targets.map(t=>t.audits.length),[8,7,18,14]);
 test("fixed_source_bytes",targets.reduce((v,t)=>v+t.source.bytes,0)===43094);
 for(const k of ["build_order","counts","limits","source_bundle","public_types","source_reviews","current_dependency_bindings","current_parent_selection_overlay","guard16_restoration","prior_guard16_public_type_audits"])eq("selection:"+k,s[k],m[k]);
 for(const k of ["counts","limits","selection","source_reviews","current_dependency_bindings","current_parent_selection_overlay","guard16_restoration","prior_guard16_public_type_audits"])eq("authority:"+k,a[k],m[k]);
 eq("authority_manifest",a.manifest,pin("manifest"));eq("manifest_selection",m.selection,pin("selection"));
 test("disabled_authority",a.execution_authorized===false&&a.status==="AUTHOR_DISABLED_PENDING_ROOT_FREEZE");
 eq("authority_ids",a.source_ids,targets.map(t=>t.source.git_blob));eq("new_ids",a.new_guard_source_ids,a.source_ids);
 eq("limits",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
 test("no_copy_rebuild_or_retry",a.dependency_cache_rebuild_authorized===false&&a.restored_provider_compiler_invocations===0&&a.automatic_retry_allowed===false&&a.separate_official_object_checker===false);
 for(const [key,value]of Object.entries(d.prior_restorations))eq("old_restoration:"+key,m[key],value);
 eq("old_manifest",m.historical_guard16_manifest,pin("old_manifest"));eq("old_parent_overlay",m.historical_guard16_parent_selection_overlay,oldm.current_parent_selection_overlay);
 eq("old_provider_prefix",g.providers.slice(0,54),oldg.providers);test("provider_sum",g.providers.length===59&&g.providers.reduce((v,x)=>v+x.object.bytes,0)===45115904);
 test("no_duplicate_providers",new Set(g.providers.map(x=>x.module)).size===59);
 eq("graph_counts",g.counts,{providers:59,quarantined:0,selected:4,modules:63,selected_import_edges:5,missing:0,cycles:0});
 eq("graph_overlay",g.current_parent_overlay,pin("overlay"));eq("current_parents",o.current_qualified_parents,g.providers.slice(-5));
 eq("current_failure_history",o.original_failed,ad.failed);eq("current_uninvoked_history",o.original_uninvoked,b.uninvoked);
 eq("latest_adoption",o.root_accepted_five,d.root_acceptance);eq("latest_custody",o.root_custody_review,d.root_custody_review);
 test("physical_commit",o.physical_evidence_commit==="3587c4c599e32ceec8e7e6651aabac4e392cc1f4");
 eq("original_statuses",b.results.map(x=>x.status),["PASS","REJECTED","PASS","PASS","PASS","PASS","REJECTED"]);
 test("original_run",b.run_id===53001143093&&b.head==="778911abb987b9c3b064533dc154cd1f4640f802"&&b.attempt===1);
 test("original_process_counts",b.source_compiler_invocations===7&&b.new_guard_source_compiler_invocations===7&&b.imported_type_audit_compiler_invocations===5&&b.restored_provider_compiler_invocations===0&&b.prior_passed_type_audit_reexecutions===0);
 eq("original_batch_manifest",b.manifest,pin("old_manifest"));eq("original_receipts",m.prior_guard16_public_type_audits.map(x=>x.receipt),b.imported_type_audit_results);
 eq("new_actual_provider_rows",g.providers.slice(-5).map(x=>[x.module,x.source,x.object]),ad.accepted.map(x=>[x.module,x.source,x.object]));
 eq("old_type_prefix_rows",types.prior_guard16_passed_modules,[0,2,3,4,5].map(i=>oldt.new_modules[i]));
 for(const [key,value]of Object.entries(oldt))if(key==="core"||key.startsWith("prior_")||key.startsWith("historical_"))eq("prior_type_literal:"+key,types[key],value);
 test("type_totals",types.counts.current_public_types===61&&types.counts.prior_passed_public_types===520&&types.counts.prior_guard16_passed_types===53&&types.counts.current_drivers===4);
 const entered=new Set(b.results.map(x=>x.source.git_blob)),consumed=new Set(j("ledger").consumed_source_ids),providers=new Map(g.providers.map(x=>[x.module,x]));
 const keyNames=["nine","headboundary","headone","a9"],edges=[];
 for(let i=0;i<targets.length;i++){
  const t=targets[i],api=j("api_"+keyNames[i]),peer=j("peer_"+keyNames[i]),source=raw("source_"+i),driver=raw("driver_"+i),td=t.public_type_audit;
  eq("source_identity:"+i,H.textPin(source),Object.fromEntries(["git_blob","bytes","sha256"].map(k=>[k,t.source[k]])));
  eq("driver_identity:"+i,H.textPin(driver),Object.fromEntries(["git_blob","bytes","sha256"].map(k=>[k,td.source[k]])));
  test("not_consumed:"+i,!entered.has(t.source.git_blob)&&!consumed.has(t.source.git_blob)&&!g.providers.some(x=>x.source.git_blob===t.source.git_blob));
  eq("imports:"+i,Array.from(source.matchAll(/^import\s+(\S+)$/gm),m=>m[1]),t.imports);
  eq("options:"+i,source.split("\n").filter(x=>x.startsWith("set_option ")),t.options);
  eq("source_labels:"+i,source.split("\n").filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits);
  test("source_no_bypass:"+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(source));
  test("driver_no_bypass:"+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(driver));
  eq("api_source:"+i,t.source_authority_binding.api_source_path.reduce((x,k)=>x[k],api),t.source);
  eq("peer_source:"+i,t.source_authority_binding.peer_source_path.reduce((x,k)=>x[k],peer),t.source);
  test("peer_status:"+i,peer.status===t.source_authority_binding.peer_status);
  eq("peer_driver:"+i,t.driver_authority.peer_driver_path.reduce((x,k)=>x[k],peer),td.source);
  eq("bundle_source:"+i,bundle.rows[i].source,t.source);test("whole_source:"+i,bundle.rows[i].full_source===source);
  eq("current_type_descriptor:"+i,types.drivers[i],td);eq("module_type_source:"+i,types.new_modules[i].source,t.source);
  test("exact_type_count:"+i,types.new_modules[i].rows.length===t.public_type_count&&Array.from(driver.matchAll(/^example\b/gm)).length===t.public_type_count);
  eq("driver_labels:"+i,driver.split("\n").filter(x=>x.startsWith("#print axioms ")),td.literal_ordered_audits);
  eq("ordered_expected_names:"+i,td.audits,t.audits);
  for(let z=0;z<td.audits.length;z++)test("driver_label_name:"+i+":"+z,td.literal_ordered_audits[z]==="#print axioms "+td.audits[z]||td.literal_ordered_audits[z]==="#print axioms "+td.audits[z].replace(t.module+".",""));
  for(const row of types.new_modules[i].rows)test("full_type_example:"+row.name,driver.includes(row.example)&&row.example.includes(row.name)&&typeof row.complete_type_header==="string"&&row.complete_type_header.length>0);
  for(const imp of t.imports){const p=providers.get(imp);test("qualified_import:"+i+":"+imp,!!p);if(p)edges.push({from:t.module,to:imp,kind:"ACTUAL_QUALIFIED_PROVIDER",source:p.source,object:p.object});}
 }
 eq("exact_edges",g.selected_import_edges,edges);eq("no_selected_parent",o.current_selected_dependencies,[]);
 test("full_a9_named_source",targets[3].source.name==="GrowingCollarNineStockUpdate.lean"&&targets[3].public_type_audit.source.name==="GrowingCollarNineStockUpdateTypes.lean");
 const fullBlock=(s,kind,name)=>{const m=new RegExp("^"+kind+" "+name+"\\b","m").exec(s);if(!m)return null;const rest=s.slice(m.index),next=/\n(?=(?:def |class |if __name__))/g.exec(rest);return(next?rest.slice(0,next.index):rest).replace(/\s+$/,"")+"\n";};
 const oldc=raw("old_controller"),c=raw("controller"),fc=raw("frozen_controller");
 const functions=Array.from(oldc.matchAll(/^def (\w+)\(/gm),m=>m[1]),unchanged=functions.filter(n=>!["activation_guard","validate_inputs","main"].includes(n));
 test("literal_function_count",unchanged.length===36);
 for(const n of unchanged)test("literal_function:"+n,fullBlock(oldc,"def",n)===fullBlock(c,"def",n));
 test("literal_redirect",fullBlock(oldc,"class","SafeRedirect")===fullBlock(c,"class","SafeRedirect"));
 test("literal_failure_footer",oldc.slice(oldc.lastIndexOf('if __name__'))===c.slice(c.lastIndexOf('if __name__')));
 for(const n of [...functions,"restore_original_guard16_passes"])test("frozen_function:"+n,fullBlock(c,"def",n)===fullBlock(fc,"def",n));
 eq("added_helper_text",fullBlock(c,"def","restore_original_guard16_passes"),raw("helper"));
 for(const [key,name]of [["validate","validate_inputs"],["main","main"],["activation_guard","activation_guard"]])eq("component:"+name,fullBlock(c,"def",name),raw(key));
 test("generation_origin",raw("main").includes('"origin":"ORIGINAL_GUARD17_SOURCE_BUILD"')&&!raw("main").includes('"origin":"ORIGINAL_GUARD16_SOURCE_BUILD"'));
 test("new_restore_before_runtime",raw("main").indexOf("restore_original_guard16_passes")<raw("main").indexOf("lean=install_runtime"));
 test("prior16_no_type_rerun",raw("main").includes('"prior_guard16_public_type_audit_compiler_invocations":0'));
 const sequential=(label,rec,beforeKey="before_utf8",afterKey="after_utf8")=>{
  let text=rec[beforeKey];for(let i=0;i<rec.operations.length;i++){const op=rec.operations[i];test(label+":forward_region:"+i,text.slice(op.before_start_utf16,op.before_start_utf16+op.before.length)===op.before);text=text.slice(0,op.before_start_utf16)+op.after+text.slice(op.before_start_utf16+op.before.length);}test(label+":forward_whole",text===rec[afterKey]);
  for(let i=rec.operations.length-1;i>=0;i--){const op=rec.operations[i];test(label+":reverse_region:"+i,text.slice(op.after_start_utf16,op.after_start_utf16+op.after.length)===op.after);text=text.slice(0,op.after_start_utf16)+op.before+text.slice(op.after_start_utf16+op.after.length);}test(label+":reverse_whole",text===rec[beforeKey]);
 };
 sequential("controller_inverse",j("controller_inverse"));sequential("workflow_inverse",j("workflow_inverse"));sequential("helper_inverse",j("helper_inverse"));
 for(const [name,rec]of Object.entries(j("components_inverse").components))sequential("component_inverse:"+name,rec);
 for(const key of ["manifest","selection","authority","source_bundle","public_types","dependency_graph","parent_overlay"]){
  const inv=j("data_inverse_"+key),before=JSON.parse(inv.before_utf8),after=JSON.parse(inv.after_utf8);
  const apply=(start,dir)=>{const v=JSON.parse(start);for(const op of dir==="forward"?inv.operations:[...inv.operations].reverse()){const present=dir==="forward"?op.after_present:op.before_present;if(present)v[op.key]=dir==="forward"?op.after:op.before;else delete v[op.key];}const order=dir==="forward"?inv.after_key_order:inv.before_key_order;return JSON.stringify(Object.fromEntries(order.map(k=>[k,v[k]])),null,2)+"\n";};
  test("data_inverse_forward:"+key,apply(inv.before_utf8,"forward")===inv.after_utf8);test("data_inverse_reverse:"+key,apply(inv.after_utf8,"reverse")===inv.before_utf8);
 }
 const fr=j("freeze_inverse");test("five_assignments",fr.assignments===5&&fr.changed_function_bodies===0&&fr.changed_sources===0);
 for(const rec of fr.records){let text=rec.before_text;for(const op of rec.edits){test("freeze_unique_before:"+rec.component,text.split(op.before).length===2);text=text.replace(op.before,op.after);}test("freeze_exact_forward:"+rec.component,text===rec.after_text);for(const op of [...rec.edits].reverse()){test("freeze_unique_after:"+rec.component,text.split(op.after).length===2);text=text.replace(op.after,op.before);}test("freeze_exact_reverse:"+rec.component,text===rec.before_text);}
 test("frozen_authority",f.execution_authorized===true&&f.status==="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE");
 const stripped=x=>{const r=JSON.parse(JSON.stringify(x));delete r.status;delete r.execution_authorized;return r;};eq("authority_only_two_fields",stripped(a),stripped(f));
 eq("frozen_manifest",f.manifest,pin("manifest"));eq("frozen_selection",f.selection,pin("selection"));
 test("frozen_bootstrap_pin",raw("frozen_workflow").includes("CONTROLLER_PIN="+JSON.stringify(pin("frozen_controller"))));
 test("controller_authority_pin",fc.includes("AUTHORITY_PIN="+JSON.stringify(pin("frozen_authority"))));
 test("bootstrap_and_activation_file",raw("workflow").includes("original-guard17-ACTIVATE.json")&&raw("activation_guard").includes("original-guard17-ACTIVATE.json"));
 test("workflow_no_checkout",!raw("workflow").includes("actions/checkout"));
 const findings=checks.filter(x=>!x.pass);
 return{schema:"P196_ORIGINAL_GUARD17_AUTHOR_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",comparisons:checks.length,findings,checks,scope:"Static text, identity, schema, source/type authority, exact original receipt, literal function, and reversible transformation checks only.",controller_execution:0,source_execution:0,provider_execution:0,driver_execution:0,original_endpoint_acquisitions:0};
}