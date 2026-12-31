function guard12Structure(c,H,split){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=H.equal;
 const iv=JSON.parse(c.controller_inverse.raw),wi=JSON.parse(c.workflow_inverse.raw),before=split(c.parent.raw),after=split(c.controller.raw);
 function round(label,b,a,ops){let x=b;for(let i=0;i<ops.length;i++){const e=ops[i],p=e.before_start_utf16;ck(label+".f."+i,x.slice(p,p+e.before.length)===e.before);x=x.slice(0,p)+e.after+x.slice(p+e.before.length);}ck(label+".forward",x===a);x=a;for(let i=ops.length-1;i>=0;i--){const e=ops[i],p=e.after_start_utf16;ck(label+".r."+i,x.slice(p,p+e.after.length)===e.after);x=x.slice(0,p)+e.before+x.slice(p+e.after.length);}ck(label+".reverse",x===b);}
 for(const k of ["controller","controller_inverse","authority","manifest","selection","workflow","workflow_inverse","interface","template","helper","descriptor","helper_inverse","parent","parent_manifest","parent_authority","parent_workflow"])ck("pin."+k,eq(H.textPin(c[k].raw),c[k].pin));
 ck("inverse.parent",iv.before.whole_source===c.parent.raw&&eq(iv.before.pin,c.parent.pin));ck("inverse.current",iv.after.whole_source===c.controller.raw&&eq(iv.after.pin,c.controller.pin));
 ck("inverse.five_regions",iv.operations.length===5);round("controller",c.parent.raw,c.controller.raw,iv.operations);
 ck("functions.counts",Object.keys(before).length===33&&Object.keys(after).length===34);
 ck("functions.classification",iv.unchanged_functions.length===30&&eq(iv.changed_functions,["activation_guard","validate_inputs","main"])&&eq(iv.added_functions,["restore_original_guard11_passes"]));
 for(const n of iv.unchanged_functions)ck("literal."+n,before[n]===after[n]);
 ck("literal.safe_redirect",c.parent.raw.match(/^class SafeRedirect[\s\S]*?(?=^def )/m)[0]===c.controller.raw.match(/^class SafeRedirect[\s\S]*?(?=^def )/m)[0]);
 ck("literal.failure",c.parent.raw.slice(c.parent.raw.indexOf("\nif __name__"))===c.controller.raw.slice(c.controller.raw.indexOf("\nif __name__")));
 ck("helper.exact",after.restore_original_guard11_passes.trimEnd()===c.helper.raw.trimEnd());
 ck("activation.path_only",before.activation_guard.replaceAll("original-guard11-ACTIVATE.json","original-guard12-ACTIVATE.json")===after.activation_guard);
 for(const n of ["validate_inputs","main"])round("component."+n,before[n],after[n],iv.component_operations[n]);
 ck("workflow.before",wi.before.whole_source===c.parent_workflow.raw&&eq(wi.before.pin,c.parent_workflow.pin));ck("workflow.after",wi.after.whole_source===c.workflow.raw&&eq(wi.after.pin,c.workflow.pin));
 ck("workflow.twelve_regions",wi.operations.length===12);round("workflow",c.parent_workflow.raw,c.workflow.raw,wi.operations);
 ck("main.exact_loop",before.main.slice(before.main.indexOf("    results=[]"),before.main.indexOf("    dependency_calls=")).replaceAll("ORIGINAL_GUARD11_SOURCE_BUILD","ORIGINAL_GUARD12_SOURCE_BUILD")===after.main.slice(after.main.indexOf("    results=[]"),after.main.indexOf("    dependency_calls=")));
 ck("main.only_new_audits",(after.main.match(/import_type_audit\(/g)||[]).length===1&&after.main.includes('"prior_passed_type_audit_reexecutions":0'));
 ck("main.restore_before_runtime",after.main.indexOf("restore_original_guard11_passes(")<after.main.indexOf("lean=install_runtime(m)"));
 ck("main.readiness",after.main.includes('if final["status"]=="PASS":')&&after.main.includes('if audit["status"]!="PASS":')&&after.main.includes('final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()'));
 return {scope:"structure_and_whole_inverse",comparisons:checks.length,checks,open_findings:checks.filter(x=>!x.pass)};
}

function guard12Data(c,H){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=H.equal,get=p=>JSON.parse(c.bag[p.git_blob].raw);
 const m=JSON.parse(c.manifest.raw),s=JSON.parse(c.selection.raw),a=JSON.parse(c.authority.raw),it=JSON.parse(c.interface.raw),tm=JSON.parse(c.template.raw),oldm=JSON.parse(c.parent_manifest.raw);
 for(const {name,pin}of c.current_refs)ck("input."+name,eq(H.textPin(c.bag[pin.git_blob].raw),pin));
 const authorityKeys=["selection","counts","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_reviews","historical_guard10_computational_probe","current_parent_selection_overlay","guard10_restoration","guard11_restoration"];
 for(const k of authorityKeys)ck("authority."+k,eq(m[k],a[k]));
 const selectionKeys=["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_bundle","public_types","source_reviews","current_parent_selection_overlay","guard10_restoration","guard11_restoration"];
 for(const k of selectionKeys)ck("selection."+k,eq(m[k],s[k]));
 const retainedKeys=["restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","guard10_restoration","runtime","limits","historical_dependency_authority","current_consumption_context","historical_guard9_quarantined_public_type_audit","historical_guard10_computational_probe","prior_core_public_type_audit","prior_guard3_public_type_audits","prior_guard4_public_type_audits","prior_guard6_public_type_audits","prior_guard7_public_type_audits","prior_guard8_public_type_audits","prior_guard9_public_type_audits","prior_guard10_public_type_audits"];
 for(const k of retainedKeys)ck("retained."+k,eq(m[k],oldm[k]));
 ck("manifest.schema",m.schema==="P196_ORIGINAL_GUARD12_NATIVE_MANIFEST_V1");ck("selection.schema",s.schema==="P196_ORIGINAL_GUARD12_EXACT_SELECTION_V1");
 ck("task",m.task===a.task&&m.task===s.task&&m.task==="root494839-original-guard12");ck("scope",m.result_scope===a.result_scope&&m.result_scope==="ACTUAL_LEAN_SOURCE_COMPILATION_ORDERED_AXIOMS_AND_IMPORTED_TYPES");
 ck("limits",eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1})&&eq(a.limits,m.limits));
 ck("disabled",a.status==="DISABLED_PENDING_ROOT_FREEZE"&&a.execution_authorized===false&&c.controller.raw.includes('PLAN_STATUS="DISABLED_PENDING_ROOT_FREEZE"'));
 for(const[k,v]of Object.entries({dependency_cache_rebuild_authorized:false,source_invocations_per_identity_in_this_run:1,prior_fresh_objects_copied:37,restored_provider_compiler_invocations:0,historical_objects_copied:0,historical_registry_or_ledger_writes:0,automatic_retry_allowed:false,separate_official_object_checker:false,prior_imported_type_audit_reexecutions:0,quarantined_original_objects_copied:0,quarantined_proof_source_recompilations:0,quarantined_imported_type_audit_invocations_max:0}))ck("authority_rule."+k,a[k]===v);
 ck("manifest.pin",eq(a.manifest,c.manifest.pin));ck("selection.pin",eq(m.selection,c.selection.pin)&&eq(a.selection,c.selection.pin));
 const counts={restored_fresh_objects:37,restored_object_bytes:35934504,restored_original_ordered_axioms:375,prior_core_public_types:19,prior_guard3_public_types:39,prior_guard4_public_types:65,prior_guard6_public_types:33,prior_guard7_public_types:39,prior_guard8_public_types:43,prior_guard9_public_types:37,prior_guard10_public_types:18,prior_imported_public_types:323,quarantined_original_objects:0,quarantined_object_bytes:0,quarantined_imported_type_audits_max:0,quarantined_public_types:0,quarantined_ordered_audits:0,quarantined_proof_source_recompilations:0,dependency_cache_sources:0,new_guard_sources:6,source_processes_max:6,dependency_ordered_axioms:0,new_guard_ordered_axioms:29,total_source_ordered_axioms:29,source_bytes:32050,imported_type_audits_max:6,core_public_types:0,new_public_types:36,bounded_computational_sources:0,bounded_computational_eval_commands:0,prior_guard11_public_types:30};
 ck("counts",eq(m.counts,counts)&&eq(it.counts,counts));
 const d=get(m.guard11_restoration),b=get(d.batch),p=get(d.original_manifest);
 ck("descriptor",eq(m.guard11_restoration,c.descriptor.pin));ck("prior11.pins",eq(d.original_manifest,c.parent_manifest.pin)&&eq(d.original_controller,c.parent.pin)&&eq(d.original_authority,c.parent_authority.pin));
 ck("prior11.runtime",eq(p.runtime,m.runtime)&&eq(p.limits,m.limits));for(const[k,v]of Object.entries(d.prior_restorations))ck("prior11."+k,eq(p[k],v)&&eq(m[k],v));
 ck("batch11.origin",b.run_id===52973407259&&b.head==="22b2a71228b5c784eba61789a78d9b4929de6de7"&&b.attempt===1&&eq(b.manifest,d.original_manifest)&&eq(b.selection,d.original_selection));
 ck("batch11.results",eq(b.results.map(x=>[x.index,x.status]),[[0,"PASS"],[1,"PASS"],[2,"PASS"]])&&b.uninvoked.length===0);
 ck("batch11.counts",b.source_compiler_invocations===3&&b.new_guard_source_compiler_invocations===3&&b.prior_fresh_objects_copied===34&&b.imported_type_audit_compiler_invocations===3&&b.dependency_cache_compiler_invocations===0&&b.restored_provider_compiler_invocations===0&&b.prior_passed_type_audit_reexecutions===0);
 const restKeys=["restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard6_restoration","guard7_restoration","guard8_restoration","guard9_restoration","guard10_restoration","guard11_restoration"],providers=restKeys.flatMap(k=>get(m[k]).rows);
 ck("providers.unique37",providers.length===37&&new Set(providers.map(x=>x.module)).size===37);ck("providers.bytes",providers.reduce((n,x)=>n+x.object.bytes,0)===35934504);
 const entered=new Set();for(const key of [...restKeys,"guard5_quarantine"]){const desc=get(m[key]),batch=get(desc.batch);for(const r of batch.results)entered.add(r.source.git_blob);}
 const ledger=get(m.current_consumption_context),history=get(m.historical_dependency_authority);
 ck("history.reference47",history.status==="ALL_47_TRANSITIVE_NONSTD_PROVIDER_PAIRS_MATCH_PREVIOUS_ACCEPTANCE"&&history.count===47&&history.records.length===47&&history.provider_native_calls===0);
 ck("ledger803",ledger.count===803&&ledger.consumed_source_ids.length===803&&new Set(ledger.consumed_source_ids).size===803);
 const ids=m.build_order.map(t=>t.source.git_blob);ck("subjects.six_unique",ids.length===6&&new Set(ids).size===6&&new Set(m.build_order.map(t=>t.module)).size===6);
 ck("subjects.exact_ids",eq(ids,a.source_ids)&&eq(ids,a.new_guard_source_ids)&&eq(a.dependency_cache_source_ids,[]));ck("subjects.no_reentry",ids.every(id=>!entered.has(id)&&!ledger.consumed_source_ids.includes(id)&&!providers.some(r=>r.source.git_blob===id)));
 ck("subjects.bytes",m.build_order.reduce((n,t)=>n+t.source.bytes,0)===32050);ck("subjects.audits",m.build_order.reduce((n,t)=>n+t.audits.length,0)===29);
 const bundle=get(m.source_bundle),types=get(m.public_types),graph=get(m.current_dependency_bindings),ov=get(m.current_parent_selection_overlay);
 ck("bundle.scope",bundle.schema==="P196_ORIGINAL_GUARD12_COMPLETE_SOURCE_BUNDLE_V1"&&bundle.rows.length===6&&bundle.source_byte_total===32050);
 ck("graph.counts",eq(graph.counts,{providers:37,selected:6,modules:43,selected_import_edges:8,missing:0,cycles:0}));
 ck("graph.providers",eq(graph.providers.map(x=>[x.module,x.source,x.object]),providers.map(x=>[x.module,x.source,x.object])));ck("graph.no_quarantine",eq(graph.quarantined,[]));
 ck("graph.selected",eq(graph.selected,m.build_order.map(t=>({index:t.index,module:t.module,source:t.source,imports:t.imports,role:t.role,partition:t.partition,evidence_kind:t.evidence_kind}))));
 ck("overlay.status",ov.status==="CURRENT_SELECTION_BINDINGS_NOT_NATIVE_ACCEPTANCE");
 for(const[o,k]of [["original_guard11_manifest","original_manifest"],["original_guard11_batch","batch"],["original_guard11_cache","cache"],["root_custody_review","root_custody_review"],["root_accepted_three","root_acceptance"]])ck("overlay."+o,eq(ov[o],d[k]));
 ck("overlay.subjects",eq(ov.unchanged_subjects,m.build_order.map(t=>({module:t.module,source:t.source,author_api:t.author_api}))));
 ck("overlay.parents",eq(ov.current_qualified_parents,graph.providers.slice(-3)));ck("overlay.edges",eq(ov.current_selected_dependencies,graph.selected_import_edges.filter(x=>x.kind==="EARLIER_SELECTED_NEW_SOURCE")));
 ck("overlay.no_change",ov.source_changes===0&&ov.source_execution===0&&ov.provider_replay===0);
 ck("types.schema",types.schema==="P196_ORIGINAL_GUARD12_PUBLIC_TYPE_CONTRACTS_V1");ck("types.core",types.core.rows.length===19);
 const sizes={prior_guard3_passed_modules:[15,18,6],prior_guard4_passed_modules:[18,9,10,16,12],prior_guard6_passed_modules:[27,6],prior_guard7_passed_modules:[28,3,6,2],prior_guard8_passed_modules:[24,2,6,11],prior_guard9_passed_modules:[14,5,10,8],prior_guard10_passed_modules:[11,3,4],prior_guard11_passed_modules:[11,12,7],new_modules:[14,9,4,3,2,4]};
 for(const[k,n]of Object.entries(sizes))ck("types.size."+k,eq(types[k].map(x=>x.rows.length),n));
 const ot=get(oldm.public_types);for(const k of ["core","prior_guard3_passed_modules","prior_guard4_passed_modules","prior_guard6_passed_modules","prior_guard7_passed_modules","prior_guard8_passed_modules","prior_guard9_passed_modules","prior_guard10_passed_modules"])ck("types.retained."+k,eq(types[k],ot[k]));
 ck("types.prior11",eq(types.prior_guard11_passed_modules,ot.new_modules));ck("types.prior11_receipts",eq(m.prior_guard11_public_type_audits.map(x=>x.receipt),b.imported_type_audit_results));
 ck("types.drivers",eq(m.new_source_public_type_audits,types.drivers)&&eq(m.public_type_audits_by_module,Object.fromEntries(m.build_order.map((t,i)=>[t.module,types.drivers[i]]))));
 for(const[k,v]of [["controller","controller"],["authority","authority"],["workflow","workflow"],["manifest","manifest"],["selection","selection"],["controller_inverse","controller_inverse"],["workflow_inverse","workflow_inverse"],["restoration_helper","helper"],["restoration_descriptor","descriptor"],["restoration_inverse","helper_inverse"],["activation_template","template"]])ck("interface."+k,eq(it[k],c[v].pin));
 ck("interface.scope",it.entry_contract.copied_prior_objects===37&&it.entry_contract.current_sources===6&&it.entry_contract.current_source_audits===29&&it.entry_contract.current_public_types===36&&it.entry_contract.accepted_source_reexecutions===0&&it.entry_contract.prior_type_reexecutions===0);
 ck("template.disabled",tm.status==="DISABLED_TEMPLATE_NOT_AN_ACTIVATION"&&tm.stage_commit==="ROOT_STAGE_COMMIT_REQUIRED");for(const k of ["controller","authority","manifest","selection","workflow"])ck("template."+k,eq(tm[k],c[k].pin));
 return {scope:"current_data_and_preserved_history",comparisons:checks.length,checks,open_findings:checks.filter(x=>!x.pass)};
}

function guard12Subjects(c,H){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=H.equal,get=p=>JSON.parse(c.bag[p.git_blob].raw),text=p=>c.bag[p.git_blob].raw,at=(x,p)=>p.reduce((v,k)=>v[k],x);
 const m=JSON.parse(c.manifest.raw),bundle=get(m.source_bundle),types=get(m.public_types),graph=get(m.current_dependency_bindings),known=new Set(graph.providers.map(x=>x.module)),edges=[];
 for(let i=0;i<m.build_order.length;i++){
  const t=m.build_order[i],src=text(t.source),driver=text(t.public_type_audit.source),row=bundle.rows[i],api=get(t.author_api),peer=get(t.independent_peer),binding=t.source_authority_binding;
  ck("subject"+i+".pin",eq(H.textPin(src),t.source)&&row.full_source===src);
  ck("subject"+i+".identity",t.index===i&&t.new_subject_index===i&&t.relative_source===t.module.replaceAll(".","/")+".lean"&&row.module===t.module&&eq(row.source,t.source)&&row.role===t.role);
  ck("subject"+i+".classification",t.role==="new_guard_source"&&t.status==="FRESH_NEW_SOURCE_UNCOMPILED"&&t.partition==="new_original_target_source"&&t.evidence_kind==="LEAN_THEOREM_AND_DEFINITION_SOURCE");
  ck("subject"+i+".imports",eq([...src.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),t.imports)&&t.imports.every(x=>known.has(x)||["Std","Lean"].includes(x)));
  ck("subject"+i+".unique_module",!known.has(t.module));
  for(const imp of t.imports)edges.push({from:t.module,to:imp,kind:graph.providers.some(x=>x.module===imp)?"ACTUAL_QUALIFIED_PROVIDER":"EARLIER_SELECTED_NEW_SOURCE"});
  ck("subject"+i+".options",eq(src.split("\n").filter(x=>x.startsWith("set_option ")),t.options));
  ck("subject"+i+".audits",eq(src.split("\n").filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits)&&t.literal_ordered_audits.length===t.audits.length);
  ck("subject"+i+".resolved_audit_names",eq(t.literal_ordered_audits.map(x=>t.module+"."+x.slice("#print axioms ".length)),t.audits));
  ck("subject"+i+".no_bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(src));
  ck("subject"+i+".source_peer",eq(at(api,binding.api_source_path),t.source)&&eq(at(peer,binding.peer_source_path),t.source)&&peer.status===binding.peer_status);
  ck("subject"+i+".source_review",eq(m.source_reviews.subjects[i],{module:t.module,source:t.source,author_api:t.author_api,independent_peer:t.independent_peer,source_authority_binding:binding}));
  const db=t.driver_authority,dp=get(db.independent_peer);
  ck("subject"+i+".driver_peer",eq(at(dp,db.peer_driver_path),t.public_type_audit.source)&&dp.status===db.peer_status);
  ck("subject"+i+".driver_pin",eq(H.textPin(driver),t.public_type_audit.source));
  ck("subject"+i+".driver_commands",eq(driver.split("\n").filter(x=>x.startsWith("#print axioms ")),t.audits.map(x=>"#print axioms "+x))&&(driver.match(/^example\b/gm)||[]).length===t.public_type_count);
  ck("subject"+i+".driver_no_bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(driver));
  const ty=types.new_modules[i];ck("subject"+i+".type_binding",ty.module===t.module&&eq(ty.source,t.source)&&ty.rows.length===t.public_type_count&&eq(m.new_source_public_type_audits[i],t.public_type_audit)&&eq(types.drivers[i],t.public_type_audit));
  for(let j=0;j<ty.rows.length;j++){const tr=ty.rows[j],dec=tr.author_declaration;
   ck("type"+i+"."+j+".header",tr.full_type===dec.full_header&&src.includes(dec.full_header));
   ck("type"+i+"."+j+".declaration",src.includes(dec.full_declaration.trimEnd())&&eq(H.textPin(dec.full_declaration),dec.declaration_identity));
   ck("type"+i+"."+j+".example",driver.includes(tr.example.trimEnd()));
   ck("type"+i+"."+j+".source",eq(dec.source,t.source)&&dec.qualified_name===tr.name);
  }
  known.add(t.module);
 }
 ck("graph.edges",eq(edges,graph.selected_import_edges));ck("graph.all43",known.size===43);
 return {scope:"six_source_and_complete_public_type_authority_bindings",comparisons:checks.length,checks,open_findings:checks.filter(x=>!x.pass),source_proof_replays:0,driver_evaluation:0};
}
