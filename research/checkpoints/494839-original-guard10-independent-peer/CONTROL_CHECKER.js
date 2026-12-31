function checkGuard10Control(q,H){
const checks=[],C=(n,p)=>checks.push({name:n,pass:!!p}),E=H.equal,J=w=>JSON.parse(w.raw);
const w=p=>{const r=q.bag[p.git_blob];if(!r)throw Error("Missing exact input "+p.git_blob);C("readback:"+p.git_blob,r.readback&&E(H.textPin(r.raw),p));return r;},j=p=>J(w(p));
const M=J(q.manifest),A=J(q.authority),S=J(q.selection),T=J(q.types),U=J(q.source_bundle),G=J(q.graph),P=J(q.parent_manifest),R=J(q.descriptor),B=j(R.batch),PT=j(P.public_types),V=J(q.controller_inverse),F=J(q.interface);
const extract=(s,n)=>{const a=s.indexOf("def "+n+"(");if(a<0)throw Error(n);const m=s.slice(a+1).match(/\n(?=def |class |if __name__)/);return s.slice(a,m?a+1+m.index:s.length).trimEnd()+"\n";};
const apply=(s,ops,rev,label)=>{for(const [i,o]of (rev?[...ops].reverse():ops).entries()){const a=rev?o.after:o.before,b=rev?o.before:o.after;C(label+":"+i,s.slice(o.at_utf16,o.at_utf16+a.length)===a);s=s.slice(0,o.at_utf16)+b+s.slice(o.at_utf16+a.length);}return s;};
C("controller_pin",E(H.textPin(q.controller.raw),V.current));C("parent_pin",E(H.textPin(q.parent.raw),V.parent));
C("whole_before",V.complete_before===q.parent.raw);C("whole_after",V.complete_after===q.controller.raw);
C("13_exact_whole_regions",V.operations.length===13);
C("whole_forward",apply(q.parent.raw,V.operations,false,"forward")===q.controller.raw);
C("whole_reverse",apply(q.controller.raw,V.operations,true,"reverse")===q.parent.raw);
C("added_helper_pin",E(V.added_helper,q.helper.pin));C("added_helper_inverse",E(V.added_helper_inverse,q.helper_inverse.pin));
C("helper_exact_full_body",extract(q.controller.raw,"restore_original_guard9_passes")===q.helper.raw.trimEnd()+"\n");
const oldnames=[...q.parent.raw.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]),newnames=[...q.controller.raw.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]);
C("31_parent_functions",oldnames.length===31);C("32_current_functions",newnames.length===32);
C("only_new_helper",E(newnames.filter(n=>!oldnames.includes(n)),["restore_original_guard9_passes"]));C("no_old_function_removed",oldnames.every(n=>newnames.includes(n)));
for(const n of oldnames.filter(n=>!["activation_guard","validate_inputs","main"].includes(n)))C("literal_function:"+n,extract(q.parent.raw,n)===extract(q.controller.raw,n));
for(const [n,ops]of Object.entries(V.component_operations)){C("component_forward:"+n,apply(extract(q.parent.raw,n),ops,false,"component_"+n)===extract(q.controller.raw,n));C("component_reverse:"+n,apply(extract(q.controller.raw,n),ops,true,"component_reverse_"+n)===extract(q.parent.raw,n));}
const cl=s=>s.slice(s.indexOf("class SafeRedirect"),s.indexOf("def ",s.indexOf("class SafeRedirect")));
C("redirect_class_literal",cl(q.parent.raw)===cl(q.controller.raw));
C("failure_boundary_literal",q.parent.raw.slice(q.parent.raw.indexOf("if __name__"))===q.controller.raw.slice(q.controller.raw.indexOf("if __name__")));
C("disabled_status",q.controller.raw.includes('PLAN_STATUS="PREPARED_DISABLED"')&&A.status==="PREPARED_DISABLED"&&A.execution_authorized===false);
C("authority_pin_literal",q.controller.raw.includes("AUTHORITY_PIN="+JSON.stringify(q.authority.pin)));
C("manifest_pin_literal",q.controller.raw.includes("MANIFEST_PIN="+JSON.stringify(q.manifest.pin)));
for(const [k,n]of Object.entries({controller:"controller",authority:"authority",workflow:"workflow",manifest:"manifest",selection:"selection",source_bundle:"source_bundle",public_types:"types",current_dependencies:"graph",controller_inverse:"controller_inverse",workflow_inverse:"workflow_inverse",restoration_helper:"helper",restoration_descriptor:"descriptor",restoration_inverse:"helper_inverse",preentry_projection_correction:"correction_inverse"}))C("interface_pin:"+k,E(F[k],q[n].pin));
C("current_schema",M.schema==="P196_ORIGINAL_GUARD10_NATIVE_MANIFEST_V1"&&S.schema==="P196_ORIGINAL_GUARD10_EXACT_SELECTION_V1");
C("exact_scope",M.result_scope===A.result_scope&&M.result_scope==="ACTUAL_LEAN_SOURCE_COMPILATION_ORDERED_AXIOMS_AND_IMPORTED_TYPES_WITH_ONE_BOUNDED_COMPUTATIONAL_STDOUT");
C("task_join",M.task===S.task&&M.task===A.task&&M.task===F.task&&M.task==="root494839-original-guard10");
C("selection_pin",E(M.selection,q.selection.pin)&&E(A.selection,q.selection.pin));C("authority_manifest",E(A.manifest,q.manifest.pin));
const authorityKeys=["selection","counts","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_reviews","computational_probe"];
for(const k of authorityKeys)C("authority_field:"+k,E(M[k],A[k]));
const selectionKeys=["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_bundle","public_types","source_reviews"];
for(const k of selectionKeys)C("selection_field:"+k,E(S[k],M[k]));
for(const k of ["runtime","limits","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","prior_core_public_type_audit","prior_guard3_public_type_audits","prior_guard4_public_type_audits","prior_guard6_public_type_audits","prior_guard7_public_type_audits","prior_guard8_public_type_audits"])C("literal_parent_data:"+k,E(M[k],P[k]));
C("same_limits",E(M.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1})&&E(M.limits,A.limits)&&E(M.limits,F.limits));
for(const [k,v]of Object.entries({dependency_cache_rebuild_authorized:false,source_invocations_per_identity_in_this_run:1,prior_fresh_objects_copied:31,restored_provider_compiler_invocations:0,historical_objects_copied:0,historical_registry_or_ledger_writes:0,automatic_retry_allowed:false,separate_official_object_checker:false,prior_imported_type_audit_reexecutions:0,quarantined_original_objects_copied:0,quarantined_proof_source_recompilations:0,quarantined_imported_type_audit_invocations_max:0}))C("authority_permission:"+k,E(A[k],v));
C("source_peer_gate",A.source_reviews.all_selected_source_peers_closed===true);
const ledger=j(M.current_consumption_context),hist=j(M.historical_dependency_authority);
C("803_historical_consumed",ledger.count===803&&ledger.consumed_source_ids.length===803&&new Set(ledger.consumed_source_ids).size===803);
C("historical_reference_only",hist.status==="ALL_47_TRANSITIVE_NONSTD_PROVIDER_PAIRS_MATCH_PREVIOUS_ACCEPTANCE"&&hist.count===hist.records.length&&hist.count===47&&hist.provider_native_calls===0);
C("new_restoration_binding",E(M.guard9_restoration,q.descriptor.pin));
C("actual_manifest_parent",E(R.original_manifest,q.parent_manifest.pin)&&E(M.historical_guard9_manifest,q.parent_manifest.pin));
for(const [k,p]of Object.entries(R.prior_restorations))C("all_prior_restorations:"+k,E(M[k],P[k])&&E(M[k],p));
C("historical_quarantine_driver",E(P.quarantined_public_type_audit,M.historical_guard9_quarantined_public_type_audit));
C("prior9_full_type_receipts",E(M.prior_guard9_public_type_audits.map(x=>x.receipt),B.imported_type_audit_results));
C("finite21_current_qualified_pin",E(M.prior_guard9_public_type_audits[0].qualified_receipt,R.rows[3].qualified_receipt));
C("finite21_original_source_pin",E(M.prior_guard9_public_type_audits[0].source,R.rows[3].source));
C("finite21_corrected_type_descriptor",E(M.prior_guard9_public_type_audits[0].descriptor,M.historical_guard9_quarantined_public_type_audit));
for(const x of M.prior_guard9_public_type_audits){C("prior9_type_status:"+x.module,x.receipt.status==="PASS"&&x.receipt.exit_code===0);C("prior9_receipt_hash:"+x.module,E(H.textPin(JSON.stringify(x.receipt,null,2)+"\n"),x.receipt_pin)||E(j(x.receipt_pin),x.receipt));C("prior9_qualified_pin:"+x.module,R.rows.some(r=>r.module===x.module&&E(r.qualified_receipt,x.qualified_receipt)));}
const counts={restored_fresh_objects:31,restored_object_bytes:33188632,restored_original_ordered_axioms:338,prior_core_public_types:19,prior_guard3_public_types:39,prior_guard4_public_types:65,prior_guard6_public_types:33,prior_guard7_public_types:39,prior_guard8_public_types:43,prior_guard9_public_types:37,prior_imported_public_types:275,quarantined_original_objects:0,quarantined_object_bytes:0,quarantined_imported_type_audits_max:0,quarantined_public_types:0,quarantined_ordered_audits:0,quarantined_proof_source_recompilations:0,dependency_cache_sources:0,new_guard_sources:4,source_processes_max:4,dependency_ordered_axioms:0,new_guard_ordered_axioms:21,total_source_ordered_axioms:21,source_bytes:22259,imported_type_audits_max:4,core_public_types:0,new_public_types:29,bounded_computational_sources:1,bounded_computational_eval_commands:1};
for(const[k,v]of Object.entries(counts))C("count:"+k,M.counts[k]===v);
C("exact_count_fields",E(M.counts,counts)&&E(M.counts,F.counts));
C("source_bundle_pin",E(M.source_bundle,q.source_bundle.pin));C("types_pin",E(M.public_types,q.types.pin));C("graph_pin",E(M.current_dependency_bindings,q.graph.pin));
C("source_bundle_schema",U.schema==="P196_ORIGINAL_GUARD10_COMPLETE_SOURCE_BUNDLE_V1"&&U.rows.length===4&&U.source_byte_total===22259);
const targets=M.build_order,ids=targets.map(x=>x.source.git_blob),providers=[...J(q.parent_dependencies).providers,...R.rows];
C("four_unique_targets",targets.length===4&&new Set(ids).size===4&&new Set(targets.map(x=>x.module)).size===4);
C("authority_exact_selection",E(ids,A.source_ids)&&E(ids,A.new_guard_source_ids)&&E(A.dependency_cache_source_ids,[]));
C("no_historical_consumed_identity",ids.every(x=>!ledger.consumed_source_ids.includes(x)));
const entered=B.results.map(r=>r.source.git_blob);C("no_guard9_reentry",ids.every(x=>!entered.includes(x)));
C("no_provider_reentry",ids.every(x=>!providers.some(r=>r.source.git_blob===x)));
C("31_provider_rows",providers.length===31&&new Set(providers.map(r=>r.module)).size===31);
C("graph_provider_identity",E(G.providers.map(r=>[r.module,r.source,r.object]),providers.map(r=>[r.module,r.source,r.object])));
C("graph_selected_identity",E(G.selected,targets.map(t=>({index:t.index,module:t.module,source:t.source,imports:t.imports,role:t.role,partition:t.partition,evidence_kind:t.evidence_kind}))));
C("graph_counts",E(G.counts,{providers:31,selected:4,modules:35,selected_import_edges:4,missing:0,cycles:0})&&E(G.quarantined,[]));
C("graph_authority",E(G.guard9_acceptance,q.acceptance.pin)&&E(G.guard9_inventory,q.inventory.pin));
const seen=new Set(providers.map(r=>r.module)),path=(a,ks)=>ks.reduce((x,k)=>x?.[k],a);
for(const t of targets){
 const i=t.index,n=t.module,b=U.rows[i],src=b.full_source,api=j(t.author_api),peer=j(t.independent_peer),binding=t.source_authority_binding;
 C("target_position:"+i,i===t.new_subject_index&&targets[i]===t&&t.role==="new_guard_source");
 C("target_path:"+i,t.relative_source===n.replace(/\./g,"/")+".lean");
 C("target_bytes:"+i,E(H.textPin(src),t.source)&&E(b.source,t.source)&&b.module===n&&b.role===t.role);
 const imports=[...src.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
 C("literal_imports:"+i,E(imports,t.imports));C("topological_imports:"+i,imports.every(x=>seen.has(x)||["Std","Lean"].includes(x)));
 C("literal_options:"+i,E(src.split("\n").filter(x=>x.startsWith("set_option ")),t.options));
 C("literal_source_audits:"+i,E(src.split("\n").filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits));
 C("no_source_bypass:"+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(src));
 C("source_authority_api:"+i,E(path(api,binding.api_source_path),t.source));
 C("source_authority_peer:"+i,E(path(peer,binding.peer_source_path),t.source)&&peer.status===binding.peer_status);
 C("source_review_row:"+i,E(M.source_reviews.subjects[i],{module:n,source:t.source,author_api:t.author_api,independent_peer:t.independent_peer,source_authority_binding:binding}));
 if(t.driver_authority){
  const db=t.driver_authority,dp=j(db.independent_peer),pin=path(dp,db.peer_driver_path);
  C("driver_peer:"+i,E(pin,t.public_type_audit.source)&&dp.status===db.peer_status);
  if(db.overlay){const o=j(db.overlay);C("driver_overlay:"+i,E(o.subject,t.source)&&E(o.base_complete_api,t.author_api)&&E(o.driver.source,pin));}
 }
 if(i<2){
  const oi=i===0?3:4,previous=P.build_order[oi];
  C("original_descriptor:"+i,t.original_guard9_index===oi&&E(t.historical_guard9_descriptor,previous)&&E(t.original_guard9_source,previous.source));
  for(const k of ["imports","options","audits","literal_ordered_audits","public_type_audit"])C("retained_subject_interface:"+i+":"+k,E(t[k],previous[k]));
  if(i===1){const no=B.uninvoked.find(x=>x.index===4);C("explicit_uninvoked_exact",E(no.source,t.source)&&E(t.source,previous.source)&&no.module===n&&no.status==="EXPLICIT_UNINVOKED"&&no.compiler_invocations===0&&t.original_guard9_disposition==="EXPLICIT_UNINVOKED"&&t.status==="UNCHANGED_EXPLICIT_UNINVOKED"&&t.partition==="guard9_explicit_uninvoked");}
  else{
   const iv=j(t.measured_repair.inverse),receipt=j(t.measured_repair.original_receipt),diag=w(t.measured_repair.original_stdout),old=w(previous.source).raw,br=B.results.find(x=>x.index===3);
   C("measured_rejected_exact",br.status==="REJECTED"&&E(br.source,previous.source)&&E(receipt,br.original)&&t.original_guard9_disposition==="REJECTED"&&t.status==="FRESH_MEASURED_REPAIR_UNCOMPILED"&&t.partition==="measured_guard9_repair");
   C("measured_diagnostic",diag.pin.bytes===receipt.stdout.bytes&&diag.pin.sha256===receipt.stdout.sha256);
   C("measured_whole_sources",E(iv.before.source,previous.source)&&E(iv.after.source,t.source)&&iv.before.source_text===old&&iv.after.source_text===src);
   C("unchanged_measured_driver",E(iv.public_type_driver_unchanged,t.public_type_audit.source));
   C("one_measured_region",iv.changes.length===1&&t.measured_repair.operations===1);
   const o=iv.changes[0];C("measured_inverse_both_directions",old.split(o.before).length===2&&src.split(o.after).length===2&&old.replace(o.before,o.after)===src&&src.replace(o.after,o.before)===old);
  }
 }else C("fresh_new_partition:"+i,t.status==="FRESH_NEW_SOURCE_UNCOMPILED"&&t.partition==="new_guarded_collar_source");
 C("evidence_kind:"+i,t.evidence_kind===(i===3?"BOUNDED_COMPUTATIONAL_EVIDENCE_NO_THEOREM":"LEAN_THEOREM_AND_DEFINITION_SOURCE"));
 seen.add(n);
}
C("source_totals",targets.reduce((s,t)=>s+t.source.bytes,0)===22259&&targets.reduce((s,t)=>s+t.audits.length,0)===21);
C("public_type_schema",T.schema==="P196_ORIGINAL_GUARD10_PUBLIC_TYPE_CONTRACTS_V1");
for(const k of ["core","prior_guard3_passed_modules","prior_guard4_passed_modules","prior_guard6_passed_modules","prior_guard7_passed_modules","prior_guard8_passed_modules"])C("literal_prior_type_contracts:"+k,E(T[k],PT[k]));
C("same_finite21_type_contract",E(T.historical_guard9_quarantined_type_contract.module,PT.quarantined_module));
C("same_finite21_old_driver",E(T.historical_guard9_quarantined_type_contract.driver,PT.quarantined_driver));
C("same_finite21_old_driver_inverse",E(T.historical_guard9_quarantined_type_contract.inverse,PT.quarantined_driver_inverse));
C("same_finite21_old_driver_peer",E(T.historical_guard9_quarantined_type_contract.peer,PT.quarantined_driver_peer));
C("new_type_shape",E(T.new_modules.map(x=>x.rows.length),[11,3,11,4]));
C("prior9_type_shape",E(T.prior_guard9_passed_modules.map(x=>x.rows.length),[14,5,10,8]));
const p9=T.prior_guard9_passed_modules;
C("prior9_finite21_type_rows",E(p9[0],PT.quarantined_module));
for(let i=1;i<4;i++)C("prior9_passed_type_rows:"+i,E(p9[i],PT.new_modules[i-1]));
C("exact_driver_array",E(T.drivers,M.new_source_public_type_audits)&&E(M.public_type_audits_by_module,Object.fromEntries(targets.map((x,i)=>[x.module,T.drivers[i]]))));
let rowCount=0;
for(const [i,group]of T.new_modules.entries()){
 const d=T.drivers[i],t=targets[i],src=U.rows[i].full_source,driver=w(d.source).raw;
 C("driver_target:"+i,E(d,t.public_type_audit)&&E(d.audits,t.audits)&&d.public_type_count===group.rows.length&&group.module===t.module&&E(group.source,t.source));
 C("driver_path:"+i,d.relative_source===d.module.replace(/\./g,"/")+".lean");
 C("driver_import:"+i,E([...driver.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),[t.module]));
 C("driver_examples_count:"+i,[...driver.matchAll(/^example\b/gm)].length===d.public_type_count);
 C("driver_ordered_audits:"+i,E(driver.split("\n").filter(x=>x.startsWith("#print axioms ")),d.audits.map(x=>"#print axioms "+x)));
 C("driver_no_bypass_or_eval:"+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(driver));
 for(const r of group.rows){
  const name=r.name;rowCount++;
  C("full_header:"+name,src.includes(r.full_type));
  C("full_example:"+name,driver.includes(r.example));
  C("declaration_name:"+name,r.module===t.module&&name.startsWith(t.module+"."));
  const a=r.author_declaration;
  C("author_full_header:"+name,a.full_header===r.full_type);
  if(a.source)C("author_source:"+name,E(a.source,t.source));
  if(a.header_identity)C("author_header_hash:"+name,E(H.textPin(a.full_header),a.header_identity));
  if(a.full_declaration)C("author_declaration_extent:"+name,src.includes(a.full_declaration));
 }
}
C("29_total_new_types",rowCount===29);
const probe=targets[3],program=U.rows[3].full_source;
C("bounded_probe_zero_axioms",E(probe.audits,[])&&probe.public_type_count===4);
C("one_exact_eval",E(program.split("\n").filter(x=>x.startsWith("#eval ")),["#eval rows"]));
C("probe_exact_binding",E(M.computational_probe.source,probe.source)&&M.computational_probe.module===probe.module);
C("probe_scope",M.computational_probe.theorem_count===0&&M.computational_probe.definition_count===4&&M.computational_probe.cases===56&&M.computational_probe.further_transitions===60&&M.computational_probe.stdout_role==="BOUNDED_COMPUTATIONAL_EVIDENCE_NOT_KERNEL_THEOREM");
C("probe_no_expansion",M.computational_probe.no_new_search_or_cases===true&&M.computational_probe.raw_stdout_must_be_preserved===true);
C("probe_reference_pin",E(M.computational_probe.expected_reference,probe.computational_output.expected_reference));w(M.computational_probe.expected_reference);
const main=extract(q.controller.raw,"main"),invoke=extract(q.controller.raw,"invoke_original_guard"),audit=extract(q.controller.raw,"audits");
C("one_new_restoration_call",main.split("restore_original_guard9_passes(m,imports,ready)").length===2);
C("no_current_quarantine_execution",!main.includes("restore_original_guard8_quarantine(")&&!main.includes("quarantined_finite21_public_types"));
C("prior_proofs_and_types_not_entered",main.indexOf("restore_original_guard9_passes")<main.indexOf("install_runtime(m)")&&main.indexOf("install_runtime(m)")<main.indexOf('for index,target in enumerate(m["build_order"])'));
C("original_invocation_once_per_target",main.split("invoke_original_guard(").length===2);
C("blocked_targets_not_consumed",main.includes('"status":"EXPLICIT_UNINVOKED","blocked_imports":blockers,"compiler_invocations":0')&&main.indexOf("if blockers:")<main.indexOf("receipt=invoke_original_guard"));
C("unchanged_dependency_object_before_entry",main.includes('"Unchanged exact dependency "+name'));
C("fresh_object_not_ready_before_type_pass",main.indexOf('if audit["status"]!="PASS":')<main.indexOf('final["usable_fresh_object"]=True')&&main.includes('final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()'));
C("evidence_kind_retained",main.includes('"evidence_kind":target["evidence_kind"]'));
C("old_finite21_qualification_retained",main.includes('"historical_guard9_quarantine_qualification":m["prior_guard9_public_type_audits"][0]["qualified_receipt"]'));
C("31_prior_no_replay_counts",main.includes('"prior_ready_object_count":31')&&main.includes('"copied_dependency_count":31')&&main.includes('"prior_guard9_public_type_audit_compiler_invocations":0'));
C("probe_raw_streams_retained",invoke.includes("STDOUT.txt")&&invoke.includes("STDERR.txt")&&main.includes('"computational_probe":m["computational_probe"]'));
C("whole_batch_requires_all_qualified",main.includes('return 0 if len(results)==m["counts"]["new_guard_sources"] and all(r["usable_fresh_object"] for r in results) else 1'));
C("no_control_or_source_invocations",q.source_or_controller_invocations===0&&q.binary_acquisitions===0);
return {schema:"P196_GUARD10_INDEPENDENT_CONTROL_DATA_CHECKS_V1",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
