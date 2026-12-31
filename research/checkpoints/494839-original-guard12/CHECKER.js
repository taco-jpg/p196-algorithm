function checkGuard12(I,read,H){
const checks=[],Q=(id,v)=>{checks.push({id,pass:!!v});},eq=H.equal,raw=p=>read(p.git_blob),J=p=>JSON.parse(raw(p)),A=k=>J(I.files[k]),T=k=>raw(I.files[k]),at=(o,p)=>p.reduce((x,k)=>x[k],o);
const block=(s,name)=>{const m=new RegExp("^def "+name+"\\b","m").exec(s);if(!m)throw Error(name);const r=s.slice(m.index),n=/\n(?=(?:def |class |if __name__))/g.exec(r);return(n?r.slice(0,n.index):r).replace(/\s+$/,"")+"\n";};
for(const[k,p]of Object.entries(I.files))Q("whole_pin:"+k,eq(H.textPin(raw(p)),p));
for(const x of I.original_text_members)Q("original_member_pin:"+x.path,eq(H.textPin(raw(x.pin)),x.pin));
const m=A("manifest"),s=A("selection"),a=A("authority"),g=A("graph"),ty=A("types"),bun=A("bundle"),d=A("descriptor"),b=A("original_batch"),c=A("original_cache"),inv=A("original_inventory"),review=A("original_review"),ad=A("original_acceptance"),oldM=A("parent_manifest"),oldTy=A("parent_types"),oldG=A("parent_graph"),o=A("overlay"),limits={timeout_seconds:1200,address_space_bytes:6442450944,jobs:1};
Q("limits_all",eq(m.limits,limits)&&eq(s.limits,limits)&&eq(a.limits,limits)&&eq(oldM.limits,limits));
Q("fixed6",m.build_order.length===6&&eq(m.build_order,s.build_order));
Q("bytes32050",m.build_order.reduce((n,t)=>n+t.source.bytes,0)===32050);
Q("audits29",m.build_order.reduce((n,t)=>n+t.audits.length,0)===29);
Q("types36",m.build_order.reduce((n,t)=>n+t.public_type_count,0)===36);
Q("current_counts",eq(m.counts,s.counts)&&eq(m.counts,a.counts)&&m.counts.restored_fresh_objects===37&&m.counts.restored_object_bytes===35934504&&m.counts.restored_original_ordered_axioms===375&&m.counts.prior_imported_public_types===323&&m.counts.bounded_computational_sources===0&&m.counts.bounded_computational_eval_commands===0);
for(const k of["selection","counts","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_reviews","historical_guard10_computational_probe","current_parent_selection_overlay","guard10_restoration","guard11_restoration"])Q("authority_join:"+k,eq(m[k],a[k]));
for(const k of["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_bundle","public_types","source_reviews","current_parent_selection_overlay","guard10_restoration","guard11_restoration"])Q("selection_join:"+k,eq(m[k],s[k]));
Q("parent34_literal",eq(g.providers.slice(0,34),oldG.providers));
Q("new3_provider_dictionary",eq(g.providers.slice(34),o.current_qualified_parents));
Q("37_unique",g.providers.length===37&&new Set(g.providers.map(x=>x.module)).size===37);
Q("43_total",eq(g.counts,{providers:37,selected:6,modules:43,selected_import_edges:8,missing:0,cycles:0}));
Q("source_reviews_closed",m.source_reviews.all_selected_source_peers_closed===true);
const seen=new Set(g.providers.map(x=>x.module));
for(let i=0;i<m.build_order.length;i++){
const t=m.build_order[i],v=I.subjects[i],st=raw(t.source),dr=raw(t.public_type_audit.source),api=J(t.author_api),peer=J(t.independent_peer);
Q("subject_pin:"+i,eq(H.textPin(st),t.source)&&eq(t.source,v.source));
Q("driver_pin:"+i,eq(H.textPin(dr),t.public_type_audit.source)&&eq(t.public_type_audit.source,v.driver));
Q("api_peer_binding:"+i,eq(at(api,t.source_authority_binding.api_source_path),t.source)&&eq(at(peer,t.source_authority_binding.peer_source_path),t.source)&&peer.status===t.source_authority_binding.peer_status);
Q("driver_peer_binding:"+i,eq(at(peer,t.driver_authority.peer_driver_path),t.public_type_audit.source)&&peer.status===t.driver_authority.peer_status);
const imports=[...st.matchAll(/^import (\S+)/gm)].map(x=>x[1]);
Q("imports:"+i,eq(imports,t.imports)&&t.imports.every(n=>seen.has(n)||["Std","Lean"].includes(n)));
Q("current_entry_index:"+i,t.index===i&&t.new_subject_index===i&&t.role==="new_guard_source"&&t.partition==="new_original_target_source"&&t.status==="FRESH_NEW_SOURCE_UNCOMPILED"&&t.relative_source===t.module.replace(/\./g,"/")+".lean");
Q("source_options:"+i,eq(st.split("\n").filter(x=>x.startsWith("set_option ")),t.options));
Q("source_commands:"+i,eq(st.split("\n").filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits)&&t.literal_ordered_audits.length===t.audits.length);
Q("source_no_bypass:"+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(st));
Q("driver_labels:"+i,eq([...dr.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.audits));
Q("driver_examples:"+i,[...dr.matchAll(/^example\b/gm)].length===t.public_type_count);
Q("source_bundle:"+i,eq(bun.rows[i].source,t.source)&&bun.rows[i].full_source===st);
Q("type_module:"+i,ty.new_modules[i].module===t.module&&eq(ty.new_modules[i].source,t.source)&&ty.new_modules[i].rows.length===t.public_type_count);
for(const z of ty.new_modules[i].rows){Q("complete_header:"+z.name,st.slice(z.author_declaration.source_start_utf16,z.author_declaration.source_end_utf16)===z.author_declaration.full_declaration&&z.full_type===z.author_declaration.full_header);Q("retained_type_example:"+z.name,dr.includes(z.example.trimEnd()));}
Q("no_provider_reentry:"+i,!g.providers.some(p=>p.source.git_blob===t.source.git_blob));
Q("no_original11_reentry:"+i,!b.results.some(r=>r.source.git_blob===t.source.git_blob));seen.add(t.module);
}
Q("new_type_rows",eq(ty.new_modules.map(x=>x.rows.length),[14,9,4,3,2,4]));
Q("prior11_types_literal",eq(ty.prior_guard11_passed_modules,oldTy.new_modules));
for(const k of Object.keys(oldTy).filter(k=>k==="core"||/^prior_guard\d+_passed_modules$/.test(k)))Q("all_prior_types_literal:"+k,eq(ty[k],oldTy[k]));
Q("prior30_receipts",eq(m.prior_guard11_public_type_audits.map(x=>x.receipt),b.imported_type_audit_results));
Q("history_probe_literal",eq(m.historical_guard10_computational_probe,oldM.historical_guard10_computational_probe));
Q("inventory_shape",inv.schema==="P196_ORIGINAL_GUARD11_RAW_INVENTORY_V1"&&inv.status==="ALL_RAW_FILES_HASH_VERIFIED_AND_STORED"&&inv.files.length===496&&inv.counts.files===496&&inv.files.reduce((n,x)=>n+x.bytes,0)===4220796&&inv.counts.bytes===4220796);
Q("root_review",review.status==="PASS"&&review.counts.findings===0&&review.counts.comparisons===76&&review.checks.length===76&&review.checks.every(x=>x.pass===true));
Q("root_acceptance",ad.schema==="P196_ORIGINAL_GUARD11_ACCEPTED_OBJECTS_V1"&&ad.status==="THREE_QUALIFIED_ORIGINAL_OBJECTS"&&ad.accepted.length===3&&eq(ad.root_review,d.root_custody_review)&&eq(ad.inventory,d.inventory));
Q("original_run",b.run_id===52973407259&&b.head==="22b2a71228b5c784eba61789a78d9b4929de6de7"&&b.attempt===1&&eq(b.manifest,d.original_manifest)&&eq(b.selection,d.original_selection));
Q("original_three_pass",eq(b.results.map(x=>x.index),[0,1,2])&&b.results.every(x=>x.status==="PASS")&&b.uninvoked.length===0&&b.source_compiler_invocations===3&&b.imported_type_audit_compiler_invocations===3&&b.restored_provider_compiler_invocations===0&&b.prior_fresh_objects_copied===34);
Q("original_cache",c.restored_rows.length===34&&c.copied_dependency_count===34&&c.verified_new_guard_objects.length===3&&c.rows.length===0);
const byPath=new Map(inv.files.map(x=>[x.path,{git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}]));
for(const x of I.original_text_members)Q("inventory_member:"+x.path,eq(byPath.get(x.path),x.pin));
const auditRows=text=>[...text.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs)].map(x=>({declaration:x[1],axioms:x[2]===undefined?[]:x[2].split(",").map(z=>z.trim()).filter(Boolean)}));
for(let i=0;i<3;i++){
const r=d.rows[i],orig=ad.accepted[i],p=J(r.receipt),q=J(r.qualified_receipt),ta=J(r.imported_type_receipt),con=J(r.evidence.consumed.pin),start=J(r.evidence.process_started.pin),entry=J(r.type_evidence.entry.pin);
Q("root_row_literal:"+i,Object.entries(orig).every(([k,v])=>eq(r[k],v)));
Q("root_row_index:"+i,r.index===i&&r.restored_index===34+i&&r.kind==="ORIGINAL_GUARD11_FRESH_OBJECT"&&eq(r.original_target,oldM.build_order[i]));
Q("source_pass:"+i,p.status==="PASS"&&p.exit_code===0&&p.original_invocations===1&&p.adoptable_object===true&&eq(p.source,r.source)&&eq(p.candidate_object,r.object)&&eq(p.limits,limits));
Q("qualified_pass:"+i,q.status==="PASS"&&q.usable_fresh_object===true&&eq(q,b.results[i])&&eq(q.original,p)&&eq(q.imported_type_audit,ta));
for(const side of["stdout","stderr"]){const st=raw(r.evidence[side].pin),pin=H.textPin(st);Q("source_stream:"+i+":"+side,p[side].bytes===pin.bytes&&p[side].sha256===pin.sha256);}
Q("source_audits:"+i,eq(auditRows(raw(r.evidence.stdout.pin)),p.printed_axioms)&&eq(p.printed_axioms,r.source_audits)&&eq(p.printed_axioms.map(x=>x.declaration),r.audits));
Q("consumed_marker:"+i,con.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&con.reentry_allowed===false&&eq(con.target,r.original_target)&&eq(con.limits,limits)&&con.command.length===6&&eq(con.command.slice(1,4),["-j","1","-o"]));
Q("started_marker:"+i,eq(start.source,r.source)&&start.module===r.module&&start.dependency_cache_compiler_invocations===0&&start.new_guard_source_compiler_invocations===1&&Number.isInteger(start.pid)&&start.pid>0);
Q("type_pass:"+i,ta.status==="PASS"&&ta.exit_code===0&&eq(ta.source,r.type_descriptor.source)&&ta.public_type_count===r.imported_public_type_count&&ta.original_subject_proof_recompilations===0&&ta.accepted_provider_source_invocations===0);
for(const side of["stdout","stderr"])Q("type_stream:"+i+":"+side,eq(H.textPin(raw(r.type_evidence[side].pin)),ta[side]));
Q("type_audits:"+i,eq(auditRows(raw(r.type_evidence.stdout.pin)),ta.printed_axioms)&&eq(ta.printed_axioms.map(x=>x.declaration),r.audits));
Q("type_entry:"+i,eq(entry.source,ta.source)&&eq(entry.command,ta.command)&&entry.automatic_retry_allowed===false&&entry.original_subject_proof_recompilations===0&&entry.accepted_provider_source_invocations===0);
Q("empty_stderr:"+i,raw(r.evidence.stderr.pin)===""&&raw(r.type_evidence.stderr.pin)==="");
Q("type_descriptor:"+i,eq(r.type_descriptor,oldM.new_source_public_type_audits[i])&&eq(c.verified_new_guard_objects[i],{module:r.module,fresh:{index:i,source:r.source,object:r.object,origin:"ORIGINAL_GUARD11_SOURCE_BUILD"}}));
for(const k of["source","object","receipt","qualified_receipt"])Q("receipt_carrier:"+i+":"+k,eq(r.evidence[k].pin,r[k]));
}
Q("copy_byte_total",d.rows.reduce((n,x)=>n+x.object.bytes,0)===1764928&&g.providers.reduce((n,x)=>n+x.object.bytes,0)===35934504);
Q("copy_audit_type_totals",d.rows.reduce((n,x)=>n+x.source_audit_count,0)===25&&d.rows.reduce((n,x)=>n+x.imported_public_type_count,0)===30);
const parent=T("parent_controller"),current=T("controller"),names=[...parent.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]),changed=["activation_guard","validate_inputs","main"];
for(const n of names.filter(n=>!changed.includes(n)))Q("literal_function:"+n,block(parent,n)===block(current,n));
Q("34_functions",[...current.matchAll(/^def (\w+)\(/gm)].length===34);
Q("new_helper_literal",block(current,"restore_original_guard11_passes")===T("helper"));
for(const k of["helper_inverse","controller_inverse","workflow_inverse"]){const z=A(k),before=z.before.whole_source,after=z.after.whole_source;let f=before,r=after;for(const op of z.operations){Q("inverse_forward_region:"+k+":"+op.before_start_utf16,f.slice(op.before_start_utf16,op.before_start_utf16+op.before.length)===op.before);f=f.slice(0,op.before_start_utf16)+op.after+f.slice(op.before_start_utf16+op.before.length);}for(const op of z.operations.slice().reverse()){Q("inverse_reverse_region:"+k+":"+op.after_start_utf16,r.slice(op.after_start_utf16,op.after_start_utf16+op.after.length)===op.after);r=r.slice(0,op.after_start_utf16)+op.before+r.slice(op.after_start_utf16+op.after.length);}Q("whole_inverse:"+k,f===after&&r===before&&eq(H.textPin(before),z.before.pin)&&eq(H.textPin(after),z.after.pin));}
const main=block(current,"main"),validate=block(current,"validate_inputs");
Q("restoration_before_runtime",main.indexOf("restore_original_guard11_passes")<main.indexOf("install_runtime"));
Q("audit_before_ready",main.indexOf("audit=import_type_audit")<main.indexOf('final["usable_fresh_object"]=True')&&main.includes('final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()'));
Q("no_entry_blocker",main.indexOf('if blockers:')<main.indexOf("receipt=invoke_original_guard"));
Q("current_consumed11_guard",validate.includes('batch10["results"]+batch11["results"]')&&validate.includes('r10["rows"]+r11["rows"]'));
Q("disabled",a.execution_authorized===false&&a.status==="DISABLED_PENDING_ROOT_FREEZE"&&current.includes('PLAN_STATUS="DISABLED_PENDING_ROOT_FREEZE"'));
const frozenA={...a,status:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE",execution_authorized:true};
Q("root_two_authority_changes",eq(frozenA,A("frozen_authority")));
Q("root_two_controller_changes",current.replace('PLAN_STATUS="DISABLED_PENDING_ROOT_FREEZE"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace("AUTHORITY_PIN="+JSON.stringify(I.files.authority),"AUTHORITY_PIN="+JSON.stringify(I.files.frozen_authority))===T("frozen_controller"));
Q("root_one_workflow_change",T("workflow").replace("CONTROLLER_PIN="+JSON.stringify(I.files.controller),"CONTROLLER_PIN="+JSON.stringify(I.files.frozen_controller))===T("frozen_workflow"));
Q("activation_only_contract",block(current,"activation_guard").includes('len(files)==1')&&block(current,"activation_guard").includes('run["run_attempt"]==a["run_attempt"]==1')&&block(current,"activation_guard").includes('files[0]["status"]=="added"'));
Q("no_checkout",!T("workflow").includes("actions/checkout"));
return{schema:"P196_ORIGINAL_GUARD12_AUTHOR_STATIC_CHECKS_V1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{static_javascript_comparisons:1,python_controller:0,lean_source:0,provider:0,original_endpoint:0,ref:0}};
}
