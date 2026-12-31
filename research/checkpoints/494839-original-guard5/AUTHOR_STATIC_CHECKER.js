function checkGuard5(c,H){
 const out=[];const canonical=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canonical).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";
 const eq=(a,b)=>canonical(a)===canonical(b), ck=(n,b)=>{out.push({name:n,pass:!!b});},pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const block=(s,name)=>{const start=s.indexOf("def "+name+"(");if(start<0)throw Error("missing "+name);let end=s.length;const re=/\n(?=[^\s#\n])/g;re.lastIndex=start;for(let m;(m=re.exec(s));){const tail=s.slice(m.index+1);if(tail.startsWith("def ")||tail.startsWith("class ")||tail.startsWith("if __name__")){end=m.index+1;break;}}return s.slice(start,end).trimEnd();};
 const invert=(name,old,next,ops)=>{let x=old;for(const [i,o]of ops.entries()){ck(name+".forward_region."+i,x.slice(o.offset,o.offset+o.before.length)===o.before);x=x.slice(0,o.offset)+o.after+x.slice(o.offset+o.before.length);}ck(name+".forward_whole",x===next);for(const [i,o]of [...ops].reverse().entries()){ck(name+".reverse_region."+i,x.slice(o.offset,o.offset+o.after.length)===o.after);x=x.slice(0,o.offset)+o.before+x.slice(o.offset+o.after.length);}ck(name+".reverse_whole",x===old);};
 ck("current.controller_pin",eq(H.textPin(c.controller),c.controller_pin));ck("parent.controller_pin",eq(H.textPin(c.parent),c.parent_pin));
 invert("controller",c.parent,c.controller,c.controller_ops);invert("workflow",c.parent_workflow,c.workflow,c.workflow_ops);
 invert("helper",c.helper_before,c.helper,c.helper_ops);
 for(const n of c.unchanged_functions)ck("unchanged_body."+n,block(c.parent,n)===block(c.controller,n));
 ck("function_count",Array.from(c.controller.matchAll(/^def (\w+)\(/gm)).length===26);
 ck("fourth_helper_literal",block(c.controller,"restore_original_guard4_passes")===c.helper.trimEnd());
 ck("unchanged_redirect",c.parent.slice(c.parent.indexOf("class SafeRedirect"),c.parent.indexOf("def request"))===c.controller.slice(c.controller.indexOf("class SafeRedirect"),c.controller.indexOf("def request")));
 ck("unchanged_failure_tail",c.parent.slice(c.parent.lastIndexOf('if __name__'))===c.controller.slice(c.controller.lastIndexOf('if __name__')));
 ck("disabled.controller",c.controller.includes('PLAN_STATUS="DISABLED_PREPARATION_ONLY"'));
 ck("disabled.authority",c.authority.status==="DISABLED_PENDING_ROOT_FREEZE"&&c.authority.execution_authorized===false);
 for(const [name,p]of Object.entries({MANIFEST_PIN:c.manifest_pin,AUTHORITY_PIN:c.authority_pin}))ck("current.global."+name,eq(JSON.parse(c.controller.match(new RegExp("^"+name+"=(.*)$","m"))[1]),p));
 ck("current.workflow_pin",eq(JSON.parse(c.workflow.match(/CONTROLLER_PIN=(\{[^\n]+\})/)[1]),c.controller_pin));
 for(const key of ["selection","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","source_reviews","historical_dependency_authority","current_consumption_context"])ck("authority."+key,eq(c.authority[key],c.manifest[key]));
 for(const key of ["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","source_bundle","public_types","source_reviews"])ck("selection."+key,eq(c.selection[key],c.manifest[key]));
 ck("manifest.selection",eq(c.manifest.selection,c.selection_pin));ck("authority.manifest",eq(c.authority.manifest,c.manifest_pin));
 ck("runtime.unchanged",eq(c.manifest.runtime,c.oldmanifest.runtime));ck("limits.unchanged",eq(c.manifest.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 ck("workflow.no_checkout",!c.workflow.includes("actions/checkout"));ck("workflow.upload_always",c.workflow.includes("if: always()"));
 ck("workflow.new_activation",c.workflow.includes("research/checkpoints/494839-original-guard5/ACTIVATE.json")&&!c.workflow.includes("original-guard4"));
 ck("workflow.one_attempt",c.workflow.includes("github.run_attempt == 1"));ck("workflow360_unchanged",c.workflow.includes("timeout-minutes: 360")&&c.parent_workflow.includes("timeout-minutes: 360"));
 ck("history47.literal",c.historical.count===47&&c.historical.records.length===47&&c.historical.provider_native_calls===0);
 ck("consumption803.literal",c.ledger.count===803&&new Set(c.ledger.consumed_source_ids).size===803);
 const targets=c.manifest.build_order;const providers=[...c.r1.rows,...c.r2.rows,...c.r3.rows,...c.r4.rows];
 ck("seventeen.provider_count",providers.length===17&&new Set(providers.map(x=>x.module)).size===17);
 ck("seventeen.object_bytes",providers.reduce((s,x)=>s+x.object.bytes,0)===23344616);
 ck("seventeen.audits",providers.reduce((s,x)=>s+x.audits.length,0)===242);
 ck("five.new_object_bytes",c.r4.rows.reduce((s,x)=>s+x.object.bytes,0)===2560040);
 ck("four.unique_sources",targets.length===4&&new Set(targets.map(x=>x.module)).size===4&&new Set(targets.map(x=>x.source.git_blob)).size===4);
 ck("source.bytes",targets.reduce((s,x)=>s+x.source.bytes,0)===23718);
 ck("source.audits",targets.reduce((s,x)=>s+x.audits.length,0)===24);
 ck("source.no_consumed803",targets.every(x=>!c.ledger.consumed_source_ids.includes(x.source.git_blob)));
 const entered=new Set(c.entered_source_ids);
 ck("source.no_prior_guard_reentry",targets.every(x=>!entered.has(x.source.git_blob)));
 ck("guard4.result_indices",eq(c.batch.results.map(x=>x.index),[0,1,2,3,4,6]));ck("guard4.result_statuses",eq(c.batch.results.map(x=>x.status),["PASS","PASS","PASS","REJECTED","PASS","PASS"]));
 ck("guard4.uninvoked",eq(c.batch.uninvoked.map(x=>x.index),[5,7])&&c.batch.uninvoked.every(x=>x.status==="EXPLICIT_UNINVOKED"&&x.compiler_invocations===0));
 ck("guard4.invocations",c.batch.source_compiler_invocations===6&&c.batch.new_guard_source_compiler_invocations===6&&c.batch.dependency_cache_compiler_invocations===0&&c.batch.restored_provider_compiler_invocations===0);
 ck("guard4.cache",c.cache.rows.length===0&&c.cache.verified_new_guard_objects.length===5&&c.cache.copied_dependency_count===12);
 ck("guard4.frozen_manifest",eq(c.batch.manifest,c.r4.original_manifest)&&eq(c.batch.selection,c.r4.original_selection));
 ck("guard4.inventory",c.inventory.schema===c.r4.original_cloud_inventory_schema&&c.inventory.files.length===218&&c.inventory.counts.files===218&&c.inventory.all_decoded_byte_identities_verified===true&&c.inventory.all_raw_blobs_published===true);
 const members=new Map(c.inventory.files.map(x=>[x.path,pin(x)]));
 for(const [kind,item]of Object.entries(c.r4.archive_control_members)){ck("control_member."+kind,eq(members.get(item.path),item.pin));ck("control_bytes."+kind,eq(H.textPin(c.text_members[item.pin.git_blob]),item.pin));}
 const safe=new Set();for(const row of providers){ck("provider.order."+row.module,row.imports.every(n=>safe.has(n)||["Lean","Std"].includes(n)));safe.add(row.module);}
 for(const [i,t]of targets.entries()){
  const row=c.bundle.rows[i],s=row.full_source;ck("subject.position."+i,t.index===i&&t.new_subject_index===i&&row.index===i&&row.module===t.module);
  ck("subject.source_pin."+i,eq(H.textPin(s),t.source)&&eq(row.source,t.source));
  ck("subject.imports."+i,eq([...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),t.imports));
  ck("subject.closed_imports."+i,t.imports.every(n=>safe.has(n)||["Lean","Std"].includes(n)));safe.add(t.module);
  ck("subject.options."+i,eq(s.split("\n").filter(x=>x.startsWith("set_option ")),t.options));
  ck("subject.audit_commands."+i,eq(s.split("\n").filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits));
  ck("subject.audit_counts."+i,t.audits.length===t.literal_ordered_audits.length);
  ck("subject.no_bypass."+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(s));
  if(i<3){const oi=[3,5,7][i],prior=c.oldmanifest.build_order[oi];
   for(const key of ["imports","options","audits","literal_ordered_audits"])ck("prior_preserved."+i+"."+key,eq(t[key],prior[key]));
   ck("prior_binding."+i,t.original_guard4_index===oi&&eq(t.historical_guard4_descriptor,prior)&&eq(t.original_guard4_source,prior.source));
   if(i>0){const u=c.batch.uninvoked.find(x=>x.index===oi);ck("prior_no_entry.same_source."+i,eq(t.source,prior.source)&&eq(t.source,u.source)&&u.compiler_invocations===0);}
   else{const inv=c.repair_inverse;
    ck("repair.original",eq(H.textPin(inv.complete_before),t.original_guard4_source));
    ck("repair.current",eq(H.textPin(inv.complete_after),t.source)&&inv.complete_after===s);
    invert("repair",inv.complete_before,inv.complete_after,inv.sequential_operations);
    ck("repair.evidence_receipt",eq(inv.measured_evidence.receipt,t.measured_repair.original_receipt));
    ck("repair.evidence_stdout",eq(inv.measured_evidence.stdout,t.measured_repair.original_stdout));
    ck("repair.source_api",eq(c.nfa_api.subject.source,t.source)&&c.nfa_api.subject.source_text===s);
    ck("repair.audit_api",eq(c.nfa_api.subject.audits.map(x=>x.expected_stdout_name),t.audits));
   }
  }else{const a=c.collared_api;ck("collared.api",a.module===t.module&&eq(a.source,t.source)&&eq(a.imports,t.imports));
   ck("collared.audits",eq(a.ordered_audits,t.literal_ordered_audits)&&eq(t.audits,a.ordered_audits.map(x=>a.module+"."+x.slice(14))));
   const numeric=c.r3.rows.find(x=>x.module==="P196.OriginalArithmeticGuard.Numeric");
   ck("collared.original_numeric",eq(a.dependency.source,numeric.source)&&eq(a.dependency.object,numeric.object));
  }
 }
 ck("new_public_type_count",c.types.new_modules.reduce((s,x)=>s+x.rows.length,0)===59);
 ck("new_public_type_partition",eq(c.types.new_modules.map(x=>x.rows.length),[27,24,2,6]));
 ck("old_types_preserved",c.types.core.rows.length===19&&eq(c.types.prior_guard3_passed_modules.map(x=>x.rows.length),[15,18,6])&&eq(c.types.prior_guard4_passed_modules.map(x=>x.rows.length),[18,9,10,16,12]));
 ck("driver_map",eq(c.manifest.new_source_public_type_audits,c.types.drivers));
 for(const [i,g]of c.types.new_modules.entries()){
  const t=targets[i],s=c.bundle.rows[i].full_source,d=c.types.drivers[i],raw=c.drivers[d.source.git_blob];
  ck("type.source."+i,g.module===t.module&&eq(g.source,t.source));ck("type.driver_pin."+i,eq(H.textPin(raw),d.source));
  ck("type.driver_labels."+i,eq(raw.split("\n").filter(x=>x.startsWith("#print axioms ")),d.audits.map(x=>"#print axioms "+x)));
  ck("type.complete_public_names."+i,d.public_type_count===g.rows.length&&d.audits.every(n=>g.rows.some(r=>r.name===n))&&eq(d.audits,t.audits));
  ck("type.driver_no_bypass."+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(raw));
  ck("type.module_mapping."+i,eq(c.manifest.public_type_audits_by_module[t.module],d));
  for(const [j,r]of g.rows.entries()){ck("type.literal_header."+i+"."+j,s.slice(r.source_start_utf16,r.source_start_utf16+r.full_type.length)===r.full_type);
   ck("type.import_example."+i+"."+j,raw.includes("@"+r.name));}
 }
 for(const [position,row]of c.r4.rows.entries()){
  const i=row.index,b=c.batch.results.find(x=>x.index===i);ck("restore4.original_target."+i,eq(row.original_target,c.oldmanifest.build_order[i]));
  ck("restore4.original_receipt."+i,eq(row.original_receipt,b.original));ck("restore4.qualified."+i,eq(row.qualified_receipt,b));ck("restore4.cache."+i,eq(row.fresh_cache_row,c.cache.verified_new_guard_objects[position]));
  ck("restore4.index."+i,row.restored_index===position+12);ck("restore4.source_object."+i,eq(row.source,row.fresh_cache_row.fresh.source)&&eq(row.object,row.fresh_cache_row.fresh.object));
  for(const [kind,path]of Object.entries(row.archive_members)){ck("restore4.member."+i+"."+kind,eq(members.get(path),row.member_pins[kind]));if(kind!=="object")ck("restore4.bytes."+i+"."+kind,eq(H.textPin(c.text_members[row.member_pins[kind].git_blob]),row.member_pins[kind]));}
  const consumed=JSON.parse(c.text_members[row.member_pins.consumed.git_blob]),started=JSON.parse(c.text_members[row.member_pins.process_started.git_blob]);
  ck("restore4.consumed."+i,eq(consumed.target,row.original_target)&&eq(consumed.limits,c.manifest.limits)&&consumed.role==="new_guard_source"&&consumed.reentry_allowed===false&&consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY");
  ck("restore4.started."+i,started.new_guard_source_compiler_invocations===1&&started.dependency_cache_compiler_invocations===0&&eq(started.source,row.source)&&started.pid>0);
  ck("restore4.command."+i,consumed.command.length===6&&eq(consumed.command.slice(1,4),["-j","1","-o"])&&consumed.command[5]===row.original_target.relative_source);
  ck("restore4.receipt_pass."+i,row.original_receipt.status==="PASS"&&row.original_receipt.exit_code===0&&row.qualified_receipt.usable_fresh_object===true&&row.original_receipt.adoptable_object===true);
  ck("restore4.receipt_limits."+i,eq(row.original_receipt.limits,c.manifest.limits));ck("restore4.receipt_audit_names."+i,eq(row.original_receipt.printed_axioms.map(x=>x.declaration),row.audits));
  ck("restore4.stderr_empty."+i,c.text_members[row.member_pins.stderr.git_blob]==="");
 }
 ck("prior65.receipt_list",eq(c.batch.imported_type_audit_results,c.r4.prior_public_type_audits.map(x=>x.receipt))&&c.batch.imported_type_audit_compiler_invocations===5);
 for(const a of c.r4.prior_public_type_audits){const i=a.original_index;ck("prior65.receipt."+i,eq(a.receipt,c.batch.results.find(x=>x.index===i).imported_type_audit)&&a.receipt.status==="PASS"&&a.receipt.exit_code===0);
  ck("prior65.count."+i,a.receipt.public_type_count===a.descriptor.public_type_count&&eq(a.receipt.source,a.descriptor.source));
  for(const [kind,path]of Object.entries(a.archive_members)){ck("prior65.member."+i+"."+kind,eq(members.get(path),a.member_pins[kind]));if(kind!=="object")ck("prior65.bytes."+i+"."+kind,eq(H.textPin(c.text_members[a.member_pins[kind].git_blob]),a.member_pins[kind]));}
 }
 ck("guard.only4_selected",c.manifest.counts.new_guard_sources===4&&c.controller.includes('len(results)+len(uninvoked)==m["counts"]["new_guard_sources"]')&&c.controller.includes('return 0 if len(results)==m["counts"]["new_guard_sources"]'));
 ck("guard.restore_order",c.controller.indexOf("ready,additional=restore_original_guard2_passes")<c.controller.indexOf("ready,third=restore_original_guard3_passes")&&c.controller.indexOf("ready,third=restore_original_guard3_passes")<c.controller.indexOf("ready,fourth=restore_original_guard4_passes")&&c.controller.indexOf("ready,fourth=restore_original_guard4_passes")<c.controller.indexOf("lean=install_runtime(m)",c.controller.indexOf("def main")));
 ck("guard.preserved123_no_replay",c.controller.includes('"prior_guard3_public_type_audit_compiler_invocations":0')&&c.controller.includes('"prior_guard4_public_type_audit_compiler_invocations":0'));
 ck("guard.complete_measured_inverse",c.controller.includes('inv["complete_before"]==original and inv["complete_after"]==text')&&c.controller.includes('len(inv["sequential_operations"])==3'));
 ck("all_source_peers_closed",c.manifest.source_reviews.all_selected_source_peers_closed===true);
 ck("root_only.activation_disabled",c.template.status==="DISABLED_TEMPLATE_NOT_AN_ACTIVATION"&&c.template.stage_commit==="ROOT_PREPARED_COMMIT_SHA");
 for(const key of ["controller","authority","manifest","selection","workflow"])ck("template."+key,eq(c.template[key],c[key+"_pin"]));
 return {schema:"P196_ORIGINAL_GUARD5_STATIC_AUTHOR_CHECKS_V1",status:out.every(x=>x.pass)?"PASS":"FAIL",checks:out,counts:{comparisons:out.length,failures:out.filter(x=>!x.pass).length},source_execution:0,controller_execution:0,archive_requests:0,provider_compiler_invocations:0};
}