function checkGuard9Controls(c,H,wholeBlock){
 const checks=[],eq=H.equal,ck=(name,pass)=>checks.push({name,pass:!!pass});
 const read=p=>{const t=c.blobs[p.git_blob];if(typeof t!=="string")throw Error("Missing text "+p.git_blob);return t;},j=p=>JSON.parse(read(p));
 const pin=(n,p)=>ck(n,eq(H.textPin(read(p)),p)),m=j(c.manifest),s=j(c.selection),a=j(c.authority),old=j(c.parent_manifest);
 const ctrl=read(c.controller),parent=read(c.parent_controller),workflow=read(c.workflow),oldworkflow=read(c.parent_workflow);
 const types=j(m.public_types),oldtypes=j(old.public_types),bundle=j(m.source_bundle),graph=j(m.current_dependency_bindings),r8=j(m.guard8_restoration),q8=j(m.guard8_quarantine),b=j(c.original_batch);
 for(const [n,p] of Object.entries(c.named_inputs))pin("whole input "+n,p);
 for(const [label,iv,before,after]of[["controller",j(c.controller_inverse),parent,ctrl],["workflow",j(c.workflow_inverse),oldworkflow,workflow]]){
  ck(label+" whole endpoints",iv.before.source_text===before&&iv.after.source_text===after);
  let raw=before;
  for(const [i,op]of iv.operations.entries()){ck(label+" forward "+i,raw.slice(op.at_utf16,op.at_utf16+op.before.length)===op.before);raw=raw.slice(0,op.at_utf16)+op.after+raw.slice(op.at_utf16+op.before.length);}
  ck(label+" complete forward",raw===after);
  for(let i=iv.operations.length-1;i>=0;i--){const op=iv.operations[i];ck(label+" reverse "+i,raw.slice(op.at_utf16,op.at_utf16+op.after.length)===op.after);raw=raw.slice(0,op.at_utf16)+op.before+raw.slice(op.at_utf16+op.after.length);}
  ck(label+" complete reverse",raw===before);
 }
 const priorNames=[...parent.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]),names=[...ctrl.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]);
 ck("29 prior plus two additive helpers",priorNames.length===29&&names.length===31&&new Set(names).size===31);
 for(const n of priorNames)if(!["activation_guard","validate_inputs","main"].includes(n))ck("literal old function "+n,wholeBlock(parent,"def",n)===wholeBlock(ctrl,"def",n));
 ck("literal safe redirect",wholeBlock(parent,"class","SafeRedirect")===wholeBlock(ctrl,"class","SafeRedirect"));
 ck("exact PASS helper",wholeBlock(ctrl,"def","restore_original_guard8_passes")===read(c.restorer));
 ck("exact quarantine helper",wholeBlock(ctrl,"def","restore_original_guard8_quarantine")===read(c.quarantine_helper));
 ck("activation body only temporary path",wholeBlock(ctrl,"def","activation_guard")===wholeBlock(parent,"def","activation_guard").replace("original-guard8-ACTIVATE.json","original-guard9-ACTIVATE.json"));
 for(const [n,p]of[["MANIFEST_PIN",c.manifest],["AUTHORITY_PIN",c.authority]])ck("exact literal "+n,eq(JSON.parse(ctrl.match(new RegExp("^"+n+"=(.*)$","m"))[1]),p));
 ck("workflow controller pin",workflow.includes("CONTROLLER_PIN="+JSON.stringify(c.controller)));
 ck("disabled controls",a.status==="DISABLED_PREPARATION_ONLY"&&a.execution_authorized===false&&ctrl.includes('PLAN_STATUS="DISABLED_PREPARATION_ONLY"'));
 ck("distinct first-entry paths",m.task===a.task&&m.task==="root494839-original-guard9"&&m.workflow_path===".github/workflows/research-494839-original-guard9-once.yml"&&m.activation_path==="research/checkpoints/494839-original-guard9/ACTIVATE.json"&&workflow.includes(m.activation_path));
 ck("literal runtime and limits",eq(m.runtime,old.runtime)&&eq(m.limits,old.limits)&&eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 for(const k of ["selection","counts","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","quarantined_public_type_audit","current_dependency_bindings","source_reviews"])ck("authority field "+k,eq(m[k],a[k]));
 for(const k of ["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","quarantined_public_type_audit","current_dependency_bindings","source_bundle","public_types","source_reviews"])ck("selection field "+k,eq(m[k],s[k]));
 for(const k of ["historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","prior_core_public_type_audit","prior_guard3_public_type_audits","prior_guard4_public_type_audits","prior_guard6_public_type_audits","prior_guard7_public_type_audits"])ck("historical data literal "+k,eq(m[k],old[k]));
 ck("full fixed count dictionary",eq(m.counts,c.expected_counts));
 ck("exact proof subject totals",m.build_order.length===5&&m.build_order.reduce((n,t)=>n+t.source.bytes,0)===37803&&m.build_order.reduce((n,t)=>n+t.audits.length,0)===30&&m.build_order.reduce((n,t)=>n+t.public_type_count,0)===37);
 ck("original8 exact run/head/outcomes",b.run_id===52959955222&&b.head==="469383b0f992b610a0f76d7190b5e61dc4e46d6b"&&b.attempt===1&&eq(b.manifest,c.parent_manifest)&&eq(b.results.map(r=>r.index),[0,1,2,3,4,5])&&eq(b.results.map(r=>r.status),["PASS","PASS","PASS","PASS","IMPORT_TYPE_AUDIT_REJECTED","REJECTED"])&&eq(b.uninvoked.map(r=>r.index),[6])&&b.uninvoked[0].compiler_invocations===0);
 ck("original8 actual call counts",b.source_compiler_invocations===6&&b.new_guard_source_compiler_invocations===6&&b.dependency_cache_compiler_invocations===0&&b.restored_provider_compiler_invocations===0&&b.prior_fresh_objects_copied===23&&b.imported_type_audit_compiler_invocations===5);
 const inventory=j(r8.inventory),review=j(r8.root_custody_review),accepted=j(r8.root_acceptance);
 ck("actual inventory schema",inventory.counts.files===379&&inventory.counts.bytes===3200056&&inventory.files.length===379);
 ck("Root actual review field",review.checks.open_findings===0&&review.counts.total_ready_objects===27&&review.counts.total_public_types===238);
 ck("four accepted and distinct quarantine",accepted.accepted.length===4&&accepted.quarantined.module===q8.module&&eq(accepted.quarantined.source,q8.source)&&b.results[4].index===4&&eq(accepted.quarantined.object,q8.object));
 const ledger=j(m.current_consumption_context),ids=m.build_order.map(t=>t.source.git_blob),entered=b.results.map(t=>t.source.git_blob);
 ck("historical803 consumed context",ledger.count===803&&ledger.consumed_source_ids.length===803&&new Set(ledger.consumed_source_ids).size===803);
 ck("no consumed or prior8 source replay",new Set(ids).size===5&&ids.every(x=>!ledger.consumed_source_ids.includes(x)&&!entered.includes(x))&&!ids.includes(q8.source.git_blob));
 ck("authority exact selected identities",eq(ids,a.source_ids)&&eq(ids,a.new_guard_source_ids)&&a.dependency_cache_source_ids.length===0);
 const priorProviders=j(old.current_dependency_bindings).providers;
 ck("literal prior23 provider rows",eq(graph.providers.slice(0,23),priorProviders));
 ck("four exact provider additions",eq(graph.providers.slice(23).map(r=>[r.module,r.source,r.object]),r8.rows.map(r=>[r.module,r.source,r.object])));
 ck("all27 provider totals",graph.providers.length===27&&new Set(graph.providers.map(r=>r.module)).size===27&&graph.providers.reduce((n,r)=>n+r.object.bytes,0)===31089632);
 const allProviderRows=["restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard6_restoration","guard7_restoration","guard8_restoration"].flatMap(k=>j(m[k]).rows);
 ck("runtime graph exact provider projection",eq(graph.providers.map(r=>[r.module,r.source,r.object]),allProviderRows.map(r=>[r.module,r.source,r.object])));
 const ready=new Set(graph.providers.map(r=>r.module));
 ck("quarantine separate from qualified readiness",!ready.has(q8.module)&&graph.quarantined.source.git_blob===q8.source.git_blob&&eq(graph.quarantined.object,q8.object));
 for(let i=0;i<m.build_order.length;i++){
  const t=m.build_order[i],label=i+":"+t.module,raw=read(t.source),dr=read(t.public_type_audit.source),api=j(t.author_api),peer=j(t.independent_peer);
  pin(label+" source",t.source);pin(label+" driver",t.public_type_audit.source);
  ck(label+" indices/path",t.index===i&&t.new_subject_index===i&&t.role==="new_guard_source"&&t.relative_source===t.module.replaceAll(".","/")+".lean");
  ck(label+" complete carrier",bundle.rows[i].module===t.module&&eq(bundle.rows[i].source,t.source)&&bundle.rows[i].full_source===raw&&bundle.rows[i].role===t.role);
  ck(label+" imports/topology",eq(raw.split("\n").filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).trim().split(/\s+/)),t.imports)&&t.imports.every(x=>ready.has(x)||["Std","Lean"].includes(x)));
  ck(label+" options",eq(raw.split("\n").filter(x=>x.startsWith("set_option ")),t.options));
  ck(label+" source commands",eq(raw.split("\n").filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits)&&t.literal_ordered_audits.length===t.audits.length);
  ck(label+" complete types",t.public_type_count===t.public_type_audit.public_type_count&&t.public_type_count===types.new_modules[i].rows.length&&[...dr.matchAll(/^example\b/gm)].length===t.public_type_count);
  ck(label+" exact driver audits",eq(t.public_type_audit.audits,t.audits)&&eq(dr.split("\n").filter(x=>x.startsWith("#print axioms ")),t.audits.map(x=>"#print axioms "+x)));
  ck(label+" no proof bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(raw)&&!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(dr));
  let aps=api,ps=peer;for(const k of t.source_authority_binding.api_source_path)aps=aps[k];for(const k of t.source_authority_binding.peer_source_path)ps=ps[k];
  ck(label+" exact source API/peer",eq(aps,t.source)&&eq(ps,t.source)&&peer.status===t.source_authority_binding.peer_status);
  ck(label+" source review authority",eq(m.source_reviews.subjects[i],{module:t.module,source:t.source,author_api:t.author_api,independent_peer:t.independent_peer,source_authority_binding:t.source_authority_binding}));
  ck(label+" driver/source type dictionary",types.new_modules[i].module===t.module&&eq(types.new_modules[i].source,t.source)&&eq(m.new_source_public_type_audits[i],t.public_type_audit)&&eq(m.public_type_audits_by_module[t.module],t.public_type_audit));
  for(const [n,row]of types.new_modules[i].rows.entries()){ck(label+" complete example "+n,dr.includes(row.example.trimEnd()));ck(label+" complete source header "+n,raw.includes(row.full_type));}
  if(t.driver_authority){const db=t.driver_authority,dp=j(db.independent_peer);let value=dp;for(const k of db.peer_driver_path)value=value[k];ck(label+" distinct driver authority",eq(value,t.public_type_audit.source)&&dp.status===db.peer_status);if(db.overlay){const ov=j(db.overlay);ck(label+" exact driver overlay",eq(ov.subject,t.source)&&eq(ov.base_complete_api,t.author_api)&&eq(ov.driver.source,t.public_type_audit.source));}}
  if(i===1||i===2){const oi=i===1?5:6,prev=old.build_order[oi];ck(label+" original descriptor",t.original_guard8_index===oi&&eq(t.historical_guard8_descriptor,prev)&&eq(t.original_guard8_source,prev.source));
   for(const k of ["imports","options","audits","literal_ordered_audits","public_type_audit"])ck(label+" unchanged interface "+k,eq(t[k],prev[k]));
   if(i===2){const n=b.uninvoked.find(x=>x.index===6);ck(label+" exact no-entry",eq(n.source,t.source)&&eq(prev.source,t.source)&&t.partition==="guard8_explicit_uninvoked"&&t.status==="UNCHANGED_EXPLICIT_UNINVOKED");}
   else {const result=b.results[5],iv=j(t.measured_repair.inverse);ck(label+" exact consumed failure",eq(j(t.measured_repair.original_receipt),result.original)&&result.status==="REJECTED"&&t.partition==="measured_guard8_repair");
    ck(label+" exact inverse endpoints",eq(iv.old_source,prev.source)&&eq(iv.new_source,t.source)&&iv.complete_before===read(prev.source)&&iv.complete_after===raw);
    let text=iv.complete_before;ck(label+" three measured edits",iv.operations.length===3&&t.measured_repair.operations===3);
    for(const [n,op]of iv.operations.entries()){ck(label+" forward source region "+n,text.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before);text=text.slice(0,op.offset_utf16)+op.after+text.slice(op.offset_utf16+op.before.length);}ck(label+" full measured successor",text===raw);
    for(let n=iv.operations.length-1;n>=0;n--){const op=iv.operations[n];ck(label+" reverse source region "+n,text.slice(op.offset_utf16,op.offset_utf16+op.after.length)===op.after);text=text.slice(0,op.offset_utf16)+op.before+text.slice(op.offset_utf16+op.after.length);}ck(label+" full measured inverse",text===iv.complete_before);
    const stdout=H.textPin(read(t.measured_repair.original_stdout));ck(label+" original measured stdout",stdout.bytes===result.original.stdout.bytes&&stdout.sha256===result.original.stdout.sha256);
   }
  }else ck(label+" fresh reviewed source",t.status==="FRESH_NEW_SOURCE_UNCOMPILED"&&t.partition==="new_guarded_collar_source");
  ck(label+" distinct module",!ready.has(t.module));ready.add(t.module);
 }
 ck("whole source bundle counts",bundle.schema==="P196_ORIGINAL_GUARD9_EXACT_SOURCE_BUNDLE_V1"&&bundle.rows.length===5&&bundle.source_byte_total===37803);
 for(const k of ["core","prior_guard3_passed_modules","prior_guard4_passed_modules","prior_guard6_passed_modules","prior_guard7_passed_modules"])ck("literal passed type catalogue "+k,eq(types[k],oldtypes[k]));
 ck("newly passed43 retained",eq(types.prior_guard8_passed_modules,oldtypes.new_modules.slice(0,4)));
 ck("original four passed type receipts",eq(m.prior_guard8_public_type_audits.map(x=>x.receipt),b.imported_type_audit_results.slice(0,4)));
 ck("all current driver dictionaries",eq(types.drivers,m.new_source_public_type_audits)&&eq(types.drivers,m.build_order.map(t=>t.public_type_audit)));
 const qd=m.quarantined_public_type_audit,qtext=read(qd.source);
 ck("quarantine exact driver/source",eq(qd,types.quarantined_driver)&&eq(qd,q8.new_driver)&&eq(qd,a.quarantined_public_type_audit)&&eq(types.quarantined_module.source,q8.source));
 ck("quarantine14 complete examples8labels",qd.public_type_count===14&&types.quarantined_module.rows.length===14&&[...qtext.matchAll(/^example\b/gm)].length===14&&qd.audits.length===8&&eq(qd.audits,q8.original_subject.audits)&&eq(qtext.split("\n").filter(x=>x.startsWith("#print axioms ")),qd.audits.map(x=>"#print axioms "+x)));
 for(const [i,r]of types.quarantined_module.rows.entries())ck("quarantine complete example "+i,qtext.includes(r.example.trimEnd()));
 const main=wholeBlock(ctrl,"def","main");
 ck("copy27 before quarantine before runtime",main.indexOf("restore_original_guard8_passes")<main.indexOf("restore_original_guard8_quarantine")&&main.indexOf("restore_original_guard8_quarantine")<main.indexOf("lean=install_runtime"));
 ck("quarantine audit before proof loop",main.indexOf('audit=import_type_audit(m["quarantined_public_type_audit"]')<main.indexOf('for index,target in enumerate(m["build_order"])'));
 ck("same object checked after audit",main.includes('check(quarantined_path.read_bytes(),quarantine["object"],"Same original object after corrected audit")'));
 ck("readiness only actual audit pass",main.includes('if audit["status"]=="PASS":\n        ready[quarantine["module"]]')&&main.includes('else:\n        quarantined_path.unlink()')&&main.includes('return 0 if qualification["ready"] and'));
 ck("original proof replay zero",a.quarantined_proof_source_recompilations===0&&a.quarantined_original_objects_copied===1&&a.quarantined_imported_type_audit_invocations_max===1&&a.prior_imported_type_audit_reexecutions===0);
 ck("historical238 type replay zero",main.includes('"prior_guard8_public_type_audit_compiler_invocations":0')&&main.includes('"prior_passed_type_audit_reexecutions":0'));
 ck("source/type execution machinery literal",wholeBlock(ctrl,"def","invoke_original_guard")===wholeBlock(parent,"def","invoke_original_guard")&&wholeBlock(ctrl,"def","import_type_audit")===wholeBlock(parent,"def","import_type_audit"));
 const template=j(c.template),intf=j(c.interface);
 for(const k of ["controller","authority","manifest","selection","workflow"])ck("template/interface "+k,eq(template[k],c[k])&&eq(intf.current[k],c[k]));
 ck("disabled template first-entry only",template.status==="DISABLED_AWAITING_ROOT_ACTIVATION"&&template.stage_commit==="ROOT_STAGE_COMMIT_PENDING"&&template.automatic_retry_allowed===false&&intf.freeze.assignments===5&&intf.activation.run_number===1&&intf.activation.run_attempt===1);
 return{schema:"P196_ORIGINAL_GUARD9_CONTROL_STATIC_CHECKS_V1",status:checks.every(x=>x.pass)?"PASS":"FAIL",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,source_or_controller_execution:0,provider_execution:0};
}