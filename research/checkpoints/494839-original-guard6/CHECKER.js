function verify(c,H,block){
 const checks=[];function need(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const audit=s=>s.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14));
 const imports=s=>s.split("\n").filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).split(/\s+/));
 for(const n of ["parent_controller","controller","parent_workflow","workflow","quarantine_helper","quarantine_driver","original_nfa_driver","original_nfa_source"])need("full pin "+n,eq(H.textPin(c[n].raw),c[n].pin));
 need("full inverse parent",c.inverse.complete_before===c.parent_controller.raw&&eq(c.inverse.parent,c.parent_controller.pin));
 need("full inverse current",c.inverse.complete_after===c.controller.raw&&eq(c.inverse.current,c.controller.pin));
 let fw=c.parent_controller.raw;
 for(const [i,o] of c.inverse.sequential_operations.entries()){
  need("forward exact region "+i,fw.slice(o.offset_utf16,o.offset_utf16+o.remove.length)===o.remove);
  fw=fw.slice(0,o.offset_utf16)+o.insert+fw.slice(o.offset_utf16+o.remove.length);
 }
 need("complete forward",fw===c.controller.raw);
 for(const [i,o] of c.inverse.reverse_operations.entries()){
  need("reverse exact region "+i,fw.slice(o.offset_utf16,o.offset_utf16+o.remove.length)===o.remove);
  fw=fw.slice(0,o.offset_utf16)+o.insert+fw.slice(o.offset_utf16+o.remove.length);
 }
 need("complete reverse",fw===c.parent_controller.raw);
 need("23 unchanged helper bodies",c.inverse.preserved_functions.length===23);
 for(const name of c.inverse.preserved_functions)need("literal helper "+name,block(c.parent_controller.raw,"def",name)===block(c.controller.raw,"def",name));
 need("literal redirect class",block(c.parent_controller.raw,"class","SafeRedirect")===block(c.controller.raw,"class","SafeRedirect"));
 need("literal failure and preservation tail",c.parent_controller.raw.slice(c.parent_controller.raw.indexOf('if __name__=="__main__":'))===c.controller.raw.slice(c.controller.raw.indexOf('if __name__=="__main__":')));
 const M=c.manifest,S=c.selection,A=c.authority;
 need("disabled authority",A.execution_authorized===false&&A.status==="DISABLED_PENDING_ROOT_FREEZE");
 need("disabled controller",c.controller.raw.includes('PLAN_STATUS="DISABLED_PREPARATION_ONLY"'));
 for(const k of ["task","selection","counts","limits","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","quarantined_public_type_audit","source_reviews"])need("authority exact "+k,eq(M[k],A[k]));
 for(const k of ["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","quarantined_public_type_audit","source_bundle","public_types","source_reviews"])need("selection exact "+k,eq(M[k],S[k]));
 need("manifest selection pin",eq(M.selection,c.selection_pin));
 need("authority manifest pin",eq(A.manifest,c.manifest_pin));
 need("controller manifest assignment",c.controller.raw.includes("MANIFEST_PIN="+JSON.stringify(c.manifest_pin)));
 need("controller authority assignment",c.controller.raw.includes("AUTHORITY_PIN="+JSON.stringify(c.authority_pin)));
 need("workflow controller pin",c.workflow.raw.includes("CONTROLLER_PIN="+JSON.stringify(c.controller.pin)));
 need("unchanged runtime",eq(M.runtime,c.parent_manifest.runtime));
 need("unchanged limits",eq(M.limits,c.parent_manifest.limits)&&eq(M.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 for(const k of ["restoration","guard2_restoration","guard3_restoration","guard4_restoration","historical_dependency_authority","current_consumption_context","prior_core_public_type_audit","prior_guard3_public_type_audits","prior_guard4_public_type_audits"])need("literal prior authority "+k,eq(M[k],c.parent_manifest[k]));
 need("four distinct subjects",M.build_order.length===4&&new Set(M.build_order.map(x=>x.module)).size===4&&new Set(M.build_order.map(x=>x.source.git_blob)).size===4);
 need("exact42 source audits",M.build_order.reduce((n,x)=>n+x.audits.length,0)===42&&M.counts.new_guard_ordered_axioms===42);
 need("35831 selected bytes",M.build_order.reduce((n,x)=>n+x.source.bytes,0)===35831&&M.counts.source_bytes===35831);
 need("60 new public types",c.types.new_modules.reduce((n,x)=>n+x.rows.length,0)===60&&M.counts.new_public_types===60);
 need("27 quarantine types",c.types.quarantined_module.rows.length===27&&M.counts.quarantined_public_types===27);
 need("five maximum imported audits",M.counts.imported_type_audits_max===5&&M.counts.quarantined_imported_type_audits_max===1);
 need("source ID authority",eq(A.source_ids,M.build_order.map(x=>x.source.git_blob))&&eq(A.new_guard_source_ids,A.source_ids)&&A.dependency_cache_source_ids.length===0);
 const original=c.original_batch,byPath=Object.fromEntries(c.original_inventory.files.map(x=>[x.path,x]));
 need("exact original terminal",original.run_id===52946897886&&original.head==="1bb553c81dea605e3dc2f742686402beac5ced6a"&&original.attempt===1);
 need("exact original result partition",eq(original.results.map(x=>[x.index,x.status]),[[0,"IMPORT_TYPE_AUDIT_REJECTED"],[3,"REJECTED"]])&&eq(original.uninvoked.map(x=>[x.index,x.status]),[[1,"EXPLICIT_UNINVOKED"],[2,"EXPLICIT_UNINVOKED"]]));
 need("original proof counts",original.source_compiler_invocations===2&&original.imported_type_audit_compiler_invocations===1&&original.dependency_cache_compiler_invocations===0&&original.restored_provider_compiler_invocations===0);
 need("whole238 member inventory",c.original_inventory.files.length===238&&Object.keys(byPath).length===238&&c.original_inventory.files.reduce((n,x)=>n+x.bytes,0)===1712355);
 need("root custody no promotion",c.original_review.status==="ALL_ORIGINAL_EVIDENCE_PRESERVED_NO_NEW_FULLY_QUALIFIED_ADMISSION"&&c.original_review.counts.fully_qualified_new_modules===0&&c.original_review.counts.findings===0);
 need("same17 prior objects",c.original_cache.restored_rows.length===17&&eq(c.original_cache.restored_rows,original.restored_original_cache)&&c.original_cache.verified_new_guard_objects.length===0);
 for(const row of c.original_cache.restored_rows)need("prior object evidence "+row.module,original.restored_original_cache.some(x=>eq(x,row)));
 const Q=c.quarantine;need("quarantine descriptor pin",eq(M.guard5_quarantine,c.quarantine_pin));
 need("exact quarantine source and original object",Q.source.git_blob==="17176b4bdfd78391adb319c1f1188b84f23479ec"&&Q.object.git_blob==="f61e716a7151fae22bf64666023254f5606672d4"&&Q.object.bytes===293552);
 need("quarantine13 members",Q.evidence_members.length===13);
 for(const r of Q.evidence_members){
  need("inventory member "+r.path,["bytes","sha256","git_blob"].every(k=>byPath[r.path][k]===r.pin[k]));
  if(!r.path.endsWith(".olean"))need("full original text "+r.path,eq(H.textPin(c.original_texts[r.path].raw),r.pin));
 }
 const oldQ=JSON.parse(c.original_texts["source_0/QUALIFIED_RECEIPT.json"].raw);
 need("original quarantine exact rejection",eq(oldQ,original.results[0])&&oldQ.status==="IMPORT_TYPE_AUDIT_REJECTED"&&oldQ.usable_fresh_object===false);
 need("same proof PASS/object",oldQ.original.status==="PASS"&&oldQ.original.exit_code===0&&eq(oldQ.original.candidate_object,Q.object)&&oldQ.original.original_invocations===1);
 need("old type failure retained",oldQ.imported_type_audit.status==="REJECTED"&&oldQ.imported_type_audit.exit_code===1);
 need("exact corrected quarantine driver",eq(Q.new_driver,M.quarantined_public_type_audit)&&eq(Q.new_driver.source,c.quarantine_driver.pin)&&Q.new_driver.public_type_count===27);
 need("only noncomputable scope",c.quarantine_driver.raw.replace("noncomputable section\n\n","").replace(/\nend\n$/,"")===c.original_nfa_driver.raw);
 for(const r of c.types.quarantined_module.rows){need("literal quarantine type "+r.name,c.quarantine_driver.raw.includes(r.example));need("exact NFA header "+r.name,c.original_nfa_source.raw.includes(r.full_type));}
 need("same seven quarantine audit names",eq(audit(c.quarantine_driver.raw),Q.new_driver.audits)&&Q.new_driver.audits.length===7);
 const main=block(c.controller.raw,"def","main"),helper=block(c.controller.raw,"def","restore_original_guard5_quarantine");
 need("helper literal whole",c.controller.raw.includes(c.quarantine_helper.raw)&&helper.trimEnd()===c.quarantine_helper.raw.trimEnd());
 need("helper cannot invoke Lean",!/(invoke_original_guard\(|import_type_audit\(|subprocess\.)/.test(helper));
 need("helper leaves readyfalse",helper.includes('"ready":False')&&!/ready\[/.test(helper));
 need("same-object corrected audit before source loop",main.indexOf('quarantine=restore_original_guard5_quarantine')<main.indexOf('audit=import_type_audit(m["quarantined_public_type_audit"]')&&main.indexOf('audit=import_type_audit(m["quarantined_public_type_audit"]')<main.indexOf('for index,target in enumerate(m["build_order"])'));
 need("PASS conditional ready assignment",main.includes('if audit["status"]=="PASS":\n        ready[quarantine["module"]]')&&main.includes('else:\n        quarantined_path.unlink()'));
 need("same object verified after audit",main.includes('check(quarantined_path.read_bytes(),quarantine["object"],"Same original object after corrected audit")'));
 need("failed original never overwritten",main.includes('"historical_qualification_overwritten":False')&&helper.includes('"original_qualified_receipt":q'));
 need("correct audit accounting",main.includes("type_results=[audit]")&&main.includes('"quarantined_imported_type_audit_compiler_invocations":1'));
 need("new proof compile only in selected loop",(main.match(/invoke_original_guard\(/g)||[]).length===1&&main.indexOf("invoke_original_guard(")>main.indexOf('for index,target in enumerate(m["build_order"])'));
 need("final gate requires quarantine PASS",main.includes('return 0 if qualification["ready"] and len(results)=='));
 const entered=new Set(original.results.map(r=>r.source.git_blob)),seen=new Set(c.original_cache.restored_rows.map(r=>r.module));seen.add(Q.module);
 for(let i=0;i<4;i++){
  const t=M.build_order[i],r=c.bundle.rows[i],tr=c.types.new_modules[i],dr=c.drivers[i];
  need("source hash "+i,eq(H.textPin(r.full_source),t.source));
  need("whole exact source "+i,r.module===t.module&&r.role===t.role&&eq(r.source,t.source));
  need("index/role/path "+i,t.index===i&&t.new_subject_index===i&&t.role==="new_guard_source"&&t.relative_source===t.module.replaceAll(".","/")+".lean");
  need("exact imports "+i,eq(imports(r.full_source),t.imports));
  for(const dep of t.imports)need("topological dependency "+i+" "+dep,seen.has(dep)||["Std","Lean"].includes(dep));
  need("no proof reentry "+i,!entered.has(t.source.git_blob)&&t.source.git_blob!==Q.source.git_blob);
  need("source options "+i,eq(r.full_source.split("\n").filter(x=>x.startsWith("set_option ")),t.options));
  need("literal source audit commands "+i,eq(r.full_source.split("\n").filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits));
  need("source proof hygiene "+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(r.full_source));
  need("driver pin "+i,eq(H.textPin(dr.raw),dr.descriptor.source));
  need("driver target binding "+i,eq(dr.descriptor,t.public_type_audit)&&eq(dr.descriptor,M.public_type_audits_by_module[t.module]));
  need("driver exact ordered audits "+i,eq(audit(dr.raw),t.audits)&&eq(audit(dr.raw),dr.descriptor.audits));
  need("full type module binding "+i,tr.module===t.module&&eq(tr.source,t.source));
  need("full type count "+i,tr.rows.length===t.public_type_count&&(dr.raw.match(/^example\s*:/gm)||[]).length===tr.rows.length);
  for(const row of tr.rows){need("full declaration header "+row.name,r.full_source.includes(row.full_type));need("complete example "+row.name,dr.raw.includes(row.example));}
  if(i<3){
   const old=c.parent_manifest.build_order[i+1];
   need("whole old descriptor "+i,eq(t.historical_guard5_descriptor,old)&&eq(t.original_guard5_source,old.source)&&t.original_guard5_index===i+1);
   for(const key of ["imports","options","audits","literal_ordered_audits"])need("preserved "+key+" "+i,eq(t[key],old[key]));
   if(i<2)need("exact original no-entry "+i,eq(t.source,original.uninvoked[i].source)&&t.module===original.uninvoked[i].module&&t.status==="UNCHANGED_EXPLICIT_UNINVOKED");
   else{
    const inv=c.collared_inverse;need("full current Collared inverse",inv.complete_after===r.full_source&&eq(inv.current,t.source)&&eq(inv.prior,old.source));
    let v=inv.complete_before;for(const op of inv.sequential_operations){need("unique Collared region",v.split(op.remove).length===2);v=v.replace(op.remove,op.insert);}need("whole Collared transform",v===r.full_source&&inv.sequential_operations.length===1);
    need("current Collared API",eq(c.collared_api.source,t.source)&&c.collared_api.module===t.module&&eq(c.collared_api.ordered_audits,t.literal_ordered_audits));
   }
  }else{
   need("whole Odd API",c.odd_api.subject.source_text===r.full_source&&eq(c.odd_api.subject.source,t.source)&&c.odd_api.subject.module===t.module);
   need("Odd exact audit resolution",eq(c.odd_api.audits.map(x=>x.expected_stdout_name),t.audits));
   need("Odd all28 headers",c.odd_api.own_declarations.length===28&&tr.rows.length===28);
   for(const dec of c.odd_api.own_declarations)need("Odd header/type "+dec.name,tr.rows.some(x=>x.name===dec.qualified_name&&x.full_type===dec.full_header));
  }
  seen.add(t.module);
 }
 need("current four exact modules",eq(M.build_order.map(x=>x.module),["P196.OriginalForwardImage.Recognizer","P196.OriginalArithmeticGuard.TwoStepNormalForm","P196.OriginalArithmeticGuard.CollaredNine","P196.OriginalArithmeticGuard.OddNearFullEntry"]));
 need("123 passed prior types retained",c.types.core.rows.length===19&&c.types.prior_guard3_passed_modules.reduce((n,x)=>n+x.rows.length,0)===39&&c.types.prior_guard4_passed_modules.reduce((n,x)=>n+x.rows.length,0)===65);
 need("all source peers closed",M.source_reviews.all_selected_source_peers_closed===true&&c.source_peer.findings===0);
 need("new unique workflow",c.workflow.raw.includes("research/checkpoints/494839-original-guard6/ACTIVATE.json")&&!c.workflow.raw.includes("original-guard5"));
 need("workflow read-only token",c.workflow.raw.includes("contents: read")&&c.workflow.raw.includes("actions: read"));
 need("once-only workflow",c.workflow.raw.includes("if: github.run_attempt == 1")&&c.workflow.raw.includes("cancel-in-progress: false"));
 need("separate activation filename",block(c.controller.raw,"def","activation_guard").includes('"original-guard6-ACTIVATE.json"'));
 need("template disabled exact pins",c.template.status==="DISABLED_PREPARATION_ONLY"&&eq(c.template.controller,c.controller.pin)&&eq(c.template.authority,c.authority_pin)&&eq(c.template.manifest,c.manifest_pin)&&eq(c.template.selection,c.selection_pin)&&eq(c.template.workflow,c.workflow.pin));
 need("five Root freeze assignments",c.interface.root_freeze_operations.length===5&&c.interface.activation_protocol.freeze_changes_function_bodies===false);
 need("no official checker claim",A.separate_official_object_checker===false&&M.separate_official_object_checker===false);
 return {schema:"P196_ORIGINALGUARD6_AUTHOR_STATIC_CHECKS_V1",status:"STATIC_DATA_AND_PRESERVATION_CHECKS_PASSED_NOT_NATIVE",comparisons:checks.length,findings:0,checks,source_or_provider_execution:0};
}
