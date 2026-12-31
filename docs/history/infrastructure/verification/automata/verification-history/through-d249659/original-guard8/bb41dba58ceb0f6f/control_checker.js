function checkGuard8Controls(c,H,wholeBlock){
 const out=[],stable=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]))):x;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b)),ck=(n,b)=>out.push({name:n,pass:!!b});
 const pin=(n,raw,p)=>ck(n,eq(H.textPin(raw),p)),read=p=>{if(c.blobs[p.git_blob]===undefined)throw Error("missing "+p.git_blob);return c.blobs[p.git_blob];},json=p=>JSON.parse(read(p));
 const m=json(c.manifest),s=json(c.selection),a=json(c.authority),types=json(m.public_types),bundle=json(m.source_bundle),graph=json(m.current_dependency_bindings),old=json(c.parent_manifest),oldtypes=json(old.public_types),b=json(c.original_batch),d=json(m.guard7_restoration);
 const ctrl=read(c.controller),parent=read(c.parent_controller),w=read(c.workflow),oldw=read(c.parent_workflow);
 for(const [n,p] of Object.entries(c.named_inputs))pin("complete "+n,read(p),p);
 const ci=json(c.controller_inverse),wi=json(c.workflow_inverse);
 for(const [label,iv,before,after] of [["controller",ci,parent,ctrl],["workflow",wi,oldw,w]]){
  ck(label+" complete endpoints",iv.complete_before===before&&iv.complete_after===after);let text=before;
  for(let j=0;j<iv.operations.length;j++){const x=iv.operations[j];ck(label+" forward "+j,text.slice(x.at,x.at+x.before.length)===x.before);text=text.slice(0,x.at)+x.after+text.slice(x.at+x.before.length);}
  ck(label+" full forward",text===after);
  for(let j=iv.operations.length-1;j>=0;j--){const x=iv.operations[j];ck(label+" reverse "+j,text.slice(x.at,x.at+x.after.length)===x.after);text=text.slice(0,x.at)+x.before+text.slice(x.at+x.after.length);}
  ck(label+" full reverse",text===before);
 }
 const oldnames=[...parent.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]),newnames=[...ctrl.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]);
 ck("28 prior plus one new function",oldnames.length===28&&newnames.length===29&&new Set(newnames).size===29);
 for(const n of oldnames)if(!["activation_guard","validate_inputs","main"].includes(n))ck("literal whole function "+n,wholeBlock(parent,"def",n)===wholeBlock(ctrl,"def",n));
 ck("exact new restorer body",wholeBlock(ctrl,"def","restore_original_guard7_passes").trimEnd()===read(c.restorer).trimEnd());
 const activationOld=wholeBlock(parent,"def","activation_guard"),activationNew=wholeBlock(ctrl,"def","activation_guard");
 ck("sole activation path body edit",activationNew===activationOld.replace("original-guard7-ACTIVATE.json","original-guard8-ACTIVATE.json"));
 for(const [name,p] of [["MANIFEST_PIN",c.manifest],["AUTHORITY_PIN",c.authority]])ck("controller literal "+name,eq(JSON.parse(ctrl.match(new RegExp("^"+name+"=(.*)$","m"))[1]),p));
 ck("workflow exact controller",w.includes("CONTROLLER_PIN="+JSON.stringify(c.controller)));
 ck("disabled authority/controller",a.status==="DISABLED_AWAITING_ROOT_FREEZE"&&a.execution_authorized===false&&ctrl.includes('PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"'));
 ck("new distinct paths",m.task==="root494839-original-guard8"&&a.task===m.task&&m.workflow_path===".github/workflows/research-494839-original-guard8-once.yml"&&m.activation_path==="research/checkpoints/494839-original-guard8/ACTIVATE.json"&&w.includes(m.activation_path));
 ck("unchanged native process limits",eq(m.limits,old.limits)&&eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 for(const k of ["selection","counts","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","source_reviews"])ck("authority whole field "+k,eq(m[k],a[k]));
 for(const k of ["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","source_bundle","public_types","source_reviews"])ck("selection whole field "+k,eq(m[k],s[k]));
 for(const k of ["runtime","limits","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","prior_core_public_type_audit","prior_guard3_public_type_audits","prior_guard4_public_type_audits","prior_guard6_public_type_audits"])ck("unchanged historical data "+k,eq(m[k],old[k]));
 ck("counts exact",eq(m.counts,c.expected_counts));
 ck("new total source/axioms/types",m.build_order.length===7&&m.build_order.reduce((z,t)=>z+t.source.bytes,0)===47050&&m.build_order.reduce((z,t)=>z+t.audits.length,0)===46&&m.build_order.reduce((z,t)=>z+t.public_type_count,0)===75);
 ck("all source peer closed",m.source_reviews.all_selected_source_peers_closed===true);
 const ledger=json(m.current_consumption_context),ids=m.build_order.map(t=>t.source.git_blob),entered=b.results.map(t=>t.source.git_blob);
 ck("earlier803 consumed exact",ledger.count===803&&ledger.consumed_source_ids.length===803&&new Set(ledger.consumed_source_ids).size===803);
 ck("no earlier or original7 replay",new Set(ids).size===7&&ids.every(x=>!ledger.consumed_source_ids.includes(x)&&!entered.includes(x)));
 ck("Root source IDs",eq(ids,a.source_ids)&&eq(ids,a.new_guard_source_ids)&&a.dependency_cache_source_ids.length===0);
 const ready=new Set(graph.providers.map(x=>x.module));
 ck("provider count/bytes",ready.size===23&&graph.providers.reduce((z,x)=>z+x.object.bytes,0)===30236384);
 ck("original four providers appended",eq(graph.providers.slice(19).map(x=>[x.module,x.source,x.object]),d.rows.map(x=>[x.module,x.source,x.object])));
 for(let i=0;i<m.build_order.length;i++){
  const t=m.build_order[i],name=i+": "+t.module,source=read(t.source),driver=t.public_type_audit,dr=read(driver.source),row=bundle.rows[i],ap=json(t.author_api),peer=json(t.independent_peer);
  ck(name+" current indices",t.index===i&&t.new_subject_index===i&&t.role==="new_guard_source"&&t.relative_source===t.module.replaceAll(".","/")+".lean");
  pin(name+" exact source",source,t.source);pin(name+" exact driver",dr,driver.source);
  ck(name+" whole source carrier",row.module===t.module&&eq(row.source,t.source)&&row.full_source===source&&row.role===t.role);
  ck(name+" imports",eq(source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim()),t.imports)&&t.imports.every(x=>ready.has(x)||["Std","Lean"].includes(x)));
  ck(name+" options",eq(source.split("\n").filter(x=>x.startsWith("set_option ")),t.options));
  ck(name+" literal audit commands",eq(source.split("\n").filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits));
  ck(name+" complete public driver counts",([...dr.matchAll(/^example\b/gm)]).length===t.public_type_count&&t.public_type_count===driver.public_type_count&&t.public_type_count===types.new_modules[i].rows.length);
  ck(name+" exact driver audits",eq(dr.split("\n").filter(x=>x.startsWith("#print axioms ")),t.audits.map(x=>"#print axioms "+x))&&eq(driver.audits,t.audits));
  ck(name+" no proof bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(source)&&!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(dr));
  let aps=ap,ps=peer;for(const k of t.source_authority_binding.api_source_path)aps=aps[k];for(const k of t.source_authority_binding.peer_source_path)ps=ps[k];
  ck(name+" exact API/peer source",eq(aps,t.source)&&eq(ps,t.source)&&peer.status===t.source_authority_binding.peer_status);
  ck(name+" authority review row",eq(m.source_reviews.subjects[i],{module:t.module,source:t.source,author_api:t.author_api,independent_peer:t.independent_peer,source_authority_binding:t.source_authority_binding}));
  ck(name+" type source binding",eq(types.new_modules[i].source,t.source)&&types.new_modules[i].module===t.module&&eq(m.new_source_public_type_audits[i],driver)&&eq(m.public_type_audits_by_module[t.module],driver));
  for(const [j,r] of types.new_modules[i].rows.entries())ck(name+" complete imported example "+j,dr.includes(r.example.trimEnd()));
  if(i<4){
   const oi=[0,1,4,5][i],prev=old.build_order[oi];
   ck(name+" complete original target",t.original_guard7_index===oi&&eq(t.historical_guard7_descriptor,prev)&&eq(t.original_guard7_source,prev.source));
   for(const k of ["imports","options","audits","literal_ordered_audits","public_type_audit"])ck(name+" unchanged interface "+k,eq(t[k],prev[k]));
   if([1,3].includes(i)){const n=b.uninvoked.find(x=>x.index===oi);ck(name+" exact explicit no-entry",eq(n.source,t.source)&&eq(prev.source,t.source)&&t.original_guard7_disposition==="EXPLICIT_UNINVOKED"&&t.partition==="guard7_explicit_uninvoked");}
   else{
    const r=b.results.find(x=>x.index===oi),iv=json(t.measured_repair.inverse);
    ck(name+" original rejected receipt",r.status==="REJECTED"&&eq(json(t.measured_repair.original_receipt),r.original)&&t.original_guard7_disposition==="REJECTED"&&t.partition==="measured_guard7_repair");
    ck(name+" complete inverse endpoints",eq(iv.before.source,prev.source)&&iv.before.source_text===read(prev.source)&&iv.after.source_text===source);
    let text=iv.before.source_text;const ops=i===0?iv.forward:iv.edits;
    ck(name+" exactly one edit",ops.length===1&&t.measured_repair.operations===1);
    for(const op of ops){if(i===0){ck(name+" exact offset",text.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before);text=text.slice(0,op.offset_utf16)+op.after+text.slice(op.offset_utf16+op.before.length);}else{ck(name+" unique prior region",text.split(op.before).length-1===1&&op.occurrences===1);text=text.replace(op.before,op.after);}}
    ck(name+" whole measured replacement",text===source);
    const dp=H.textPin(read(t.measured_repair.original_stdout));ck(name+" measured original diagnostic",dp.bytes===r.original.stdout.bytes&&dp.sha256===r.original.stdout.sha256);
   }
  }else ck(name+" exact new source partition",t.status==="FRESH_NEW_SOURCE_UNCOMPILED"&&t.partition==="new_guarded_collar_source");
  ck(name+" unique selected module",!ready.has(t.module));ready.add(t.module);
 }
 ck("source schema",bundle.schema==="P196_ORIGINAL_GUARD8_EXACT_SOURCE_BUNDLE_V1"&&bundle.rows.length===7&&bundle.source_byte_total===47050);
 for(const k of ["core","prior_guard3_passed_modules","prior_guard4_passed_modules","prior_guard6_passed_modules"])ck("literal prior type catalogue "+k,eq(types[k],oldtypes[k]));
 ck("exact newly passed39 retained",eq(types.prior_guard7_passed_modules,[2,3,6,7].map(i=>oldtypes.new_modules[i])));
 ck("exact four prior type receipts",eq(m.prior_guard7_public_type_audits.map(x=>x.receipt),b.imported_type_audit_results));
 ck("current driver list",eq(types.drivers,m.new_source_public_type_audits)&&eq(m.build_order.map(t=>t.public_type_audit),types.drivers));
 const main=wholeBlock(ctrl,"def","main");
 ck("new copy before runtime and invocation",main.indexOf("restore_original_guard7_passes")<main.indexOf("lean=install_runtime")&&main.indexOf("lean=install_runtime")<main.indexOf("invoke_original_guard"));
 ck("prior195 type reruns forbidden",a.prior_imported_type_audit_reexecutions===0&&main.includes('"prior_guard7_public_type_audit_compiler_invocations":0'));
 ck("unchanged single-source and imported-type gate",wholeBlock(ctrl,"def","invoke_original_guard")===wholeBlock(parent,"def","invoke_original_guard")&&wholeBlock(ctrl,"def","import_type_audit")===wholeBlock(parent,"def","import_type_audit"));
 const template=json(c.template),intf=json(c.interface);
 for(const k of ["controller","authority","manifest","selection","workflow"])ck("template current pin "+k,eq(template[k],c[k])&&eq(intf.current[k],c[k]));
 ck("disabled activation",template.status==="DISABLED_AWAITING_ROOT_ACTIVATION"&&template.stage_commit==="ROOT_STAGE_COMMIT_PENDING"&&template.automatic_retry_allowed===false&&intf.freeze.assignments===5);
 ck("activation-only first run",intf.activation.run_number===1&&intf.activation.run_attempt===1&&intf.activation.activation_not_in_author_map===true&&ctrl.includes('files[0]["status"]=="added"'));
 return {schema:"P196_ORIGINAL_GUARD8_CONTROL_STATIC_CHECKS_V1",status:out.every(x=>x.pass)?"PASS":"FAIL",comparisons:out.length,findings:out.filter(x=>!x.pass),checks:out,source_or_controller_execution:0,provider_execution:0};
}
