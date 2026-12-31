function checkOriginalGuard3(c,H){
 const checks=[];function ck(label,value){checks.push({label,pass:!!value});}
 const eq=(a,b)=>H.equal(a,b);
 function inverse(inv,label){
  let text=inv.full_before;
  for(const [i,o] of inv.operations.entries()){
   ck(label+" forward position "+i,text.slice(o.start_utf16,o.start_utf16+o.before.length)===o.before);
   text=text.slice(0,o.start_utf16)+o.after+text.slice(o.start_utf16+o.before.length);
  }
  ck(label+" forward whole",text===inv.full_after);
  for(const [i,o] of [...inv.operations].reverse().entries()){
   ck(label+" inverse position "+i,text.slice(o.start_utf16,o.start_utf16+o.after.length)===o.after);
   text=text.slice(0,o.start_utf16)+o.before+text.slice(o.start_utf16+o.after.length);
  }
  ck(label+" inverse whole",text===inv.full_before);
 }
 function functions(raw){
  const m=[...raw.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],d={};
  for(let i=0;i<m.length;i++){
   let e=i+1<m.length?m[i+1].index:raw.indexOf('\nif __name__=="__main__":',m[i].index);
   if(e<0)e=raw.length;d[m[i][1]]=raw.slice(m[i].index,e);
  }return d;
 }
 inverse(c.controller_inverse,"controller");inverse(c.workflow_inverse,"workflow");inverse(c.helper_inverse,"new restoration helper");
 ck("controller full raw inverse",c.controller_inverse.full_after===c.controller.raw&&c.controller_inverse.full_before===c.parent_controller.raw);
 ck("workflow full raw inverse",c.workflow_inverse.full_after===c.workflow.raw&&c.workflow_inverse.full_before===c.parent_workflow.raw);
 ck("controller identity",eq(H.textPin(c.controller.raw),c.controller.pin));
 ck("workflow identity",eq(H.textPin(c.workflow.raw),c.workflow.pin));
 const pf=functions(c.parent_controller.raw),nf=functions(c.controller.raw);
 const changed=["activation_guard","validate_inputs","main"];
 ck("23 prior and24 current functions",Object.keys(pf).length===23&&Object.keys(nf).length===24);
 for(const n of Object.keys(pf))ck("whole preserved function "+n,changed.includes(n)||pf[n]===nf[n]);
 ck("only one added function",eq(Object.keys(nf).filter(n=>!(n in pf)),["restore_original_guard2_passes"]));
 ck("new helper exact whole",nf.restore_original_guard2_passes===c.helper_inverse.full_after+"\n");
 ck("activation only filename amendment",pf.activation_guard.replace("original-guard2-ACTIVATE.json","original-guard3-ACTIVATE.json")===nf.activation_guard);
 for(const n of ["invoke_original_guard","import_type_audit","install_runtime","audits","restore_original_guard1","install_fresh_object"])
  ck("critical compiler/restoration body literal "+n,pf[n]===nf[n]);
 const tail=x=>x.slice(x.indexOf('\nif __name__=="__main__":'));
 ck("complete failure and preservation tail literal",tail(c.parent_controller.raw)===tail(c.controller.raw));
 ck("disabled author controller",c.controller.raw.includes('PLAN_STATUS="DISABLED_PENDING_ROOT_FREEZE"'));
 for(const [name,pin] of [["MANIFEST_PIN",c.manifest_pin],["AUTHORITY_PIN",c.authority_pin]]){
  const line=c.controller.raw.match(new RegExp("^"+name+"=(.*)$","m"));
  ck("exact literal "+name,!!line&&eq(JSON.parse(line[1]),pin));
 }
 const m=c.manifest,s=c.selection,a=c.authority,t=m.build_order;
 for(const k of ["selection","counts","limits","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","source_reviews"])
  ck("manifest/authority "+k,eq(m[k],a[k]));
 for(const k of ["build_order","counts","limits","restoration","guard2_restoration","source_bundle","public_types","source_reviews"])
  ck("manifest/selection "+k,eq(m[k],s[k]));
 ck("disabled authority",a.status==="DISABLED_PENDING_ROOT_FREEZE"&&a.execution_authorized===false);
 ck("all current source peers closed",a.source_reviews.all_selected_source_peers_closed===true);
 ck("current source processes six",t.length===6&&a.counts.source_processes_max===6);
 ck("provider compiler permission false",a.dependency_cache_rebuild_authorized===false&&a.dependency_cache_source_ids.length===0&&a.restored_provider_compiler_invocations===0);
 ck("exact native process limits",eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 ck("runtime unchanged",eq(m.runtime,c.parent_manifest.runtime));
 ck("ledger803 unchanged",c.ledger.count===803&&c.ledger.consumed_source_ids.length===803&&new Set(c.ledger.consumed_source_ids).size===803);
 ck("47 historical providers are reference only",c.history.count===47&&c.history.records.length===47&&c.history.provider_native_calls===0);
 const ids=t.map(x=>x.source.git_blob),entered=c.original1_batch.results.concat(c.original2_batch.results).map(x=>x.source.git_blob);
 ck("unique six identities",new Set(ids).size===6&&new Set(t.map(x=>x.module)).size===6);
 ck("no entered source selected",ids.every(x=>!entered.includes(x)&&!c.ledger.consumed_source_ids.includes(x)));
 ck("authority source list",eq(ids,a.source_ids)&&eq(ids,a.new_guard_source_ids));
 ck("second original exact statuses",eq(c.original2_batch.results.map(x=>[x.index,x.status]),[[0,"PASS"],[1,"PASS"],[2,"REJECTED"],[3,"REJECTED"]]));
 ck("second original exact no-entry",eq(c.original2_batch.uninvoked.map(x=>x.index),[4,5,6,7])&&c.original2_batch.uninvoked.every(x=>x.status==="EXPLICIT_UNINVOKED"&&x.compiler_invocations===0));
 const seen=new Set(c.restoration1.rows.concat(c.restoration2.rows).map(x=>x.module));
 ck("exact nine original modules",seen.size===9);
 for(let i=0;i<t.length;i++){
  const x=t[i],b=c.bundle.rows[i],old=c.parent_manifest.build_order[i+2];
  const label=x.module;
  ck(label+" full identity",eq(H.textPin(b.full_source),x.source)&&eq(b.source,x.source));
  ck(label+" index role",x.index===i&&x.new_subject_index===i&&x.role==="new_guard_source");
  ck(label+" path",x.relative_source===x.module.replaceAll(".","/")+".lean");
  ck(label+" preserved old descriptor",eq(x.historical_guard2_descriptor,old)&&eq(x.original_guard2_source,old.source)&&x.original_guard2_index===i+2);
  const imports=[...b.full_source.matchAll(/^import (.*)$/gm)].flatMap(z=>z[1].trim().split(/\s+/));
  ck(label+" source imports",eq(imports,x.imports)&&eq(imports,old.imports));
  for(const imp of imports)ck(label+" dependency "+imp,seen.has(imp)||["Lean","Std"].includes(imp));
  ck(label+" options",eq(b.full_source.split("\n").filter(z=>z.startsWith("set_option ")),x.options)&&eq(x.options,old.options));
  ck(label+" audit commands",eq(b.full_source.split("\n").filter(z=>z.startsWith("#print axioms ")),x.literal_ordered_audits)&&eq(x.literal_ordered_audits,old.literal_ordered_audits));
  ck(label+" expected audit labels",eq(x.audits,old.audits)&&new Set(x.audits).size===x.audits.length);
  ck(label+" proof bypass absent",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(b.full_source));
  if(i>=2)ck(label+" unchanged uninvoked",eq(x.source,old.source)&&eq(x.source,c.original2_batch.uninvoked[i-2].source)&&x.original_guard2_disposition==="EXPLICIT_UNINVOKED");
  else ck(label+" fresh measured successor",x.source.git_blob!==old.source.git_blob&&x.original_guard2_disposition==="REJECTED"&&!!x.measured_repair.independent_peer);
  const type=c.types.new_modules[i],priorType=c.prior_types.new_modules[i];
  ck(label+" current type source",eq(type.source,x.source)&&type.module===x.module);
  ck(label+" type header order",eq(type.rows.map(r=>r.full_type),priorType.rows.map(r=>r.full_type)));
  for(const r of type.rows)ck(r.name+" complete header",b.full_source.slice(r.source_start_utf16,r.source_start_utf16+r.full_type.length)===r.full_type);
  const d=m.new_source_public_type_audits[i],raw=c.drivers[d.module].raw;
  ck(label+" exact imported driver",eq(d,c.prior_types.drivers[i+1])&&eq(H.textPin(raw),d.source));
  ck(label+" imported audit order",eq(raw.split("\n").filter(z=>z.startsWith("#print axioms ")),d.audits.map(z=>"#print axioms "+z)));
  ck(label+" current driver table",eq(m.public_type_audits_by_module[x.module],d));
  seen.add(x.module);
 }
 const product=c.product_inverse,numeric=c.numeric_inverse;
 ck("Product old body",H.textPin(product.full_before).git_blob===t[0].original_guard2_source.git_blob);
 ck("Product whole exact repair",product.full_before.replace(product.operation.before,product.operation.after)===c.bundle.rows[0].full_source&&product.full_after===c.bundle.rows[0].full_source);
 let n=numeric.original_source;for(const [i,o] of numeric.operations.entries()){ck("Numeric unique region "+i,n.split(o.before).length===2);n=n.replace(o.before,o.after);}
 ck("Numeric whole exact repair",n===c.bundle.rows[1].full_source&&numeric.successor_source===n);
 ck("57 selected ordered axioms",t.reduce((n,x)=>n+x.audits.length,0)===57);
 ck("46721 selected source bytes",t.reduce((n,x)=>n+x.source.bytes,0)===46721);
 ck("76 new public types",c.types.new_modules.reduce((n,x)=>n+x.rows.length,0)===76);
 ck("six drivers, no Core reexecution",Object.keys(m.public_type_audits_by_module).length===6&&!m.public_type_audits_by_module[c.parent_manifest.build_order[1].module]);
 ck("Core19 preserved separately",eq(c.types.core,c.prior_types.core)&&eq(m.prior_core_public_type_audit,c.restoration2.prior_core_type_audit));
 const v=c.original2_inventory;
 ck("107 original files",v.files.length===107&&v.counts.files===107&&v.all_decoded_byte_identities_verified===true&&v.all_raw_blobs_published===true);
 const filemap=Object.fromEntries(v.files.map(f=>[f.path,{git_blob:f.git_blob,bytes:f.bytes,sha256:f.sha256}]));
 for(const row of c.restoration2.rows){
  const label=row.module,i=row.index;
  ck(label+" original target",eq(row.original_target,c.parent_manifest.build_order[i]));
  ck(label+" original BATCH receipt",eq(row.original_receipt,c.original2_batch.results[i].original)&&eq(row.qualified_receipt,c.original2_batch.results[i]));
  ck(label+" original fresh cache",eq(row.fresh_cache_row,c.original2_cache.rows[i]));
  ck(label+" original object identity",eq(row.object,c.original2_batch.results[i].original.candidate_object)&&eq(row.object,c.original2_cache.rows[i].fresh.object));
  ck(label+" original source identity",eq(row.source,c.original2_cache.rows[i].fresh.source));
  for(const [kind,path] of Object.entries(row.archive_members)){
   ck(label+" inventory "+kind,eq(filemap[path],row.member_pins[kind]));
   if(kind!=="object")ck(label+" actual text "+kind,eq(H.textPin(c.original2_text_records[path].raw),row.member_pins[kind]));
  }
  const receipt=JSON.parse(c.original2_text_records[row.archive_members.receipt].raw);
  const marker=JSON.parse(c.original2_text_records[row.archive_members.consumed].raw);
  const start=JSON.parse(c.original2_text_records[row.archive_members.process_started].raw);
  ck(label+" exact actual receipt",eq(receipt,row.original_receipt)&&receipt.status==="PASS"&&receipt.exit_code===0);
  ck(label+" original target marker",eq(marker.target,row.original_target)&&marker.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&marker.reentry_allowed===false);
  ck(label+" real original start",start.pid>0&&eq(start.source,row.source)&&start.dependency_cache_compiler_invocations===1);
  ck(label+" empty stderr",c.original2_text_records[row.archive_members.stderr].raw==="");
  ck(label+" receipt source audit order",eq(receipt.printed_axioms.map(x=>x.declaration),row.audits));
  ck(label+" allowed original axioms",receipt.printed_axioms.every(x=>x.axioms.every(y=>["propext","Classical.choice","Quot.sound"].includes(y))));
  ck(label+" restored output index",row.restored_index===row.index+7);
 }
 for(const [name,x] of Object.entries(c.restoration2.archive_control_members))ck("original control inventory "+name,eq(filemap[x.path],x.pin));
 const ca=c.restoration2.prior_core_type_audit;
 for(const [kind,path] of Object.entries(ca.archive_members))ck("Core19 original inventory "+kind,eq(filemap[path],ca.member_pins[kind]));
 const ar=JSON.parse(c.original2_text_records[ca.archive_members.receipt].raw),ae=JSON.parse(c.original2_text_records[ca.archive_members.entry].raw);
 ck("Core19 actual passed receipt",eq(ar,ca.receipt)&&eq(ar,c.original2_batch.results[1].imported_type_audit)&&ar.status==="PASS"&&ar.exit_code===0&&ar.public_type_count===19);
 ck("Core19 actual entry",eq(ae.command,ar.command)&&eq(ae.source,ca.descriptor.source)&&ae.accepted_provider_source_invocations===0&&ae.original_subject_proof_recompilations===0);
 ck("Core19 exact original driver",eq(ca.descriptor,c.parent_manifest.core_public_type_audit));
 ck("all nine object bytes",c.restoration1.rows.concat(c.restoration2.rows).reduce((n,x)=>n+x.object.bytes,0)===18538448);
 ck("old source audits156 and new11",c.restoration1.rows.reduce((n,x)=>n+x.audits.length,0)===156&&c.restoration2.rows.reduce((n,x)=>n+x.audits.length,0)===11);
 ck("original artifact2 metadata exact",c.restoration2.artifact.id===18317058081&&c.restoration2.artifact.bytes===350648&&c.restoration2.artifact.sha256==="f66eeebb54e993aff59f57a995261381854151b06bccd8a0abb40810eecb45cd");
 ck("descriptor correct original run",c.restoration2.original_run.run_id===52936714817&&c.restoration2.original_run.head===c.original2_batch.head);
 ck("workflow no checkout",!c.workflow.raw.includes("actions/checkout"));
 ck("workflow controller pin",c.workflow.raw.includes("CONTROLLER_PIN="+JSON.stringify(c.controller.pin)));
 ck("workflow separate activation",c.workflow.raw.includes("research/checkpoints/494839-original-guard3/ACTIVATE.json"));
 ck("workflow no retry",c.workflow.raw.includes("github.run_attempt == 1")&&c.workflow.raw.includes("cancel-in-progress: false"));
 ck("workflow full evidence preserved",c.workflow.raw.includes("if: always()")&&c.workflow.raw.includes("actions/upload-artifact@v4"));
 ck("template disabled",c.template.status==="DISABLED_TEMPLATE_NOT_ACTIVATION");
 for(const [k,vv] of [["controller",c.controller.pin],["authority",c.authority_pin],["manifest",c.manifest_pin],["selection",c.selection_pin],["workflow",c.workflow.pin]])ck("template pin "+k,eq(c.template[k],vv));
 ck("interface source limits",eq(c.interface.counts,m.counts)&&eq(c.interface.limits,m.limits));
 ck("five exact stage files",c.interface.required_stage_files.length===5);
 ck("two authority fields freeze",Object.keys(c.interface.root_freeze_order[0].exact_fields).length===2);
 ck("two controller assignments freeze",Object.keys(c.interface.root_freeze_order[1].exact_assignments).length===2);
 return{schema:"P196_ORIGINAL_GUARD3_STATIC_COMPARISONS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution_scope:"STATIC_TEXT_AND_IMMUTABLE_DATA_ONLY",source_or_controller_invocations:0,artifact_or_job_log_requests:0};
}