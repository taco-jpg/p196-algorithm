"use strict";
// Static text, JSON and hash comparisons only. No reviewed Python, Lean, workflow or provider is executed.
const methodBlock = (raw,name,indent)=>{const ls=raw.split("\n"),prefix=" ".repeat(indent),s=ls.findIndex(l=>l.startsWith(prefix+"def "+name+"("));if(s<0)return null;let e=s+1;while(e<ls.length&&(!ls[e]||ls[e].startsWith(prefix+" ")||ls[e].startsWith(prefix+"#")))e++;return ls.slice(s,e).join("\n");};
const restorer_base = function(p,H){const out=[],ok=(id,v)=>out.push({id,ok:!!v}),eq=H.equal,J=x=>JSON.parse(p.bag[x.git_blob].raw),d=JSON.parse(p.descriptor.raw),iv=JSON.parse(p.inverse.raw);
for(const n of ["restorer","descriptor","inverse","old_restorer","parent"])ok("identity:"+n,eq(H.textPin(p[n].raw),p[n].pin));
for(const pin of p.required)ok("input:"+pin.git_blob,eq(H.textPin(p.bag[pin.git_blob].raw),pin));
let forward=iv.before;for(const e of iv.operations){ok("inverse_region:"+e.at,forward.slice(e.at,e.at+e.before.length)===e.before);forward=forward.slice(0,e.at)+e.after+forward.slice(e.at+e.before.length);}ok("inverse:forward",forward===iv.after&&iv.after===p.restorer.raw&&iv.before===p.old_restorer.raw);let reverse=iv.after;for(const e of iv.operations.slice().reverse()){ok("reverse_region:"+e.at,reverse.slice(e.at,e.at+e.after.length)===e.after);reverse=reverse.slice(0,e.at)+e.before+reverse.slice(e.at+e.after.length);}ok("inverse:reverse",reverse===iv.before);
ok("zero_execution",["source_compiler_invocations","provider_compiler_invocations","imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes"].every(k=>d[k]===0)&&d.automatic_retry_allowed===false&&!d.separate_official_object_checker);
const inv=J(d.inventory),review=J(d.root_custody_review),a=J(d.root_acceptance);ok("original_run",eq(d.original_run,{run_id:52955102042,job_id:163954007275,head:"5c7e7c6dbe579cddabf97028b6b7646e489b2db2",attempt:1}));ok("inventory:run",inv.original_run===d.original_run.run_id&&inv.original_job===d.original_run.job_id&&inv.original_head===d.original_run.head);ok("inventory:321",inv.files.length===321&&inv.counts.raw_files===321&&new Set(inv.files.map(x=>x.path)).size===321&&inv.files.reduce((a,x)=>a+x.bytes,0)===6664712);ok("inventory:verified",inv.all_decoded_byte_identities_verified&&inv.all_raw_blobs_published);
ok("root:review",review.status==="FOUR_ORIGINAL_SOURCES_AND_IMPORTED_TYPES_PASS_TWO_REJECTED_TWO_BLOCKED"&&eq(review.inventory,d.inventory)&&eq(review.batch,d.batch)&&eq(review.fresh_cache,d.cache)&&review.counts.findings===0&&review.counts.accepted_objects_total===23);
ok("root:admission",a.status==="ORIGINAL_SOURCE_AND_IMPORTED_PUBLIC_TYPES_PASS"&&a.run===d.original_run.run_id&&a.job===d.original_run.job_id&&eq(a.custody_review,d.root_custody_review)&&a.accepted.length===4);
return out;};
const restorer_controls = function(p,H){const out=[],ok=(id,v)=>out.push({id,ok:!!v}),eq=H.equal,J=x=>JSON.parse(p.bag[x.git_blob].raw),d=JSON.parse(p.descriptor.raw),inv=J(d.inventory),idx=new Map(inv.files.map(x=>[x.path,x])),member=x=>p.bag[x.pin.git_blob].raw;
const c=Object.fromEntries(Object.entries(d.control_members).map(([k,v])=>[k,JSON.parse(member(v))]));
for(const[k,x]of Object.entries(d.control_members)){const r=idx.get(x.path);ok("control_custody:"+k,!!r&&eq({git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256},x.pin));}
for(const[k,v]of[["batch","batch"],["cache","cache"],["manifest","original_manifest"],["selection","original_selection"],["authority","original_authority"]])ok("control_pin:"+k,eq(d.control_members[k].pin,d[v]));
for(const[k,v]of[["controller","original_controller"],["authority","original_authority"],["manifest","original_manifest"],["selection","original_selection"]])ok("activation:"+k,eq(c.activation[k],d[v]));
for(const[k,v]of[["manifest","original_manifest"],["selection","original_selection"]])ok("authority:"+k,eq(c.authority[k],d[v]));
const b=c.batch,cache=c.cache;ok("batch:pins",eq(b.manifest,d.original_manifest)&&eq(b.selection,d.original_selection));ok("batch:run",b.run_id===d.original_run.run_id&&b.head===d.original_run.head&&b.attempt===1);ok("batch:outcomes",eq(b.results.map(x=>[x.index,x.status]),[[0,"REJECTED"],[2,"PASS"],[3,"PASS"],[4,"REJECTED"],[6,"PASS"],[7,"PASS"]]));ok("batch:blocked",eq(b.uninvoked.map(x=>x.index),[1,5])&&b.uninvoked.every(x=>x.status==="EXPLICIT_UNINVOKED"&&x.compiler_invocations===0));
ok("batch:entries",b.source_compiler_invocations===6&&b.new_guard_source_compiler_invocations===6&&b.imported_type_audit_compiler_invocations===4);ok("batch:no_provider",b.dependency_cache_compiler_invocations===0&&b.restored_provider_compiler_invocations===0&&b.prior_passed_type_audit_reexecutions===0&&b.prior_fresh_objects_copied===19);
ok("cache:counts",cache.copied_dependency_count===19&&cache.restored_rows.length===19&&cache.rows.length===0&&cache.verified_new_guard_objects.length===4);
for(const[k,v]of Object.entries(d.prior_restorations))ok("prior_descriptor:"+k,eq(c.manifest[k],v));
ok("supplier_order",eq(d.rows.map(r=>r.index),[2,3,6,7])&&eq(d.rows.map(r=>r.restored_index),[19,20,21,22]));
ok("totals:new",d.rows.reduce((a,x)=>a+x.object.bytes,0)===4755792&&d.rows.reduce((a,x)=>a+x.source_audit_count,0)===35&&d.rows.reduce((a,x)=>a+x.imported_public_type_count,0)===39);
ok("totals:ready",cache.restored_rows.reduce((a,x)=>a+x.object.bytes,0)+4755792===30236384);
return out;};
const restorer_rows = function(p,H){const out=[],ok=(id,v)=>out.push({id,ok:!!v}),eq=H.equal,J=x=>JSON.parse(p.bag[x.git_blob].raw),d=JSON.parse(p.descriptor.raw),inv=J(d.inventory),idx=new Map(inv.files.map(x=>[x.path,x])),a=J(d.root_acceptance),original=J(d.original_manifest),b=J(d.batch),cache=J(d.cache);
const raw=x=>p.bag[x.pin.git_blob].raw,axes=s=>[...s.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)].map(m=>({declaration:m[1],axioms:(m[2]||"").split(",").map(x=>x.trim()).filter(Boolean)})),ready=new Map(cache.restored_rows.map(x=>[x.module,x]));
for(let pos=0;pos<4;pos++){const r=d.rows[pos],id="row"+r.index+":",pr=J(r.evidence.receipt.pin),q=J(r.evidence.qualified_receipt.pin),c=J(r.evidence.consumed.pin),s=J(r.evidence.process_started.pin);
ok(id+"admission",Object.entries(a.accepted[pos]).every(([k,v])=>eq(r[k],v)));
for(const[k,x]of Object.entries({...r.evidence,...Object.fromEntries(Object.entries(r.type_evidence).map(([k,v])=>["type_"+k,v]))})){const z=idx.get(x.path);ok(id+"custody:"+k,!!z&&eq({git_blob:z.git_blob,bytes:z.bytes,sha256:z.sha256},x.pin));}
for(const[k,v]of[["source","source"],["object","object"],["receipt","receipt"],["qualified_receipt","qualified_receipt"]])ok(id+"pin:"+k,eq(r.evidence[k].pin,r[v]));
ok(id+"pass",pr.status==="PASS"&&pr.exit_code===0&&pr.adoptable_object===true&&pr.original_invocations===1&&pr.new_guard_source_compiler_invocations===1&&pr.dependency_cache_compiler_invocations===0);
ok(id+"source_object",eq(pr.source,r.source)&&pr.module===r.module&&eq(pr.candidate_object,r.object)&&eq(pr.limits,original.limits));
for(const k of ["stdout","stderr"]){const pin=H.textPin(raw(r.evidence[k]));ok(id+"stream:"+k,pin.bytes===pr[k].bytes&&pin.sha256===pr[k].sha256);}
ok(id+"stderr_empty",raw(r.evidence.stderr)==="");ok(id+"axioms",eq(axes(raw(r.evidence.stdout)),pr.printed_axioms)&&eq(pr.printed_axioms.map(x=>x.declaration),r.audits)&&pr.printed_axioms.length===r.source_audit_count&&pr.printed_axioms.every(x=>x.axioms.every(y=>["propext","Classical.choice","Quot.sound"].includes(y))));
ok(id+"consumed",c.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&eq(c.target,r.original_target)&&eq(c.limits,original.limits)&&c.reentry_allowed===false&&c.role==="new_guard_source");
ok(id+"command",c.command.length===6&&eq(c.command.slice(1,4),["-j","1","-o"])&&c.command.at(-1)===r.original_target.relative_source);
ok(id+"started",s.module===r.module&&eq(s.source,r.source)&&s.role==="new_guard_source"&&s.dependency_cache_compiler_invocations===0&&s.new_guard_source_compiler_invocations===1&&Number.isInteger(s.pid)&&s.pid>0);
ok(id+"qualified",eq(q,b.results.find(x=>x.index===r.index))&&q.status==="PASS"&&q.usable_fresh_object&&eq(q.original,pr));
ok(id+"target",eq(r.original_target,original.build_order[r.index])&&eq(r.audits,r.ordered_declarations)&&eq(r.audits,r.original_target.audits));
const imports=(raw(r.evidence.source).match(/^import .+$/gm)||[]).map(x=>x.slice(7));ok(id+"imports",eq(imports,r.imports)&&eq(imports,r.original_target.imports)&&imports.every(x=>ready.has(x)));ok(id+"no_replace",!ready.has(r.module));ready.set(r.module,r);
ok(id+"cache",eq(cache.verified_new_guard_objects[pos],{module:r.module,fresh:{index:r.index,source:r.source,object:r.object,origin:"ORIGINAL_GUARD7_SOURCE_BUILD"}}));
}ok("ready23",ready.size===23);return out;};
const restorer_types = function(p,H){const out=[],ok=(id,v)=>out.push({id,ok:!!v}),eq=H.equal,d=JSON.parse(p.descriptor.raw),J=x=>JSON.parse(p.bag[x.git_blob].raw),raw=x=>p.bag[x.pin.git_blob].raw,original=J(d.original_manifest),b=J(d.batch);
const axes=s=>[...s.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)].map(m=>({declaration:m[1],axioms:(m[2]||"").split(",").map(x=>x.trim()).filter(Boolean)}));
for(const r of d.rows){const id="type"+r.index+":",t=J(r.type_evidence.receipt.pin),e=J(r.type_evidence.entry.pin),q=J(r.evidence.qualified_receipt.pin);
ok(id+"receipt_pin",eq(r.type_evidence.receipt.pin,r.imported_type_receipt));ok(id+"source_pin",eq(r.type_descriptor.source,r.type_evidence.source.pin)&&eq(t.source,r.type_descriptor.source));
ok(id+"pass",t.status==="PASS"&&t.exit_code===0&&eq(t.limits,original.limits));ok(id+"count",t.public_type_count===r.imported_public_type_count&&t.public_type_count===r.type_descriptor.public_type_count);
ok(id+"zero_replay",t.original_subject_proof_recompilations===0&&t.accepted_provider_source_invocations===0&&t.separate_official_object_checker===false);
ok(id+"batch",b.imported_type_audit_results.some(x=>eq(x,t)));ok(id+"qualification",eq(q.imported_type_audit,t));ok(id+"descriptor",eq(r.type_descriptor,original.new_source_public_type_audits[r.index]));
for(const k of ["stdout","stderr"]){const pin=H.textPin(raw(r.type_evidence[k]));ok(id+"stream:"+k,eq(pin,t[k]));}
ok(id+"stderr_empty",raw(r.type_evidence.stderr)==="");ok(id+"axioms",eq(axes(raw(r.type_evidence.stdout)),t.printed_axioms)&&eq(t.printed_axioms.map(x=>x.declaration),r.type_descriptor.audits));
ok(id+"entry",eq(e.source,t.source)&&eq(e.command,t.command)&&eq(e.limits,original.limits)&&e.accepted_provider_source_invocations===0&&e.original_subject_proof_recompilations===0&&e.automatic_retry_allowed===false);
}
const s=p.restorer.raw;ok("helper:no_native_call",!/\b(?:invoke|imported_type_audit|Popen|subprocess|os\.system|run_suite|run_prepare_worker)\s*\(/.test(s));ok("helper:exclusive_copy",s.includes('with dest.open("xb")')&&s.includes("dest.chmod(0o444)")&&s.includes('require(row["module"] not in ready and not dest.exists()'));
ok("helper:literal_parent",p.parent.raw.includes(p.old_restorer.raw.trimEnd()));return out;};
const current_data = function(p,H){const out=[],ok=(id,v)=>out.push({id,ok:!!v}),eq=H.equal,J=n=>JSON.parse(p[n].raw),m=J("manifest"),s=J("selection"),a=J("authority"),d=J("descriptor"),old=JSON.parse(p.bag[d.original_manifest.git_blob].raw),types=J("type_packet"),bundle=J("source_bundle");
for(const n of ["manifest","selection","authority","source_bundle","type_packet","dependency_bindings"])ok("identity:"+n,eq(H.textPin(p[n].raw),p[n].pin));
ok("manifest:selection",eq(m.selection,p.selection.pin));ok("authority:pins",eq(a.manifest,p.manifest.pin)&&eq(a.selection,p.selection.pin));ok("build_order",eq(m.build_order,s.build_order)&&m.build_order.length===7);
ok("counts:same",eq(m.counts,s.counts)&&eq(a.counts,s.counts));ok("counts:7_46_75",s.build_order.reduce((a,x)=>a+x.source.bytes,0)===47050&&s.build_order.reduce((a,x)=>a+x.audits.length,0)===46&&s.build_order.reduce((a,x)=>a+x.public_type_count,0)===75);
ok("counts:declared",s.counts.source_bytes===47050&&s.counts.new_guard_sources===7&&s.counts.new_guard_ordered_axioms===46&&s.counts.new_public_types===75&&s.counts.prior_imported_public_types===195&&s.counts.restored_fresh_objects===23&&s.counts.restored_object_bytes===30236384);
ok("limits",eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1})&&eq(m.limits,s.limits)&&eq(m.limits,a.limits)&&eq(m.limits,old.limits));ok("runtime",eq(m.runtime,old.runtime));
for(const[k,v]of Object.entries(d.prior_restorations))ok("retained:"+k,eq(m[k],v)&&eq(s[k],v)&&eq(a[k],v));ok("new_restorer",eq(m.guard7_restoration,p.descriptor.pin)&&eq(s.guard7_restoration,p.descriptor.pin)&&eq(a.guard7_restoration,p.descriptor.pin));
ok("retained_types",["prior_core_public_type_audit","prior_guard3_public_type_audits","prior_guard4_public_type_audits","prior_guard6_public_type_audits"].every(k=>eq(m[k],old[k])));ok("added_prior_type_descriptors",eq(m.prior_guard7_public_type_audits.map(x=>x.descriptor),[2,3,6,7].map(i=>old.new_source_public_type_audits[i])));const batch7=JSON.parse(p.bag[d.batch.git_blob].raw);ok("added_prior_type_receipts",eq(m.prior_guard7_public_type_audits.map(x=>x.receipt),batch7.imported_type_audit_results));for(let j=0;j<4;j++){const x=m.prior_guard7_public_type_audits[j],r=d.rows[j];ok("added_prior_type_source:"+j,x.module===r.module&&eq(x.source,r.source));ok("added_prior_type_full_receipt:"+j,eq(JSON.parse(p.bag[x.receipt_pin.git_blob].raw),x.receipt));ok("added_prior_type_qualification:"+j,eq(JSON.parse(p.bag[x.qualified_receipt.git_blob].raw).imported_type_audit,x.receipt));}
ok("review_objects",eq(m.source_reviews,s.source_reviews)&&eq(a.source_reviews,s.source_reviews));ok("authority:disabled",a.status==="DISABLED_AWAITING_ROOT_FREEZE"&&a.execution_authorized===false);
ok("source_ids",eq(a.source_ids,s.build_order.map(x=>x.source.git_blob))&&eq(a.new_guard_source_ids,a.source_ids)&&new Set(a.source_ids).size===7);
ok("no_provider_build",a.dependency_cache_rebuild_authorized===false&&a.dependency_cache_source_ids.length===0&&a.restored_provider_compiler_invocations===0&&a.prior_imported_type_audit_reexecutions===0&&!a.automatic_retry_allowed&&!a.separate_official_object_checker);
ok("bundle:totals",bundle.rows.length===7&&bundle.source_count===7&&bundle.source_byte_total===47050);ok("types:totals",types.new_modules.length===7&&types.drivers.length===7&&types.counts.current_public_types===75&&types.counts.current_source_audits===46);
return out;};
const preservation = function(p,H,old,fn){
 const out=[],ok=(id,v)=>out.push({id,ok:!!v}),eq=H.equal,J=n=>JSON.parse(p[n].raw);
 const ci=J("controller_inverse"),wi=J("workflow_inverse");
 function inverse(label,x,before,after){
  ok(label+":before_identity",eq(x.before,H.textPin(before)));
  ok(label+":after_identity",eq(x.after,H.textPin(after)));
  ok(label+":complete_before",x.complete_before===before);
  ok(label+":complete_after",x.complete_after===after);
  let f=before;
  for(let i=0;i<x.operations.length;i++){const z=x.operations[i];ok(label+":forward_region:"+i,f.slice(z.at,z.at+z.before.length)===z.before);f=f.slice(0,z.at)+z.after+f.slice(z.at+z.before.length);}
  ok(label+":forward_whole",f===after);
  let r=after;
  for(let i=x.operations.length-1;i>=0;i--){const z=x.operations[i];ok(label+":reverse_region:"+i,r.slice(z.at,z.at+z.after.length)===z.after);r=r.slice(0,z.at)+z.before+r.slice(z.at+z.after.length);}
  ok(label+":reverse_whole",r===before);
 }
 inverse("controller",ci,p.parent.raw,p.controller.raw);
 inverse("workflow",wi,old.frozen_workflow.raw,p.workflow.raw);
 const names=r=>[...r.matchAll(/^def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)].map(x=>x[1]),pn=names(p.parent.raw),cn=names(p.controller.raw);
 ok("functions:parent_unique",pn.length===28&&new Set(pn).size===28);ok("functions:current_unique",cn.length===29&&new Set(cn).size===29);
 ok("functions:sole_addition",eq(cn.filter(x=>!pn.includes(x)),["restore_original_guard7_passes"]));
 ok("functions:none_removed",pn.every(x=>cn.includes(x)));
 for(const n of ci.preserved_functions)ok("function:literal:"+n,fn(p.parent.raw,n,0)===fn(p.controller.raw,n,0));
 ok("functions:preserved_count",ci.preserved_functions.length===25);
 ok("functions:changed_exact",eq(pn.filter(n=>fn(p.parent.raw,n,0)!==fn(p.controller.raw,n,0)),["activation_guard","validate_inputs","main"]));
 for(const [n,ops]of Object.entries(ci.components).filter(([n,ops])=>Array.isArray(ops))){
  let s=fn(p.parent.raw,n,0).trimEnd()+"\n";
  for(let i=0;i<ops.length;i++){const x=ops[i];ok("component:"+n+":"+i,s.slice(x.at,x.at+x.before.length)===x.before);s=s.slice(0,x.at)+x.after+s.slice(x.at+x.before.length);}
  ok("component:"+n+":whole",s===fn(p.controller.raw,n,0).trimEnd()+"\n");
 }
 ok("restorer:whole_embed",fn(p.controller.raw,"restore_original_guard7_passes",0).trimEnd()+"\n"===p.restorer.raw);
 ok("activation:only_filename",fn(p.parent.raw,"activation_guard",0).replace("original-guard7-ACTIVATE.json","original-guard8-ACTIVATE.json")===fn(p.controller.raw,"activation_guard",0));
 const tail=r=>r.slice(r.indexOf('if __name__=="__main__":'));
 ok("failure_boundary:literal",tail(p.parent.raw)===tail(p.controller.raw));
 const head=p.controller.raw.slice(0,p.controller.raw.indexOf("\ndef "));
 for(const [k,v]of Object.entries({REPO:"taco-jpg/p196-algorithm",TASK:"root494839-original-guard8",WORKFLOW_PATH:".github/workflows/research-494839-original-guard8-once.yml",CHECKPOINT_ROOT:"research/checkpoints/494839-original-guard8",PLAN_STATUS:"DISABLED_AWAITING_ROOT_FREEZE"}))ok("constant:"+k,head.includes(k+"="+JSON.stringify(v)+"\n"));
 for(const [k,v]of [["MANIFEST_PIN",p.manifest.pin],["AUTHORITY_PIN",p.authority.pin]])ok("constant:"+k,eq(JSON.parse(head.match(new RegExp("^"+k+"=(.+)$","m"))[1]),v));
 const main=fn(p.controller.raw,"main",0);
 ok("main:restoration_order",["restore_original_guard1","restore_original_guard2_passes","restore_original_guard3_passes","restore_original_guard4_passes","restore_original_guard6_passes","restore_original_guard7_passes"].map(n=>main.indexOf(n+"(")).every((v,i,a)=>v>=0&&(i===0||v>a[i-1])));
 ok("main:no_quarantine_reaudit",!main.includes("restore_original_guard5_quarantine")&&!main.includes("quarantined_"));
 ok("main:restore_before_runtime",main.indexOf("restore_original_guard7_passes")<main.indexOf("install_runtime(m)"));
 ok("main:source_before_type",main.indexOf("invoke_original_guard")<main.indexOf("import_type_audit"));
 ok("main:readiness_after_type",main.indexOf('if final["status"]=="PASS":')>main.indexOf('if audit["status"]!="PASS":'));
 const w=p.workflow.raw;ok("workflow:no_checkout",!w.includes("actions/checkout"));
 ok("workflow:no_retry_dispatch",!w.includes("workflow_dispatch")&&w.includes("github.run_attempt == 1"));
 ok("workflow:read_only",w.includes("permissions:\n  contents: read\n  actions: read"));
 ok("workflow:sole_activation_path",w.includes("paths:\n      - research/checkpoints/494839-original-guard8/ACTIVATE.json"));
 ok("workflow:current_controller",eq(JSON.parse(w.match(/^          CONTROLLER_PIN=(.+)$/m)[1]),p.controller.pin));
 ok("workflow:bootstrap_output_join",w.includes('root/"original-guard8-ACTIVATE.json"')&&w.includes('root/"original-guard8-controller.py"')&&w.includes('run: python3 "$RUNNER_TEMP/original-guard8-controller.py"'));
 ok("workflow:artifact_output_join",w.includes("${{ runner.temp }}/p196-original-guard8-${{ github.run_id }}/"));
 return out;
};
const subjects = function(p,H,old){
 const out=[],ok=(id,v)=>out.push({id,ok:!!v}),eq=H.equal;
 const get=pin=>{const w=p.bag[pin.git_blob]||old.bag[pin.git_blob];if(!w)throw Error("Missing exact text "+pin.git_blob);return w;},J=pin=>JSON.parse(get(pin).raw);
 const m=JSON.parse(p.manifest.raw),s=JSON.parse(p.selection.raw),a=JSON.parse(p.authority.raw),dep=JSON.parse(p.dependency_bindings.raw),types=JSON.parse(p.type_packet.raw),bundle=JSON.parse(p.source_bundle.raw),d=JSON.parse(p.descriptor.raw),prior=J(d.original_manifest),batch=J(d.batch),oldm=JSON.parse(old.manifest.raw);
 for(const k of ["historical_dependency_authority","current_consumption_context","runtime","limits","prior_core_public_type_audit","prior_guard3_public_type_audits","prior_guard4_public_type_audits","prior_guard6_public_type_audits"])ok("current:retained:"+k,eq(m[k],oldm[k]));
 for(const k of ["selection","counts","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","source_reviews"])ok("authority:exact:"+k,eq(m[k],a[k]));
 const keys=["restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard6_restoration","guard7_restoration"],providers=keys.flatMap(k=>J(m[k]).rows);
 ok("providers:count",providers.length===23&&new Set(providers.map(x=>x.module)).size===23);
 ok("providers:objectbytes",providers.reduce((n,x)=>n+x.object.bytes,0)===30236384);
 ok("providers:no_source_selected",!providers.some(r=>s.build_order.some(x=>x.source.git_blob===r.source.git_blob)));
 ok("providers:catalogue_count",dep.providers.length===23&&dep.counts.accepted_providers===23&&dep.counts.selected_sources===7&&dep.counts.missing_imports===0&&dep.counts.cycles===0);
 for(let i=0;i<23;i++){const x=providers[i],z=dep.providers.find(r=>r.module===x.module);ok("provider:catalogue:"+i,!!z&&eq(z.source,x.source)&&eq(z.object,x.object));}
 const seen=new Set(providers.map(x=>x.module)),oldResults=new Map(batch.results.map(x=>[x.index,x])),blocked=new Map(batch.uninvoked.map(x=>[x.index,x]));
 const ledger=J(m.current_consumption_context);ok("consumed:803",ledger.count===803&&ledger.consumed_source_ids.length===803&&new Set(ledger.consumed_source_ids).size===803);
 const entered=new Set();
 for(const k of ["restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration"])for(const r of J(J(m[k]).batch).results)entered.add(r.source.git_blob);
 for(let i=0;i<7;i++){
  const t=m.build_order[i],row=bundle.rows[i],tm=types.new_modules[i],dr=m.new_source_public_type_audits[i],sr=m.source_reviews.subjects[i],raw=row.full_source;
  ok("subject:index:"+i,t.index===i&&t.new_subject_index===i&&t.role==="new_guard_source");
  ok("subject:path:"+i,t.relative_source===t.module.replace(/\./g,"/")+".lean");
  ok("subject:full_source:"+i,eq(H.textPin(raw),t.source)&&eq(row.source,t.source)&&row.module===t.module&&row.role===t.role);
  const imports=[...raw.matchAll(/^import\s+([^\r\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));ok("subject:imports:"+i,eq(imports,t.imports)&&imports.every(n=>seen.has(n)||["Std","Lean"].includes(n)));
  ok("subject:options:"+i,eq(raw.split("\n").filter(x=>x.startsWith("set_option ")),t.options));
  ok("subject:literal_audits:"+i,eq(raw.split("\n").filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits));
  ok("subject:no_bypass:"+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(raw));
  ok("subject:not_consumed:"+i,!entered.has(t.source.git_blob)&&!ledger.consumed_source_ids.includes(t.source.git_blob));
  const ap=J(t.author_api),peer=J(t.independent_peer),bd=t.source_authority_binding,as=bd.api_source_path.reduce((x,k)=>x[k],ap),ps=bd.peer_source_path.reduce((x,k)=>x[k],peer);
  ok("subject:closed_api_peer:"+i,eq(as,t.source)&&eq(ps,t.source)&&peer.status===bd.peer_status);
  ok("subject:review_row:"+i,eq(sr,{module:t.module,source:t.source,author_api:t.author_api,independent_peer:t.independent_peer,source_authority_binding:bd}));
  const edge=dep.selected[i];ok("subject:dependency_catalogue:"+i,edge.module===t.module&&eq(edge.source,t.source)&&eq(edge.imports,t.imports)&&eq(edge.author_api,t.author_api)&&eq(edge.independent_peer,t.independent_peer));
  ok("subject:type_contract:"+i,tm.module===t.module&&eq(tm.source,t.source)&&eq(dr,t.public_type_audit)&&eq(dr.audits,t.audits)&&tm.rows.length===dr.public_type_count);
  const driver=get(dr.source).raw;
  ok("subject:driver_identity:"+i,eq(H.textPin(driver),dr.source));
  ok("subject:driver_examples:"+i,[...driver.matchAll(/^example\b/gm)].length===dr.public_type_count);
  ok("subject:driver_ordered_audits:"+i,eq(driver.split("\n").filter(x=>x.startsWith("#print axioms ")),dr.audits.map(n=>"#print axioms "+n)));
  ok("subject:driver_no_bypass:"+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(driver));
  for(let j=0;j<tm.rows.length;j++){const r=tm.rows[j];ok("type:full_header:"+i+":"+j,raw.includes(r.full_type));ok("type:exact_example:"+i+":"+j,driver.includes(r.example));}
  if(i<4){
   const oi=[0,1,4,5][i],prev=prior.build_order[oi];ok("subject:previous_descriptor:"+i,t.original_guard7_index===oi&&eq(t.historical_guard7_descriptor,prev)&&eq(t.original_guard7_source,prev.source));
   ok("subject:previous_interface:"+i,["imports","options","audits","literal_ordered_audits","public_type_audit"].every(k=>eq(t[k],prev[k])));
   if(i===1||i===3){const r=blocked.get(oi);ok("subject:explicit_uninvoked:"+i,eq(r.source,t.source)&&eq(t.source,prev.source)&&r.module===t.module&&r.compiler_invocations===0&&r.status==="EXPLICIT_UNINVOKED"&&t.status==="UNCHANGED_EXPLICIT_UNINVOKED"&&t.original_guard7_disposition==="EXPLICIT_UNINVOKED"&&t.partition==="guard7_explicit_uninvoked");}
   else{
    const inv=J(t.measured_repair.inverse),res=oldResults.get(oi),rece=J(t.measured_repair.original_receipt);ok("subject:measured_original:"+i,res.status==="REJECTED"&&eq(res.source,prev.source)&&eq(rece,res.original)&&eq(Object.fromEntries(["bytes","sha256"].map(k=>[k,H.textPin(get(t.measured_repair.original_stdout).raw)[k]])),res.original.stdout));
    ok("subject:measured_scope:"+i,t.status==="FRESH_MEASURED_REPAIR_UNCOMPILED"&&t.original_guard7_disposition==="REJECTED"&&t.partition==="measured_guard7_repair");
    ok("subject:inverse_pins:"+i,eq(inv.before.source,prev.source)&&eq(H.textPin(inv.before.source_text),prev.source)&&eq(H.textPin(inv.after.source_text),t.source)&&inv.after.source_text===raw);
    const ops=i===0?inv.forward:inv.edits;ok("subject:single_proof_region:"+i,ops.length===t.measured_repair.operations&&ops.length===1);
    let transformed=inv.before.source_text;
    for(const op of ops){if(i===0){ok("subject:proof_offset:"+i,transformed.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before);transformed=transformed.slice(0,op.offset_utf16)+op.after+transformed.slice(op.offset_utf16+op.before.length);}else{ok("subject:proof_unique:"+i,transformed.split(op.before).length-1===op.occurrences&&op.occurrences===1);transformed=transformed.replace(op.before,op.after);}}
    ok("subject:inverse_complete:"+i,transformed===raw);
   }
  }else ok("subject:new_reviewed:"+i,t.status==="FRESH_NEW_SOURCE_UNCOMPILED"&&t.partition==="new_guarded_collar_source");
  seen.add(t.module);
 }
 ok("prior_type_structure",types.core.rows.length===19&&eq(types.prior_guard3_passed_modules.map(x=>x.rows.length),[15,18,6])&&eq(types.prior_guard4_passed_modules.map(x=>x.rows.length),[18,9,10,16,12])&&eq(types.prior_guard6_passed_modules.map(x=>x.rows.length),[27,6])&&eq(types.prior_guard7_passed_modules.map(x=>x.rows.length),[28,3,6,2]));
 ok("current_driver_map",eq(m.public_type_audits_by_module,Object.fromEntries(m.build_order.map((x,i)=>[x.module,m.new_source_public_type_audits[i]])))&&eq(types.drivers,m.new_source_public_type_audits));
 return out;
};
const finish = function(p,H,old,fn){
 const out=[],ok=(id,v)=>out.push({id,ok:!!v}),eq=H.equal,J=n=>JSON.parse(p[n].raw),api=J("author_api"),idx=J("author_index"),con=J("author_contracts"),intr=J("interface"),fi=J("freeze_inverse"),map=J("author_map"),ap=J("author_append"),hand=J("author_handoff"),m=J("manifest"),temp=J("template");
 for(const n of ["controller","controller_inverse","workflow","workflow_inverse","interface","template","frozen_controller","frozen_authority","frozen_workflow","freeze_inverse","author_api","author_index","author_map","author_contracts","author_inputs","author_append","author_handoff"])ok("current_identity:"+n,eq(H.textPin(p[n].raw),p[n].pin));
 ok("freeze:interface",eq(fi.interface,p.interface.pin)&&eq(fi.changes,intr.freeze.order)&&fi.changes.length===5);
 for(const sub of fi.subjects){
  const before=p[sub.role],after=p["frozen_"+sub.role];
  ok("freeze:whole_before:"+sub.role,sub.before.source_text===before.raw&&eq(sub.before.source,before.pin));
  ok("freeze:whole_after:"+sub.role,sub.after.source_text===after.raw&&eq(sub.after.source,after.pin));
 }
 const auth=JSON.parse(p.authority.raw);auth.status="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE";auth.execution_authorized=true;
 ok("freeze:authority_exact_json",eq(auth,J("frozen_authority")));
 let ar=p.authority.raw.replace('"status": "DISABLED_AWAITING_ROOT_FREEZE"','"status": "ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace('"execution_authorized": false','"execution_authorized": true');
 ok("freeze:authority_exact_bytes",ar===p.frozen_authority.raw);
 let c=p.controller.raw.replace('PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace("AUTHORITY_PIN="+JSON.stringify(p.authority.pin),"AUTHORITY_PIN="+JSON.stringify(p.frozen_authority.pin));
 ok("freeze:controller_exact_bytes",c===p.frozen_controller.raw);
 let w=p.workflow.raw.replace("CONTROLLER_PIN="+JSON.stringify(p.controller.pin),"CONTROLLER_PIN="+JSON.stringify(p.frozen_controller.pin));
 ok("freeze:workflow_exact_bytes",w===p.frozen_workflow.raw);
 ok("freeze:controller_reverse",c.replace('PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"','PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"').replace("AUTHORITY_PIN="+JSON.stringify(p.frozen_authority.pin),"AUTHORITY_PIN="+JSON.stringify(p.authority.pin))===p.controller.raw);
 ok("freeze:workflow_reverse",w.replace("CONTROLLER_PIN="+JSON.stringify(p.frozen_controller.pin),"CONTROLLER_PIN="+JSON.stringify(p.controller.pin))===p.workflow.raw);
 for(const z of con.functions){const full=fn(p.controller.raw,z.name,0).trimEnd()+"\n";ok("contract:function_text:"+z.name,z.complete_function===full);ok("contract:function_pin:"+z.name,eq(H.textPin(full),z.pin));ok("freeze:function_literal:"+z.name,fn(p.frozen_controller.raw,z.name,0)===fn(p.controller.raw,z.name,0));}
 ok("contract:whole_controller",con.whole_controller_source===p.controller.raw&&con.whole_frozen_controller_source===p.frozen_controller.raw);
 ok("contract:whole_workflow",con.whole_workflow_source===p.workflow.raw&&con.whole_frozen_workflow_source===p.frozen_workflow.raw);
 ok("contract:counts",con.functions.length===29&&api.function_catalogue.length===29);
 ok("api:function_catalogue",eq(api.function_catalogue,con.functions.map(({complete_function,...r})=>r)));
 ok("api:controller_workflow",api.complete_controller_source===p.controller.raw&&api.complete_workflow_source===p.workflow.raw);
 for(const [k,n]of [["complete_manifest","manifest"],["complete_selection","selection"],["complete_disabled_authority","authority"],["complete_root_frozen_authority","frozen_authority"],["complete_new_restoration_descriptor","descriptor"]])ok("api:whole_json:"+k,eq(api[k],J(n)));
 ok("api:contracts_pin",eq(api.complete_control_contracts,p.author_contracts.pin));
 ok("api:whole_sources",eq(api.complete_sources,J("source_bundle").rows));
 for(let i=0;i<7;i++){const x=api.complete_public_type_drivers[i],t=J("type_packet").new_modules[i],d=m.new_source_public_type_audits[i];ok("api:driver_contract:"+i,eq(x.rows,t.rows)&&x.module===t.module&&eq(x.source,t.source)&&eq(x.driver,d)&&eq(H.textPin(x.complete_driver_source),d.source));}
 ok("api:graph",eq(api.current_dependency_graph,J("dependency_bindings")));
 ok("api:interface",eq(api.interface,p.interface.pin));
 ok("api:root_frozen",eq(api.root_frozen,{controller:p.frozen_controller.pin,authority:p.frozen_authority.pin,workflow:p.frozen_workflow.pin,inverse:p.freeze_inverse.pin}));
 for(const [k,n]of [["controller","controller"],["controller_inverse","controller_inverse"],["workflow","workflow"],["workflow_inverse","workflow_inverse"],["authority","authority"],["manifest","manifest"],["selection","selection"],["source_bundle","source_bundle"],["public_types","type_packet"],["dependencies","dependency_bindings"],["restorer","restorer"],["restore_descriptor","descriptor"],["interface","interface"],["activation_template","template"],["restorer_inverse","inverse"]])ok("api:current_pin:"+k,eq(api.current[k],p[n].pin));
 const di=JSON.parse((p.bag[intr.inverses.data.git_blob]||old.bag[intr.inverses.data.git_blob]).raw);
 for(const r of di.records){const before=r.kind==="authority"?old.frozen_authority:old[r.kind];ok("data_inverse:before:"+r.kind,JSON.stringify(r.complete_before,null,2)+"\n"===before.raw&&eq(r.before,H.textPin(before.raw)));ok("data_inverse:after:"+r.kind,JSON.stringify(r.complete_after,null,2)+"\n"===p[r.kind].raw&&eq(r.after,H.textPin(p[r.kind].raw)));}
 ok("index:api_interface",eq(idx.api,p.author_api.pin)&&eq(idx.interface,p.interface.pin)&&eq(idx.root_frozen,api.root_frozen));
 ok("index:source_counts",eq(idx.counts,m.counts)&&eq(api.counts,m.counts)&&eq(intr.counts,m.counts)&&eq(hand.counts,m.counts));
 ok("template:disabled",temp.status==="DISABLED_AWAITING_ROOT_ACTIVATION"&&temp.stage_commit==="ROOT_STAGE_COMMIT_PENDING"&&temp.automatic_retry_allowed===false);
 for(const k of ["controller","authority","manifest","selection","workflow"])ok("template:pin:"+k,eq(temp[k],p[k].pin));
 ok("handoff:final",eq(hand.frozen,api.root_frozen)&&eq(hand.api,p.author_api.pin)&&eq(hand.map,p.author_map.pin)&&eq(hand.index,p.author_index.pin));
 ok("map:nonrecursive_count",map.entries.length===map.entry_count&&map.entry_count===141&&ap.base_entries===141&&ap.append_entries===2&&ap.total_author_paths===143&&eq(ap.base_map,p.author_map.pin));
 const entries=[...map.entries,...ap.entries],paths=new Set(entries.map(x=>x.path));
 ok("map:unique_paths",paths.size===143);ok("map:no_activation",!entries.some(x=>x.path===intr.paths.activation)&&map.activation_file_included===false&&ap.activation_file_included===false);
 for(let i=0;i<entries.length;i++){const x=entries[i];ok("map:entry_shape:"+i,x.type==="blob"&&x.mode==="100644"&&/^[0-9a-f]{40}$/.test(x.sha)&&Number.isInteger(x.bytes)&&x.bytes>=0&&/^[0-9a-f]{64}$/.test(x.sha256)&&!x.path.startsWith("/")&&!x.path.split("/").includes(".."));}
 const bypath=new Map(entries.map(x=>[x.path,x])),findpin=(path,pin)=>{const x=bypath.get(path);return!!x&&eq({git_blob:x.sha,bytes:x.bytes,sha256:x.sha256},pin);};
 for(const [k,n]of [["controller","frozen_controller"],["authority","frozen_authority"],["workflow","frozen_workflow"],["manifest","manifest"],["selection","selection"],["disabled_template","template"]])ok("map:primary:"+k,findpin(intr.paths[k],p[n].pin));
 const pins=new Map(entries.map(x=>[x.sha,{git_blob:x.sha,bytes:x.bytes,sha256:x.sha256}]));
 for(const [k,v]of Object.entries(p))if(v?.pin&&typeof v.raw==="string"&&["controller","controller_inverse","workflow","workflow_inverse","authority","manifest","selection","restorer","descriptor","inverse","interface","template","frozen_controller","frozen_authority","frozen_workflow","freeze_inverse","author_api","author_index","author_inputs","author_contracts","author_review","author_handoff","author_map","source_bundle","type_packet","dependency_bindings"].includes(k))ok("map:exact_current_artifact:"+k,eq(pins.get(v.pin.git_blob),v.pin));
 for(let i=0;i<7;i++){const t=m.build_order[i];for(const[k,pin]of Object.entries({source:t.source,driver:t.public_type_audit.source,api:t.author_api,peer:t.independent_peer}))ok("map:subject:"+i+":"+k,eq(pins.get(pin.git_blob),pin));}
 const d=J("descriptor");for(let i=0;i<4;i++)ok("map:original_object:"+i,eq(pins.get(d.rows[i].object.git_blob),d.rows[i].object));
 return out;
};
export function review(inputs,H){
 const p=inputs.current,old=inputs.executed_parent;
 const groups={restorer_base:restorer_base(p,H),restorer_controls:restorer_controls(p,H),restorer_rows:restorer_rows(p,H),restorer_types:restorer_types(p,H),current_data:current_data(p,H),preservation:preservation(p,H,old,methodBlock),subjects:subjects(p,H,old),finish:finish(p,H,old,methodBlock)};
 const rows=Object.entries(groups).flatMap(([component,checks])=>checks.map(x=>({component,...x})));
 return {comparisons:rows.length,findings:rows.filter(x=>!x.ok),rows};
}
