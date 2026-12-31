function checkGuard3(I,H){
const checks=[];const stable=x=>JSON.stringify(x,(_k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
const eq=(n,a,b)=>checks.push({name:n,pass:stable(a)===stable(b)}),ok=(n,b)=>checks.push({name:n,pass:!!b});
const hashes=new Map(),hash=r=>{if(!hashes.has(r))hashes.set(r,H.textPin(r));return hashes.get(r);};
const pin=(n,r,p)=>eq(n,hash(r),{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
const get=p=>I.available[typeof p==="string"?p:p.git_blob],json=p=>JSON.parse(get(p));
function block(raw,name){const ls=raw.split("\n"),p=ls.findIndex(l=>new RegExp("^(?:def|class) "+name+"(?:\\(|:)").test(l));if(p<0)throw Error("Missing "+name);let q=p+1;for(;q<ls.length;q++)if(ls[q]&&!/^\s|^#/.test(ls[q]))break;return ls.slice(p,q).join("\n").trimEnd();}
function assignment(raw,name){const rows=raw.split("\n").filter(l=>new RegExp("^\\s*"+name+"=").test(l));if(rows.length!==1)throw Error("Assignment "+name);return JSON.parse(rows[0].slice(rows[0].indexOf("=")+1));}
const fnames=s=>s.split("\n").filter(l=>/^(?:def|class) /.test(l)).map(l=>l.match(/^(?:def|class) ([^( :]+)/)[1]);
const m=JSON.parse(I.manifest),s=JSON.parse(I.selection),a=JSON.parse(I.authority),int=JSON.parse(I.interface),t=JSON.parse(I.template),r=JSON.parse(I.cache),b=JSON.parse(I.batch),ca=JSON.parse(I.priorCache),v=JSON.parse(I.inventory),prior=JSON.parse(I.oldManifest),types=JSON.parse(I.types),oldTypes=JSON.parse(I.oldTypes),bundle=JSON.parse(I.bundle),ledger=JSON.parse(I.ledger),act=JSON.parse(I.priorActivation);
const original1=json(m.restoration),batch1=json(original1.batch);

for(const [name,iv,old,current,count] of [
 ["controller",JSON.parse(I.inverse),I.oldController,I.controller,12],
 ["workflow",JSON.parse(I.workflowInverse),I.oldWorkflow,I.workflow,12],
 ["restore",JSON.parse(I.restorerInverse),block(I.oldController,"restore_original_guard1")+"\n",I.restorer,13]]){
 eq("inverse.before."+name,iv.full_before,old);eq("inverse.after."+name,iv.full_after,current);
 if(name!=="restore"){pin("inverse.oldpin."+name,old,iv.parent);pin("inverse.newpin."+name,current,iv.current);}
 eq("inverse.count."+name,iv.operations.length,count);
 let x=iv.full_before;for(const [i,o]of iv.operations.entries()){eq("inverse.forward.site."+name+"."+i,x.slice(o.start_utf16,o.start_utf16+o.before.length),o.before);x=x.slice(0,o.start_utf16)+o.after+x.slice(o.start_utf16+o.before.length);}
 eq("inverse.forward."+name,x,current);
 for(const [i,o]of [...iv.operations].reverse().entries()){eq("inverse.reverse.site."+name+"."+i,x.slice(o.start_utf16,o.start_utf16+o.after.length),o.after);x=x.slice(0,o.start_utf16)+o.before+x.slice(o.start_utf16+o.after.length);}
 eq("inverse.reverse."+name,x,old);
}
const changed=["activation_guard","validate_inputs","main"],oldNames=fnames(I.oldController),newNames=fnames(I.controller);
eq("old.component.count",oldNames.length,24);eq("new.component.count",newNames.length,25);
eq("added.component",newNames.filter(n=>!oldNames.includes(n)),["restore_original_guard2_passes"]);
eq("changed.component",oldNames.filter(n=>block(I.oldController,n)!==block(I.controller,n)),changed);
for(const n of oldNames.filter(x=>!changed.includes(x)))eq("literal.component."+n,block(I.oldController,n),block(I.controller,n));
eq("literal.activation_except_route",block(I.controller,"activation_guard"),block(I.oldController,"activation_guard").replace('"original-guard2-ACTIVATE.json"','"original-guard3-ACTIVATE.json"'));
eq("restorer.bound",block(I.controller,"restore_original_guard2_passes"),I.restorer.trimEnd());
eq("literal.failure_tail",I.controller.slice(I.controller.indexOf('if __name__=="__main__":')),I.oldController.slice(I.oldController.indexOf('if __name__=="__main__":')));
eq("controller.manifest",assignment(I.controller,"MANIFEST_PIN"),hash(I.manifest));eq("controller.authority",assignment(I.controller,"AUTHORITY_PIN"),hash(I.authority));
eq("controller.status",assignment(I.controller,"PLAN_STATUS"),"DISABLED_PENDING_ROOT_FREEZE");
eq("controller.task",assignment(I.controller,"TASK"),m.task);eq("controller.workflow",assignment(I.controller,"WORKFLOW_PATH"),m.workflow_path);eq("controller.root",assignment(I.controller,"CHECKPOINT_ROOT"),m.checkpoint_root);
eq("workflow.controller",assignment(I.workflow,"CONTROLLER_PIN"),hash(I.controller));eq("workflow.activation",assignment(I.workflow,"ACTIVATION_PATH"),m.activation_path);
ok("workflow.read_only",I.workflow.includes("  contents: read\n  actions: read"));ok("workflow.no_checkout",!I.workflow.includes("actions/checkout"));ok("workflow.attempt1",I.workflow.includes("if: github.run_attempt == 1"));
ok("workflow.no_cancel",I.workflow.includes("cancel-in-progress: false"));ok("workflow.evidence_always",I.workflow.includes("if: always()"));ok("workflow.controller_run_once",I.workflow.split('run: python3 "$RUNNER_TEMP/original-guard3-controller.py"').length===2);
eq("authority.disabled",a.execution_authorized,false);eq("authority.status",a.status,"DISABLED_PENDING_ROOT_FREEZE");eq("authority.manifest",a.manifest,hash(I.manifest));
eq("manifest.selection",m.selection,hash(I.selection));
for(const k of ["task","result_scope","selection","counts","limits","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","source_reviews"])eq("authority.field."+k,a[k],m[k]);
for(const k of ["build_order","counts","limits","restoration","guard2_restoration","source_bundle","public_types","source_reviews"])eq("selection.field."+k,s[k],m[k]);
for(const [k,raw]of [["controller",I.controller],["controller_inverse",I.inverse],["workflow",I.workflow],["workflow_inverse",I.workflowInverse],["authority",I.authority],["manifest",I.manifest],["selection",I.selection],["activation_template",I.template]])eq("interface.author."+k,int.author[k],hash(raw));
eq("interface.parent.controller",int.preserved_parent.controller,hash(I.oldController));eq("interface.parent.workflow",int.preserved_parent.workflow,hash(I.oldWorkflow));
eq("interface.counts",int.counts,m.counts);eq("interface.limits",int.limits,m.limits);
eq("template.manifest",t.manifest,hash(I.manifest));eq("template.selection",t.selection,hash(I.selection));eq("template.controller",t.controller,hash(I.controller));eq("template.authority",t.authority,hash(I.authority));eq("template.workflow",t.workflow,hash(I.workflow));eq("template.status",t.status,"DISABLED_TEMPLATE_NOT_ACTIVATION");
eq("limits",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
eq("authority.no_rebuild",a.dependency_cache_rebuild_authorized,false);eq("authority.no_provider_calls",a.restored_provider_compiler_invocations,0);eq("authority.prior_objects",a.prior_fresh_objects_copied,9);eq("authority.no_retry",a.automatic_retry_allowed,false);eq("authority.no_registry_write",a.historical_registry_or_ledger_writes,0);
eq("authority.no_invented_checker",a.separate_official_object_checker,false);

pin("source_bundle",I.bundle,m.source_bundle);pin("types",I.types,m.public_types);pin("second_restoration",I.cache,m.guard2_restoration);
eq("first_restoration.literal",m.restoration,prior.restoration);eq("runtime.literal",m.runtime,prior.runtime);eq("limits.prior",m.limits,prior.limits);
eq("ledger.count",ledger.count,803);eq("ledger.unique",new Set(ledger.consumed_source_ids).size,803);pin("ledger.pin",I.ledger,m.current_consumption_context);
eq("prior.batch.statuses",b.results.map(x=>x.status),["PASS","PASS","REJECTED","REJECTED"]);eq("prior.batch.indices",b.results.map(x=>x.index),[0,1,2,3]);
eq("prior.uninvoked.indices",b.uninvoked.map(x=>x.index),[4,5,6,7]);
for(const u of b.uninvoked){eq("prior.uninvoked.status."+u.index,u.status,"EXPLICIT_UNINVOKED");eq("prior.uninvoked.calls."+u.index,u.compiler_invocations,0);}
eq("prior.run",b.run_id,52936714817);eq("prior.head",b.head,"c0bf360d6f944af9b646794a78ab0c9a099430eb");eq("prior.attempt",b.attempt,1);
eq("prior.totalcalls",b.source_compiler_invocations,4);eq("prior.depcalls",b.dependency_cache_compiler_invocations,2);eq("prior.guardcalls",b.new_guard_source_compiler_invocations,2);eq("prior.copycalls",b.restored_provider_compiler_invocations,0);eq("prior.copies",b.prior_fresh_objects_copied,7);
eq("prior.types.calls",b.imported_type_audit_compiler_invocations,1);eq("prior.types.result",b.imported_type_audit_results,[r.prior_core_type_audit.receipt]);
eq("first.batch.statuses",batch1.results.map(x=>x.status),[...Array(7).fill("PASS"),"REJECTED"]);
const entered=new Set([...batch1.results,...b.results].map(x=>x.source.git_blob)),subjects=m.build_order,ids=subjects.map(x=>x.source.git_blob);
eq("subjects.count",subjects.length,6);eq("subjects.unique",new Set(ids).size,6);eq("modules.unique",new Set(subjects.map(x=>x.module)).size,6);
eq("authority.ids",a.source_ids,ids);eq("authority.guardids",a.new_guard_source_ids,ids);eq("authority.depids",a.dependency_cache_source_ids,[]);
ok("no_prior_entry",ids.every(x=>!entered.has(x)));ok("no_consumed803",ids.every(x=>!ledger.consumed_source_ids.includes(x)));
eq("counts",m.counts,{restored_fresh_objects:9,restored_object_bytes:18538448,restored_original_ordered_axioms:167,prior_core_public_types:19,dependency_cache_sources:0,new_guard_sources:6,source_processes_max:6,dependency_ordered_axioms:0,new_guard_ordered_axioms:57,total_source_ordered_axioms:57,source_bytes:46721,imported_type_audits_max:6,core_public_types:0,new_public_types:76});
eq("source.bytes",subjects.reduce((n,x)=>n+x.source.bytes,0),46721);eq("audit.total",subjects.reduce((n,x)=>n+x.audits.length,0),57);
eq("bundle.count",bundle.rows.length,6);eq("bundle.bytes",bundle.source_byte_total,46721);
const seen=new Set([...original1.rows,...r.rows].map(x=>x.module));eq("restored.modules",seen.size,9);
for(let i=0;i<subjects.length;i++){const q=subjects[i],old=prior.build_order[i+2],raw=get(q.source),br=bundle.rows[i];
pin("source.pin."+i,raw,q.source);eq("source.index."+i,q.index,i);eq("source.new_index."+i,q.new_subject_index,i);eq("source.old_index."+i,q.original_guard2_index,i+2);eq("source.role."+i,q.role,"new_guard_source");eq("source.old_descriptor."+i,q.historical_guard2_descriptor,old);eq("source.old_pin."+i,q.original_guard2_source,old.source);eq("source.path."+i,q.relative_source,q.module.replaceAll(".","/")+".lean");
eq("source.imports."+i,raw.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)),q.imports);eq("source.old_imports."+i,q.imports,old.imports);ok("source.closed_imports."+i,q.imports.every(n=>seen.has(n)||["Std","Lean"].includes(n)));
eq("source.options."+i,raw.split("\n").filter(l=>l.startsWith("set_option ")),q.options);eq("source.audits.literal."+i,raw.split("\n").filter(l=>l.startsWith("#print axioms ")),q.literal_ordered_audits);eq("source.audits.old."+i,q.audits,old.audits);
eq("bundle.module."+i,br.module,q.module);eq("bundle.pin."+i,br.source,q.source);eq("bundle.body."+i,br.full_source,raw);eq("bundle.role."+i,br.role,q.role);
if(i<2){eq("source.failed_old."+i,q.original_guard2_disposition,"REJECTED");eq("source.fresh."+i,q.status,"FRESH_MEASURED_REPAIR_UNCOMPILED");const iv=json(q.measured_repair.inverse),before=i===0?iv.full_before:iv.original_source,after=i===0?iv.full_after:iv.successor_source,ops=i===0?[iv.operation]:iv.operations;eq("repair.old_source."+i,hash(before),q.original_guard2_source);eq("repair.new_source."+i,hash(after),q.source);let x=before;for(const op of ops){eq("repair.unique."+i+"."+ops.indexOf(op),x.split(op.before).length,2);x=x.replace(op.before,op.after);}eq("repair.full."+i,x,raw);eq("repair.operation_count."+i,ops.length,i===0?1:3);
}else{const u=b.uninvoked.find(x=>x.index===i+2);eq("source.uninvoked_status."+i,q.status,"UNCHANGED_EXPLICIT_UNINVOKED");eq("source.original_disposition."+i,q.original_guard2_disposition,"EXPLICIT_UNINVOKED");eq("source.untouched."+i,q.source,u.source);eq("source.unchanged."+i,q.source,old.source);}
seen.add(q.module);}
eq("types.core.reference",types.core,oldTypes.core);eq("types.current_module_count",types.new_modules.length,6);eq("types.public_counts",types.new_modules.map(x=>x.rows.length),[15,18,18,9,6,10]);
eq("drivers.literal",types.drivers,oldTypes.drivers.slice(-6));eq("drivers.manifest",m.new_source_public_type_audits,types.drivers);eq("drivers.module_map",m.public_type_audits_by_module,Object.fromEntries(subjects.map((q,i)=>[q.module,types.drivers[i]])));
eq("prior_core.descriptor",m.prior_core_public_type_audit,r.prior_core_type_audit);
for(let i=0;i<6;i++){const n=types.new_modules[i],o=oldTypes.new_modules[i],q=subjects[i];eq("types.source."+i,n.source,q.source);eq("types.module."+i,n.module,q.module);eq("types.rows.count."+i,n.rows.length,o.rows.length);
for(let j=0;j<n.rows.length;j++){const nr=n.rows[j],or=o.rows[j];for(const k of ["module","name","kind","full_type","delimiter","explicit_type_audit_override"])eq("type."+i+"."+j+"."+k,nr[k],or[k]);}
const d=types.drivers[i],dr=get(d.source);pin("driver.source."+i,dr,d.source);eq("driver.public_count."+i,d.public_type_count,n.rows.length);eq("driver.audit_lines."+i,dr.split("\n").filter(l=>l.startsWith("#print axioms ")),d.audits.map(n=>"#print axioms "+n));ok("driver.excludes_core."+i,d.module!=="P196OriginalGuardAudit.Core");}
eq("types.total_new",types.new_modules.reduce((n,x)=>n+x.rows.length,0),76);

pin("prior.batch.pin",I.batch,r.batch);pin("prior.cache.pin",I.priorCache,r.fresh_cache_manifest);pin("prior.inventory.pin",I.inventory,r.original_cloud_inventory);pin("prior.custody.pin",I.custody,r.root_custody_review);
eq("prior.manifest.pin",r.original_manifest,hash(I.oldManifest));eq("prior.selection.pin",r.original_selection,hash(I.oldSelection));eq("prior.controller.pin",r.original_controller,hash(I.oldController));
eq("inventory.schema",v.schema,"P196_ROOT_GUARD2_ORIGINAL_CLOUD_INVENTORY_V1");eq("inventory.files",v.files.length,107);eq("inventory.unique",new Set(v.files.map(x=>x.path)).size,107);eq("inventory.count",v.counts.files,107);eq("inventory.run",v.original_run,52936714817);eq("inventory.job",v.original_job,163892575043);eq("inventory.head",v.original_head,r.original_run.head);eq("inventory.verified",v.all_decoded_byte_identities_verified,true);eq("inventory.published",v.all_raw_blobs_published,true);
eq("archive.id",r.artifact.id,18317058081);eq("archive.bytes",r.artifact.bytes,350648);eq("archive.sha256",r.artifact.sha256,"f66eeebb54e993aff59f57a995261381854151b06bccd8a0abb40810eecb45cd");
eq("archive.run",r.original_run,{run_id:52936714817,job_id:163892575043,head:"c0bf360d6f944af9b646794a78ab0c9a099430eb",attempt:1});
const members=new Map(v.files.map(x=>[x.path,{git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}]));
for(const [k,c] of Object.entries(r.archive_control_members)){eq("control.inventory."+k,members.get(c.path),c.pin);const raw=get(c.pin);pin("control.identity."+k,raw,c.pin);}
eq("original.activation.controller",act.controller,r.original_controller);eq("original.activation.manifest",act.manifest,r.original_manifest);eq("original.activation.selection",act.selection,r.original_selection);eq("original.activation.authority",act.authority,r.archive_control_members.authority.pin);
eq("original.authority.manifest",json(act.authority).manifest,r.original_manifest);eq("original.authority.selection",json(act.authority).selection,r.original_selection);
eq("original.batch.manifest",b.manifest,r.original_manifest);eq("original.batch.selection",b.selection,r.original_selection);
eq("restore.rows",r.rows.length,2);eq("cache.rows",ca.rows.length,2);eq("cache.compilecalls",ca.dependency_compiler_invocations,2);
eq("restore.object_bytes",r.rows.reduce((n,x)=>n+x.object.bytes,0),387640);eq("restore.audit_count",r.rows.reduce((n,x)=>n+x.audits.length,0),11);
eq("combined.bytes",[...original1.rows,...r.rows].reduce((n,x)=>n+x.object.bytes,0),18538448);eq("combined.audits",[...original1.rows,...r.rows].reduce((n,x)=>n+x.audits.length,0),167);
function parsedAudits(raw){const out=[];for(const line of raw.split("\n")){let q=line.match(/^'([^']+)' depends on axioms: \[(.*)\]$/);if(q)out.push({declaration:q[1],axioms:q[2]?q[2].split(", "):[]});else{q=line.match(/^'([^']+)' does not depend on any axioms$/);if(q)out.push({declaration:q[1],axioms:[]});}}return out;}
const readyNames=new Set(original1.rows.map(x=>x.module));
for(let i=0;i<2;i++){const row=r.rows[i],raw={};
eq("restore.index."+i,row.index,i);eq("restore.combined_index."+i,row.restored_index,i+7);eq("restore.target."+i,row.original_target,prior.build_order[i]);eq("restore.receipt_binding."+i,row.original_receipt,b.results[i].original);eq("restore.qualified_binding."+i,row.qualified_receipt,b.results[i]);eq("restore.cache_binding."+i,row.fresh_cache_row,ca.rows[i]);
for(const [kind,path]of Object.entries(row.archive_members)){eq("member.inventory."+i+"."+kind,members.get(path),row.member_pins[kind]);if(kind!=="object"){raw[kind]=get(row.member_pins[kind]);pin("member.text_identity."+i+"."+kind,raw[kind],row.member_pins[kind]);}}
const rc=JSON.parse(raw.receipt),qr=JSON.parse(raw.qualified_receipt),en=JSON.parse(raw.consumed),start=JSON.parse(raw.process_started);
eq("receipt.embedded."+i,rc,row.original_receipt);eq("qualified.embedded."+i,qr,row.qualified_receipt);eq("receipt.PASS."+i,rc.status,"PASS");eq("qualified.PASS."+i,qr.status,"PASS");eq("receipt.exit."+i,rc.exit_code,0);eq("receipt.adoptable."+i,rc.adoptable_object,true);eq("qualified.usable."+i,qr.usable_fresh_object,true);eq("receipt.object."+i,rc.candidate_object,row.object);eq("receipt.source."+i,rc.source,row.source);eq("receipt.limits."+i,rc.limits,m.limits);eq("receipt.dep_calls."+i,rc.dependency_cache_compiler_invocations,1);eq("receipt.new_calls."+i,rc.new_guard_source_compiler_invocations,0);
eq("receipt.stdout."+i,rc.stdout,{bytes:hash(raw.stdout).bytes,sha256:hash(raw.stdout).sha256});eq("receipt.stderr."+i,rc.stderr,{bytes:hash(raw.stderr).bytes,sha256:hash(raw.stderr).sha256});eq("stderr.empty."+i,raw.stderr,"");
eq("stdout.audit_records."+i,parsedAudits(raw.stdout),rc.printed_axioms);eq("stdout.audit_names."+i,rc.printed_axioms.map(x=>x.declaration),row.audits);ok("stdout.allowed_axioms."+i,rc.printed_axioms.every(x=>x.axioms.every(a=>["propext","Quot.sound","Classical.choice"].includes(a))));
eq("entry.target."+i,en.target,row.original_target);eq("entry.status."+i,en.status,"CONSUMED_BEFORE_PROCESS_ENTRY");eq("entry.limits."+i,en.limits,m.limits);eq("entry.role."+i,en.role,"dependency_cache_rebuild");eq("entry.no_reentry."+i,en.reentry_allowed,false);eq("entry.argv_flags."+i,en.command.slice(1,4),["-j","1","-o"]);eq("entry.argv_length."+i,en.command.length,6);eq("entry.source_path."+i,en.command[5],row.original_target.relative_source);eq("entry.object_basename."+i,en.command[4].split("/").pop(),row.module.split(".").pop()+".olean");
eq("start.module."+i,start.module,row.module);eq("start.source."+i,start.source,row.source);eq("start.role."+i,start.role,"dependency_cache_rebuild");eq("start.dep_calls."+i,start.dependency_cache_compiler_invocations,1);eq("start.new_calls."+i,start.new_guard_source_compiler_invocations,0);ok("start.pid."+i,Number.isInteger(start.pid)&&start.pid>0);
eq("restored.source_imports."+i,raw.source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),row.imports);ok("restored.import_order."+i,row.imports.every(n=>readyNames.has(n)||["Std","Lean"].includes(n)));readyNames.add(row.module);
}
const pa=r.prior_core_type_audit,ar={};for(const [kind,path]of Object.entries(pa.archive_members)){eq("coreaudit.inventory."+kind,members.get(path),pa.member_pins[kind]);if(kind!=="object"){ar[kind]=get(pa.member_pins[kind]);pin("coreaudit.identity."+kind,ar[kind],pa.member_pins[kind]);}}
const acr=JSON.parse(ar.receipt),ace=JSON.parse(ar.entry);eq("coreaudit.embedded",acr,pa.receipt);eq("coreaudit.batch",acr,b.results[1].imported_type_audit);eq("coreaudit.status",acr.status,"PASS");eq("coreaudit.exit",acr.exit_code,0);eq("coreaudit.types",acr.public_type_count,19);eq("coreaudit.descriptor",acr.source,pa.descriptor.source);eq("coreaudit.limits",acr.limits,m.limits);eq("coreaudit.subject_recompile",acr.original_subject_proof_recompilations,0);eq("coreaudit.provider_calls",acr.accepted_provider_source_invocations,0);eq("coreaudit.no_checker",acr.separate_official_object_checker,false);
eq("coreaudit.stdout",hash(ar.stdout),acr.stdout);eq("coreaudit.stderr",hash(ar.stderr),acr.stderr);eq("coreaudit.empty_stderr",ar.stderr,"");eq("coreaudit.parsed",parsedAudits(ar.stdout),acr.printed_axioms);eq("coreaudit.names",acr.printed_axioms.map(x=>x.declaration),pa.descriptor.audits);
eq("coreaudit.entry_command",ace.command,acr.command);eq("coreaudit.entry_source",ace.source,pa.descriptor.source);eq("coreaudit.entry_limits",ace.limits,m.limits);eq("coreaudit.entry_provider",ace.accepted_provider_source_invocations,0);eq("coreaudit.entry_subject",ace.original_subject_proof_recompilations,0);eq("coreaudit.entry_retry",ace.automatic_retry_allowed,false);
ok("restore.no_compiler",!/(?:subprocess\.|invoke_original_guard\(|import_type_audit\(|install_runtime\()/.test(I.restorer));
ok("restore.token_safe_inherited",block(I.controller,"SafeRedirect").includes('nxt.remove_header("Authorization")'));
ok("restore.readback",I.restorer.includes('check(dest.read_bytes(),row["object"],"Restored fresh object readback")'));
ok("restore.readonly",I.restorer.includes("dest.chmod(0o444)"));ok("restore.no_replace",I.restorer.includes('require(not dest.exists(),"No restored object replacement")'));
ok("restore.Core_not_reexecuted",I.restorer.includes('"audit_compiler_invocations":0,"provider_compiler_invocations":0'));
const main=block(I.controller,"main");
ok("main.restore_before_runtime",main.indexOf("restore_original_guard2_passes")<main.indexOf("install_runtime"));
ok("main.fresh_empty_cache",main.includes("imports.mkdir(exist_ok=False)"));eq("main.source_invocation_site",main.split("invoke_original_guard(").length-1,1);
ok("main.type_dispatch",main.includes('m["public_type_audits_by_module"].get(target["module"])'));ok("main.unqualified_removed",main.includes('final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()'));ok("main.blocked_no_entry",main.includes('"status":"EXPLICIT_UNINVOKED","blocked_imports":blockers,"compiler_invocations":0'));
ok("main.zero_dependencies",main.includes('require(dependency_calls==0 and len(results)+len(uninvoked)==6'));
ok("main.prior_Core_count0",main.includes('"prior_core_public_type_audit_compiler_invocations":0'));

const api=JSON.parse(I.authorAPI),index=JSON.parse(I.authorIndex),map=JSON.parse(I.authorMap),app=JSON.parse(I.authorAppend),hand=JSON.parse(I.authorHandoff);
for(const[k,raw]of [["controller",I.controller],["workflow",I.workflow],["authority",I.authority],["manifest",I.manifest],["selection",I.selection],["API",I.authorAPI],["interface",I.interface],["activation_template",I.template],["file_map",I.authorMap],["controller_inverse",I.inverse],["workflow_inverse",I.workflowInverse]])eq("index."+k,index[k],hash(raw));
eq("index.counts",index.counts,m.counts);eq("api.counts",api.counts,m.counts);eq("api.limits",api.limits,m.limits);eq("api.subjects",api.sources.ordered_subjects,m.build_order);eq("api.bundle",api.sources.whole_bundle,m.source_bundle);eq("api.types",api.sources.complete_public_type_contracts,m.public_types);eq("api.drivers",api.sources.drivers,m.new_source_public_type_audits);eq("api.peers",api.sources.source_peer_bindings,m.source_reviews);
function range(raw,name){const xs=[...raw.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],k=xs.findIndex(x=>x[1]===name);if(k<0)return null;const end=k+1<xs.length?xs[k+1].index:raw.indexOf('\nif __name__=="__main__":',xs[k].index);return raw.slice(xs[k].index,end<0?raw.length:end);}
eq("api.function.count",api.exact_control_functions.length,24);
for(const f of api.exact_control_functions){pin("api.current.function."+f.name,range(I.controller,f.name),f.current_body);const old=range(I.oldController,f.name);if(old!==null)pin("api.prior.function."+f.name,old,f.prior_body);else eq("api.prior.new_null."+f.name,f.prior_body,null);}
eq("map.base_count",map.entries.length,73);eq("map.stated_count",map.count,map.entries.length);eq("map.append_count",app.entries.length,4);eq("map.append_base",app.base_map,hash(I.authorMap));eq("map.no_live_activation",map.activation_file_included,false);
const all=[...map.entries,...app.entries];eq("map.path_unique",new Set(all.map(x=>x.path)).size,77);eq("handoff.entries",hand.entries,all);eq("handoff.count",hand.count,77);eq("handoff.root_required",hand.root_freeze_required,true);
const binary=r.rows.map(x=>x.object);
let textCount=0,binaryCount=0;
for(const e of all){ok("map.safe_path."+e.path,!e.path.startsWith("/")&&!e.path.includes("\\")&&e.path.split("/").every(p=>p&&p!=="."&&p!==".."));eq("map.mode."+e.path,e.mode,"100644");eq("map.type."+e.path,e.type,"blob");ok("map.not_ACTIVATE."+e.path,e.path!==m.activation_path);
const raw=get(e.sha);if(typeof raw==="string"){pin("map.text_identity."+e.path,raw,{git_blob:e.sha,bytes:e.bytes,sha256:e.sha256});textCount++;}
else{const p=binary.find(p=>p.git_blob===e.sha);ok("map.root_custodied_binary."+e.path,!!p);if(p)eq("map.binary_identity_binding."+e.path,{git_blob:e.sha,bytes:e.bytes,sha256:e.sha256},p);binaryCount++;}}
eq("map.text_count",textCount,75);eq("map.binary_bindings_count",binaryCount,2);
for(const path of int.required_stage_files)ok("required.stage_path."+path,all.some(e=>e.path===path));
eq("map.current_source_paths",m.build_order.map(q=>q.source.git_blob).filter(p=>all.some(e=>e.sha===p)).length,6);
const fi=JSON.parse(I.freezeInverse),fa=JSON.parse(I.frozenAuthority);
eq("freeze.interface",fi.interface,hash(I.interface));eq("freeze.no_source",fi.source_changes,0);eq("freeze.no_function",fi.function_body_changes,0);
for(const[k,before,after]of [["authority",I.authority,I.frozenAuthority],["controller",I.controller,I.frozenController],["workflow",I.workflow,I.frozenWorkflow]]){const q=fi[k];pin("freeze.before_pin."+k,before,q.before);pin("freeze.after_pin."+k,after,q.after);eq("freeze.full_before."+k,q.full_before,before);eq("freeze.full_after."+k,q.full_after,after);}
eq("freeze.authority.changed_fields",fi.authority.changed_fields,["status","execution_authorized"]);
eq("freeze.authority.exact",fa,{...a,status:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE",execution_authorized:true});
for(const[k,old,current,expect]of [["controller",I.controller,I.frozenController,2],["workflow",I.workflow,I.frozenWorkflow,1]]){const ops=fi[k].operations;eq("freeze.operation_count."+k,ops.length,expect);let x=old;for(const[i,o]of ops.entries()){eq("freeze.unique.forward."+k+"."+i,x.split(o.before).length,2);x=x.replace(o.before,o.after);}eq("freeze.forward."+k,x,current);for(const[i,o]of [...ops].reverse().entries()){eq("freeze.unique.reverse."+k+"."+i,x.split(o.after).length,2);x=x.replace(o.after,o.before);}eq("freeze.reverse."+k,x,old);}
eq("freeze.status",assignment(I.frozenController,"PLAN_STATUS"),"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE");eq("freeze.authority_pin",assignment(I.frozenController,"AUTHORITY_PIN"),hash(I.frozenAuthority));eq("freeze.manifest_pin",assignment(I.frozenController,"MANIFEST_PIN"),hash(I.manifest));eq("freeze.workflow_controller",assignment(I.frozenWorkflow,"CONTROLLER_PIN"),hash(I.frozenController));
for(const n of newNames)eq("freeze.literal.component."+n,block(I.controller,n),block(I.frozenController,n));
eq("freeze.literal.failure_tail",I.controller.slice(I.controller.indexOf('if __name__=="__main__":')),I.frozenController.slice(I.frozenController.indexOf('if __name__=="__main__":')));
eq("freeze.manifest_authority",fa.manifest,hash(I.manifest));eq("freeze.selection_authority",fa.selection,hash(I.selection));
return{schema:"P196_ORIGINAL_GUARD3_INDEPENDENT_CHECKS_V1",comparisons:checks.length,failures:checks.filter(x=>!x.pass),checks,source_provider_controller_or_endpoint_invocations:0};}