function checkGuard11(c,H){
 const checks=[],test=(name,pass)=>checks.push({name,pass:pass===true});
 const stable=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const eq=(a,b)=>stable(a)===stable(b),sum=(a,f)=>a.reduce((s,x)=>s+f(x),0);
 const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const imports=s=>s.split("\n").filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).trim().split(/\s+/));
 const ax=s=>[...s.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs)].map(m=>({declaration:m[1],axioms:m[2]===undefined?[]:m[2].split(",").map(x=>x.trim()).filter(Boolean)}));
 const block=(s,k,n)=>{const a=new RegExp("^"+k+" "+n+"\\b","m").exec(s);if(!a)return null;const z=s.slice(a.index),b=/\n(?=(?:def |class |if __name__))/.exec(z);return(b?z.slice(0,b.index):z).replace(/\s+$/,"")+"\n";};
 const inverse=(label,before,after,edits)=>{let x=before;for(const [i,e]of edits.entries()){const p=e.before_start_utf16;test(label+" forward region "+i,x.slice(p,p+e.before.length)===e.before);x=x.slice(0,p)+e.after+x.slice(p+e.before.length);}test(label+" whole forward",x===after);for(let i=edits.length-1;i>=0;i--){const e=edits[i],p=e.after_start_utf16;test(label+" reverse region "+i,x.slice(p,p+e.after.length)===e.after);x=x.slice(0,p)+e.before+x.slice(p+e.after.length);}test(label+" whole reverse",x===before);};
 const d=c.descriptor,b=c.batch,m=c.manifest,a=c.authority,t=c.targets;
 const indexed=new Map(c.inventory.files.map(x=>[x.path,pin(x)]));
 test("complete unique original custody",indexed.size===463&&c.inventory.counts.files===463&&sum(c.inventory.files,x=>x.bytes)===3313843);
 test("exact original run/job/head",c.inventory.run===d.original_run.run_id&&c.inventory.job===d.original_run.job_id&&c.inventory.head===d.original_run.head);
 test("Root closed custody and admissions",c.review.open_findings===0&&c.review.checks_count===66&&c.review.checks.every(x=>x.pass===true)&&eq(c.review.accepted,c.acceptance.accepted));
 test("Root admitted pool",eq(c.acceptance.qualified_pool,{objects:34,bytes:34169576,source_audits:350,imported_public_types:293}));
 test("original four consumed dispositions",eq(b.results.map(x=>[x.index,x.status]),[[0,"PASS"],[1,"PASS"],[2,"REJECTED"],[3,"PASS"]])&&b.uninvoked.length===0);
 test("original invocation counts",b.source_compiler_invocations===4&&b.imported_type_audit_compiler_invocations===3&&b.restored_provider_compiler_invocations===0&&b.dependency_cache_compiler_invocations===0&&b.prior_fresh_objects_copied===31&&b.prior_passed_type_audit_reexecutions===0);
 const member=e=>{test("custody "+e.path,eq(indexed.get(e.path),e.pin));return c.members[e.pin.git_blob];};
 for(const [k,e]of Object.entries(d.control_members)){const raw=member(e);test("control identity "+k,eq(H.textPin(raw),e.pin));}
 for(const e of c.textMembers)test("whole text identity "+e.path,typeof c.members[e.pin.git_blob]==="string"&&eq(H.textPin(c.members[e.pin.git_blob]),e.pin));
 const json=e=>JSON.parse(member(e));
 const previous=c.providers.slice(0,31),ready=new Set(previous.map(x=>x.module));
 for(const [p,row]of d.rows.entries()){
  const prefix="original "+row.index+" ";
  const rr=Object.fromEntries(Object.entries(row.evidence).map(([k,e])=>[k,k==="object"?(test(prefix+"object member pin",eq(indexed.get(e.path),e.pin)),null):member(e)]));
  const tr=Object.fromEntries(Object.entries(row.type_evidence).map(([k,e])=>[k,member(e)]));
  const proof=JSON.parse(rr.receipt),qualified=JSON.parse(rr.qualified_receipt),consumed=JSON.parse(rr.consumed),started=JSON.parse(rr.process_started),audit=JSON.parse(tr.receipt),entry=JSON.parse(tr.entry);
  for(const[k,v]of Object.entries(c.acceptance.accepted[p]))test(prefix+"Root admission "+k,eq(row[k],v));
  test(prefix+"source bytes and target",eq(H.textPin(rr.source),row.source)&&eq(row.original_target,c.parentManifest.build_order[row.index]));
  test(prefix+"source PASS",proof.status==="PASS"&&proof.exit_code===0&&proof.original_invocations===1&&proof.adoptable_object===true&&eq(proof.source,row.source)&&eq(proof.candidate_object,row.object)&&eq(proof.limits,m.limits));
  test(prefix+"source invocation provenance",proof.new_guard_source_compiler_invocations===1&&proof.dependency_cache_compiler_invocations===0&&proof.historical_registry_or_ledger_writes===0);
  test(prefix+"source streams",rr.stderr===""&&H.textPin(rr.stdout).bytes===proof.stdout.bytes&&H.textPin(rr.stdout).sha256===proof.stdout.sha256);
  const axioms=ax(rr.stdout);
  test(prefix+"ordered source axioms",eq(axioms,proof.printed_axioms)&&eq(axioms.map(x=>x.declaration),row.audits)&&axioms.every(x=>x.axioms.every(z=>["propext","Classical.choice","Quot.sound"].includes(z)))&&!rr.stdout.includes("sorryAx"));
  test(prefix+"consumption marker",consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed.reentry_allowed===false&&eq(consumed.target,row.original_target)&&eq(consumed.limits,m.limits));
  test(prefix+"source command",consumed.command.length===6&&eq(consumed.command.slice(1,4),["-j","1","-o"])&&consumed.command.at(-1)===row.original_target.relative_source);
  test(prefix+"actual process marker",eq(started.source,row.source)&&started.module===row.module&&Number.isInteger(started.pid)&&started.pid>0&&started.new_guard_source_compiler_invocations===1&&started.dependency_cache_compiler_invocations===0);
  test(prefix+"driver exact",eq(H.textPin(tr.source),row.type_descriptor.source)&&eq(audit.source,row.type_descriptor.source));
  test(prefix+"original type PASS",audit.status==="PASS"&&audit.exit_code===0&&audit.public_type_count===row.imported_public_type_count&&eq(audit.limits,m.limits)&&audit.original_subject_proof_recompilations===0&&audit.accepted_provider_source_invocations===0);
  test(prefix+"type streams",tr.stderr===""&&eq(H.textPin(tr.stdout),audit.stdout)&&eq(H.textPin(tr.stderr),audit.stderr));
  const aa=ax(tr.stdout);
  test(prefix+"ordered imported axioms",eq(aa,audit.printed_axioms)&&eq(aa.map(x=>x.declaration),row.type_descriptor.audits)&&aa.every(x=>x.axioms.every(z=>["propext","Classical.choice","Quot.sound"].includes(z)))&&!tr.stdout.includes("sorryAx"));
  test(prefix+"audit entry",eq(entry.source,audit.source)&&eq(entry.command,audit.command)&&eq(entry.limits,m.limits)&&entry.accepted_provider_source_invocations===0&&entry.original_subject_proof_recompilations===0&&entry.automatic_retry_allowed===false);
  test(prefix+"qualified batch",eq(qualified,b.results.find(x=>x.index===row.index))&&eq(qualified.original,proof)&&eq(qualified.imported_type_audit,audit)&&qualified.status==="PASS"&&qualified.usable_fresh_object===true);
  test(prefix+"exact cache entry",eq(c.cache.verified_new_guard_objects[p],{module:row.module,fresh:{index:row.index,source:row.source,object:row.object,origin:"ORIGINAL_GUARD10_SOURCE_BUILD"}}));
  test(prefix+"import topology",eq(imports(rr.source),row.imports)&&row.imports.every(x=>ready.has(x)||x==="Std"||x==="Lean"));
  test(prefix+"result kind",row.evidence_kind===qualified.evidence_kind&&row.evidence_kind===row.original_target.evidence_kind);
  ready.add(row.module);
 }
 test("34 ready objects and byte total",ready.size===34&&c.providers.length===34&&sum(c.providers,x=>x.object.bytes)===34169576);
 test("three copied source/type totals",sum(d.rows,x=>x.source_audit_count)===12&&sum(d.rows,x=>x.imported_public_type_count)===18&&sum(d.rows,x=>x.object.bytes)===980944);
 test("copied probe remains computation",d.rows[2].evidence_kind==="BOUNDED_COMPUTATIONAL_EVIDENCE_NO_THEOREM"&&d.rows[2].audits.length===0&&d.rows[2].imported_public_type_count===4&&eq(d.historical_computational_probe,c.parentManifest.computational_probe));
 test("new counts and limits",eq(m.counts,c.counts)&&eq(a.counts,c.counts)&&eq(c.selection.counts,c.counts)&&eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1})&&eq(m.limits,a.limits));
 for(const k of ["build_order","source_bundle","public_types","source_reviews","current_dependency_bindings","current_parent_selection_overlay","guard10_restoration"])test("manifest/selection "+k,eq(m[k],c.selection[k]));
 test("exact three source totals",t.length===3&&sum(t,x=>x.source.bytes)===29872&&sum(t,x=>x.audits.length)===25&&sum(t,x=>x.public_type_count)===30&&eq(t,m.build_order));
 test("authority disabled",a.execution_authorized===false&&a.status==="DISABLED_PENDING_ROOT_FREEZE");
 test("no prior replay or quarantine",a.prior_imported_type_audit_reexecutions===0&&a.restored_provider_compiler_invocations===0&&m.counts.quarantined_original_objects===0&&m.counts.bounded_computational_sources===0&&m.counts.bounded_computational_eval_commands===0);
 for(const[i,s]of t.entries()){
  const text=c.sources[i],driver=c.drivers[i],typeRows=c.types.new_modules[i].rows,prefix="subject "+i+" ";
  test(prefix+"whole source",eq(H.textPin(text),s.source)&&eq(c.bundle.rows[i].source,s.source)&&c.bundle.rows[i].full_source===text);
  test(prefix+"imports",eq(imports(text),s.imports)&&s.imports.every(x=>ready.has(x)||x==="Std"||x==="Lean"));
  test(prefix+"options",eq(text.split("\n").filter(x=>x.startsWith("set_option ")),s.options));
  test(prefix+"literal audit commands",eq(text.split("\n").filter(x=>x.startsWith("#print axioms ")),s.literal_ordered_audits));
  test(prefix+"exact driver",eq(H.textPin(driver),s.public_type_audit.source)&&eq(c.types.drivers[i],s.public_type_audit));
  test(prefix+"driver public examples",driver.includes("noncomputable section")&&(driver.match(/^example\b/gm)||[]).length===s.public_type_count&&typeRows.length===s.public_type_count);
  test(prefix+"driver ordered audits",eq(driver.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14).trim()),s.audits));
  const path=(o,p)=>p.reduce((x,k)=>x[k],o);
  test(prefix+"source author API",eq(path(c.apis[i],s.source_authority_binding.api_source_path),s.source));
  test(prefix+"source peer",eq(path(c.peers[i],s.source_authority_binding.peer_source_path),s.source)&&c.peers[i].status===s.source_authority_binding.peer_status);
  for(const row of typeRows){
   test(prefix+"complete declaration "+row.name,text.includes(row.author_declaration.full_declaration)&&row.full_type===row.author_declaration.full_header);
   test(prefix+"exact public type check "+row.name,driver.includes(row.example));
  }
  test(prefix+"no forbidden proof token",!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(text));
  ready.add(s.module);
 }
 const ai=c.sourceInverse;
 test("consumed failure remains rejected",b.results[2].status==="REJECTED"&&eq(c.originalReceipt,b.results[2].original)&&eq(c.originalConsumed.target,c.parentManifest.build_order[2]));
 test("AllParity exact measured inverse",ai.original.source_text===c.originalSource&&ai.replacement.source_text===c.sources[0]&&c.originalSource.split(ai.region.before).length===2&&c.sources[0].split(ai.region.after).length===2&&c.originalSource.replace(ai.region.before,ai.region.after)===c.sources[0]&&c.sources[0].replace(ai.region.after,ai.region.before)===c.originalSource);
 test("unchanged original audit and driver",eq(t[0].audits,c.parentManifest.build_order[2].audits)&&eq(t[0].public_type_audit,c.parentManifest.build_order[2].public_type_audit));
 for(const [i,row]of c.overlay.contracts.entries()){
  test("current imported contract "+i,eq(row.current_selected_source,t[0].source)&&row.complete_type===row.historical_declaration.full_header&&row.complete_type===row.current_declaration.full_header&&row.historical_declaration.full_declaration===row.current_declaration.full_declaration);
  test("current imported body physically present "+i,c.sources[0].includes(row.current_declaration.full_declaration)&&c.originalSource.includes(row.historical_declaration.full_declaration));
 }
 test("five explicit current-parent contracts",c.overlay.contracts.length===5&&eq(c.overlay.selection_order,t.map(x=>({index:x.index,module:x.module,source:x.source})))&&c.overlay.api_rewrites===0);
 const prior=[c.types.core,...Object.entries(c.types).filter(([k])=>k.startsWith("prior_")&&k.endsWith("_modules")).flatMap(([,v])=>v)];
 test("293 passed public types retained",sum(prior,x=>x.rows.length)===293&&c.types.counts.prior_passed_type_reexecutions===0);
 test("prior34 not replaced by selected",c.providers.every(p=>!t.some(x=>x.source.git_blob===p.source.git_blob))&&ready.size===37);
 inverse("controller",c.parentController,c.controller,c.controllerInverse.edits);
 inverse("workflow",c.parentWorkflow,c.workflow,c.workflowInverse.edits);
 inverse("restorer",c.helperInverse.before.source_text,c.helper,c.helperInverse.edits);
 test("new helper exact inserted",block(c.controller,"def","restore_original_guard10_passes")===c.helper.trimEnd()+"\n");
 const oldNames=[...c.parentController.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]);
 let unchanged=0;
 for(const name of oldNames){if(["activation_guard","validate_inputs","main"].includes(name))continue;const same=block(c.parentController,"def",name)===block(c.controller,"def",name);test("historical whole function "+name,same);if(same)unchanged++;}
 test("29 historical functions retained",unchanged===29&&oldNames.length===32);
 test("redirect class literal",block(c.parentController,"class","SafeRedirect")===block(c.controller,"class","SafeRedirect"));
 const main=block(c.controller,"def","main");
 test("copy precedes runtime and fresh sources",main.indexOf("restore_original_guard10_passes")<main.indexOf("lean=install_runtime")&&main.indexOf("lean=install_runtime")<main.indexOf("invoke_original_guard"));
 test("same-object type PASS precedes readiness",main.indexOf('if audit["status"]!="PASS":')<main.indexOf('if final["status"]=="PASS":')&&main.includes('dest.unlink()')&&main.includes('blockers='));
 for(const role of ["authority","controller","workflow"]){
  const s=c.freeze.subjects.find(x=>x.role===role),before=c[role==="authority"?"authorityRaw":role],after=c["frozen_"+role];
  test("freeze whole "+role,s.before.source_text===before&&s.after.source_text===after&&eq(H.textPin(before),s.before.source)&&eq(H.textPin(after),s.after.source));
 }
 let fa=JSON.parse(c.authorityRaw);fa.status="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE";fa.execution_authorized=true;
 test("freeze only two authority fields",eq(fa,JSON.parse(c.frozen_authority)));
 let fc=c.controller.replace('PLAN_STATUS="DISABLED_PENDING_ROOT_FREEZE"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace("AUTHORITY_PIN="+JSON.stringify(H.textPin(c.authorityRaw)),"AUTHORITY_PIN="+JSON.stringify(H.textPin(c.frozen_authority)));
 test("freeze only two controller assignments",fc===c.frozen_controller);
 test("freeze only workflow controller pin",c.workflow.replace("CONTROLLER_PIN="+JSON.stringify(H.textPin(c.controller)),"CONTROLLER_PIN="+JSON.stringify(H.textPin(c.frozen_controller)))===c.frozen_workflow);
 test("exact five freeze fields",c.freeze.changes.length===5&&c.freeze.checks.every(x=>x.pass===true));
 test("new workflow activation-only path",c.workflow.includes(m.activation_path)&&!c.workflow.includes("original-guard10")&&eq(c.interface.root_activation.child_changes_exactly,[m.activation_path]));
 test("disabled template scope",c.template.status==="DISABLED_TEMPLATE_NOT_AN_ACTIVATION"&&eq(c.template.manifest,H.textPin(c.manifestRaw))&&eq(c.template.selection,H.textPin(c.selectionRaw)));
 return{schema:"P196_GUARD11_AUTHOR_STATIC_CHECKS_V1",checks_count:checks.length,open_findings:checks.filter(x=>!x.pass).length,checks,scope:"STATIC_TEXT_IDENTITY_AND_ORIGINAL_EVIDENCE_JOINS_ONLY",controller_execution:0,helper_execution:0,source_execution:0,provider_execution:0,original_endpoint_requests:0};
}