function guard12HelperReview(c,H) {
 const out=[];const ck=(id,pass,detail)=>out.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=H.equal, raw=p=>c.bag[p.git_blob].raw, obj=p=>JSON.parse(raw(p));
 const d=JSON.parse(c.descriptor.raw),iv=JSON.parse(c.inverse.raw);
 ck("helper.pin",eq(H.textPin(c.helper.raw),c.helper.pin));ck("descriptor.pin",eq(H.textPin(c.descriptor.raw),c.descriptor.pin));ck("inverse.pin",eq(H.textPin(c.inverse.raw),c.inverse.pin));
 ck("inverse.before_pin",eq(H.textPin(iv.before.whole_source),iv.before.pin));ck("inverse.after_pin",eq(H.textPin(iv.after.whole_source),iv.after.pin));ck("inverse.current_whole",iv.after.whole_source===c.helper.raw);
 ck("inverse.original_donor",iv.before.pin.git_blob==="3696b7456cf364968c3abe02a165b63540d0fbca");ck("inverse.operation_count",iv.operations.length===42);
 let fw=iv.before.whole_source;for(let i=0;i<iv.operations.length;i++){const e=iv.operations[i],at=e.before_start_utf16;ck("inverse.forward."+i,fw.slice(at,at+e.before.length)===e.before);fw=fw.slice(0,at)+e.after+fw.slice(at+e.before.length);}ck("inverse.forward_whole",fw===iv.after.whole_source);
 let rv=iv.after.whole_source;for(let i=iv.operations.length-1;i>=0;i--){const e=iv.operations[i],at=e.after_start_utf16;ck("inverse.reverse."+i,rv.slice(at,at+e.after.length)===e.after);rv=rv.slice(0,at)+e.before+rv.slice(at+e.after.length);}ck("inverse.reverse_whole",rv===iv.before.whole_source);
 ck("helper.new_name",c.helper.raw.startsWith("def restore_original_guard11_passes(m,imports,prior_ready):"));
 ck("helper.no_process_calls",!/\b(?:invoke|subprocess|Popen|run_suite|urlopen|install_runtime)\s*\(/.test(c.helper.raw));
 ck("helper.exclusive_copy",c.helper.raw.includes('with dest.open("xb") as f:')&&c.helper.raw.includes("dest.chmod(0o444)")&&c.helper.raw.includes('row["module"] not in ready and not dest.exists()'));
 ck("helper.no_mutable_refs",!/\b(?:update_ref|create_ref|git push|gh workflow|dispatch)\b/.test(c.helper.raw));
 for(const p of c.references){const w=c.bag[p.pin.git_blob];ck("text."+p.name,!!w&&w.readback===true&&eq(H.textPin(w.raw),p.pin));}
 const inventory=obj(d.inventory),review=obj(d.root_custody_review),acceptance=obj(d.root_acceptance),run=d.original_run;
 ck("run.exact",eq(run,{run_id:52973407259,job_id:164014676142,head:"22b2a71228b5c784eba61789a78d9b4929de6de7",attempt:1}));
 ck("descriptor.schema",d.schema==="P196_ORIGINAL_GUARD12_EXACT_GUARD11_PASS_RESTORATION_V1");ck("descriptor.transport",d.transport==="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS");
 for(const k of ["source_compiler_invocations","provider_compiler_invocations","imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes"])ck("descriptor.zero."+k,d[k]===0);
 ck("descriptor.no_retry",d.automatic_retry_allowed===false&&d.separate_official_object_checker===false);
 ck("inventory.schema",inventory.schema==="P196_ORIGINAL_GUARD11_RAW_INVENTORY_V1");ck("inventory.status",inventory.status==="ALL_RAW_FILES_HASH_VERIFIED_AND_STORED");
 ck("inventory.origin",inventory.run===run.run_id&&inventory.job===run.job_id&&inventory.head===run.head);ck("inventory.files",inventory.files.length===496&&inventory.counts.files===496);
 ck("inventory.bytes",inventory.files.reduce((n,x)=>n+x.bytes,0)===4220796&&inventory.counts.bytes===4220796);
 const indexed={};for(const x of inventory.files)indexed[x.path]={git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256};ck("inventory.unique_paths",Object.keys(indexed).length===496);
 ck("review.schema",review.schema==="P196_ROOT_GUARD11_ACTUAL_REVIEW_V1");ck("review.status",review.status==="PASS"&&review.run===run.run_id&&review.head===run.head);
 ck("review.zero",review.counts.findings===0&&review.counts.comparisons===76&&review.checks.length===76&&review.checks.every(x=>x.pass===true));
 for(const k of ["inventory","batch","cache"]){ck("review."+k,eq(review[k],d[k]));ck("acceptance."+k,eq(acceptance[k],d[k]));}
 ck("review.counts",eq(review.counts,{comparisons:76,findings:0,new_source_audits:25,new_public_types:30,new_objects:3,qualified_objects:37,qualified_object_bytes:35934504,qualified_source_audits:375,qualified_public_types:323}));
 ck("acceptance.schema",acceptance.schema==="P196_ORIGINAL_GUARD11_ACCEPTED_OBJECTS_V1");ck("acceptance.status",acceptance.status==="THREE_QUALIFIED_ORIGINAL_OBJECTS"&&acceptance.provider_or_source_replay===0&&acceptance.accepted.length===3);
 ck("acceptance.review",eq(acceptance.root_review,d.root_custody_review));ck("acceptance.counts",eq(acceptance.counts,{new_objects:3,total_qualified_objects:37,total_qualified_bytes:35934504,total_source_audits:375,total_public_types:323}));
 const controls={};for(const [k,item] of Object.entries(d.control_members)){ck("control.member."+k,eq(indexed[item.path],item.pin));controls[k]=obj(item.pin);}
 const b=controls.batch,cache=controls.cache,original=controls.manifest;
 for(const k of ["manifest","selection","authority"])ck("control.activation."+k,eq(controls.activation[k],d["original_"+k]));ck("control.activation.controller",eq(controls.activation.controller,d.original_controller));
 for(const k of ["manifest","selection"]){ck("control.authority."+k,eq(controls.authority[k],d["original_"+k]));ck("batch."+k,eq(b[k],d["original_"+k]));}
 for(const k of ["batch","cache","manifest","selection","authority"])ck("control.pin."+k,eq(d.control_members[k].pin,d[k]||d["original_"+k]));
 ck("batch.origin",b.run_id===run.run_id&&b.head===run.head&&b.attempt===1);ck("batch.results",eq(b.results.map(x=>[x.index,x.status]),[[0,"PASS"],[1,"PASS"],[2,"PASS"]])&&b.uninvoked.length===0);
 for(const k of ["source_compiler_invocations","new_guard_source_compiler_invocations","imported_type_audit_compiler_invocations"])ck("batch.three."+k,b[k]===3);
 for(const k of ["dependency_cache_compiler_invocations","restored_provider_compiler_invocations","prior_passed_type_audit_reexecutions"])ck("batch.zero."+k,b[k]===0);
 ck("batch.prior34",b.prior_fresh_objects_copied===34);ck("cache.counts",cache.copied_dependency_count===34&&cache.restored_rows.length===34&&cache.rows.length===0&&cache.verified_new_guard_objects.length===3);
 ck("manifest.limits",eq(original.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200}));
 for(const [k,p] of Object.entries(d.prior_restorations))ck("manifest.prior."+k,eq(original[k],p));
 ck("rows.indices",eq(d.rows.map(x=>x.index),[0,1,2])&&eq(d.rows.map(x=>x.restored_index),[34,35,36]));
 ck("rows.modules",eq(d.rows.map(x=>x.module),["P196.OriginalArithmeticGuard.OddNearFullAllParity","P196.OriginalArithmeticGuard.EvenCollarFamily","P196.OriginalArithmeticGuard.CanonicalGrowingEntry"]));
 const ready=new Map(cache.restored_rows.map(x=>[x.module,{source:x.source,object:x.object}]));ck("cache.unique34",ready.size===34);
 const auditParse=s=>[...s.matchAll(/'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)].map(m=>({declaration:m[1],axioms:m[2]===undefined?[]:m[2].split(",").map(x=>x.trim()).filter(Boolean)}));
 const slim=p=>({bytes:p.bytes,sha256:p.sha256});
 for(let position=0;position<d.rows.length;position++) {
  const row=d.rows[position],id="row"+row.index,ad=acceptance.accepted[position];
  for(const [k,v] of Object.entries(ad))ck(id+".admitted."+k,eq(row[k],v));
  for(const [k,item] of Object.entries(row.evidence))ck(id+".proof_member."+k,eq(indexed[item.path],item.pin));
  for(const [k,item] of Object.entries(row.type_evidence))ck(id+".type_member."+k,eq(indexed[item.path],item.pin));
  const pr=obj(row.evidence.receipt.pin),q=obj(row.evidence.qualified_receipt.pin),co=obj(row.evidence.consumed.pin),st=obj(row.evidence.process_started.pin),au=obj(row.type_evidence.receipt.pin),en=obj(row.type_evidence.entry.pin);
  const stdout=raw(row.evidence.stdout.pin),stderr=raw(row.evidence.stderr.pin),tout=raw(row.type_evidence.stdout.pin),terr=raw(row.type_evidence.stderr.pin);
  for(const k of ["source","object","receipt","qualified_receipt"])ck(id+".pin."+k,eq(row.evidence[k].pin,row[k]));
  ck(id+".audit_pin",eq(row.type_evidence.receipt.pin,row.imported_type_receipt)&&eq(row.type_descriptor.source,row.type_evidence.source.pin));
  ck(id+".ordered_audits",eq(row.audits,row.ordered_declarations)&&eq(row.audits,row.original_target.audits));
  ck(id+".proof_status",pr.status==="PASS"&&pr.exit_code===0&&pr.adoptable_object===true&&pr.original_invocations===1);
  ck(id+".proof_source",eq(pr.source,row.source)&&pr.module===row.module&&eq(pr.candidate_object,row.object));
  ck(id+".proof_limits",eq(pr.limits,original.limits)&&pr.dependency_cache_compiler_invocations===0&&pr.new_guard_source_compiler_invocations===1);
  ck(id+".proof_streams",stderr===""&&eq(slim(H.textPin(stdout)),pr.stdout)&&eq(slim(H.textPin(stderr)),pr.stderr));
  ck(id+".proof_audits",eq(auditParse(stdout),pr.printed_axioms)&&eq(pr.printed_axioms,row.source_audits)&&pr.printed_axioms.length===row.source_audit_count&&eq(pr.printed_axioms.map(x=>x.declaration),row.audits));
  ck(id+".allowed_axioms",pr.printed_axioms.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
  ck(id+".consumed",co.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&eq(co.target,row.original_target)&&eq(co.limits,original.limits)&&co.role==="new_guard_source"&&co.reentry_allowed===false);
  ck(id+".command",co.command.length===6&&eq(co.command.slice(1,4),["-j","1","-o"])&&co.command.at(-1)===row.original_target.relative_source);
  ck(id+".started",st.module===row.module&&eq(st.source,row.source)&&st.role==="new_guard_source"&&st.dependency_cache_compiler_invocations===0&&st.new_guard_source_compiler_invocations===1&&Number.isInteger(st.pid)&&st.pid>0);
  ck(id+".types.status",au.status==="PASS"&&au.exit_code===0&&eq(au.limits,original.limits));
  ck(id+".types.source",eq(au.source,row.type_descriptor.source)&&au.public_type_count===row.imported_public_type_count&&au.public_type_count===row.type_descriptor.public_type_count);
  ck(id+".types.no_replay",au.original_subject_proof_recompilations===0&&au.accepted_provider_source_invocations===0&&au.separate_official_object_checker===false);
  ck(id+".types.batch",b.imported_type_audit_results.some(x=>eq(x,au)));
  ck(id+".types.streams",terr===""&&eq(H.textPin(tout),au.stdout)&&eq(H.textPin(terr),au.stderr));
  ck(id+".types.audits",eq(auditParse(tout),au.printed_axioms)&&eq(au.printed_axioms,row.public_types.audits)&&eq(au.printed_axioms.map(x=>x.declaration),row.type_descriptor.audits));
  ck(id+".types.entry",eq(en.source,au.source)&&eq(en.command,au.command)&&eq(en.limits,original.limits)&&en.accepted_provider_source_invocations===0&&en.original_subject_proof_recompilations===0&&en.automatic_retry_allowed===false);
  ck(id+".root_public_types",row.public_types.status==="PASS"&&eq(row.public_types.source,row.type_descriptor.source)&&row.public_types.count===row.imported_public_type_count);
  ck(id+".target",row.kind==="ORIGINAL_GUARD11_FRESH_OBJECT"&&eq(row.original_target,original.build_order[row.index]));
  ck(id+".qualified",eq(q,b.results.find(x=>x.index===row.index))&&q.status==="PASS"&&q.usable_fresh_object===true&&eq(q.original,pr)&&eq(q.imported_type_audit,au));
  ck(id+".descriptor",eq(row.type_descriptor,original.new_source_public_type_audits[row.index]));
  ck(id+".cache_new",eq(cache.verified_new_guard_objects[position],{module:row.module,fresh:{index:row.index,source:row.source,object:row.object,origin:"ORIGINAL_GUARD11_SOURCE_BUILD"}}));
  ck(id+".evidence_kind",row.evidence_kind==="LEAN_THEOREM_AND_DEFINITION_SOURCE"&&q.evidence_kind===row.evidence_kind&&row.original_target.evidence_kind===row.evidence_kind);
  const imports=[...raw(row.source).matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
  ck(id+".imports",eq(imports,row.imports)&&eq(row.imports,row.original_target.imports));ck(id+".topology",row.imports.every(x=>ready.has(x)||x==="Std"));ck(id+".no_collision",!ready.has(row.module));ready.set(row.module,{source:row.source,object:row.object});
 }
 ck("totals.ready37",ready.size===37);ck("totals.new_bytes",d.rows.reduce((n,x)=>n+x.object.bytes,0)===1764928);ck("totals.all_bytes",[...ready.values()].reduce((n,x)=>n+x.object.bytes,0)===35934504);
 ck("totals.new_audits",d.rows.reduce((n,x)=>n+x.source_audit_count,0)===25);ck("totals.new_types",d.rows.reduce((n,x)=>n+x.imported_public_type_count,0)===30);
 ck("helper.return_boundary",c.helper.raw.trimEnd().endsWith("return ready,restored"));
 return {schema:"P196_GUARD12_HELPER_INDEPENDENT_STATIC_CHECKS_V1",comparisons:out.length,open_findings:out.filter(x=>!x.pass),checks:out,qualifications:["Static text and immutable JSON comparison only; helper not evaluated.","Binary object bytes are not acquired; existing authenticated Root original object identities are joined.","Current manifest runtime/limits/prior restoration joins and historical-body inclusion require the forthcoming whole-controller packet."]};
}
