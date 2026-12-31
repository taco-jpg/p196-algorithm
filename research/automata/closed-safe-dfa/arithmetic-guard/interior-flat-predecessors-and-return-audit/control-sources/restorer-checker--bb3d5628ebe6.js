function checkGuard15EightObjectRestoration(C,H){
 const checks=[];const q=(name,pass)=>checks.push({name,pass:!!pass});
 const eq=(a,b)=>H.equal(a,b),bare=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const read=p=>C.texts[p.git_blob],parse=p=>JSON.parse(read(p));
 for(const p of C.text_refs)q("Whole text identity "+p.git_blob,eq(H.textPin(read(p)),p));
 const d=C.descriptor,iv=parse(d.inventory),review=parse(d.root_custody_review),a=parse(d.root_acceptance);
 const controls=Object.fromEntries(Object.entries(d.control_members).map(([k,x])=>[k,parse(x.pin)]));
 const b=controls.batch,cache=controls.cache,m=controls.manifest;
 q("Original run/job/head/attempt",eq(d.original_run,{run_id:52989664476,job_id:164068783865,head:"036ded3ca8fa54f2d9a86531f2096f8174026b45",attempt:1}));
 q("Original complete inventory",iv.schema==="P196_ROOT494839_GUARD14_ORIGINAL_STREAM_INVENTORY_V1"&&iv.run_id===d.original_run.run_id&&iv.job_id===d.original_run.job_id&&iv.head===d.original_run.head&&iv.file_count===725&&iv.files.length===725&&iv.chunk_count===860&&iv.raw_bytes===6771878&&iv.files.reduce((n,x)=>n+x.bytes,0)===6771878&&eq(iv.original_endpoint_acquisitions,{metadata:1,job_log:1,artifacts_metadata:1})&&iv.original_run_reexecutions===0);
 const byPath=Object.fromEntries(iv.files.map(x=>[x.path,bare(x)]));q("725 unique original member paths",Object.keys(byPath).length===725);
 for(const [k,x]of Object.entries(d.control_members))q("Executed control member "+k,eq(byPath[x.path],x.pin));
 q("Root review exact successful comparisons",review.schema==="P196_ROOT494839_GUARD14_NATIVE_REVIEW_V1"&&review.comparisons===284&&review.checks.length===284&&review.findings.length===0&&review.checks.every(x=>x.pass===true));
 q("Root nine proof and nine type entries",review.source_invocations===9&&review.imported_type_invocations===9&&review.provider_replay===0&&review.prior_type_replay===0);
 q("Root current eight/held module identities",eq(review.accepted_modules,d.rows.map(x=>x.module))&&eq(review.held_import_type_modules,d.original_held.map(x=>x.module))&&review.uninvoked_modules.length===0);
 q("Root acceptance exact pins",eq(a.root_review,d.root_custody_review)&&eq(a.inventory,d.inventory)&&eq(a.batch,d.batch)&&eq(a.cache,d.cache));
 q("Root acceptance dispositions preserved",a.schema==="P196_ROOT494839_GUARD14_ACCEPTED_EIGHT_V1"&&a.status==="EIGHT_FULL_PASS_ONE_SOURCE_PASS_TYPE_HELD"&&a.accepted.length===8&&eq(a.held,d.original_held)&&a.held.length===1&&eq(a.failed,d.original_failed)&&a.failed.length===0&&eq(a.uninvoked,d.original_uninvoked)&&a.uninvoked.length===0&&a.provider_or_source_replay===0);
 q("Root cumulative counts",eq(a.counts,{prior_providers:45,new_providers:8,total_providers:53,new_object_bytes:3206312,total_object_bytes:42191024,new_source_audits:54,total_source_audits:484,new_public_types:63,total_public_types:457,held_objects:1,held_object_bytes:147528,held_source_audits:8,held_public_types:10}));
 for(const k of ["controller","authority","manifest","selection"])q("Activation exact "+k,eq(controls.activation[k],d["original_"+k]));
 q("Authority manifest and selection",eq(controls.authority.manifest,d.original_manifest)&&eq(controls.authority.selection,d.original_selection));
 q("Batch exact run and pins",b.run_id===d.original_run.run_id&&b.head===d.original_run.head&&b.attempt===1&&eq(b.manifest,d.original_manifest)&&eq(b.selection,d.original_selection));
 q("All nine original dispositions",eq(b.results.map(x=>x.index),[0,1,2,3,4,5,6,7,8])&&eq(b.results.map(x=>x.status),["PASS","PASS","PASS","PASS","PASS","IMPORT_TYPE_AUDIT_REJECTED","PASS","PASS","PASS"])&&b.uninvoked.length===0);
 q("Held original explicitly excluded",b.results[5].usable_fresh_object===false&&b.results[5].original.status==="PASS"&&b.results[5].imported_type_audit.status==="REJECTED"&&eq(b.results[5].source,a.held[0].source)&&eq(b.results[5].original.candidate_object,a.held[0].object));
 q("Original actual process counters",b.source_compiler_invocations===9&&b.new_guard_source_compiler_invocations===9&&b.imported_type_audit_compiler_invocations===9&&b.dependency_cache_compiler_invocations===0&&b.restored_provider_compiler_invocations===0&&b.prior_fresh_objects_copied===45&&b.prior_passed_type_audit_reexecutions===0);
 q("Original cache eight qualified new objects",cache.copied_dependency_count===45&&cache.restored_rows.length===45&&cache.rows.length===0&&cache.verified_new_guard_objects.length===8);
 q("Unchanged runtime and limits",eq(m.runtime,C.prior_manifest.runtime)&&eq(m.limits,C.prior_manifest.limits));
 for(const[k,p]of Object.entries(d.prior_restorations))q("Unchanged prior descriptor "+k,eq(m[k],p)&&eq(C.prior_manifest[k],p));
 q("Eight exact original indices and new positions",eq(d.rows.map(x=>x.index),[0,1,2,3,4,6,7,8])&&eq(d.rows.map(x=>x.restored_index),[45,46,47,48,49,50,51,52]));
 const ready=new Map(C.prior_providers.map(x=>[x.module,x]));
 q("45 original providers before append",ready.size===45&&!ready.has(d.original_held[0].module));
 function observed(t){return[...t.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs)].map(x=>({declaration:x[1],axioms:x[2]===undefined?[]:x[2].split(",").map(v=>v.trim()).filter(Boolean)}));}
 for(let pos=0;pos<d.rows.length;pos++){
  const r=d.rows[pos],P=r.module+": ",ev=r.evidence,ty=r.type_evidence;
  for(const[k,v]of Object.entries(a.accepted[pos]))q(P+"Root admission field "+k,eq(r[k],v));
  for(const[k,x]of Object.entries(ev))q(P+"original member "+k,eq(byPath[x.path],x.pin));
  for(const[k,x]of Object.entries(ty))q(P+"type member "+k,eq(byPath[x.path],x.pin));
  const proof=parse(ev.receipt.pin),qualified=parse(ev.qualified_receipt.pin),consumed=parse(ev.consumed.pin),started=parse(ev.process_started.pin),audit=parse(ty.receipt.pin),entry=parse(ty.entry.pin);
  q(P+"complete original target and driver",eq(r.original_target,m.build_order[r.index])&&eq(r.type_descriptor,m.new_source_public_type_audits[r.index]));
  q(P+"physical source/object pins",eq(ev.source.pin,bare(r.source))&&eq(ev.object.pin,r.object)&&eq(ev.receipt.pin,r.receipt)&&eq(ty.source.pin,bare(r.type_descriptor.source))&&eq(ty.receipt.pin,r.imported_type_receipt));
  q(P+"original proof native PASS",proof.status==="PASS"&&proof.exit_code===0&&proof.adoptable_object===true&&proof.original_invocations===1&&eq(proof.source,r.source)&&proof.module===r.module&&eq(proof.candidate_object,r.object)&&eq(proof.limits,m.limits)&&proof.dependency_cache_compiler_invocations===0&&proof.new_guard_source_compiler_invocations===1);
  const out=read(ev.stdout.pin),err=read(ev.stderr.pin),pt=H.textPin(out),pe=H.textPin(err);
  q(P+"original source stream identities",err===""&&eq({bytes:pt.bytes,sha256:pt.sha256},proof.stdout)&&eq({bytes:pe.bytes,sha256:pe.sha256},proof.stderr));
  const oa=observed(out);q(P+"original ordered source audits",eq(oa,proof.printed_axioms)&&eq(oa,r.source_audits)&&eq(oa.map(x=>x.declaration),r.audits)&&eq(r.audits,r.ordered_declarations)&&eq(r.audits,r.original_target.audits)&&oa.length===r.source_audit_count);
  q(P+"approved native axioms",oa.every(x=>x.axioms.every(v=>["propext","Classical.choice","Quot.sound"].includes(v)))&&!out.includes("sorryAx"));
  q(P+"consumed original command and target",consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&eq(consumed.target,r.original_target)&&eq(consumed.limits,m.limits)&&consumed.role==="new_guard_source"&&consumed.reentry_allowed===false&&consumed.command.length===6&&eq(consumed.command.slice(1,4),["-j","1","-o"])&&consumed.command.at(-1)===r.original_target.relative_source);
  q(P+"process entry source and role",started.module===r.module&&eq(started.source,r.source)&&started.role==="new_guard_source"&&started.dependency_cache_compiler_invocations===0&&started.new_guard_source_compiler_invocations===1&&Number.isInteger(started.pid)&&started.pid>0);
  q(P+"original imported-type native PASS",audit.status==="PASS"&&audit.exit_code===0&&eq(audit.limits,m.limits)&&eq(audit.source,r.type_descriptor.source)&&audit.public_type_count===r.imported_public_type_count&&audit.public_type_count===r.type_descriptor.public_type_count&&audit.original_subject_proof_recompilations===0&&audit.accepted_provider_source_invocations===0&&audit.separate_official_object_checker===false&&b.imported_type_audit_results.some(x=>eq(x,audit)));
  const tout=read(ty.stdout.pin),terr=read(ty.stderr.pin),ta=observed(tout);
  q(P+"original full type streams",terr===""&&eq(H.textPin(tout),audit.stdout)&&eq(H.textPin(terr),audit.stderr));
  q(P+"exact imported type audits",eq(ta,audit.printed_axioms)&&eq(ta,r.public_types.audits)&&eq(ta.map(x=>x.declaration),r.type_descriptor.audits)&&ta.every(x=>x.axioms.every(v=>["propext","Classical.choice","Quot.sound"].includes(v)))&&!tout.includes("sorryAx"));
  q(P+"original imported type entry",eq(entry.source,audit.source)&&eq(entry.command,audit.command)&&eq(entry.limits,m.limits)&&entry.accepted_provider_source_invocations===0&&entry.original_subject_proof_recompilations===0&&entry.automatic_retry_allowed===false);
  q(P+"original qualification full receipt",eq(qualified,b.results[r.index])&&qualified.status==="PASS"&&qualified.usable_fresh_object===true&&eq(qualified.original,proof)&&eq(qualified.imported_type_audit,audit));
  q(P+"cache exact new origin",eq(cache.verified_new_guard_objects[pos],{module:r.module,fresh:{index:r.index,source:r.source,object:r.object,origin:"ORIGINAL_GUARD14_SOURCE_BUILD"}}));
  q(P+"type count and source identity",r.public_types.status==="PASS"&&eq(r.public_types.source,r.type_descriptor.source)&&r.public_types.count===r.imported_public_type_count);
  q(P+"theorem evidence kind retained",r.evidence_kind===qualified.evidence_kind&&r.evidence_kind===r.original_target.evidence_kind&&r.evidence_kind==="LEAN_THEOREM_AND_DEFINITION_SOURCE");
  const im=[...read(ev.source.pin).matchAll(/^import\s+([A-Za-z0-9_.']+)\s*$/gm)].map(x=>x[1]);
  q(P+"exact original source imports",eq(im,r.imports)&&eq(im,r.original_target.imports));
  q(P+"copy order respects exact accepted dependencies",im.every(n=>ready.has(n)||["Std","Lean"].includes(n))&&!ready.has(r.module));
  ready.set(r.module,{module:r.module,source:r.source,object:r.object});
 }
 q("53 copies and held remains absent",ready.size===53&&!ready.has(d.original_held[0].module));
 q("Exact new and cumulative bytes",d.rows.reduce((n,x)=>n+x.object.bytes,0)===3206312&&[...ready.values()].reduce((n,x)=>n+x.object.bytes,0)===42191024);
 q("54 retained source audits and63 public types",d.rows.reduce((n,x)=>n+x.source_audit_count,0)===54&&d.rows.reduce((n,x)=>n+x.imported_public_type_count,0)===63);
 let f=C.inverse.before_text;for(let i=0;i<C.inverse.operations.length;i++){const o=C.inverse.operations[i];q("Forward edit "+i,f.slice(o.before_start_utf16,o.before_start_utf16+o.before.length)===o.before);f=f.slice(0,o.before_start_utf16)+o.after+f.slice(o.before_start_utf16+o.before.length);}
 q("Whole forward exactly new helper",f===C.helper);
 let rev=C.helper;for(let i=C.inverse.operations.length-1;i>=0;i--){const o=C.inverse.operations[i];q("Reverse edit "+i,rev.slice(o.after_start_utf16,o.after_start_utf16+o.after.length)===o.after);rev=rev.slice(0,o.after_start_utf16)+o.before+rev.slice(o.after_start_utf16+o.after.length);}
 q("Whole inverse restores historical helper",rev===C.inverse.before_text);
 q("No invocation/runtime/endpoint execution entry in new helper",!/\b(?:invoke_original_guard|import_type_audit|install_runtime|request|download|subprocess)\s*\(/.test(C.helper));
 return{schema:"P196_ORIGINAL_GUARD15_EIGHT_RESTORER_STATIC_CHECKS_V1",checks,comparisons:checks.length,findings:checks.filter(x=>!x.pass),source_execution:false,provider_execution:false,helper_execution:false};
}
