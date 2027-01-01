function checkSavedOriginal34Copies(d,H){
 const checks=[];const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),ok=(label,pass)=>checks.push({label,pass:!!pass}),pin=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const D=d.descriptor,A=d.adoption,C=d.custody,I=d.inventory,B=d.batch,K=d.cache,M=d.manifest,P=d.parentDescriptor,R=d.runtime;
 ok("exact helper source identity",pin(H.textPin(d.helper),d.api.subject.helper));ok("exact embedded helper",d.helper===d.api.subject.whole_helper_utf8);ok("exact embedded descriptor",eq(D,d.api.subject.whole_descriptor));
 ok("whole parent inverse before",d.inverse.before_utf8===d.parentHelper);ok("whole current inverse after",d.inverse.after_utf8===d.helper);
 let forward=d.parentHelper;const stages=[];
 for(const [i,op]of d.inverse.operations.entries()){
   const before=forward;
   if(op.operation==="SIMULTANEOUS_LITERAL_INTEGER_TOKENS"){
     for(const e of op.edits)ok("integer region "+e.offset,before.slice(e.offset,e.offset+e.before.length)===e.before&&op.mapping[e.before]===e.after);
     const rebuilt=before.replace(/\b[0-9]+\b/g,x=>Object.prototype.hasOwnProperty.call(op.mapping,x)?op.mapping[x]:x);
     forward=before;for(const e of [...op.edits].sort((a,b)=>b.offset-a.offset))forward=forward.slice(0,e.offset)+e.after+forward.slice(e.offset+e.before.length);
     ok("all simultaneous integer changes declared",forward===rebuilt);
   }else{ok("literal operation count "+i,before.split(op.before).length-1===op.count);forward=before.split(op.before).join(op.after);}
   stages.push({before,after:forward,op});
 }
 ok("complete forward inverse",forward===d.helper);let reverse=d.helper;
 for(const [i,s]of [...stages].reverse().entries()){
   ok("reverse stage current "+i,reverse===s.after);
   if(s.op.operation==="SIMULTANEOUS_LITERAL_INTEGER_TOKENS"){let shift=0;const edits=s.op.edits.map(e=>{const x={...e,post:e.offset+shift};shift+=e.after.length-e.before.length;return x;});for(const e of edits.reverse()){ok("reverse integer "+e.post,reverse.slice(e.post,e.post+e.after.length)===e.after);reverse=reverse.slice(0,e.post)+e.before+reverse.slice(e.post+e.after.length);}}
   else reverse=reverse.split(s.op.after).join(s.op.before);
   ok("reverse stage original "+i,reverse===s.before);
 }
 ok("complete reverse inverse",reverse===d.parentHelper);
 ok("closed parent helper reuse",pin(d.api.parent.helper,d.parentPeer.subject.helper)&&pin(d.api.parent.descriptor,d.parentPeer.subject.descriptor)&&d.parentPeer.status==="CLOSED_UNCHANGED_COMPONENT_AND_DELIVERY_NO_EXECUTION");
 for(const[k,v]of Object.entries(D.parent_saved54.manifest_bindings))ok("unchanged manifest binding "+k,eq(v,M[k]));
 for(const[k,v]of Object.entries(P.parent_saved50.manifest_bindings))ok("inherited pre54 binding "+k,eq(v,D.parent_saved54.manifest_bindings[k]));
 ok("saved54 helper remains separately bound",pin(D.parent_saved54.manifest_bindings.adopted_guard32_helper,d.api.parent.helper));
 ok("saved54 descriptor remains separately bound",pin(D.parent_saved54.manifest_bindings.adopted_guard32_descriptor,d.api.parent.descriptor));
 ok("adoption schema/status",A.schema==="P196_GUARD34_ROOT_ORIGINAL_PARTITION_ADOPTION_V1"&&A.status==="VERIFIED_ORIGINAL_PARTITION_FOUR_SOURCE_AND_TYPE_ADMISSIONS");
 ok("adoption observer closed",A.comparisons===2614&&eq(A.findings,[]));
 for(const k of ["custody","inventory","observer_result","observer_peer"])ok("adoption "+k,eq(A[k],D.authorities[{observer_result:"observation"}[k]||k]));
 ok("adoption partition",A.source_and_type_admissions.length===4&&A.rejected_sources.length===1&&A.consumed.length===5&&A.uninvoked.length===14);
 ok("consumption literal",eq(A.consumed,D.original_partition.consumed));ok("uninvoked literal",eq(A.uninvoked.map(x=>x.source),D.original_partition.uninvoked_sources));
 ok("custody exact complete capture",C.schema==="P196_GUARD34_ROOT_ORIGINAL_CUSTODY_V1"&&C.status==="COMPLETE_ORIGINAL_CAPTURE_NO_REACQUISITION"&&C.root_authenticated_original_custody===true&&C.complete_output_inventory===true);
 for(const k of ["inventory","batch","cache"])ok("custody authority "+k,eq(C[k],D.authorities[k]));
 ok("same original manifest",eq(C.manifest,D.original_manifest)&&eq(B.manifest,D.original_manifest)&&eq(D.original_manifest,D.parent_saved54.manifest));
 ok("same original run",C.run_id===A.origin.run_id&&C.run_id===B.run_id&&C.job_id===A.origin.job_id&&C.activation_commit===A.origin.activation_commit&&C.activation_commit===B.head&&C.attempt===A.origin.attempt&&C.attempt===B.attempt&&B.attempt===1);
 for(const k of ["original_endpoint_reacquisitions","original_run_reexecutions","artifact_archive_downloads","restored_provider_compiler_invocations"])ok("custody zero "+k,C.execution_facts[k]===0);
 ok("exact inventory counts",eq(I.counts,{files:375,chunks:824,raw_bytes:18966501,binary_files:24})&&I.files.length===375&&I.published_unique_blobs.length===328);
 ok("batch/cache schemas",B.schema==="P196_ORIGINAL_GUARD34_COMPLETE_BATCH_V1"&&K.schema==="P196_ORIGINAL_GUARD34_FRESH_CACHE_V1");
 ok("actual entered partition",eq(B.results.map(x=>x.index),[0,1,2,15,16])&&eq(B.results.map(x=>x.status),["PASS","PASS","REJECTED","PASS","PASS"]));
 ok("actual uninvoked partition",eq(B.uninvoked.map(x=>x.index),[3,4,5,6,7,8,9,10,11,12,13,14,17,18])&&eq(B.uninvoked.map(x=>x.source),D.original_partition.uninvoked_sources));
 ok("actual invocation counts",B.source_compiler_invocations===5&&B.new_guard_source_compiler_invocations===5&&B.imported_type_audit_compiler_invocations===4);
 for(const k of ["restored_provider_compiler_invocations","dependency_cache_compiler_invocations"])ok("batch zero "+k,B[k]===0);
 for(const k of ["new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits","historical_registry_or_ledger_writes"])ok("literal batch/cache zero "+k,B[k]===0&&K[k]===0);
 ok("restored54 BATCH/cache dictionaries literal",eq(B.restored_original_cache,K.restored_rows));
 for(const [i,r]of B.restored_original_cache.entries()){
   const q=d.prior54.providers[i];ok("prior54 exact module/source/object/imports "+i,r.module===q.module&&eq(r.source,q.source)&&eq(r.object,q.object)&&eq(r.imports,q.imports));
   if(i<49)ok("prior54 original record literal "+i,eq(r,q));
   else if(i===49)ok("prior Growth descriptor qualification projection",eq(r.original_qualification_locator,{document:q.qualification.document,path:q.qualification.path})&&eq(r.original_qualification_digest,q.qualification.whole_row_digest)&&r.original_public_types===q.public_type_count&&eq(r.original_ordered_audits,q.ordered_audits)&&eq(r.original_driver,q.driver));
   else ok("prior original32 admission qualification projection "+i,eq(r.original_qualification_locator,{document:d.prior54.adoption,path:["source_and_type_admissions",i-50]})&&eq(r.original_qualification_digest,P.providers[i-50].qualification.whole_row_digest)&&r.original_public_types===q.public_types&&eq(r.original_ordered_audits,q.ordered_source_audits)&&eq(r.original_driver,q.driver));
 }
 ok("restored54 count and bytes",B.restored_original_cache.length===54&&B.restored_original_cache.reduce((n,r)=>n+r.object.bytes,0)===37465576);
 ok("no unrelated cache rows",eq(K.rows,[])&&K.verified_new_guard_objects.length===4);
 for(const k of ["guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot","guard29_consumption_snapshot","guard30_consumption_snapshot","guard31_consumption_snapshot","guard32_consumption_snapshot","guard33_consumption_snapshot","saved_affine_snapshot"])ok("literal prior snapshot "+k,eq(B[k],K[k])&&eq(B[k],M[k]));
 ok("same official runtime",eq(R.archive,M.runtime.archive)&&eq(R.executable,M.runtime.executable)&&eq(R.hydration_receipt,M.runtime.hydration_pin)&&R.version_from_original===M.runtime.version&&R.version_probe_invocations===0);
 const members=new Map(I.files.map(x=>[x.path,x.pin]));ok("unique original inventory paths",members.size===375);
 for(const[k,path]of Object.entries({batch:"control_evidence/BATCH_RECEIPT.json",cache:"control_evidence/FRESH_CACHE_MANIFEST.json",runtime:"control_evidence/RUNTIME.json"}))ok("inventory authority "+k,eq(members.get(path),D.authorities[k]));
 const ready=new Set(d.prior54.providers.map(p=>p.module));ok("exact four rows",D.providers.length===4&&D.original_targets.length===4);
 for(const[j,p]of D.providers.entries()){
   const pre=p.module+":",q=A.source_and_type_admissions[j],oi=[0,1,15,16][j],e=d.evidence[p.module],target=M.build_order[oi];
   ok(pre+"ready and original indices",p.index===54+j&&p.original_index===oi&&q.index===oi);
   ok(pre+"exact current target",eq(D.original_targets[j],target));
   ok(pre+"qualification path",eq(p.qualification.path,["source_and_type_admissions",j])&&eq(p.qualification.document,D.authorities.adoption));
   ok(pre+"complete qualification digest",pin(H.textPin(stable(q)+"\n"),p.qualification.whole_row_digest));
   for(const k of ["module","source","object","driver"])ok(pre+"admitted "+k,eq(p[k],q[k]));
   ok(pre+"qualification and retained scope",q.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"&&p.qualification.status===q.status&&p.qualification.new_public_type_credit===0&&p.archive_acquisitions===0&&p.kind==="ORIGINAL_GUARD34_SOURCE_AND_TYPES_PASS");
   ok(pre+"original full type count",q.public_types===p.public_type_count&&p.public_type_count===[2,6,3,1][j]);
   ok(pre+"exact ordered audits",eq(q.ordered_source_audits,p.ordered_audits)&&eq(q.ordered_type_audits,p.ordered_audits)&&p.ordered_audits.length===[2,6,2,1][j]);
   ok(pre+"evidence exact",eq(q.evidence,p.evidence)&&eq(q.object_member,p.original_object_member));
   ok(pre+"dependency availability",!ready.has(p.module)&&p.imports.every(m=>ready.has(m)||m==="Std"));ready.add(p.module);
   for(const x of p.original_members)ok(pre+"member "+x.path,eq(members.get(x.path),x.pin));
   ok(pre+"fourteen exact members",p.original_members.length===14);
   const json=n=>JSON.parse(e[n]),cons=json("consumed"),started=json("started"),src=json("source_receipt"),qual=json("qualified_receipt"),typ=json("type_receipt"),entry=json("type_entry");
   ok(pre+"exact consumed target",eq(cons.target,target)&&cons.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&cons.reentry_allowed===false&&cons.unknown_outcome_requires_preservation===true);
   ok(pre+"original process entry",started.module===p.module&&eq(started.source,p.source)&&started.new_guard_source_compiler_invocations===1&&started.dependency_cache_compiler_invocations===0&&started.pid>0);
   ok(pre+"original result index rather than position",eq(qual,B.results.find(r=>r.index===oi))&&qual.status==="PASS"&&qual.usable_fresh_object===true&&eq(qual.original,src)&&eq(qual.imported_type_audit,typ));
   ok(pre+"source qualified",src.schema==="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1"&&src.status==="PASS"&&src.exit_code===0&&eq(src.source,p.source)&&eq(src.candidate_object,p.object)&&src.adoptable_object===true);
   ok(pre+"source original-only invocation",src.original_invocations===1&&src.new_guard_source_compiler_invocations===1&&src.dependency_cache_compiler_invocations===0&&src.historical_object_reused===false&&eq(src.limits,M.limits));
   ok(pre+"type array position",eq(typ,B.imported_type_audit_results[j]));
   ok(pre+"type qualified",typ.schema==="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1"&&typ.status==="PASS"&&typ.exit_code===0&&eq(typ.source,p.driver)&&typ.public_type_count===p.public_type_count&&typ.structure_field_count===0&&eq(typ.limits,M.limits));
   ok(pre+"type did not recompile proof",typ.accepted_provider_source_invocations===0&&typ.original_subject_proof_recompilations===0);
   ok(pre+"type entry",entry.schema==="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1"&&eq(entry.source,p.driver)&&eq(entry.command,typ.command)&&eq(entry.limits,M.limits)&&entry.automatic_retry_allowed===false);
   for(const[label,receipt]of [["source",src],["type",typ]]){
     for(const io of ["stdout","stderr"]){const text=e[label+"_"+io],got=H.textPin(text);ok(pre+label+" "+io+" exact",got.bytes===receipt[io].bytes&&got.sha256===receipt[io].sha256&&(!receipt[io].git_blob||got.git_blob===receipt[io].git_blob));}
     const reports=[...(e[label+"_stdout"]+e[label+"_stderr"]).matchAll(/'([^']+)' depends on axioms: \[([\s\S]*?)\]/g)].map(m=>({declaration:m[1],axioms:m[2].split(",").map(x=>x.trim()).filter(Boolean)}));
     ok(pre+label+" parsed original ordered audits",eq(reports.map(r=>r.declaration),p.ordered_audits)&&eq(reports,receipt.printed_axioms)&&reports.every(r=>r.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
   }
   const imports=s=>s.split("\n").filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).trim().split(/\s+/));
   ok(pre+"exact source text",pin(H.textPin(e.SOURCE),p.source)&&eq(imports(e.SOURCE),p.imports));
   ok(pre+"exact driver text",pin(H.textPin(e.DRIVER),p.driver)&&eq(imports(e.DRIVER),[p.module]));
   ok(pre+"target source/type binding",eq(target.source,p.source)&&eq(target.public_type_audit.source,p.driver)&&target.public_type_count===p.public_type_count);
   ok(pre+"full retained emission",p.retained_path==="saved_guard34/"+p.module.split(".").at(-1)+".olean"&&p.cloud_bytes==="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION");
   ok(pre+"physical object custody",d.readback.some(r=>r.path.endsWith("/"+p.original_object_member.path)&&eq(r.pin,p.object)&&r.status==="PHYSICAL_PATH_FULL_BYTES_MATCH"));
   ok(pre+"actual58 exact admitted row",d.actual58.providers.some(r=>r.module===p.module&&eq(r.source,p.source)&&eq(r.object,p.object)));
 }
 ok("four-copy byte total",D.providers.reduce((n,p)=>n+p.object.bytes,0)===1188328&&A.new_original_object_bytes===1188328);
 ok("58 output provider count and bytes",ready.size===58&&D.counts.total_qualified_objects===58&&D.counts.total_object_bytes===38653904);
 for(const k of ["total_payload_bytes","native_and_affine_object_bytes","fully_emitted_additional_object_bytes"])ok("delta byte total "+k,D.counts[k]===P.counts[k]+1188328);
 ok("retained twelve full types and eleven audits",D.counts.original_full_public_types_retained===12&&D.counts.original_ordered_source_audits_retained===11&&D.counts.new_full_public_type_credit===0);
 ok("unchanged old38 scope",D.counts.old38_omission_payload_bytes===P.counts.old38_omission_payload_bytes&&D.preservation.old38_omission_scope_unchanged===true);
 ok("helper only validates omission membership",(d.helper.match(/PRIOR_CARRIER_ALLOWLIST/g)||[]).length===1&&d.helper.includes('p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST'));
 ok("no helper compiler or archive entry",!/\b(?:subprocess|Popen|exec|eval|compile|download|urlopen|requests)\s*[.(]/.test(d.helper));
 ok("copied file exclusive immutable verification",d.helper.includes('with path.open("xb")')&&d.helper.includes('path.chmod(0o444);check(path.read_bytes(),p["object"]'));
 ok("ready appended only after full emission",d.helper.indexOf('p["retained_path"] in EMITTED_CLOUD_FILES')<d.helper.indexOf('ready[p["module"]]='));
 ok("result retained in output",d.helper.includes('save(OUT/"RESTORED_ADOPTED_GUARD34.json",result)')&&d.helper.includes('"schema":"P196_GUARD35_ADOPTED_GUARD34_COPY_RESULT_V1"'));
 const findings=checks.filter(c=>!c.pass);
 return {schema:"P196_SAVED58_DISTINCT_COMPONENT_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",comparisons:checks.length,findings:findings.length,failed:findings,checks,scope:"Independent complete text/data/inverse review; no helper, source, type, binary or endpoint execution."};
}
