function guard7RestorationReview(p,H){
const out=[],E=H.equal,P=H.textPin,core=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
const C=(label,a,b)=>{const pass=E(a,b);out.push({label,pass,...(pass?{}:{actual:a,expected:b})});};
const K=(label,a,b)=>{for(const[k,v]of Object.entries(b))C(label+"."+k,a?.[k],v);};
const B=(label,x)=>C(label,!!x,true),J=x=>JSON.parse(x.raw),bag=p.original_text_members;
const W=pin=>{if(!bag[pin.git_blob])throw Error("Unfetched text "+pin.git_blob);return bag[pin.git_blob];};
const R=pin=>J(W(pin));
for(const[k,w]of Object.entries(p))if(w&&typeof w.raw==="string")C("subject_pin."+k,P(w.raw),core(w.pin));
for(const[k,w]of Object.entries(bag)){C("text_lookup."+k,w.pin.git_blob,k);C("text_pin."+k,P(w.raw),core(w.pin));C("text_readback."+k,w.readback,true);}
const d=J(p.descriptor),a=J(p.addition_inverse),f=J(p.correction_inverse);
const apply=(s,ops,label)=>{for(const[i,o]of ops.entries()){C(label+"."+i+".removed",s.slice(o.offset_utf16,o.offset_utf16+o.remove.length),o.remove);s=s.slice(0,o.offset_utf16)+o.insert+s.slice(o.offset_utf16+o.remove.length);}return s;};
K("addition",a,{complete_before:"",complete_after:p.held_helper.raw,before:P(""),after:p.held_helper.pin,descriptor:p.descriptor.pin});
C("addition.forward",apply(a.complete_before,a.sequential_operations,"addition.forward"),a.complete_after);
C("addition.reverse",apply(a.complete_after,a.reverse_operations,"addition.reverse"),a.complete_before);
K("correction",f,{complete_before:p.held_helper.raw,complete_after:p.current_helper.raw,prior:p.held_helper.pin,current:p.current_helper.pin});
C("correction.count",f.operations.length,1);
K("correction.literal",f.operations[0],{remove:'inventory["counts"]["files"]',insert:'inventory["counts"]["raw_files"]'});
C("correction.forward",apply(f.complete_before,f.operations,"correction.forward"),f.complete_after);
C("correction.reverse",apply(f.complete_after,[...f.operations].reverse().map(x=>({...x,remove:x.insert,insert:x.remove})),"correction.reverse"),f.complete_before);
K("descriptor",d,{schema:"P196_ORIGINAL_GUARD7_EXACT_GUARD6_PASS_RESTORATION_V1",status:"COPY_TWO_ALREADY_QUALIFIED_OBJECTS_WITHOUT_REEXECUTION",transport:"PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS",source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,original_endpoint_requests:0,historical_registry_or_ledger_writes:0,separate_official_object_checker:false,automatic_retry_allowed:false});
const run={run_id:52950585732,job_id:163938975301,head:"23cd20bbd3dcdf12aac0819b7d9ea3b81c5451b5",attempt:1};
C("run",d.original_run,run);
const inv=R(d.inventory),review=R(d.root_custody_review),accept=R(d.root_acceptance);
K("inventory",inv,{original_run:run.run_id,original_job:run.job_id,original_head:run.head,all_decoded_byte_identities_verified:true,all_raw_blobs_published:true});
C("inventory.members",inv.files.length,266);C("inventory.raw_files",inv.counts.raw_files,266);B("inventory.old_files_absent",!("files"in inv.counts));
C("inventory.byte_sum",inv.files.reduce((n,r)=>n+r.bytes,0),3765528);
C("inventory.path_uniqueness",new Set(inv.files.map(x=>x.path)).size,266);
const indexed=Object.fromEntries(inv.files.map(x=>[x.path,core(x)]));
K("custody",review,{status:"ORIGINAL_FAILURE_FULLY_PRESERVED_TWO_QUALIFIED_ADMISSIONS",inventory:d.inventory,batch:d.batch,fresh_cache:d.cache});
K("custody.counts",review.counts,{findings:0,accepted_objects_total:19});
K("acceptance",accept,{schema:"P196_ROOT494839_GUARD6_ACCEPTED_TWO_V1",status:"LEAN419_SOURCE_AND_EXACT_IMPORTED_TYPE_VERIFIED",run:run.run_id,job:run.job_id,custody_review:d.root_custody_review});
C("acceptance.rows",accept.accepted.length,2);
const member=(label,x,read=true)=>{C(label+".inventory",indexed[x.path],x.pin);if(read){C(label+".pin",P(W(x.pin).raw),x.pin);return W(x.pin).raw;}};
const controls={};for(const[k,x]of Object.entries(d.control_members))controls[k]=JSON.parse(member("control."+k,x));
const b=controls.batch,cache=controls.cache,m=controls.manifest,historical=R(d.historical_guard5_quarantine);
for(const[k,v]of Object.entries({batch:d.batch,cache:d.cache,manifest:d.original_manifest,selection:d.original_selection,authority:d.original_authority}))C("control_binding."+k,d.control_members[k].pin,v);
K("activation",controls.activation,{controller:d.original_controller,authority:d.original_authority,manifest:d.original_manifest,selection:d.original_selection});
K("authority",controls.authority,{manifest:d.original_manifest,selection:d.original_selection});
K("batch",b,{manifest:d.original_manifest,selection:d.original_selection,run_id:run.run_id,head:run.head,attempt:1,source_compiler_invocations:3,new_guard_source_compiler_invocations:3,dependency_cache_compiler_invocations:0,restored_provider_compiler_invocations:0,prior_fresh_objects_copied:17,quarantined_original_objects_copied:1,quarantined_original_proof_recompilations:0,imported_type_audit_compiler_invocations:2,quarantined_imported_type_audit_compiler_invocations:1});
C("batch.indices",b.results.map(x=>x.index),[0,2,3]);C("batch.statuses",b.results.map(x=>x.status),["REJECTED","PASS","REJECTED"]);C("batch.uninvoked",b.uninvoked.map(x=>x.index),[1]);
K("batch.uninvokedrow",b.uninvoked[0],{status:"EXPLICIT_UNINVOKED",compiler_invocations:0});
K("cache",cache,{copied_dependency_count:17,rows:[]});C("cache.old_rows",cache.restored_rows.length,17);C("cache.new_rows",cache.verified_new_guard_objects.length,1);
for(const[k,v]of Object.entries(d.prior_restorations))C("prior_descriptor."+k,m[k],v);C("prior_quarantine",m.guard5_quarantine,d.historical_guard5_quarantine);
C("new.indices",d.rows.map(x=>x.restored_index),[17,18]);C("new.modules",d.rows.map(x=>x.module),["P196.OriginalForwardImage.FiniteNFA","P196.OriginalArithmeticGuard.CollaredNine"]);
const ready=new Set(cache.restored_rows.map(x=>x.module));C("prior.unique",ready.size,17);C("prior.bytes",cache.restored_rows.reduce((n,x)=>n+x.object.bytes,0),23344616);
const ax=s=>Array.from(s.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([\s\S]*?)\]|(does not depend on any axioms))/g)).map(x=>({declaration:x[1],axioms:x[3]?[]:x[2].split(",").map(z=>z.trim()).filter(Boolean)}));
const streams=(label,raw,receipt,names)=>{for(const k of["stdout","stderr"]){const pin=P(raw[k]);K(label+"."+k,pin,receipt[k]);}C(label+".empty_error",raw.stderr,"");const rows=ax(raw.stdout);C(label+".ordered_names",rows.map(x=>x.declaration),names);C(label+".exact_axioms",rows,receipt.printed_axioms);B(label+".allowed_axioms",rows.every(x=>x.axioms.every(v=>["propext","Classical.choice","Quot.sound"].includes(v))));};
for(const[i,row]of d.rows.entries()){
const l="row."+i;K(l+".admitted",row,accept.accepted[i]);
const raw={},typed={};for(const[k,item]of Object.entries(row.evidence)){const v=member(l+".proof."+k,item,k!=="object");if(k!=="object")raw[k]=v;}
for(const[k,item]of Object.entries(row.type_evidence))typed[k]=member(l+".type."+k,item);
const proof=JSON.parse(raw.receipt),qold=JSON.parse(raw.qualified_receipt),consumed=JSON.parse(raw.consumed),started=JSON.parse(raw.process_started),audit=JSON.parse(typed.receipt),entry=JSON.parse(typed.entry);
for(const[k,pin]of Object.entries({source:row.source,object:row.object,receipt:row.receipt}))C(l+".proof_binding."+k,row.evidence[k].pin,pin);
C(l+".type_receipt_binding",row.type_evidence.receipt.pin,row.imported_type_receipt);C(l+".type_source_binding",row.type_descriptor.source,row.type_evidence.source.pin);
C(l+".ordered_declarations",row.audits,row.ordered_declarations);C(l+".target_audits",row.audits,row.original_target.audits);
K(l+".proof",proof,{status:"PASS",exit_code:0,adoptable_object:true,original_invocations:1,source:row.source,module:row.module,candidate_object:row.object,limits:m.limits,dependency_cache_compiler_invocations:0,new_guard_source_compiler_invocations:1});
streams(l+".proof_stream",raw,proof,row.audits);C(l+".audit_count",proof.printed_axioms.length,row.source_audit_count);
K(l+".consumed",consumed,{status:"CONSUMED_BEFORE_PROCESS_ENTRY",target:row.original_target,limits:m.limits,role:"new_guard_source",reentry_allowed:false});
C(l+".command_length",consumed.command.length,6);C(l+".command_options",consumed.command.slice(1,4),["-j","1","-o"]);C(l+".command_source",consumed.command[5],row.original_target.relative_source);
K(l+".process",started,{module:row.module,source:row.source,role:"new_guard_source",dependency_cache_compiler_invocations:0,new_guard_source_compiler_invocations:1});
B(l+".pid",Number.isInteger(started.pid)&&started.pid>0);
K(l+".type_receipt",audit,{status:"PASS",exit_code:0,limits:m.limits,source:row.type_descriptor.source,public_type_count:row.imported_public_type_count,original_subject_proof_recompilations:0,accepted_provider_source_invocations:0,separate_official_object_checker:false});
C(l+".type_count",row.type_descriptor.public_type_count,row.imported_public_type_count);B(l+".type_in_batch",b.imported_type_audit_results.some(x=>E(x,audit)));
streams(l+".type_stream",typed,audit,row.type_descriptor.audits);
K(l+".type_entry",entry,{source:audit.source,command:audit.command,limits:m.limits,accepted_provider_source_invocations:0,original_subject_proof_recompilations:0,automatic_retry_allowed:false});
if(i===0){
K(l+".historical",row,{kind:"SAME_ORIGINAL_GUARD5_OBJECT_QUALIFIED_IN_GUARD6",original_target:historical.original_subject,source:historical.source,object:historical.object,type_descriptor:historical.new_driver});
C(l+".current_driver",row.type_descriptor,m.quarantined_public_type_audit);C(l+".old_qualified_pin",row.evidence.qualified_receipt.pin,row.original_failed_qualified_receipt);
K(l+".old_qualification",qold,{status:"IMPORT_TYPE_AUDIT_REJECTED",usable_fresh_object:false,original:proof});
const oldtyped={};for(const[k,item]of Object.entries(row.old_type_evidence))oldtyped[k]=member(l+".old_type."+k,item);
const oa=JSON.parse(oldtyped.receipt);C(l+".old_type_record",oa,qold.imported_type_audit);K(l+".old_type_status",oa,{status:"REJECTED",exit_code:1,source:historical.old_driver});
for(const k of["stdout","stderr"])K(l+".old_"+k,P(oldtyped[k]),oa[k]);C(l+".old_stderr",oldtyped.stderr,"");
const q=JSON.parse(member(l+".qualification",row.qualification_member));
C(l+".new_qualification_pin",row.qualification_member.pin,row.qualified_receipt);C(l+".batch_qualification",q,b.quarantined_object_qualification);C(l+".cache_qualification",q,cache.quarantined_object_qualification);
K(l+".new_qualification",q,{status:"PASS",ready:true,source:row.source,object:row.object,original_qualified_receipt:qold,corrected_imported_type_audit:audit,historical_qualification_overwritten:false,original_proof_recompilations:0,proof_source_compiler_invocations:0,provider_source_compiler_invocations:0,original_endpoint_requests:0});
}else{
K(l+".original",row,{kind:"ORIGINAL_GUARD6_FRESH_OBJECT",index:2,original_target:m.build_order[2]});
C(l+".qualified_batch",qold,b.results[1]);K(l+".qualified",qold,{status:"PASS",usable_fresh_object:true,original:proof,imported_type_audit:audit});
C(l+".qualified_pin",row.evidence.qualified_receipt.pin,row.qualified_receipt);C(l+".driver",row.type_descriptor,m.new_source_public_type_audits[2]);
C(l+".cache_object",cache.verified_new_guard_objects[0],{module:row.module,fresh:{index:2,source:row.source,object:row.object,origin:"ORIGINAL_GUARD6_SOURCE_BUILD"}});
}
const imports=raw.source.split(/\r?\n/).filter(x=>/^import\s/.test(x)).flatMap(x=>x.replace(/^import\s+/,"").trim().split(/\s+/));
C(l+".literal_imports",imports,row.imports);C(l+".target_imports",imports,row.original_target.imports);
B(l+".ready_imports",imports.every(x=>ready.has(x)||["Lean","Std","Init"].some(v=>x===v||x.startsWith(v+"."))));B(l+".new_module",!ready.has(row.module));ready.add(row.module);
}
C("ready.final_count",ready.size,19);C("ready.added_bytes",d.rows.reduce((n,r)=>n+r.object.bytes,0),2135976);
C("ready.final_bytes",cache.restored_rows.reduce((n,r)=>n+r.object.bytes,0)+d.rows.reduce((n,r)=>n+r.object.bytes,0),25480592);
C("counts.added_audits",d.rows.reduce((n,r)=>n+r.audits.length,0),d.counts.added_source_audits);C("counts.added_types",d.rows.reduce((n,r)=>n+r.imported_public_type_count,0),d.counts.added_public_types);
C("counts.final_audits",d.counts.prior_source_audits+d.counts.added_source_audits,254);C("counts.final_types",d.counts.prior_public_types+d.counts.added_public_types,156);
const s=p.current_helper.raw;
for(const lit of ['dest.open("xb")','dest.chmod(0o444)','not dest.exists()','No ready object replaced','os.fsync(f.fileno())','Original rejected type stdout','historical_qualification_overwritten','RESTORED_GUARD6_CACHE.json','return ready,restored'])B("body_boundary."+lit,s.includes(lit));
B("body.no_execution_call",!/\b(?:invoke|audit_imported_types|subprocess|Popen|urlopen|requests|exec|eval)\s*\(/.test(s));
B("body.no_retry",!/\b(?:retry|sleep)\s*\(/.test(s));
return {schema:"P196_FRONTIER_GUARD7_RESTORATION_STATIC_CHECKS_V1",status:"STATIC_TEXT_AND_AUTHENTICATED_RECORD_COMPARISONS_ONLY",subject:p.current_helper.pin,descriptor:p.descriptor.pin,checks:out,counts:{comparisons:out.length,findings:out.filter(x=>!x.pass).length},findings:out.filter(x=>!x.pass),executed_source:false,binary_fetches:0,original_endpoint_requests:0};
}
