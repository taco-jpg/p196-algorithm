function intakeRecovered(scope){
 const h=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()");
 const r=load("root"+scope+"_actual_receipt"),d=load("root212_decoded_scope"+scope),cf=load("root"+scope+"_controller_files"),spec=load("root212_data_specs")[scope],targets=load("root"+scope+"_exact_target_specs"),target=targets[0],module=target.module,checks=[];
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(scope+" intake: "+name);};
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.permissions===b.permissions;
 const oneBySuffix=(obj,suffix)=>{const rows=Object.entries(obj).filter(([p])=>p.endsWith(suffix));ck("unique protected "+suffix,rows.length===1);return rows[0][1];};
 const parseRecords=tag=>load("root212_data_scope"+scope+"_stdout").split("\n").map(x=>x.replace(/^\uFEFF(?=\d{4}-\d{2}-\d{2}T[^\s]+Z )/,"").replace(/^\d{4}-\d{2}-\d{2}T[^\s]+Z /,"").replace(/\r$/,"")).filter(x=>x.startsWith(tag+" ")).map(x=>JSON.parse(x.slice(tag.length+1)));
 const bs=parseRecords("P196_DATA212_BOUND"),ds=parseRecords("P196_DATA212_DONE");
 ck("complete verified public transport",d.transport_verified===true&&d.component_admission===false);
 ck("one actual recovery binding and completion",bs.length===1&&ds.length===1);
 const b=bs[0],done=ds[0];
 ck("fixed original artifact and run",b.scope===scope&&b.artifact_id===spec.artifact_id&&b.native_run_id===spec.run_id&&b.native_head===spec.head&&b.original_archive.bytes===spec.artifact_bytes&&b.original_archive.sha256===spec.artifact_sha256);
 ck("original runner exact reviewed source",b.original_runner.sha256===spec.runner_sha256&&b.original_runner.git_blob_sha1===h.fingerprint(cf["HOSTED_RUNNER.py"]).git_blob_sha1);
 ck("original private receipt hash retained",b.original_receipt.bytes===d.manifest.original_receipt.bytes&&b.original_receipt.sha256===d.manifest.original_receipt.sha256&&b.original_receipt.git_blob_sha1===d.manifest.original_receipt.git_blob_sha1);
 ck("recovery no native provider or Git mutation",b.native_calls===0&&b.provider_calls===0&&b.git_writes===0&&done.native_calls===0&&done.provider_calls===0&&done.git_writes===0&&done.component_admission===false);
 ck("original native run and commit",r.github.GITHUB_SHA===spec.head&&r.github.GITHUB_RUN_ID===String(spec.run_id)&&r.github.GITHUB_RUN_ATTEMPT==="1"&&r.github.GITHUB_REPOSITORY==="taco-jpg/p196-algorithm"&&r.github.GITHUB_REF_NAME==="p196-custody/f86-v163-recovery");
 const activation=load("root"+scope+"_native_activation")||load("root"+scope+"_activation");
 ck("original exact consumed activation",r.activation_id===activation.activation_id&&eq(r.task,activation.task));
 ck("sole actual accepted prefix",eq(r.target_order,targets.map(t=>t.module))&&eq(r.accepted_modules,[module])&&eq(r.component_verified_prefix,[module]));
 ck("permanent original unknown and canonical flags retained",r.canonical_pool_admission===false&&r.old70705_status==="INTERRUPTED_UNKNOWN"&&r.unknown_historical_remainder==="UNQUANTIFIED"&&r.all_column50_seconds===null);
 ck("final runtime and input integrity",r.runtime_inputs===1476&&r.runtime_inputs_unchanged===true&&eq(r.final_input_integrity_errors,[])&&BigInt(r.terminal_observed_unix_ns)>BigInt(r.runner_started_unix_ns));
 ck("zero provider native repeats",r.provider_reconstruction_attempts===0&&r.accepted_provider_stage_reruns_started===0&&r.accepted_provider_replays_started===0&&r.accepted_source_recompilations_started===0&&r.provider_verification_is_repeated===false);
 const manifestRaw=cf["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"],mh=h.fingerprint(manifestRaw),closure=JSON.parse(manifestRaw);
 ck("exact original closed manifest",eq(r.closed_manifest_pin,[mh.bytes,mh.sha256])&&closure.complete===true&&closure.unresolved.length===0);
 ck("all exact previously accepted providers",r.restored_accepted_objects.length===closure.objects.length&&closure.objects.every(row=>{const rows=r.restored_accepted_objects.filter(x=>x.module===row.module);return rows.length===1&&pin(rows[0],row.expected_object)&&rows[0].git_blob_sha1===row.expected_object.git_blob_sha1&&eq(rows[0].parts,row.parts)&&rows[0].provider_compile_or_replay===false;}));
 const core=r.modules[0],object=d.files.find(x=>x.role==="admitted_leaf_object");
 ck("exact accepted component output counters",core.module===module&&core.accepted===true&&core.status==="PASS_COMPILE_DEFAULT_REPLAY_FULL_LITERAL_AUDIT"&&core.source_query_count===target.source_queries.length&&core.source_query_outputs===target.source_queries.length&&core.full_audit_query_count===target.audit_queries.length&&core.audit_query_outputs===target.audit_queries.length&&core.full_literal_declarations===target.literal_declarations);
 ck("compiled and preserved original object",pin(core.compiled_object,object.identity)&&r.generated_objects_preserved.some(x=>x.module===module&&x.component_accepted===true&&pin(x,object.identity)));
 const leaf=r.stages.filter(x=>x.role==="leaf").slice(0,3);
 ck("three exact original ordered gates",eq(leaf.map(x=>x.kind),["compile","default_replay","full_literal_audit"]));
 const axioms=[];
 for(let i=0;i<leaf.length;i++){
   const s=leaf[i],lf=d.files.find(x=>x.path===s.log.path);
   ck(s.kind+" actual success and bounded execution",s.started===true&&s.returncode===0&&s.status==="PASS"&&s.timed_out===false&&s.measured_cpu_overrun===false&&s.measured_wall_overrun===false&&s.output_limit_exceeded===false);
   ck(s.kind+" actual protected identity",s.protected_unchanged===true&&eq(s.protected_before,s.protected_after));
   ck(s.kind+" complete original saved log",!!lf&&pin(lf.identity,s.log)&&h.fingerprint(lf.body).git_blob_sha1===lf.identity.git_blob_sha1);
   if(i!==1){
     ck(s.kind+" strict Lean invocation",s.command[0].endsWith("/toolchain/bin/lean")&&["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"].every(x=>s.command.includes(x))&&s.command.at(-1)===module+(i===0?"":"Audit")+".lean");
     const expected=i===0?target.source_queries:target.audit_queries;
     const events=[...lf.body.matchAll(/^'([A-Za-z0-9_.]+)' depends on axioms:\s*\[([\s\S]*?)\]|^(P196\.[A-Za-z0-9_.]+)(?=\s|:)/gm)].map(m=>m[1]?{kind:"axioms",name:m[1],axioms:m[2].split(",").map(x=>x.trim()).filter(Boolean)}:{kind:"check",name:m[3]});
     ck(s.kind+" all ordered query outputs",eq(events.map(x=>[x.kind,x.name]),expected)&&s.query_outputs===expected.length&&s.query_status==="PASS_ALL_ORDERED_QUERIES");
     ck(s.kind+" no diagnostic or unproved output",!/(?:sorryAx|\bwarning:|\berror:)/.test(lf.body));
     for(const q of events.filter(x=>x.kind==="axioms")){ck("allowed actual axioms "+q.name,q.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));axioms.push(q);}
   }else{
     ck("official default same-object replay",s.command.length===2&&s.command[0].endsWith("/checker/.lake/build/bin/lean4checker")&&s.command[1]===module&&s.query_status==="NOT_EVALUATED"&&lf.body==="");
   }
   if(i>0)ck(s.kind+" same compiled object",pin(oneBySuffix(s.protected_before,"/objects/"+module+".olean"),object.identity)&&pin(oneBySuffix(s.protected_after,"/objects/"+module+".olean"),object.identity));
 }
 for(const[k,suffix,p]of[["source",".lean",target.source_pin],["full audit","Audit.lean",target.audit_pin]]){
  const raw=cf["source/"+module+suffix+".txt"];const fp=h.fingerprint(raw),actual=oneBySuffix(leaf[0].protected_before,"/source/"+module+suffix);
  ck("exact reviewed "+k+" read-only native input",fp.bytes===p[0]&&fp.sha256===p[1]&&actual.bytes===p[0]&&actual.sha256===p[1]&&actual.permissions===292);
 }
 const ns=BigInt(r.current_runner_charge_ns);const sec=ns/1000000000n+"."+String(ns%1000000000n).padStart(9,"0");
 ck("actual positive whole-wrapper charge",ns>0n&&sec===r.current_runner_charge_seconds);
 if(scope==="206"){
   const failure=r.stages.filter(x=>x.role==="leaf")[3],extra=parseRecords("P196_DATA212_EXTRA");
   ck("Four remains failed and unadmitted",r.status==="FAILED_PARTIAL_1_ADMITTED"&&r.modules[1].accepted===false&&failure.kind==="compile"&&failure.returncode===1&&failure.stage_elapsed_seconds==="5.933823057");
   ck("exact failed Four raw log recovered",extra.length===1&&extra[0].path===spec.extra_public_log.path&&extra[0].sha256===spec.extra_public_log.sha256&&extra[0].git_blob_sha1===spec.extra_public_log.git_blob_sha1);
   const from64=eval("("+load("root199_base64_decode_code")+")"),raw=from64(extra[0].base64),body=decodeURIComponent(Array.from(raw,b=>"%"+b.toString(16).padStart(2,"0")).join(""));
   ck("full failed Four log byte identity",h.fingerprint(body).sha256===failure.log.sha256&&h.fingerprint(body).git_blob_sha1===spec.extra_public_log.git_blob_sha1&&body===load("root212_extra_expected_log_raw")&&body===load("root206_actual_four_failure_log_excerpt_raw")+"\n");
   store("root206_actual_four_failure_log_raw",body);
 }else ck("original complete success status",r.status===(scope==="207"?"PASS_SOLE_REPAIRED_CORE":"PASS_SINGLE_NEW_CORE"));
 const result={schema:"p196-root-recovered-original-component-intake-v1",scope,component_status:"ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT",module,p196_status:"UNRESOLVED",native:{run_id:spec.run_id,head:spec.head,job_id:spec.job_id,artifact_id:spec.artifact_id},recovery:{data_run_id:52480094929,data_commit:"686b96ec83b40b2880b1dfe217e3715ceb1d3957",bound:b,done,transport_bundle:d.bundle_id,transport_consumer:h.fingerprint(load("root516_public_transport_decoder_code")),complete_manifest:d.manifest,original_gates_not_rerun:true},root_independent_checks:checks,actual_axioms:axioms,actual_generated_object:object.identity,actual_gate_commands:leaf.map(x=>({kind:x.kind,command:x.command,seconds:x.stage_elapsed_seconds,returncode:x.returncode})),original_receipt_status:r.status,original_receipt_canonical_pool_admission:r.canonical_pool_admission,exact_source:target.source_git_sha1,exact_audit:target.audit_git_sha1,full_literal_declarations:target.literal_declarations,source_review_authority_reused:true,cost:{actual_whole_wrapper_seconds:r.current_runner_charge_seconds,leaf_seconds_included_not_added_again:true,recovery_transport_seconds:done.transport_elapsed_seconds,recovery_transport_not_native_charge:true,total_seconds:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED"},scope_qualification:scope==="206"?"Accept only Positive prefix; Four failed source/log/cost retained without acceptance. No global P196 conclusion.":"Accept only the conditional SAME-ancestor core with all original hypotheses; no global P196 conclusion."};
 store("root"+scope+"_root_component_admission",result);store("root"+scope+"_root_intake_checks",checks);
 return {scope,checks:checks.length,passed:checks.filter(x=>x.pass).length,module,object:object.identity,charge:r.current_runner_charge_seconds};
}
