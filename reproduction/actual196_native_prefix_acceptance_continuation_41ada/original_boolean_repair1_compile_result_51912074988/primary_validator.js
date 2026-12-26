function validatePrefixBooleanRepair1Original(i,H){
 const checks=[];const ck=(name,ok)=>checks.push({name,ok:!!ok});
 const r=i.receipt,q=i.report,p=i.plan,f=Object.fromEntries(i.records.filter(x=>x.status==="EXACT_RAW_BYTES").map(x=>[x.role,x]));
 ck("exact activation",i.binding.source_commit==="78584d20891169a7fb6abbf678b268a78e1b10b3"&&q.source_commit===i.binding.source_commit);
 ck("exact new original run",i.binding.run_id===51912074988&&i.binding.job_id===160499444891&&i.binding.attempt===1&&q.run_id===i.binding.run_id&&q.run_attempt===1);
 ck("module",r.module===p.module&&q.module===p.module);
 ck("source bytes",H(i.source)===p.source_sha256&&r.source_sha256===p.source_sha256&&f.compiler_stage_source_snapshot.sha256===p.source_sha256);
 ck("source length",unescape(encodeURIComponent(i.source)).length===17533);
 ck("no placeholder declarations",!/(^|\s)(sorry|admit|axiom)\b/m.test(i.source));
 ck("actual compiler success",r.status==="COMPILER_SUCCESS"&&r.returncode===0);
 ck("reviewed compiler",r.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 ck("unchanged limits",r.timeout_seconds===60&&r.virtual_memory_limit_bytes===8589934592);
 ck("strict options",r.command.includes("-j1")&&r.command.includes("-s262144")&&r.command.includes("-DwarningAsError=true"));
 ck("new source and output command",r.command[r.command.length-1].endsWith("/"+p.module.replaceAll(".","/")+".lean")&&r.command[r.command.indexOf("-o")+1]===r.stage_path+"/module.olean");
 ck("not official replay",r.official_replay===false&&r.old_import_build===false);
 ck("compiler log hash",H(i.compiler_log)===r.compiler_log_sha256&&r.compiler_log_sha256===f.compiler_stage_log.sha256);
 ck("compiled receipt hash",q.compile_receipt_sha256===f.compiler_stage_receipt.sha256);
 ck("object exact",r.object_sha256===f.compiler_stage_object.sha256&&r.object_bytes===f.compiler_stage_object.bytes&&q.object_sha256===r.object_sha256&&q.object_bytes===r.object_bytes);
 ck("72 before/after protections",Object.keys(r.protected_inputs_before).length===72&&Object.keys(r.protected_inputs_after).length===72);
 for(const [path,sha]of Object.entries(r.protected_inputs_before))ck("unchanged:"+path,r.protected_inputs_after[path]===sha);
 ck("71 reviewed protected inputs",i.execution_inputs.protected_files.length===71);
 for(const x of i.execution_inputs.protected_files){ck("reviewed before:"+x.path,r.protected_inputs_before[x.path]===x.sha256);ck("reviewed after:"+x.path,r.protected_inputs_after[x.path]===x.sha256);}
 ck("new target source protection",r.protected_inputs_before[r.command[r.command.length-1]]===p.source_sha256&&r.protected_inputs_after[r.command[r.command.length-1]]===p.source_sha256);ck("reviewed helper receipt",r.harness_sha256===p.harness_sha256&&q.harness_sha256===p.harness_sha256);
 ck("protection declarations",r.protected_inputs_unchanged===true&&q.old_inputs_unchanged===true&&q.original_protected_paths===71&&q.actual_compile_protection_entries===72);
 ck("30 accepted imports",i.inventory.modules.length===30&&q.accepted_dependencies===30);
 ck("31 closure",Object.keys(q.complete_closure).length===31);
 for(const m of i.inventory.modules){const a=q.complete_closure[m.module];ck("accepted source:"+m.module,a?.source===m.source_sha256);ck("accepted object:"+m.module,a?.object===m.object_sha256);}
 ck("new closure pair",q.complete_closure[p.module]?.source===p.source_sha256&&q.complete_closure[p.module]?.object===r.object_sha256);
 for(const k of ["old_import_compiles","old_proof_replays","official_replays","fresh_imported_axiom_audits"])ck("zero "+k,q[k]===0);
 ck("exact one new compile",q.new_target_compilations===1&&q.compile_helper_invocations===1);
 ck("strict status only",q.status==="COMPILED_ONLY_OFFICIAL_PENDING"&&q.full_kernel_acceptance===false&&q.P196==="UNRESOLVED");
 ck("genuine source installation",i.installation.prepared_commit==="8d98c21d98741b580214e18fac0e1abb861e293c"&&i.installation.source_sha256===p.source_sha256);
 ck("source unchanged installed",i.installation.old_protected_inputs_unchanged===true&&i.installation.old_protected_rows===71);
 const audits=[...i.compiler_log.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)].map(m=>({name:m[1],axioms:m[2].split(",").map(s=>s.trim()).filter(Boolean)}));
 ck("four printed endpoint audits",audits.length===4&&p.endpoints.length===4);
 for(const e of p.endpoints){const a=audits.find(x=>x.name===e);ck("exact printed endpoint:"+e,!!a);ck("standard axioms:"+e,a?.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));}
 ck("no sorryAx or compiler error",!i.compiler_log.includes("sorryAx")&&!i.compiler_log.includes("error:"));
 ck("exact once-only original log",i.binding.original_log_requests===1&&i.binding.original_artifact_reads===0);
 return{schema:"p196-prefix-boolean-repair1-primary-original-compile-validation-v1",all_checks_pass:checks.every(x=>x.ok),check_count:checks.length,checks,axioms_printed_during_compilation:audits,official_kernel_acceptance:false,independent_strict_acceptance:false,subject_calls:0,compiler_calls:0,original_log_reads:0,decoder_invocations:0,P196:"UNRESOLVED"};
}