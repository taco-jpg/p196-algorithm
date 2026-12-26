export function assess(I,decode,pin){
 const d=decode(I.original_log),checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),f=d.files;
 const get=p=>{if(!f[p])throw new Error("Missing member "+p);return f[p].text;},j=p=>JSON.parse(get(p)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("whole_original",eq(pin(I.original_log),I.whole_log));ck("decoder443",d.checks===443);ck("exact34_absent43",Object.keys(f).length===34&&Object.keys(d.statuses).length===43);
 ck("footer77",d.footer.members.length===77&&d.footer.status==="ALLOWLIST_EXPORT_FINISHED_NO_ACCEPTANCE_CLAIM");
 for(const[p,v]of Object.entries(f)){const q=pin(v.text);ck("member:"+p,q.bytes===v.bytes&&q.sha256===v.sha256);}
 for(const[p,v]of Object.entries(I.expected_members))ck("expected:"+p,get(p)===v);
 const prep=j("r91-mirrored-physical-four-prepare/preparation.json"),runtime=j("r91-mirrored-physical-four-runtime-receipt.json"),result=j("r91-mirrored-physical-four-run/result.json"),outcome=j("r91-mirrored-physical-four-job-outcomes.json");
 ck("prepared_exact4",prep.status==="EXACT_FOUR_TARGETS_EIGHT_ENDPOINTS_PREPARED_NO_NATIVE"&&eq(prep.modules,I.modules)&&prep.control_sha256===I.control.sha256);
 ck("copied3_files7_no_old_native",prep.copied_old_module_count===3&&prep.copied_old_file_count===7&&prep.native_processes===0&&prep.dependency_compilations===0&&prep.dependency_replays===0);
 ck("runtime_hydrated",runtime.status==="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH");for(const[k,v]of Object.entries(I.runtime))ck("runtime:"+k,runtime[k]===v);
 ck("runtime_no_native",runtime.native_processes_launched===0&&runtime.p196_compilations===0&&runtime.p196_replays===0&&runtime.proof_acceptance_credit===0);
 ck("actual_source_run",result.source_commit===I.candidate&&result.workflow_run===String(I.run));
 ck("first_compile_failed_native1_accepted0",result.status==="FAILED"&&result.failed_module===I.modules[0]&&result.native_processes===1&&result.accepted_modules.length===0);
 ck("job_outcomes",outcome.source_commit===I.candidate&&outcome.workflow_run===String(I.run)&&outcome.workflow_attempt==="1"&&eq(outcome.outcomes,{PREPARE_OUTCOME:"success",RUNTIME_OUTCOME:"success",NATIVE_OUTCOME:"failure"}));
 const dir="r91-mirrored-physical-four-run/modules/00-ElevenFiveFourMirroredNext/evidence/",rec=j(dir+"compile.json"),log=get(dir+"compile.log"),dep=j(dir+"dependency-reuse.json");
 ck("receipt_failure",rec.stage==="compile"&&rec.exit_code===1&&rec.status==="FAIL"&&rec.seconds===12.798420127);
 ck("compile_exact_command",eq(rec.command,[I.compiler,"-DwarningAsError=true","-j1","-o",rec.cwd+"/P196/Direct196Nongrowth/ElevenFiveFourMirroredNext.olean",rec.cwd+"/P196/Direct196Nongrowth/ElevenFiveFourMirroredNext.lean"]));
 ck("limits",rec.LEAN_NUM_THREADS==="1"&&rec.LEAN_PATH===rec.cwd&&eq(rec.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200}));
 ck("source_audit",rec.source_sha256===I.source.sha256&&rec.audit_source_sha256===I.audit.sha256);
 ck("raw_log_and_dependencies",rec.log_sha256===pin(log).sha256&&rec.dependency_reuse_sha256===pin(get(dir+"dependency-reuse.json")).sha256);
 ck("old_dependencies_exact",eq(dep.original_dependencies,I.dependencies)&&dep.accepted_prior_targets.length===0&&dep.dependency_compilations===0&&dep.dependency_replays===0);
 ck("single_original_error",log.split("error:").length===2&&log.includes(":648:6: error: type mismatch")&&log.includes("a k = 3 + 9 * carry a (A - k)")&&log.includes("a k = 3 : Prop"));
 ck("failed_placeholder_no_acceptance",log.includes("sorryAx")&&result.accepted_modules.length===0);
 for(const s of ["replay.json","replay.log","audit.json","audit.log"])ck("first_absent:"+s,d.statuses[dir+s]?.status==="ABSENT");
 for(let n=0;n<4;n++){const name=I.modules[n].split(".").at(-1);for(const s of [".olean",".trace"])ck("absent_object:"+name+s,d.statuses["r91-mirrored-physical-four-run/work/P196/Direct196Nongrowth/"+name+s]?.status==="ABSENT");if(n)for(const s of ["compile","replay","audit"])ck("unattempted:"+name+":"+s,d.statuses["r91-mirrored-physical-four-run/modules/"+String(n).padStart(2,"0")+"-"+name+"/evidence/"+s+".json"]?.status==="ABSENT");}
 return{schema:"p196-root-physical4-r1-original-failure-assessment-v1",status:checks.every(x=>x.pass)?"PASS_FAILURE_CUSTODY_NO_ACCEPTANCE":"FAIL",candidate:I.candidate,run_id:I.run,job_id:I.job,attempt:1,whole_log:I.whole_log,checks,check_count:checks.length,decoder_checks:d.checks,exact_members:34,absent_members:43,compile:rec,compile_log:log,original_result:result,original_outcomes:outcome,runtime,dependencies:dep,native_processes:1,accepted_modules:0,accepted_endpoints:0,original_intake:{log_requests:1,artifact_requests:0,status:"CLOSED"},scope:"Only first compile ran. No replay/audit/object or downstream result accepted. Exporter-native0 is exporter activity. Existing runtime count qualifications remain inherited.",diagnosis:"The failed simplifier rewrite names local gamma while hAPrevious retains the definitionally equal carry expression. A narrow source repair is separate and uncompiled."};
}
