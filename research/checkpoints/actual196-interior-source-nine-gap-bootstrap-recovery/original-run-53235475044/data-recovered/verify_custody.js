function verifyOriginal532354(files,H,targets) {
const checks=[];function check(name,ok){checks.push({name,passed:!!ok});}
const parse=p=>JSON.parse(files[p].content);const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const receipt=parse("public/LEAN_VERIFICATION.redacted.json"),index=parse("ORIGINAL_MEMBER_INDEX.json"),result=parse("RECOVERY_RESULT.json"),redaction=parse("REDACTION_BINDING.json");
check("exact24publicfiles",Object.keys(files).length===24);
for(const [path,x]of Object.entries(files)){const p=H(x.content);check("wholepin:"+path,["bytes","sha256","git_blob"].every(k=>p[k]===x.pin[k]));}
check("dataresult",result.status==="PASS_ORIGINAL_DATA_RECOVERY_NOT_NATIVE_ACCEPTANCE");
for(const k of ["native_invocations","provider_invocations","original_job_log_requests","repository_mutations","source_claim_mutations","automatic_retries"])check("zero:"+k,result[k]===0);
check("onearchive",result.archive_api_requests===1&&result.signed_delivery_requests===1);
check("originalidentity",receipt.github.GITHUB_RUN_ID==="53235475044"&&receipt.github.GITHUB_RUN_ATTEMPT==="1"&&receipt.github.GITHUB_SHA==="94c83cbd2615b0862912be55a583f82040a11a7b");
check("literalpartialstatus",receipt.status==="FAILED_PARTIAL_1_ADMITTED"&&receipt.canonical_pool_admission===false);
check("onlyInteriorreported",equal(receipt.accepted_modules,[targets[0].module])&&equal(receipt.component_verified_prefix,[targets[0].module]));
check("runtimeintegrity",receipt.runtime_inputs_unchanged===true&&equal(receipt.final_input_integrity_errors,[]));
check("original201objects",receipt.restored_accepted_objects.length===201&&receipt.restored_accepted_sources.length===201);
for(const k of ["provider_reconstruction_attempts","accepted_provider_stage_reruns_started","accepted_source_recompilations_started","accepted_provider_replays_started"])check("noacceptedrepeat:"+k,receipt[k]===0);
check("counts",receipt.p196_verification_subprocesses_started===4&&receipt.controlled_subprocesses_started===7&&receipt.stages.length===7);
for(const s of receipt.stages){
check("preserved:"+s.label,s.protected_unchanged===true);
const p="resources/"+s.label+".json";check("resource:"+s.label,equal(parse(p),s));
const lp="logs/"+s.label+".log";const log=files[lp];check("log:"+s.label,log&&log.pin.bytes===s.log.bytes&&log.pin.sha256===s.log.sha256);
if(s.label.startsWith("setup")||s.label.startsWith("01_"))check("pass:"+s.label,s.started===true&&s.status==="PASS"&&s.returncode===0&&!s.timed_out&&!s.output_limit_exceeded&&!s.measured_cpu_overrun&&!s.measured_wall_overrun);
}
const stages=receipt.stages.slice(3,6);
check("Interiorstageorder",equal(stages.map(s=>s.kind),["compile","default_replay","full_literal_audit"]));
check("officialdefaultreplay",stages[1].command.length===2&&stages[1].command[0].endsWith("/lean4checker")&&stages[1].command[1]===targets[0].module);
for(const s of [stages[0],stages[2]])check("strictoptions:"+s.kind,["-j1","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"].every(x=>s.command.includes(x)));
check("allqueries",stages[0].query_status==="PASS_ALL_ORDERED_QUERIES"&&stages[0].query_outputs===3&&stages[2].query_status==="PASS_ALL_ORDERED_QUERIES"&&stages[2].query_outputs===154);
const m=receipt.modules[0];check("Interiorcomplete",m.accepted===true&&m.status==="PASS_COMPILE_DEFAULT_REPLAY_FULL_LITERAL_AUDIT"&&m.full_literal_declarations===115&&m.audit_query_outputs===154);
const ob=index.files.find(x=>x.path==="objects/P196/Direct196Nongrowth/ThreeEntryElevenReturnInterior.olean");
check("originalobject",ob&&ob.bytes===7816768&&ob.sha256==="e22f5809a07221776ae91ad698b296a9b7b989d034a83849e869568038b0aa74"&&ob.git_blob==="1438fec16e0140d66d1d474656f121303f681b5e"&&ob.sha256===m.compiled_object.sha256&&ob.bytes===m.compiled_object.bytes);
for(const t of targets)for(const role of ["source","audit"]){
const path="source/"+t.module+(role==="source"?".lean":"Audit.lean"),actual=index.files.find(x=>x.path===path),expected=t[role+"_pin"];
check("selected:"+path,actual&&["bytes","sha256","git_blob"].every(k=>actual[k]===expected[k]));
}
for(const kind of ["compile","full_literal_audit"]){
const content=files["logs/01_P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior_"+kind+".log"].content;
check("noerror:"+kind,!/\berror:|\bsorryAx\b|\bLean\.ofReduceBool\b|\bLean\.trustCompiler\b/.test(content));
for(const m of content.matchAll(/depends on axioms:\s*\[([^\]]*)\]/g))check("axioms:"+kind+":"+m.index,m[1].split(",").map(x=>x.trim()).filter(Boolean).every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
}
check("Gapfailed",receipt.modules[1].accepted===false&&receipt.stages[6].returncode===1&&receipt.stages[6].status==="FAILED_ACTUAL_STAGE");
const gap=files["logs/02_P196.Actual196NongrowthAdjacency.SourceNineFourthGap_compile.log"].content;
check("exactGapdiagnostic",gap.includes(":65:24: error: unexpected syntax")&&gap.includes("@original_return_growing_row")&&gap.includes(":67:10: error: no goals to be solved"));
check("charge",receipt.current_runner_charge_ns===139934670739&&receipt.fresh_pair_cumulative_charge_ns===492462930320&&receipt.cumulative_budget_usage_ns===612462930320&&receipt.fresh_pair_remaining_ns===137537069680);
check("chargearithmetic",352528259581+139934670739===492462930320&&750000000000-492462930320-120000000000===137537069680);
check("unknownreserve",receipt.unmeasured_bootstrap_reserve_ns===120000000000&&receipt.bootstrap_unknown_actual_cost_ns===null);
check("lowerboundliteral",receipt.all_column50_known_lower_bound_seconds==="19910.28935811599273839986");
check("redactions",redaction.other_receipt_bytes_literal===true&&redaction.transformations.length===18&&redaction.transformations.reduce((n,x)=>n+x.redactions.length,0)===1);
check("noarchiveexecution",index.archive_contents_executed===false&&index.binary_objects_exported_to_log===false);
return{schema:"p196-root95-original532354-custody-verification-v1",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,qualification:"Read-only checks of exact exported data. Epoch nanoseconds are retained in raw files and never reserialized. No mathematical result is inferred from DATA execution; Interior acceptance relies on the original three successful native stages and the exact source, audit, object and provider bindings. Failed Gap remains unaccepted."};
}
