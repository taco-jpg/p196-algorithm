"use strict";
function verifyOriginal18SixRetry329(input,U) {
 const checks=[],check=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,status:"PASS"});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob||r.computed_git_blob});
 const body=ref=>{if(!input.pool[ref])throw Error("Missing body "+ref);return input.pool[ref].body;};
 const record=ref=>input.pool[ref].record;
 for(const [ref,row] of Object.entries(input.pool))check("whole-pool:"+ref,eq(pin(U.rawIdentity(U.utf8Encode(row.body,U.LIMITS.logical_record_bytes))),row.record)&&row.record.git_blob===ref);
 check("literal-established-byte-utility",input.utility.identity.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa"&&eq(pin(U.rawIdentity(U.utf8Encode(input.utility.raw,U.LIMITS.logical_record_bytes))),pin(input.utility.identity)));
 check("complete-forty-one-file-runtime",input.runtime_files.length===41&&new Set(input.runtime_files.map(r=>r.path)).size===41&&input.read_paths.length===40);
 check("six-complete-pairs",input.pairs.length===6);
 let stages=0;
 for(const p of input.pairs){
  const old=body(p.before_ref),next=body(p.after_ref);let forward=old,reverse=next;
  if(p.method==="positioned_text"){
   for(const s of p.stages){
    check("span:"+p.path+":"+s.name,forward.slice(s.offset_utf16,s.offset_utf16+s.before.length)===s.before&&forward.indexOf(s.before)===s.offset_utf16&&forward.indexOf(s.before,s.offset_utf16+1)<0&&s.occurrences===1);
    forward=forward.slice(0,s.offset_utf16)+s.after+forward.slice(s.offset_utf16+s.before.length);
   }
   for(const s of [...p.stages].reverse()){if(reverse.slice(s.offset_utf16,s.offset_utf16+s.after.length)!==s.after)throw Error("Reverse span");reverse=reverse.slice(0,s.offset_utf16)+s.before+reverse.slice(s.offset_utf16+s.after.length);}
  } else if(p.method==="ordered_json_projection"){
   const apply=(raw,rev)=>{
    const obj=JSON.parse(raw);
    for(const s of rev?[...p.stages].reverse():p.stages){
     let loc=obj;for(const k of s.path.slice(0,-1))loc=loc[k];
     const k=s.path[s.path.length-1],present=rev?s.after_present:s.before_present,expected=rev?s.after:s.before;
     if(Object.prototype.hasOwnProperty.call(loc,k)!==present||(present&&!eq(loc[k],expected)))throw Error("JSON span "+s.path.join("/"));
     const result=rev?s.before:s.after,resultPresent=rev?s.before_present:s.after_present;
     if(resultPresent)loc[k]=JSON.parse(JSON.stringify(result));else delete loc[k];
    }
    return JSON.stringify(obj,null,2)+"\n";
   };
   forward=apply(old,false);reverse=apply(next,true);
  } else if(p.method==="complete_creation"){
   check("empty-creation:"+p.path,old===""&&p.stages.length===1&&p.stages[0].after_ref===p.after_ref);forward=body(p.stages[0].after_ref);reverse="";
  } else throw Error("Unexpected inverse method");
  check("forward:"+p.path,forward===next);check("inverse:"+p.path,reverse===old);stages+=p.stages.length;
 }
 check("thirty-one-stages",stages===31);
 const C=body(input.pairs[0].after_ref),oldC=body(input.pairs[0].before_ref);
 const S=JSON.parse(body(input.pairs[1].after_ref)),oldS=JSON.parse(body(input.pairs[1].before_ref));
 const B=JSON.parse(body(input.pairs[2].after_ref)),oldB=JSON.parse(body(input.pairs[2].before_ref));
 const engine=body(input.original_engine_ref);
 check("literal-six-eight-114",S.targets.length===6&&eq(S.targets.map(t=>t.full_statements.map(x=>x.explicit_arguments)),[[18],[18],[18],[0,6,18],[18],[18]])&&S.targets.reduce((n,t)=>n+t.full_statements.reduce((m,x)=>m+x.explicit_arguments,0),0)===114);
 check("unchanged-counts",eq(S.counts,oldS.counts)&&S.counts.native_stages===18&&S.counts.final_context_objects===34&&S.counts.final_context_files===89&&S.counts.retained_parent_objects===28&&S.counts.retained_parent_context_files===71);
 check("unchanged-resource-ceilings",eq(S.limits,oldS.limits)&&S.limits.overall_wall_seconds===1800&&S.limits.overall_cpu_seconds===1800&&S.limits.one_cpu===true);
 for(const f of ["runtime","allowed_axioms","helpers","accepted_suppliers_manifest","accepted_suppliers_helper","merged_parent_objects","merged_parent_context","parent_context","admitted_parent","parent_contract","duplicate_audit_observation","paths","preparation_limits","exporter_limits"])
  check("unchanged-boundary:"+f,eq(S[f],oldS[f]));
 check("only-first-source",eq(S.targets.slice(1),oldS.targets.slice(1))&&S.targets[0].source.git_blob==="a63f57e5fe6cc91504f798c7355f8694eda0cbcc");
 const firstOld=JSON.parse(JSON.stringify(oldS.targets[0])),firstNew=JSON.parse(JSON.stringify(S.targets[0]));
 for(const o of [firstOld,firstNew]){delete o.source;delete o.bytes;delete o.sha256;delete o.git_blob;}
 check("first-full-type-and-audit-literal",eq(firstOld,firstNew)&&S.targets[0].audit.git_blob==="f10b110e03dd714ed923dbb10030ff052b52de32");
 for(let i=0;i<input.targets.length;i++){
  const t=S.targets[i],r=input.targets[i],src=body(r.source_ref),audit=body(r.execution_audit_ref);
  check("source:"+i,r.module===t.module&&eq(record(r.source_ref),pin(t.source)));
  check("execution-audit:"+i,eq(record(r.execution_audit_ref),pin(t.audit))&&eq(t.audit,oldS.targets[i].audit));
  if(i===0)check("unchanged-full18-literal-header",src.includes(t.full_statements[0].public_header+" "+t.full_statements[0].header_delimiter)&&audit.includes(t.full_statements[0].full_header+t.full_statements[0].header_delimiter));
 }
 check("only-observed-parser-repair",input.pairs[3].stages.length===1&&input.pairs[3].stages[0].before==="  rw [hFirstFive] at exitAlphaBound exitBetaBound exitGammaBound\n    exitQLow6 exitPValue exitDValue"&&input.pairs[3].stages[0].after==="  rw [hFirstFive] at exitAlphaBound exitBetaBound exitGammaBound exitQLow6 exitPValue exitDValue"&&input.repair_peer==="13d659f2441f71edab79fec8e8cf425c47994ac1");

 const allowedScopeChanges=new Set(["targets","dependency_closure","fixed_input_files","qualification","historical_source_overlays","retry_history","retry_budget"]);
 check("scope-change-boundary",Object.keys(S).every(k=>allowedScopeChanges.has(k)||eq(S[k],oldS[k])));
 const fixedOld=JSON.parse(JSON.stringify(oldS.fixed_input_files));fixedOld[0].record=pin(S.targets[0].source);
 check("only-two-new-cost-inputs",S.fixed_input_files.length===oldS.fixed_input_files.length+2&&eq(S.fixed_input_files.slice(0,-2),fixedOld));
 check("unchanged-other-dependency-rows",S.dependency_closure.length===oldS.dependency_closure.length&&S.dependency_closure.every((r,i)=>r.module===S.targets[0].module?eq(r.source,pin(S.targets[0].source)):eq(r,oldS.dependency_closure[i])));
 const prior=S.retry_history,budget=S.retry_budget,execution={source_commit:"114d08b66637d5d0f42ee8353f6833661685bcc0",base_commit:"6339f47241600689cc70199f301f1a877559ec0f",run_id:52058608667,job_id:160966143604,attempt:1};
 check("exact-prior-execution",eq(prior.execution,execution));
 const attempt=U.parseLosslessJSON(body(input.pairs[4].after_ref)).value,process=U.parseLosslessJSON(body(input.pairs[5].after_ref)).value;
 check("genuine-raw-prior-pins",eq(record(input.pairs[4].after_ref),pin(prior.raw_attempt))&&eq(record(input.pairs[5].after_ref),pin(prior.raw_process))&&prior.raw_attempt.git_blob==="0f85ee7bb991ee7c7ec43cc7f2bf88beb71d65f8"&&prior.raw_process.git_blob==="0ea079c6de617d3ceb0d25b50d71b95f421a3752");
 check("genuine-failed-first-stage",Object.entries(execution).every(([k,v])=>attempt[k]===v)&&attempt.last_started_stage==="01-compile"&&attempt.completed_stage_records.length===1&&attempt.completed_stage_records[0].status==="FAILED"&&process.returncode===1&&process.timed_out===false);
 check("no-original-fresh-acceptance",eq(attempt.accepted_fresh_modules,{})&&eq(attempt.present_fresh_objects,{})&&attempt.canonical_ledger_written===false&&attempt.retained_prefix_native_runs===0);
 const num=x=>typeof x==="object"&&x!==null&&typeof x.source==="string"?x.source:String(x);
 check("exact-decimal-observations",num(process.elapsed_seconds)==="55.48592160499999"&&num(process.aggregate_wall_seconds)==="75.519169449"&&num(attempt.aggregate_native_wall_seconds)==="75.52999188999999"&&num(process.cpu_remaining_seconds)==="1799.955909");
 check("declared-costs-match-genuine-raw",eq(prior.exact_observed_decimal_literals,{compile_elapsed_seconds:num(process.elapsed_seconds),process_aggregate_wall_seconds:num(process.aggregate_wall_seconds),attempt_aggregate_wall_seconds:num(attempt.aggregate_native_wall_seconds),before_compile_cpu_remaining_seconds:num(process.cpu_remaining_seconds)}));
 check("missing-completed-cpu-stays-unknown",prior.completed_child_cpu_seconds===null&&!("cpu_elapsed_seconds" in process)&&!("completed_cpu_seconds" in process)&&budget.prior_cpu_is_measured===false);
 check("genuine-one-cpu-bound",process.cpu_affinity.length===1&&engine.includes("os.sched_setaffinity(0, {self.cpu})")&&engine.includes("self.cpu_start = resource.getrusage(resource.RUSAGE_CHILDREN)"));
 check("conservative-seventy-six-charge",eq(budget.aggregate_debit,{wall_seconds:76,cpu_seconds:76})&&eq(budget.original_aggregate_caps,{wall_seconds:1800,cpu_seconds:1800})&&budget.current_and_prior_share_original_caps===true&&budget.no_reset_between_stages===true);
 const wall=prior.exact_observed_decimal_literals.attempt_aggregate_wall_seconds.split("."),scale=10n**BigInt(wall[1].length),scaled=BigInt(wall[0])*scale+BigInt(wall[1]);
 check("exact-integer-ceiling-not-rounded-measurement",scaled>75n*scale&&scaled<76n*scale&&(scaled+scale-1n)/scale===76n);
 check("no-prior-stage-object-admission",budget.failed_objects_admitted===0&&prior.original_outcome.accepted_fresh_modules===0&&prior.original_outcome.present_fresh_objects===0&&prior.original_outcome.stage_receipt_process===null&&prior.original_outcome.stage_receipt_context_after===null);
 check("lossless-runtime-prior-parsing",C.includes("from decimal import Decimal\n")&&C.includes("json.loads(raw, parse_float=Decimal)")&&C.includes('g.read_pinned(HERE, row["path"], row, row["bytes"], self.protected_inputs)'));
 check("prior-receipts-preserved",C.includes('g.write_new(self.evidence / "prior-original329" / Path(row["path"]).name, raw, True)')&&C.includes('"original_attempt_record": pin(prior["raw_attempt"])')&&C.includes('"original_process_record": pin(prior["raw_process"])'));
 check("authenticate-before-restoration-native",C.includes("    def prepare(self):\n        self.validate_prior_cost()\n        s, paths, parent ="));
 check("same-remaining-clock-no-stage-reset",C.includes("wall, cpu = super().remaining()")&&C.includes('wall -= debit["wall_seconds"]')&&C.includes('cpu -= debit["cpu_seconds"]')&&C.includes('require(wall > 0, "Original329 plus current attempt exhausted the original wall ceiling")'));
 check("engine-stages-use-overridden-budget",engine.includes("    def stage(self, number, kind, row, classification):\n        self.remaining()")&&engine.includes('self.limits["overall_wall_seconds"] - (time.monotonic() - self.started)')&&engine.includes('resource.getrusage(resource.RUSAGE_CHILDREN)'));
 check("fresh-cpu-measured-only",C.includes("used = g.resource.getrusage(g.resource.RUSAGE_CHILDREN)")&&C.includes('"prior_completed_child_cpu_seconds": None')&&C.includes('"current_measured_child_cpu_seconds": current_cpu')&&C.includes('"cumulative_charged_cpu_seconds": debit["cpu_seconds"] + current_cpu'));
 check("success-and-failure-report-cumulative-cost",(C.match(/"retry_cumulative_costs": self.retry_cost_record\(\)/g)||[]).length===2&&(C.match(/"prior_original329_cost_validation": self.prior_cost_validation/g)||[]).length===2);
 const stageBlock=c=>c.slice(c.indexOf("    def stage("),c.indexOf("\n    def run(",c.indexOf("    def stage(")));
 check("literal-fifteen-adapter",stageBlock(C)===stageBlock(oldC)&&stageBlock(C).includes("duplicate_print_observations"));
 check("binding-only-controller-and-scope-pins",Object.keys(B).every(k=>["controller_record","scope_record"].includes(k)||eq(B[k],oldB[k]))&&eq(B.controller_record,record(input.pairs[0].after_ref))&&eq(B.scope_record,record(input.pairs[1].after_ref)));
 check("all-future-execution-identities-null",["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody"].every(k=>B[k]===null)&&["future_carrier","future_base","future_source","future_run","future_job"].every(k=>prior[k]===null));
 check("future-scope-remains-unbound",S.future_compact_authority===null&&S.future_current_execution===null&&budget.future_execution_unbound===true&&B.state==="INACTIVE_SOURCE_ONLY_SIX_SOURCES_CURRENT_EXECUTION_UNBOUND");
 check("no-provider-native-ref-or-old-suite-action",input.provider_requests===0&&input.native_actions===0&&input.ref_actions===0&&input.unchanged_existing_suites_reexecuted===0);
 return {schema:"p196-original18-six-retry329-focused-author-checks-v1",status:"PASS_SOURCE_ONLY",check_count:checks.length,checks,scope:{modules:6,endpoints:8,explicit_arguments:114,stages:18,retained_objects:28,retained_files:71,initial_files:83,final_objects:34,final_files:89},selected:{controller:record(input.pairs[0].after_ref),scope:record(input.pairs[1].after_ref),inactive_binding:record(input.pairs[2].after_ref),first_source:record(input.pairs[3].after_ref)},prior_costs:{exact_observed:prior.exact_observed_decimal_literals,completed_child_cpu_seconds:null,conservative_debit:budget.aggregate_debit,unchanged_caps:budget.original_aggregate_caps},inverse:{full_pairs:6,stages},qualification:"Pure JS source/delta/cost checks. Original329 failed without fresh acceptance. CPU76 is a conservative one-CPU wall bound, not an observed CPU time. Only the first mathematical source has the observed one-line parser repair. No Python/AST/native/provider/ref execution or old component-suite rerun."};
}
