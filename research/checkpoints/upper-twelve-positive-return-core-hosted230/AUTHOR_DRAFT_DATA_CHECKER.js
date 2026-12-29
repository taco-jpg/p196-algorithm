function verifyDisabled230Draft(files,H,applyJsonDelta){
 const checks=[]; const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
 function fp(raw,p){const a=H.fingerprint(raw);return a.bytes===p.bytes&&a.sha256===p.sha256&&a.git_blob_sha1===p.git_blob_sha1;}
 const target=JSON.parse(files["TARGET.json"]),scope=JSON.parse(files["SCOPE.json"]);
 const plan=JSON.parse(files["PROVIDER_PLAN_PENDING_ACTUAL228.json"]);
 const inv=JSON.parse(files["QUERY_INVENTORY.json"]),account=JSON.parse(files["CURRENT_ACCOUNTING_OBSERVATION.json"]);
 const a=JSON.parse(files["draft/ACTIVATION.TEMPLATE.json"]),inputs=JSON.parse(files["draft/INPUT_BINDINGS.json"]);
 const runner=files["draft/HOSTED_RUNNER.py"],workflow=files["draft/HOSTED_WORKFLOW.yml.txt"];
 const beforeR=files["reference/baseline228r1/HOSTED_RUNNER.py"],beforeW=files["transport02/candidate/current/HOSTED_WORKFLOW.yml.txt"];
 const d=JSON.parse(files["EXACT_SCOPE_DELTA.json"]),md=JSON.parse(files["EXACT_METADATA_DELTA.json"]);
 const finish=JSON.parse(files["FINALIZATION_REQUIREMENTS.json"]);
 const source=files["source/OneEightLow111UpperTwelvePositiveReturn.lean"],audit=files["source/OneEightLow111UpperTwelvePositiveReturnAudit.lean"];
 for(const [label,raw,p] of [["source",source,inv.source],["audit",audit,inv.full_audit],
 ["source-peer",files["source_authority/INDEPENDENT_SOURCE_REVIEW.json"],inv.source_peer],
 ["runner",runner,inputs.pins.draft_runner],["workflow",workflow,inputs.pins.draft_workflow],
 ["activation",files["draft/ACTIVATION.TEMPLATE.json"],inputs.pins.draft_activation]])ck("whole-pin-"+label,fp(raw,p));
 function applyGroups(raw,groups,reverse,label){
  let t=raw;for(const g of reverse?[...groups].reverse():groups){const old=reverse?g.new:g.old,next=reverse?g.old:g.new;
   const n=t.split(old).length-1;ck(label+"-"+g.id,n===g.occurrences,{occurrences:n,expected:g.occurrences});
   if(n!==g.occurrences)throw Error("delta occurrence "+g.id);t=t.split(old).join(next);
  }return t;
 }
 ck("runner-forward-exact",applyGroups(beforeR,d.runner.groups,false,"runner-forward")===runner);
 ck("runner-inverse-exact",applyGroups(runner,d.runner.groups,true,"runner-inverse")===beforeR);
 ck("workflow-forward-exact",applyGroups(beforeW,d.workflow.groups,false,"workflow-forward")===workflow);
 ck("workflow-inverse-exact",applyGroups(workflow,d.workflow.groups,true,"workflow-inverse")===beforeW);
 ck("scope-group-counts",d.runner.groups.length===16&&d.workflow.groups.length===7);
 for(const [label,before,after,delta] of [
  ["activation",files["transport02/candidate/current/ACTIVATION.TEMPLATE.json"],files["draft/ACTIVATION.TEMPLATE.json"],md.activation],
  ["inputs",files["transport02/candidate/current/INPUT_BINDINGS.json"],files["draft/INPUT_BINDINGS.json"],md.inputs]]){
  ck(label+"-metadata-forward",applyJsonDelta(before,delta,false)===after);
  ck(label+"-metadata-inverse",applyJsonDelta(after,delta,true)===before);
 }
 const targetStart=runner.indexOf("TARGETS = ")+10,targetEnd=runner.indexOf("\nSTANDARD_PINS = ",targetStart);
 ck("runner-target-complete",same(JSON.parse(runner.slice(targetStart,targetEnd)),[target]));
 ck("input-target-complete",same(inputs.ordered_targets,[target]));
 ck("activation-target-complete",same(a.target_order,[target.module])&&a.maximum_new_targets===1);
 ck("sole-source-import",same(source.split("\n").filter(x=>x.startsWith("import ")),["import OneEightLow111SmallSurvivorSuccessor"]));
 ck("sole-audit-import",same(audit.split("\n").filter(x=>x.startsWith("import ")),["import OneEightLow111UpperTwelvePositiveReturn"]));
 ck("source-exact-ordered-commands",same(source.split("\n").filter(x=>/^#(?:check|print)/.test(x)),target.source_commands));
 ck("audit-exact-ordered-commands",same(audit.split("\n").filter(x=>/^#(?:check|print)/.test(x)),target.audit_commands));
 ck("source-query-copy",same(target.source_queries,inv.source_queries)&&target.source_commands.length===4&&target.source_queries.length===4);
 ck("audit-query-copy",same(target.audit_queries,inv.audit_queries)&&target.audit_commands.length===4&&target.audit_queries.length===4);
 ck("two-full-literals",target.literal_declarations===2&&inv.literal_declarations===2&&same(inv.public_arities,[16,18])&&same(inv.literal_arities,[16,18]));
 ck("no-original26-selection",scope.original26===false&&inv.original26_selected===false);
 function span(raw,start,end){const a=raw.indexOf(start),b=raw.indexOf(end,a+start.length);if(a<0||b<0)throw Error("span "+start);return raw.slice(a,b);}
 for(const [label,start,end] of [
  ["query-parser","def parse_queries(","\nclass "],
  ["stage-and-cleanup","    def stop_group(","    def fetch_source("],
  ["failure-hook","def emit_leaf_failure_excerpt(","def emit_public_admitted_evidence("],
  ["public-evidence-helper","def emit_public_admitted_evidence(","def main("]]){
  ck(label+"-byte-exact",span(beforeR,start,end)===span(runner,start,end));
 }
 const fetchStart="          def fetch(path,limit):",fetchEnd="          try:";
 ck("transport02-fetch-byte-exact",span(beforeW,fetchStart,fetchEnd)===span(workflow,fetchStart,fetchEnd));
 ck("transport02-outer-gates",workflow.includes("timeout-minutes: 14")&&workflow.includes("timeout-minutes: 13")&&scope.runner_budget_seconds===750&&scope.final_reserve_seconds===30);
 ck("transport02-120-qualification",scope.transport_qualification.includes("not an independent hard kill or post-read elapsed rejection"));
 const expectedLimits={memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1};
 ck("resource-limits-unchanged",same(scope.limits,expectedLimits)&&same(inputs.resources,expectedLimits)&&same(a.limits,expectedLimits));
 ck("current797-owner-guard-exact",runner.includes('task["owner"] == "bowen" and task["agentNumber"] == 797')&&scope.actual_owner.owner==="bowen"&&scope.actual_owner.agentNumber===797);
 ck("fresh-authority-disabled",a.enabled===false&&a.activation_id===null&&a.task===null&&a.approved_task_id===null&&a.approved_preparation_commit===null&&a.current_control_review_pin===null);
 ck("operative-ledger-null",a.prior_accounting.prior_consumed_seconds===null&&a.prior_accounting.all_column50_seconds===null&&a.prior_accounting.all_column50_known_lower_bound_seconds===null);
 ck("draft-custody-null",runner.includes("PHYSICAL_CUSTODY = (None, None)")&&runner.includes("PHYSICAL_CUSTODY_GIT = None")&&workflow.includes("assert len(custody)==None and hashlib.sha256(custody).hexdigest()==None"));
 ck("final-object-and-admission-null",plan.pending_provider.admission===null&&plan.pending_provider.object===null&&plan.pending_provider.transport===null&&plan.pending_provider.receipt===null);
 ck("final-count-and-size-unresolved",plan.new_total_raw_bytes===null&&plan.new_encoded_part_count===null&&plan.pending_provider.raw_bytes===null&&plan.pending_provider.encoded_parts===null);
 ck("mandatory-finalization-null",finish.missing.length===8&&finish.missing.every(x=>x.value===null));
 ck("no-live-activation-or-closed52",!files["ACTIVATION.json"]&&!files["ACCEPTED_OBJECT_IDENTITIES_52.json"]&&!files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
 const ready=JSON.parse(files["reference/ready35/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
 const identities=JSON.parse(files["reference/ready35/ACCEPTED_OBJECT_IDENTITIES_51.json"]);
 ck("old35-whole-preserved",fp(files["reference/ready35/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"],plan.original_manifest)&&ready.objects.length===35);
 ck("old51-whole-preserved",fp(files["reference/ready35/ACCEPTED_OBJECT_IDENTITIES_51.json"],plan.original_identities)&&identities.objects.length===51);
 ck("ready35-selection-exact",same(ready.objects.map(x=>x.module),plan.ready_admitted_providers));
 ck("ready35-imports-exact",same(ready.accepted_imports,plan.ready_accepted_imports));
 const selected=JSON.parse(runner.match(/^SELECTED_PROVIDERS = (.+)$/m)[1]);
 ck("prospective36-selected-exact",same(selected,[...plan.ready_admitted_providers,plan.pending_provider.module])&&selected.length===36&&new Set(selected).size===36);
 ck("all-current-count-joins",runner.includes('len(recorded) == 52 and len({row["module"] for row in recorded}) == 52')&&
 runner.includes("len(SELECTED_PROVIDERS) == 36")&&runner.includes("len(carriers) == 36")&&runner.includes("len(self.provider_paths) == 36")&&
 runner.includes('len(self.report["restored_accepted_objects"]) == 36')&&runner.includes('"accepted_modules": 36'));
 const imports={...plan.ready_accepted_imports,...plan.expected_new_provider_imports,...plan.source_imports};
 let seen=new Set(["Std"]);let ordered=true;for(const m of plan.prospective_topological_order){if(!imports[m]||imports[m].some(x=>!seen.has(x)))ordered=false;seen.add(m);}
 ck("prospective-order-closes-only-one-target",ordered&&plan.prospective_topological_order.length===37&&plan.prospective_topological_order.at(-1)===target.module);
 const reachable=new Set();function walk(m){if(m==="Std")return;if(reachable.has(m))return;reachable.add(m);for(const x of imports[m]||[])walk(x);}walk(target.module);
 ck("prospective-selected-minimal",reachable.size===37&&selected.every(m=>reachable.has(m)));
 ck("ready-byte-and-part-totals",ready.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===78043736&&ready.objects.reduce((n,x)=>n+x.parts.length,0)===62);
 ck("standard1471-whole-pin",fp(files["reference/STANDARD_LIBRARY_PINS.json"],inputs.pins.standard_library));
 ck("unknown70705-retained",account.exact_total_seconds===null&&account.old70705==="INTERRUPTED_UNKNOWN"&&account.unknown_remainder==="UNQUANTIFIED");
 ck("current-observation-only",account.known_lower_bound_seconds==="5686.9753128979926"&&account.fresh_activation_ledger===null&&account.pending.every(x=>x.actual_wrapper_charge===null));
 ck("failed228-cost-once",account.original_failed228_charge_already_counted_once==="63.810028137"&&account.failed_leaf_not_separately_added==="36.694869217");
 ck("opaque-actual-failed-receipt-exact",H.fingerprint(files["reference/failed228/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1==="db195be716a7077d7724ebb3168f9b4d5cd1f7fd");
 ck("actual-2621-log-exact",H.fingerprint(files["reference/failed228/compile.log"]).git_blob_sha1==="2622b4282d4268621cca8f52cf0b59e854f0bd2d"&&H.fingerprint(files["reference/failed228/compile.log"]).bytes===2621);
 for(const k of ["source_authority/COMPLETE_SOURCE_AND_PEER_CARRIER.json","reference/baseline228r1/PEER_CARRIER.json","transport02/PEER_CARRIER.json"]){
  const c=JSON.parse(files[k]);const rows=Array.isArray(c.manifest)?c.manifest:Object.entries(c.manifest).map(([path,p])=>({path,...p}));
  ck("complete-carrier-body-count:"+k,rows.length===Object.keys(c.files).length);
  for(const row of rows)ck("whole-custody:"+k+":"+row.path,typeof c.files[row.path]==="string"&&fp(c.files[row.path],row));
 }
 ck("no-execution",Object.values(inputs.execution).every(x=>x===0)&&scope.native_started===false);
 return {schema:"p196-sole230-draft-author-data-report-v1",status:checks.every(x=>x.pass)?"PASS_DRAFT_SCOPE_ONLY_PARENT_ADMISSION_UNRESOLVED":"FAIL",comparisons:checks.length,failed:checks.filter(x=>!x.pass).length,checks,source_suite_rerun:0,old_control_suite_rerun:0,native:0,provider_compile_replay:0,scope:"Pure current draft source/pin/scope/inverse/dependency/custody checks; no candidate controller or helper execution, no final control approval."};
}