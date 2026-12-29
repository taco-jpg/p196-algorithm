function verifyCurrent230Controls(files,H,applyJsonDelta){
 const out=[];const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);const fp=H.fingerprint;
 function ck(id,ok,detail){out.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
 function pin(raw,p){const a=fp(raw);return a.bytes===p.bytes&&a.sha256===p.sha256&&a.git_blob_sha1===p.git_blob_sha1;}
 function groups(raw,list,rev,label){let x=raw;for(const g of rev?[...list].reverse():list){const from=rev?g.new:g.old,to=rev?g.old:g.new,n=x.split(from).length-1;ck(label+":"+g.id,n===g.occurrences);if(n!==g.occurrences)throw Error(label+":"+g.id);x=x.split(from).join(to);}return x;}
 const r=files["HOSTED_RUNNER.py"],w=files["HOSTED_WORKFLOW.yml.txt"],d=JSON.parse(files["EXACT_CONTROL_DELTA.json"]),p=JSON.parse(files["ACTUAL_PARENT_BINDING_DELTA.json"]);
 const baseR=files["reference/baseline228r1/HOSTED_RUNNER.py"],baseW=files["transport02/candidate/current/HOSTED_WORKFLOW.yml.txt"];
 ck("full-runner-forward",groups(baseR,d.runner.groups,false,"runner+")===r);ck("full-runner-inverse",groups(r,d.runner.groups,true,"runner-")===baseR);
 ck("full-workflow-forward",groups(baseW,d.workflow.groups,false,"workflow+")===w);ck("full-workflow-inverse",groups(w,d.workflow.groups,true,"workflow-")===baseW);
 ck("draft-runner-forward",groups(files["draft/HOSTED_RUNNER.py"],p.runner.groups,false,"draft-runner+")===r);
 ck("draft-runner-inverse",groups(r,p.runner.groups,true,"draft-runner-")===files["draft/HOSTED_RUNNER.py"]);
 ck("draft-workflow-forward",groups(files["draft/HOSTED_WORKFLOW.yml.txt"],p.workflow.groups,false,"draft-workflow+")===w);
 ck("draft-workflow-inverse",groups(w,p.workflow.groups,true,"draft-workflow-")===files["draft/HOSTED_WORKFLOW.yml.txt"]);
 ck("exact-group-counts",d.runner.groups.length===17&&d.workflow.groups.length===7&&p.runner.groups.length===4&&p.workflow.groups.length===2);
 const meta=JSON.parse(files["ACTUAL_METADATA_DELTAS.json"]),metaPaths={
 identity51_to52:["reference/ready35/ACCEPTED_OBJECT_IDENTITIES_51.json","ACCEPTED_OBJECT_IDENTITIES_52.json"],
 closed35_to36:["reference/ready35/CLOSED_ACCEPTED_OBJECT_MANIFEST.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json"],
 graph35_to36:["reference/ready35/SOURCE_IMPORT_CLOSURE.json","SOURCE_IMPORT_CLOSURE.json"],
 scope_draft_to_final:["history/pending230/SCOPE.json","SCOPE.json"],
 accounting_draft_to_actual:["history/pending230/CURRENT_ACCOUNTING_OBSERVATION.json","CURRENT_ACCOUNTING_OBSERVATION.json"],
 history_prior_to_current:["reference/PRESERVED_HISTORY.json","PRESERVED_HISTORY.json"],
 activation_transport02_to_current:["transport02/candidate/current/ACTIVATION.TEMPLATE.json","ACTIVATION.TEMPLATE.json"],
 inputs_transport02_to_current:["transport02/candidate/current/INPUT_BINDINGS.json","INPUT_BINDINGS.json"],
 activation_draft_to_current:["draft/ACTIVATION.TEMPLATE.json","ACTIVATION.TEMPLATE.json"],
 inputs_draft_to_current:["draft/INPUT_BINDINGS.json","INPUT_BINDINGS.json"]};
 for(const g of meta.groups){const [before,after]=metaPaths[g.id];ck(g.id+"-forward",applyJsonDelta(files[before],g,false)===files[after]);ck(g.id+"-inverse",applyJsonDelta(files[after],g,true)===files[before]);}
 ck("ten-metadata-groups",meta.groups.length===10);
 const target=JSON.parse(files["TARGET.json"]),inputs=JSON.parse(files["INPUT_BINDINGS.json"]),a=JSON.parse(files["ACTIVATION.TEMPLATE.json"]);
 const ids=JSON.parse(files["ACCEPTED_OBJECT_IDENTITIES_52.json"]),closed=JSON.parse(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),graph=JSON.parse(files["SOURCE_IMPORT_CLOSURE.json"]);
 const oldIds=JSON.parse(files["reference/ready35/ACCEPTED_OBJECT_IDENTITIES_51.json"]),oldClosed=JSON.parse(files["reference/ready35/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
 ck("old51-rows-exact",same(ids.objects.slice(0,51),oldIds.objects)&&ids.objects.length===52);
 ck("old35-rows-exact",same(closed.objects.slice(0,35),oldClosed.objects)&&closed.objects.length===36);
 for(let i=0;i<35;i++)ck("old-provider-row:"+oldClosed.objects[i].module,same(closed.objects[i],oldClosed.objects[i]));
 const parent="OneEightLow111SmallSurvivorSuccessor",obj=closed.objects.at(-1),identity=ids.objects.at(-1),adm=JSON.parse(files["accepted228/ROOT_COMPONENT_ADMISSION.json"]),transport=JSON.parse(files["accepted228/OBJECT_TRANSPORT.json"]);
 ck("real-parent-admission-whole",fp(files["accepted228/ROOT_COMPONENT_ADMISSION.json"]).git_blob_sha1==="90c0e2b005f8568e6dbef48e29d0daeea483b4d5");
 ck("real-admitted-status",adm.module===parent&&adm.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&adm.native.run_id===52529729731);
 ck("reported-three-gates-original",same(adm.actual_gate_commands.map(x=>x.kind),["compile","default_replay","full_literal_audit"])&&adm.actual_gate_commands.every(x=>x.returncode===0)&&adm.root_independent_checks.length===44);
 ck("parent-source-current-exact",fp(files["accepted228/source/OneEightLow111SmallSurvivorSuccessor.lean"]).git_blob_sha1==="1a17abdd414655d401c1c4517140ec49e3f2457f"&&adm.exact_source==="1a17abdd414655d401c1c4517140ec49e3f2457f");
 ck("parent-audit-current-exact",fp(files["accepted228/source/OneEightLow111SmallSurvivorSuccessorAudit.lean"]).git_blob_sha1==="a7a035a93585db5c063a657a3c6ad6c4631e70c1"&&adm.exact_audit==="a7a035a93585db5c063a657a3c6ad6c4631e70c1");
 ck("parent-raw-receipt-opaque",fp(files["accepted228/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1==="e39a14a25507cbeff6f99b6db519852d1269f02d"&&fp(files["accepted228/LEAN_VERIFICATION.redacted.json"]).bytes===273300);
 ck("parent-transport-whole",fp(files["accepted228/OBJECT_TRANSPORT.json"]).git_blob_sha1==="e7dc5f55a84a9241aa5698bb3278b60227ee8093");
 ck("parent-object-identity",obj.module===parent&&identity.module===parent&&obj.expected_object.bytes===3894032&&obj.expected_object.sha256==="bf4f9da537c4e65de60d566fb8633a70af530448c15d05ff05215aa74d7d2039"&&obj.expected_object.git_blob_sha1==="8d76c4f4321ac00e691d55cea1852d700a9c970e");
 for(const k of ["bytes","sha256","git_blob_sha1","permissions"])ck("parent-object-field:"+k,identity[k]===obj.expected_object[k]&&identity[k]===transport.original_object[k]&&identity[k]===adm.actual_generated_object[k]);
 ck("new-object-no-physical-presence-claim",identity.exists===null&&identity.resolved_path===null&&identity.unchanged_during_read===null&&identity.binding_match===true&&identity.symlink===false);
 ck("new-parent-only-one-append",closed.objects.at(-1).module===parent&&ids.objects.at(-1).module===parent&&!oldClosed.objects.some(x=>x.module===parent)&&!oldIds.objects.some(x=>x.module===parent));
 ck("ten-original-parts",transport.parts.length===10&&obj.parts.length===10);
 for(let i=0;i<10;i++){const {commit,...part}=obj.parts[i];ck("parent-part:"+String(i+1).padStart(2,"0"),same(part,transport.parts[i])&&commit==="098ee3a5d04930cebaf8db06120f5754e10c7fe9");}
 ck("part-payloads-not-redownloaded-claim",obj.provenance.transport.git_blob_sha1==="e7dc5f55a84a9241aa5698bb3278b60227ee8093"&&transport.verified_roundtrip===true);
 ck("final72-parts",closed.objects.reduce((n,x)=>n+x.parts.length,0)===72);
 ck("final81937768-bytes",closed.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===81937768);
 const selected=JSON.parse(r.match(/^SELECTED_PROVIDERS = (.+)$/m)[1]);
 ck("selected36-exact",same(selected,closed.objects.map(x=>x.module))&&selected.length===36&&new Set(selected).size===36);
 ck("all52-identities",ids.objects.length===52&&new Set(ids.objects.map(x=>x.module)).size===52);
 ck("graph-exact-map",same(graph.accepted_imports,closed.accepted_imports)&&same(closed.accepted_imports[parent],["OneEightLow111FifteenSixReduction"]));
 ck("old35-import-edges-exact",Object.entries(oldClosed.accepted_imports).every(([m,deps])=>same(closed.accepted_imports[m],deps)));
 const available=new Set(["Std"]);let ordered=true;for(const m of graph.topological_order){if(!closed.accepted_imports[m]||closed.accepted_imports[m].some(x=>!available.has(x)))ordered=false;available.add(m);}
 ck("topological36",ordered&&graph.topological_order.length===36&&same(graph.direct_imports,[parent]));
 const reachable=new Set();function visit(m){if(m==="Std"||reachable.has(m))return;reachable.add(m);for(const x of (closed.accepted_imports[m]||target.source_imports))visit(x);}visit(target.module);
 ck("minimal-closed36",reachable.size===37&&selected.every(x=>reachable.has(x))&&!selected.includes(target.module));
 const begin=r.indexOf("TARGETS = ")+10,end=r.indexOf("\nSTANDARD_PINS = ",begin);
 ck("all-current-target-copies-exact",same(JSON.parse(r.slice(begin,end)),[target])&&same(inputs.ordered_targets,[target])&&same(a.target_order,[target.module]));
 ck("source-unchanged",fp(files["source/OneEightLow111UpperTwelvePositiveReturn.lean.txt"]).git_blob_sha1==="9c9f437b0684c4dc718520eaeeb5fa57214b29f6"&&files["source/OneEightLow111UpperTwelvePositiveReturn.lean.txt"]===files["source/OneEightLow111UpperTwelvePositiveReturn.lean"]);
 ck("full-audit-unchanged",fp(files["source/OneEightLow111UpperTwelvePositiveReturnAudit.lean.txt"]).git_blob_sha1==="ed132cc3da916a8231f7f1fc5ff04cbf4e537c77"&&files["source/OneEightLow111UpperTwelvePositiveReturnAudit.lean.txt"]===files["source/OneEightLow111UpperTwelvePositiveReturnAudit.lean"]);
 ck("4plus4-query-inventory",target.source_queries.length===4&&target.audit_queries.length===4&&target.literal_declarations===2&&same(inputs.source_scope.public_arities,[16,18])&&same(inputs.source_scope.full_literal_arities,[16,18])&&inputs.source_scope.wrapper26_selected===false);
 const pinJoins=[["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"],["activation_template","ACTIVATION.TEMPLATE.json"],["identity52","ACCEPTED_OBJECT_IDENTITIES_52.json"],["closed36","CLOSED_ACCEPTED_OBJECT_MANIFEST.json"],["source_import_closure","SOURCE_IMPORT_CLOSURE.json"],["preserved_history","PRESERVED_HISTORY.json"],["current_accounting","CURRENT_ACCOUNTING_OBSERVATION.json"],["standard_library","STANDARD_LIBRARY_PINS.json"]];
 for(const[k,path]of pinJoins)ck("current-input-pin:"+k,pin(files[path],inputs.pins[k]));
 ck("runner-physical52-pins",r.includes('PHYSICAL_CUSTODY = ('+fp(files["ACCEPTED_OBJECT_IDENTITIES_52.json"]).bytes+', "'+fp(files["ACCEPTED_OBJECT_IDENTITIES_52.json"]).sha256+'")')&&r.includes('PHYSICAL_CUSTODY_GIT = "'+fp(files["ACCEPTED_OBJECT_IDENTITIES_52.json"]).git_blob_sha1+'"'));
 ck("workflow-runner-and-custody-pins",(w.split(fp(r).sha256).length-1)===2&&w.includes('assert len(custody)==53876 and hashlib.sha256(custody).hexdigest()=="'+fp(files["ACCEPTED_OBJECT_IDENTITIES_52.json"]).sha256+'"'));
 ck("closed-manifest-physical-pin",closed.physical_custody_sha256===fp(files["ACCEPTED_OBJECT_IDENTITIES_52.json"]).sha256&&same(a.closed_manifest_pin,[fp(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,fp(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
 ck("all-six-count-joins",r.includes("len(recorded) == 52")&&r.includes("len(SELECTED_PROVIDERS) == 36")&&r.includes("len(carriers) == 36")&&r.includes("len(self.provider_paths) == 36")&&r.includes('len(self.report["restored_accepted_objects"]) == 36')&&r.includes('"accepted_modules": 36'));
 function span(raw,start,end){const a=raw.indexOf(start),b=raw.indexOf(end,a+start.length);if(a<0||b<0)throw Error("span "+start);return raw.slice(a,b);}
 for(const[id,s,e]of [["parser","def parse_queries(","\nclass "],["stage-cleanup","    def stop_group(","    def fetch_source("],["failure-hook","def emit_leaf_failure_excerpt(","def emit_public_admitted_evidence("],["evidence-helper","def emit_public_admitted_evidence(","def main("]])ck("unchanged-"+id,span(r,s,e)===span(baseR,s,e));
 const finalBefore=span(baseR,"    def finalize(","def validate_activation("),finalAfter=span(r,"    def finalize(","def validate_activation(");
 ck("finalization-only-count-and-status",finalAfter.replace('len(self.report["restored_accepted_objects"]) == 36','len(self.report["restored_accepted_objects"]) == 35').replace("PASS_UPPER_TWELVE_POSITIVE_RETURN_CORE","PASS_SMALL_LOW110_SURVIVOR_SUCCESSOR_REPAIR01_CORE")===finalBefore);
 ck("no-stale-success-label",r.includes("PASS_UPPER_TWELVE_POSITIVE_RETURN_CORE")&&!r.includes("PASS_SMALL_LOW110_SURVIVOR_SUCCESSOR_REPAIR01_CORE"));
 ck("transport-fetch-exact",span(w,"          def fetch(path,limit):","          try:")===span(baseW,"          def fetch(path,limit):","          try:"));
 ck("transport120-qualification",inputs.transport02.qualification120.includes("no independent hard120-second process kill or post-read elapsed rejection"));
 ck("limits-exact",same(a.limits,JSON.parse(files["transport02/candidate/current/ACTIVATION.TEMPLATE.json"]).limits)&&a.runner_budget_seconds===750&&inputs.final_reserve_seconds===30&&w.includes("timeout-minutes: 14")&&w.includes("timeout-minutes: 13"));
 ck("owner797-exact",r.includes('task["owner"] == "bowen" and task["agentNumber"] == 797'));
 ck("fresh-authority-unset",a.enabled===false&&a.activation_id===null&&a.task===null&&a.approved_task_id===null&&a.approved_preparation_commit===null&&a.current_control_review_pin===null&&a.prior_accounting.all_column50_known_lower_bound_seconds===null&&!files["ACTIVATION.json"]);
 const account=JSON.parse(files["CURRENT_ACCOUNTING_OBSERVATION.json"]),history=JSON.parse(files["PRESERVED_HISTORY.json"]);
 ck("current-known-lower-observation",account.known_lower_bound_seconds==="5779.5967993129926"&&account.fresh_activation_ledger===null);
 ck("permanent-unknown-retained",account.exact_total_seconds===null&&account.old70705==="INTERRUPTED_UNKNOWN"&&account.unknown_remainder==="UNQUANTIFIED"&&a.prior_accounting.all_column50_seconds===null);
 ck("whole228-cost-once",account.actual228_success_added_once==="92.621486415"&&account.original_failed228_charge_already_counted_once==="63.810028137"&&account.failed_leaf_not_separately_added==="36.694869217");
 ck("actual-three-late-events-bound",same(account.new_actual_closed_events.map(x=>x.actual_added_seconds),["29.145367693","40.714909324","92.621486415"])&&history.events.slice(-3).every((x,i)=>same(x,account.new_actual_closed_events[i])));
 ck("all-old-history-events-retained",same(history.events.slice(0,-3),JSON.parse(files["reference/PRESERVED_HISTORY.json"]).events));
 ck("all-old-template-history-retained",same(a.prior_accounting.historical_evidence.slice(0,-3),JSON.parse(files["draft/ACTIVATION.TEMPLATE.json"]).prior_accounting.historical_evidence));
 ck("current231-233-not-selected",!selected.includes("OneEightLow111UpperTwelvePositiveReturn")&&a.maximum_new_targets===1);
 ck("no-execution-current",Object.values(inputs.execution).every(x=>x===0)&&inputs.provider_selection.provider_compile_replay===0);
 return {schema:"p196-sole230-current-author-control-comparisons-v1",status:out.every(x=>x.pass)?"PASS_CURRENT_DISABLED_PREPARATION":"FAIL",comparisons:out.length,failed:out.filter(x=>!x.pass).length,checks:out,old161_draft_checks_rerun:0,old_source148_and_control215_1228_transport69_suites_rerun:0,native:0,controller:0,provider_replay:0,qualification:"Author current DATA comparisons only. Root genuine current control review and fresh authority are still mandatory."};
}