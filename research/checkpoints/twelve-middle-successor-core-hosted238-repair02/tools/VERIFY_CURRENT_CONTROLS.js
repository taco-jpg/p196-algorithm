function verify238r2Controls(F,B,S,H){
const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),C=x=>JSON.parse(JSON.stringify(x)),P=H.fingerprint;
const ck=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
function spans(raw,groups,inverse){for(const g of inverse?[...groups].reverse():groups){const a=inverse?g.after:g.before,b=inverse?g.before:g.after;const n=raw.split(a).length-1;ck((inverse?"inverse ":"forward ")+g.label,n===g.count,{actual:n,expected:g.count});raw=raw.split(a).join(b);}return raw;}
function node(o,path){for(const k of path)o=o[k];return o;}
function apply(raw,g,inverse){let o=JSON.parse(raw);for(const q of inverse?[...g.operations].reverse():g.operations){const op=inverse?({add:"remove",remove:"add",replace:"replace"})[q.op]:q.op,expect=inverse?q.after:q.before,value=inverse?q.before:q.after;if(q.path.length===0){if(op!=="replace"||!eq(o,expect))throw Error("Root operation");o=C(value);continue;}const p=node(o,q.path.slice(0,-1)),k=q.path.at(-1);if(op!=="add"&&!eq(p[k],expect))throw Error("Operation preimage "+JSON.stringify(q.path));if(op==="remove"){if(Array.isArray(p))p.splice(k,1);else delete p[k];}else if(op==="add"){if(Array.isArray(p))p.splice(k,0,C(value));else{if(Object.prototype.hasOwnProperty.call(p,k))throw Error("Existing add key");p[k]=C(value);}}else p[k]=C(value);}
for(const ord of [...g.object_key_orders].sort((a,b)=>b.path.length-a.path.length)){const keys=inverse?ord.before:ord.after,v=node(o,ord.path);if(keys.length!==Object.keys(v).length||keys.some(k=>!Object.prototype.hasOwnProperty.call(v,k)))throw Error("Object order set");const out={};for(const k of keys)out[k]=v[k];if(ord.path.length===0)o=out;else node(o,ord.path.slice(0,-1))[ord.path.at(-1)]=out;}return JSON.stringify(o,null,2)+"\n";}
const d=JSON.parse(F["EXACT_CONTROLLER_DELTA.json"]),md=JSON.parse(F["EXACT_METADATA_DELTA.json"]);
for(const[k,path]of [["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"]]){
ck(k+" actual baseline pin",eq(d.actual_baseline[k],P(B[path])));ck(k+" current pin",eq(d.current[k],P(F[path])));
ck(k+" exact forward",spans(B[path],d[k+"_groups"],false)===F[path]);ck(k+" exact inverse",spans(F[path],d[k+"_groups"],true)===B[path]);}
ck("six/eight executable groups",d.runner_groups.length===6&&d.workflow_groups.length===8);
for(const g of md.groups){ck("metadata before pin "+g.path,eq(g.before,P(B[g.path])));ck("metadata after pin "+g.path,eq(g.after,P(F[g.path])));ck("metadata exact forward "+g.path,apply(B[g.path],g,false)===F[g.path]);ck("metadata exact inverse "+g.path,apply(F[g.path],g,true)===B[g.path]);}
ck("metadata counts11/531/38",md.group_count===11&&md.operation_count===531&&md.key_order_count===38);
ck("new complete failure document bound",md.new_metadata.length===1&&md.new_metadata[0].path==="CLOSED_ORIGINAL238R1_FAILURE.json"&&eq(md.new_metadata[0].pin,P(F["CLOSED_ORIGINAL238R1_FAILURE.json"])));
const I=JSON.parse(F["INPUT_BINDINGS.json"]),BI=JSON.parse(B["INPUT_BINDINGS.json"]),T=JSON.parse(F["ACTIVATION.TEMPLATE.json"]),BT=JSON.parse(B["ACTIVATION.TEMPLATE.json"]),A=JSON.parse(F["CURRENT_SOURCE_AUTHORITY.json"]),base=JSON.parse(F["BASELINE_ACTUAL_CONTROL_BINDINGS.json"]),history=JSON.parse(F["CLOSED_ORIGINAL238_AND_DIAGNOSTIC.json"]),fail=JSON.parse(F["CLOSED_ORIGINAL238R1_FAILURE.json"]),acct=JSON.parse(F["CURRENT_PREPARATION_ACCOUNTING.json"]),Q=JSON.parse(F["QUERY_INVENTORY.json"]),G=JSON.parse(F["SOURCE_IMPORT_CLOSURE.json"]),scope=JSON.parse(F["PREPARATION_SCOPE.json"]),req=JSON.parse(F["CURRENT_CONTROL_REVIEW.REQUIRED.json"]);
const targets=JSON.parse(F["HOSTED_RUNNER.py"].split("\n").find(x=>x.startsWith("TARGETS = ")).slice(10)),target=targets[0],oldTarget=BI.ordered_targets[0],sourcePeer=JSON.parse(S.peer),cost=JSON.parse(S.failure_cost),intake=JSON.parse(S.failure_intake),act=JSON.parse(S.actual_activation);
ck("sole exact runner/input target",targets.length===1&&eq(targets,I.ordered_targets));
ck("Python-compatible target literals",!JSON.stringify(targets).replace(/"(?:\\.|[^"\\])*"/g,"").match(/\b(?:true|false|null)\b/));
for(const k of ["module","source_imports","source_commands","source_queries","audit_pin","audit_git_sha1","audit_imports","audit_commands","audit_queries","literal_declarations"])ck("unchanged target "+k,eq(target[k],oldTarget[k]));
ck("current exact source",F["source/OneEightLow111TwelveMiddleSuccessor.lean.txt"]===S.source&&P(S.source).git_blob_sha1==="adac9d57ecc2d9f0896a7dcaa590a24dfef570bc");
ck("whole audit unchanged",F["source/OneEightLow111TwelveMiddleSuccessorAudit.lean.txt"]===S.audit&&S.audit===B["source/OneEightLow111TwelveMiddleSuccessorAudit.lean.txt"]);
ck("source target current fingerprint",target.source_git_sha1===P(S.source).git_blob_sha1&&eq(target.source_pin,[P(S.source).bytes,P(S.source).sha256]));
const cmd=s=>s.split("\n").filter(x=>/^#(?:check|print axioms)\b/.test(x));
ck("all source commands retained",eq(cmd(S.source),target.source_commands));ck("all full audit commands retained",eq(cmd(S.audit),target.audit_commands));
ck("public/literal18/17 and4/4",eq(Q.public_arities,[18,17])&&eq(Q.full_literal_arities,[18,17])&&Q.source_queries.length===4&&Q.audit_queries.length===4&&Q.literal_declarations===2);
ck("genuine final49/8 source authority",A.current.comparisons===49&&A.current.assessments===8&&A.current.new_full_failure_bindings===6&&A.current.publication==="6586c72c112322c4d3679f2e430d2ca5767824c8"&&eq(A.current.main,P(S.peer)));
ck("Root final peer binds same source/audit",eq(sourcePeer.source,P(S.source))&&eq(sourcePeer.full_audit,P(S.audit)));
ck("Root peer full failure joins",sourcePeer.complete_raw_log.git_blob_sha1===P(S.failure_log).git_blob_sha1&&sourcePeer.complete_public_receipt.git_blob_sha1===P(S.failure_receipt).git_blob_sha1&&sourcePeer.complete_original_failure_intake.git_blob_sha1===P(S.failure_intake).git_blob_sha1);
ck("source descriptor/index/readback/delta bound",eq(A.source_descriptor,P(S.source_descriptor))&&eq(A.source_index,P(S.source_index))&&eq(A.source_readback,P(S.source_readback))&&eq(A.source_delta,P(S.source_delta)));
ck("old120/15 and254/22 authority retained",A.prior_repair01.comparisons===120&&A.prior_repair01.assessments===15&&A.prior_original238.comparisons===254&&A.prior_original238.assessments===22);
ck("source-only no native/performance",!A.native_admission&&!A.performance_verified&&A.current_control_review===null&&A.fresh_native_authority===null&&A.old_source_or_author_suites_repeated===0);
ck("actual baseline exact run/head/job",base.run_id===52591169876&&base.job_id===162732785661&&base.head==="90501beeab0702a211afa0b629094c1ea2caf885");
ck("actual baseline exact runner/workflow",eq(base.runner,P(B["HOSTED_RUNNER.py"]))&&eq(base.workflow,P(B["HOSTED_WORKFLOW.yml.txt"])));
ck("actual consumed activation binds baseline runner",act.approved_runner_sha256===base.runner.sha256&&base.preparation===act.approved_preparation_commit&&eq(base.consumed_activation,P(S.actual_activation)));
ck("actual installed genuine1125/16 peer",base.comparisons===1125&&base.assessments===16&&eq(base.genuine_prior_control_peer,P(S.baseline_peer))&&eq(act.current_control_review_pin,[P(S.baseline_peer).bytes,P(S.baseline_peer).sha256]));
ck("actual baseline activation not reused",base.activation_reused===false);
ck("complete failure exact root custody",eq(fail.root_intake,P(S.failure_intake))&&eq(fail.public_receipt,P(S.failure_receipt))&&eq(fail.raw_log,P(S.failure_log))&&eq(fail.unique_cost,P(S.failure_cost)));
ck("complete original5510 bytes and SHA",P(S.failure_log).bytes===5510&&P(S.failure_log).sha256==="e986579e60acf4fdb58ea5a8dbda011413cdd6ca10c62992f1abcefe11fb6b44");
ck("same failed run no admission",fail.run_id===base.run_id&&fail.head===base.head&&fail.compile_returncode===1&&fail.stage_count===1&&fail.replay==="UNRUN"&&fail.audit==="UNRUN"&&fail.admitted_objects===0);
ck("whole46.200091058 once, leaf included",fail.whole_seconds==="46.200091058"&&fail.leaf_included_not_added==="21.961590794"&&fail.counted_once&&!fail.added_again&&cost.whole_original_charge_seconds===fail.whole_seconds);
ck("DATA transport separate",fail.data_transport_seconds_separate==="3.330647832");
ck("canonical accounting9283 and exactnull",acct.known_lower_bound_seconds==="9283.3400210959926"&&acct.exact_total_seconds===null&&eq(acct.whole_canonical_accounting,P(S.accounting)));
ck("70705 permanent interrupted unknown",acct.old70705==="INTERRUPTED_UNKNOWN"&&acct.unknown_remainder==="UNQUANTIFIED"&&acct.current_operative_ledger===null);
ck("raw cumulative not counted",acct.original238r1.reported_cumulative_not_added===cost.reported_cumulative_total_not_added&&acct.original238r1.added_again===false);
const oldHistory=JSON.parse(B["CLOSED_ORIGINAL238_AND_DIAGNOSTIC.json"]);
ck("original238 and diagnostic history exact",eq(history.original238,oldHistory.original238)&&eq(history.diagnostic238,oldHistory.diagnostic238));
ck("old prospective238r1 explicitly historical",eq(history.historical_prelaunch238repair01,oldHistory.current238repair01)&&!Object.prototype.hasOwnProperty.call(history,"current238repair01"));
ck("current failure and new prospective state distinct",eq(history.closed_original238repair01,fail)&&history.current238repair02.launched===false&&history.current238repair02.authority===null);
ck("fresh238r2 scope/root/workflow",I.scope_id==="238r2"&&scope.scope_id==="238r2"&&I.proposed_root==="research/checkpoints/twelve-middle-successor-core-hosted238-repair02"&&I.proposed_workflow===".github/workflows/p196-twelve-middle-successor-repair02-core.yml");
ck("fresh scope differs from actual238r1",I.proposed_root!==BI.proposed_root&&I.proposed_workflow!==BI.proposed_workflow&&I.artifact_name_pattern!==BI.artifact_name_pattern);
ck("same closure counts and provider selection",eq(I.count_joins,BI.count_joins)&&eq(I.provider_selection,BI.provider_selection)&&eq(scope.counts,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36,parts:72,raw_bytes:81937768}));
ck("same36 manifest exact activation binding",eq(T.closed_manifest_pin,BT.closed_manifest_pin)&&eq(T.closed_manifest_pin,[P(S.manifest).bytes,P(S.manifest).sha256])&&eq(T.closed_manifest_pin,act.closed_manifest_pin));
ck("same52 physical identity",I.pins.identity52.git_blob_sha1===P(S.identity).git_blob_sha1&&T.physical_custody_sha256===BT.physical_custody_sha256);
ck("same all resource fields",eq(I.resources,BI.resources)&&eq(T.limits,BT.limits)&&I.resources.cpu_seconds===600&&I.resources.wall_seconds===600&&I.resources.memory_bytes===8589934592&&I.resources.stack_bytes===67108864&&I.resources.cpu_count===1);
ck("same wrapper and outer limits",I.runner_budget_seconds===750&&I.final_reserve_seconds===30&&I.job_minutes===14&&I.step_minutes===13);
ck("same runtime and source inventory counts",eq(I.runtime,BI.runtime)&&eq(I.source_scope.public_arities,[18,17])&&eq(I.source_scope.full_literal_arities,[18,17])&&I.source_scope.source_outputs===4&&I.source_scope.audit_outputs===4);
ck("root review bootstrap alias retained",F["HOSTED_WORKFLOW.yml.txt"].includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")')&&req.required_workflow_review_path==="CURRENT_CONTROL_REVIEW.json");
ck("same actual actor797",req.actual_actor.owner==="bowen"&&req.actual_actor.agentNumber===797&&eq(I.required_actual_actor,BI.required_actual_actor));
for(const k of ["task","grant","activation_id","current_control_review","operative_ledger"])ck("unresolved input authority "+k,I.authority[k]===null);
for(const k of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"])ck("unresolved activation "+k,T[k]===null);
ck("activation disabled",T.enabled===false);
ck("current control peer Root and unresolved",req.designated_independent_reviewer==="/root"&&req.current_independent_control_peer===null&&req.fresh_task===null&&req.fresh_fence===null&&req.fresh_expiry===null&&req.fresh_activation===null&&req.operative_ledger===null);
ck("current source authority binds template",eq(T.current_source_authority_required,A)&&eq(T.required_current_source_review_pin,P(S.peer)));
ck("current runner/workflow pins bind template",T.approved_runner_sha256===P(F["HOSTED_RUNNER.py"]).sha256&&T.approved_workflow_sha256===P(F["HOSTED_WORKFLOW.yml.txt"]).sha256);
ck("source review resolved only, native unresolved",I.authority.explicit_source_review_blocker===false&&I.authority.complete_original238r1_failure_bound&&I.authority.current_control_review===null);
ck("no diagnostic/failed object reuse",scope.diagnostic_marks_selected===false&&scope.diagnostic_or_failed_object_reuse===false&&I.reused_control_baseline.old_activation_or_object_reused===false);
const strip=(x,keys)=>{x=C(x);for(const k of keys)delete x[k];return x;};
ck("all provider graph fields exact",eq(strip(G,["schema","source","proof_only_successor","actual238repair01_graph","qualification"]),strip(JSON.parse(B["SOURCE_IMPORT_CLOSURE.json"]),["schema","source","proof_only_successor","actual238repair01_graph","qualification"])));
ck("all other query inventory fields exact",eq(strip(Q,["schema","source","repaired_source_native_status","prior_repair01_inventory"]),strip(JSON.parse(B["QUERY_INVENTORY.json"]),["schema","source","repaired_source_native_status","prior_repair01_inventory"])));
const bodies={...F,"reference/source238repair02_peer/PRELIMINARY_SOURCE_REVIEW.json":S.preliminary_peer,"history/238repair01/CLOSED_ACCEPTED_OBJECT_MANIFEST.json":S.manifest,"history/238repair01/ACCEPTED_OBJECT_IDENTITIES_52.json":S.identity};
for(const[p,v]of Object.entries(B))bodies["history/238repair01/"+p]=v;
for(const[p,n]of Object.values(S.bindings||{}))bodies[p]=S[n];
for(const[k,pin]of Object.entries(I.pins)){const old=BI.pins[k],path=I.pin_paths[k];if(!eq(pin,old)||path!==BI.pin_paths[k]){if(k.startsWith("prior238r1_")){const oldKey=k.slice("prior238r1_".length);ck("prior binding exact "+k,eq(pin,BI.pins[oldKey])&&path===BI.pin_paths[oldKey]);}else ck("changed current binding "+k,typeof bodies[path]==="string"&&eq(pin,P(bodies[path])));}}
ck("only two superseded current proof-report keys removed",eq(Object.keys(BI.pins).filter(k=>!Object.prototype.hasOwnProperty.call(I.pins,k)).sort(),["source_peer_assessments","source_peer_current_comparisons"].sort()));
return{schema:"p196-sole238repair02-current-author-comparisons-v1",status:rows.every(r=>r.pass)?"PASS":"FAILED_CURRENT_DATA_COMPARISONS",rows,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,old_control1125_or_source49_120_254_or_author98_suites_repeated:false,raw_native_receipts_parsed:false,native_or_controller_executed:false};
}
