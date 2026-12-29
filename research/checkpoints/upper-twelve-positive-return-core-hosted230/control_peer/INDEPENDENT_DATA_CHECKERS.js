function reviewA(files,C,manifest,bySha,H,prior){
const rows=[]; const add=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pinok=(text,p)=>{const h=H.fingerprint(text);return ["bytes","sha256","git_blob_sha1"].every(k=>h[k]===p[k]);};
const clone=x=>JSON.parse(JSON.stringify(x));
const slice=(s,a,b)=>{let i=s.indexOf(a);if(i<0||s.indexOf(a,i+a.length)>=0)throw Error("nonunique start "+a);let j=s.indexOf(b,i+a.length);if(j<0)throw Error("missing end "+b);return s.slice(i,j);};
add("complete112-body-custody-map-reused",prior.whole.length===112&&prior.whole.every(x=>x.pass===true),{fresh_body_hash_reruns:0});
add("manifest-agrees-with-carrier",same(manifest.files,C.manifest)&&manifest.body_count===112);
add("executed-baseline-runner-whole",files["reference/baseline228r1/HOSTED_RUNNER.py"]===prior.runner);
add("executed-transport02-workflow-whole",files["transport02/candidate/current/HOSTED_WORKFLOW.yml.txt"]===prior.workflow);
for(const [name,path] of [["executed","EXACT_CONTROL_DELTA.json"],["draft","ACTUAL_PARENT_BINDING_DELTA.json"]]){
 const d=JSON.parse(files[path]);
 for(const kind of ["runner","workflow"]){
  const x=d[kind],old=bySha[x.before.git_blob_sha1],current=bySha[x.after.git_blob_sha1];
  add(name+"-"+kind+"-both-pins",typeof old==="string"&&typeof current==="string"&&pinok(old,x.before)&&pinok(current,x.after));
  let fw=old,rv=current;
  for(const g of x.groups){
   const n=fw.split(g.old).length-1;add(name+"-"+kind+"-forward-"+g.id,n===g.occurrences,{actual_occurrences:n});
   fw=fw.split(g.old).join(g.new);
  }
  for(const g of [...x.groups].reverse()){
   const n=rv.split(g.new).length-1;add(name+"-"+kind+"-inverse-"+g.id,n===g.occurrences,{actual_occurrences:n});
   rv=rv.split(g.new).join(g.old);
  }
  add(name+"-"+kind+"-complete-forward-inverse",fw===current&&rv===old,{groups:x.groups.length});
 }
}
const d=JSON.parse(files["EXACT_CONTROL_DELTA.json"]),dd=JSON.parse(files["ACTUAL_PARENT_BINDING_DELTA.json"]);
add("exact17-7-executed-groups",d.runner.groups.length===17&&d.workflow.groups.length===7);
add("exact4-2-draft-groups",dd.runner.groups.length===4&&dd.workflow.groups.length===2);
for(const sp of prior.spans){
 const old=slice(prior.runner,sp.start_anchor,sp.end_anchor),now=slice(files["HOSTED_RUNNER.py"],sp.start_anchor,sp.end_anchor);
 add("protected-"+sp.name,now===old&&pinok(now,sp.pin));
}
const bs=prior.bootstrap;
add("protected-transport02-fetch",slice(files["HOSTED_WORKFLOW.yml.txt"],bs.start_anchor,bs.end_anchor)===slice(prior.workflow,bs.start_anchor,bs.end_anchor)&&pinok(slice(prior.workflow,bs.start_anchor,bs.end_anchor),bs.pin));
const deltas=JSON.parse(files["ACTUAL_METADATA_DELTAS.json"]);
const at=(o,p)=>p.reduce((v,k)=>v[k],o);
function assign(o,p,v,remove){if(p.length===0){if(remove)throw Error("rootremove");return v;}const q=at(o,p.slice(0,-1)),k=p[p.length-1];if(remove)delete q[k];else q[k]=v;return o;}
function ordered(o,orders,side){for(const ord of [...orders].sort((a,b)=>b.path.length-a.path.length)){const node=at(o,ord.path),keys=ord[side];if(!same(Object.keys(node).sort(),[...keys].sort()))throw Error("keyset "+JSON.stringify(ord.path));const n={};for(const k of keys)n[k]=node[k];o=assign(o,ord.path,n,false);}return o;}
function operate(o,ops,rev){for(const op of rev?[...ops].reverse():ops){const p=op.path;
 if(op.kind==="append"){const a=at(o,p);const expected=rev?op.after_length:op.before_length;if(!Array.isArray(a)||a.length!==expected)throw Error("append length");if(rev){if(!same(a.slice(op.before_length),op.after))throw Error("append tail");o=assign(o,p,a.slice(0,op.before_length));}else{o=assign(o,p,[...a,...clone(op.after)]);}continue;}
 const before=rev?op.after:op.before,after=rev?op.before:op.after;
 const kind=rev?(op.kind==="add"?"remove":op.kind==="remove"?"add":op.kind):op.kind;
 if(kind==="add"){const parent=at(o,p.slice(0,-1));if(Object.prototype.hasOwnProperty.call(parent,p[p.length-1]))throw Error("add existing");o=assign(o,p,clone(after));}
 else{if(!same(at(o,p),before))throw Error("operation before "+JSON.stringify(p));o=assign(o,p,kind==="remove"?null:clone(after),kind==="remove");}
}return o;}
let operations=0;
for(const g of deltas.groups){
 const old=bySha[g.before.git_blob_sha1],current=bySha[g.after.git_blob_sha1];operations+=g.operations.length;
 add("metadata-"+g.id+"-pins",pinok(old,g.before)&&pinok(current,g.after));
 try{
  const fw=JSON.stringify(ordered(operate(JSON.parse(old),g.operations,false),g.key_orders,"after"),null,2)+"\n";
  const rv=JSON.stringify(ordered(operate(JSON.parse(current),g.operations,true),g.key_orders,"before"),null,2)+"\n";
  add("metadata-"+g.id+"-full-forward-inverse",fw===current&&rv===old,{operations:g.operations.length});
 }catch(e){add("metadata-"+g.id+"-full-forward-inverse",false,{reviewer_or_candidate_error:String(e)});}
}
add("metadata10groups448operations",deltas.groups.length===10&&operations===448,{groups:deltas.groups.length,operations});
return {schema:"p196-sole230-independent-data-A-v1",comparisons:rows.length,failed:rows.filter(x=>!x.pass),rows};
}

function reviewB(f,bySha,H,D,P){
const rows=[];const add=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(s)=>H.fingerprint(s);
const pinok=(s,p)=>typeof s==="string"&&["bytes","sha256","git_blob_sha1"].every(k=>pin(s)[k]===p[k]);
const r=f["HOSTED_RUNNER.py"],w=f["HOSTED_WORKFLOW.yml.txt"],i=JSON.parse(f["INPUT_BINDINGS.json"]),a=JSON.parse(f["ACTIVATION.TEMPLATE.json"]);
const ids=JSON.parse(f["ACCEPTED_OBJECT_IDENTITIES_52.json"]),closed=JSON.parse(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),g=JSON.parse(f["SOURCE_IMPORT_CLOSURE.json"]);
const oldids=JSON.parse(f["reference/ready35/ACCEPTED_OBJECT_IDENTITIES_51.json"]),oldclosed=JSON.parse(f["reference/ready35/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
const target=JSON.parse(r.slice(r.indexOf("TARGETS = ")+10,r.indexOf("\nSTANDARD_PINS"))),selected=JSON.parse(r.match(/^SELECTED_PROVIDERS = (.+)$/m)[1]),t=target[0];
add("sole-target-current-constant-and-input",target.length===1&&t.module==="OneEightLow111UpperTwelvePositiveReturn"&&same(target,i.ordered_targets));
for(const [path,p] of Object.entries(D.current))add("descriptor-current-pin-"+path,pinok(f[path],p));
for(const [name,p] of Object.entries(i.pins)){
 if(name==="actual_parent228_object"){add("input-pin-"+name,["bytes","sha256","git_blob_sha1","permissions"].every(k=>p[k]===P.parent.object[k]));}
 else add("input-pin-"+name,pinok(bySha[p.git_blob_sha1],p));
}
for(const kind of ["source","audit"]){
 const body=bySha[t[kind+"_git_sha1"]],old=P[kind],h=pin(body);
 add(kind+"-whole-existing-genuine-peer-reused",body===old);
 add(kind+"-current-byte-SHA-Git",same(t[kind+"_pin"],[h.bytes,h.sha256])&&h.git_blob_sha1===t[kind+"_git_sha1"]);
 const commands=body.split("\n").map(x=>x.trim()).filter(x=>/^#(?:check|print axioms)\b/.test(x));
 add(kind+"-complete-four-commands",commands.length===4&&same(commands,t[kind+"_commands"]));
 const ns="P196.Research.OneEightLow111UpperTwelvePositiveReturn"+(kind==="audit"?"Audit":"");
 const queries=commands.map(c=>c.startsWith("#check ")?["check",ns+"."+c.slice(7)]:["axioms",ns+"."+c.slice(14)]);
 add(kind+"-ordered-query-identities",same(queries,t[kind+"_queries"]));
 const imports=body.split("\n").filter(x=>/^import /.test(x)).flatMap(x=>x.slice(7).trim().split(/\s+/));
 add(kind+"-complete-imports",same(imports,t[kind+"_imports"]));
}
const peer=JSON.parse(f["source_authority/INDEPENDENT_SOURCE_REVIEW.json"]);
add("source-peer148-18-current-identity",pin(f["source_authority/INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1===t.source_review_blob&&peer.current_data.comparisons===148&&peer.current_data.manual_proof_type_assessments===18);
add("source-peer-full16-18-literals-reused",same(peer.current_data.full_literal_arities,[16,18])&&same(i.source_scope.full_literal_arities,[16,18])&&i.source_scope.literal_declarations===2&&t.literal_declarations===2);
add("original26-excluded",i.source_scope.wrapper26_selected===false&&target.length===1);
const joins={historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36};
for(const [k,v]of Object.entries(joins))add("actual-count-join-"+k,i.count_joins[k]===v);
const tokens=[
["historical","len(recorded) == 52 and len({row[\"module\"] for row in recorded}) == 52"],
["selected","len(SELECTED_PROVIDERS) == 36 and len(set(SELECTED_PROVIDERS)) == 36"],
["carriers","len(carriers) == 36 and len({row[\"module\"] for row in carriers}) == 36"],
["restored","require(len(self.provider_paths) == 36,"],
["finalized","len(self.report[\"restored_accepted_objects\"]) == 36)"],
["authority",'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 36']];
for(const [name,txt]of tokens)add("executable-count-"+name,r.includes(txt));
add("one-target-finalization",r.includes("return len(admitted) == 1")&&r.includes('"PASS_UPPER_TWELVE_POSITIVE_RETURN_CORE" if len(admitted) == 1'));
add("prior51-identities-whole-exact",ids.objects.length===52&&same(ids.objects.slice(0,51),oldids.objects));
add("prior35-carrier-rows-whole-exact",closed.objects.length===36&&same(closed.objects.slice(0,35),oldclosed.objects));
add("provider-selection-exact",same(selected,closed.objects.map(x=>x.module))&&same(selected,g.topological_order));
add("identity-unique52",new Set(ids.objects.map(x=>x.module)).size===52);
add("provider-unique36",new Set(selected).size===36&&selected.every(x=>ids.objects.some(y=>y.module===x)));
add("no-target-as-provider",!selected.includes(t.module));
add("complete-and-disabled-carriers",closed.complete===true&&closed.activation_enabled===false&&closed.unresolved.length===0);
add("provider-graph-exact-current-metadata",same(closed.accepted_imports,g.accepted_imports)&&same(Object.keys(g.accepted_imports).sort(),[...selected].sort()));
add("sole-source-import-parent228",same(g.direct_imports,["OneEightLow111SmallSurvivorSuccessor"])&&same(g.target_imports[t.module],t.source_imports));
const seen=new Set(),active=new Set(),ordered=[];let graphError=null;
function visit(n){if(n==="Std")return;if(active.has(n))throw Error("cycle");if(seen.has(n))return;active.add(n);const deps=g.accepted_imports[n];if(!Array.isArray(deps))throw Error("missing "+n);deps.forEach(visit);active.delete(n);seen.add(n);ordered.push(n);}
try{t.source_imports.forEach(visit);}catch(e){graphError=String(e);}
add("minimal-complete-reachable36",graphError===null&&seen.size===36&&selected.every(x=>seen.has(x)),{error:graphError});
add("topological-provider-order",same(ordered,selected));
const identityMap=Object.fromEntries(ids.objects.map(x=>[x.module,x]));
for(const o of closed.objects){const old=identityMap[o.module];add("provider-object-exact-"+o.module,old&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>o.expected_object[k]===old[k])&&old.binding_match===true&&old.symlink===false);}
add("encoded72parts",closed.objects.reduce((s,x)=>s+x.parts.length,0)===72&&g.encoded_parts===72);
add("raw81937768bytes",closed.objects.reduce((s,x)=>s+x.expected_object.bytes,0)===81937768&&g.total_object_bytes===81937768);
const parent=closed.objects.find(x=>x.module==="OneEightLow111SmallSurvivorSuccessor");
add("actual228-ten-part-reuse",same(parent.parts,P.parent.parts)&&parent.encoding==="base64");
add("actual228-exact-object-identity",["bytes","sha256","git_blob_sha1","permissions"].every(k=>parent.expected_object[k]===P.parent.object[k]));
add("actual228-admission-whole",f["accepted228/ROOT_COMPONENT_ADMISSION.json"]===P.parentAdmission);
add("actual228-raw-receipt-whole-no-reserialization",f["accepted228/LEAN_VERIFICATION.redacted.json"]===P.parentReceipt);
add("actual228-source-whole",f["accepted228/source/OneEightLow111SmallSurvivorSuccessor.lean"]===P.parentSource);
add("actual228-full-audit-whole",f["accepted228/source/OneEightLow111SmallSurvivorSuccessorAudit.lean"]===P.parentAudit);
add("actual228-complete-transport-whole",f["accepted228/OBJECT_TRANSPORT.json"]===P.parentTransport);
add("actual228-prior-full-decoded-custody-reused",P.parentDecode.status==="PASS_EXACT_REMOTE_PARTS_AND_DECODED_ORIGINAL_OBJECT"&&P.parentDecode.part_hashes_verified===true&&P.parentDecode.decoded_object.sha256===parent.expected_object.sha256,{new_decode_or_provider_stage:0});
add("closed-custody-pin-current52",closed.physical_custody_sha256===pin(f["ACCEPTED_OBJECT_IDENTITIES_52.json"]).sha256);
add("physical-custody-executable-pin",r.includes('PHYSICAL_CUSTODY = (53876, "'+pin(f["ACCEPTED_OBJECT_IDENTITIES_52.json"]).sha256+'")')&&r.includes('PHYSICAL_CUSTODY_GIT = "'+pin(f["ACCEPTED_OBJECT_IDENTITIES_52.json"]).git_blob_sha1+'"'));
return {schema:"p196-sole230-independent-data-B-v1",comparisons:rows.length,failed:rows.filter(x=>!x.pass),rows};
}

function reviewC(f,H,D,P){
const rows=[];const add=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const r=f["HOSTED_RUNNER.py"],w=f["HOSTED_WORKFLOW.yml.txt"],a=JSON.parse(f["ACTIVATION.TEMPLATE.json"]),i=JSON.parse(f["INPUT_BINDINGS.json"]),s=JSON.parse(f["SCOPE.json"]),account=JSON.parse(f["CURRENT_ACCOUNTING_OBSERVATION.json"]),hist=JSON.parse(f["PRESERVED_HISTORY.json"]);
const root="research/checkpoints/upper-twelve-positive-return-core-hosted230",workflow=".github/workflows/p196-upper-twelve-positive-return.yml";
add("scope-current-root",D.proposed_root===root&&i.proposed_root===root&&s.proposed_root===root&&r.includes('PACKET = "'+root+'"'));
add("scope-current-workflow",D.proposed_workflow===workflow&&i.proposed_workflow===workflow&&s.proposed_workflow===workflow&&w.includes('fetch("'+workflow+'",100000)'));
add("workflow-push-fixed-branch-and-path",w.includes("      - p196-custody/f86-v163-recovery")&&w.includes("      - "+root+"/ACTIVATION.json")&&w.includes("permissions: {}")&&w.includes("cancel-in-progress: false"));
add("workflow-runner-hashes",w.split(H.fingerprint(r).sha256).length-1===2&&a.approved_runner_sha256===H.fingerprint(r).sha256);
add("workflow-hash-current-template",a.approved_workflow_sha256===H.fingerprint(w).sha256);
add("workflow-fresh-root-no-reuse",w.includes('root.mkdir(exist_ok=False)')&&w.includes('GITHUB_RUN_ATTEMPT"]=="1"'));
add("workflow-full-artifact-always",w.includes("if: always()")&&w.includes("if-no-files-found: error")&&w.includes("compression-level: 0")&&w.includes("retention-days: 90")&&w.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
add("outer14-13-gates",w.includes("    timeout-minutes: 14")&&w.includes("        timeout-minutes: 13")&&i.job_minutes===14&&i.step_minutes===13);
const limits={memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1};
add("exact-native-resource-envelope",same(a.limits,limits)&&same(i.resources,limits)&&same(s.limits,limits));
add("750-and30-reserve",a.runner_budget_seconds===750&&i.runner_budget_seconds===750&&i.final_reserve_seconds===30&&s.runner_budget_seconds===750&&s.final_reserve_seconds===30);
add("disabled-template",a.enabled===false&&a.status.startsWith("DISABLED_"));
for(const k of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"])add("fresh-template-"+k,a[k]===null);
for(const k of ["task","grant","activation_id","current_control_review","operative_ledger"])add("fresh-input-"+k,i.authority[k]===null);
for(const k of ["fresh_task","fresh_fence","fresh_expiry","current_control_peer","grant","activation","operative_ledger"])add("fresh-descriptor-"+k,D[k]===null);
add("no-operative-activation-file",!Object.keys(f).includes("ACTIVATION.json"));
add("current-actor797",i.required_actual_actor.owner==="bowen"&&i.required_actual_actor.agentNumber===797&&r.includes('task["owner"] == "bowen" and task["agentNumber"] == 797'));
add("task-ID-nonempty-and-equal",r.includes('bool(task["taskId"].strip())')&&r.includes('bool(activation["approved_task_id"].strip())')&&r.includes('task["taskId"] == activation["approved_task_id"]'));
add("fence-active-result-expiry-guards",r.includes('task["fence"] >= 1')&&r.includes('task["status"] == "active"')&&r.includes('task["resultEventId"] is None')&&r.includes('int(time.time() * 1000) < task["expiresAt"]'));
add("fresh-dedup-not-assumed",a.deduplication.selected_target_scope_checked===false&&a.deduplication.no_other_selected_target_launch_active===false&&a.deduplication.no_observed_selected_target_acceptance===false&&a.deduplication.old70705_unknown_not_reinterpreted===true);
add("provider-stage-zero-template",same(a.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:36,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
add("helper-definition-after-finalization",r.indexOf("emit_leaf_failure_excerpt(run.report, evidence)",r.indexOf("def main():"))<r.indexOf("complete = run.finalize()",r.indexOf("def main():"))&&r.indexOf("emit_public_admitted_evidence(",r.indexOf("def main():"))>r.indexOf("complete = run.finalize()",r.indexOf("def main():")));
add("helper-control-flow-cancellation-preserved",r.includes('if type(export_error).__name__ == "StoppedBySignal":\n                    raise'));
add("current-cost-observation-consistent",same(i.accounting,account)&&same(s.current_accounting,account)&&same(a.latest_root_accounting_observation,account));
add("exact-total-null-and-permanent70705",account.exact_total_seconds===null&&account.old70705==="INTERRUPTED_UNKNOWN"&&account.unknown_remainder==="UNQUANTIFIED"&&D.exact_total_seconds===null);
add("operative-accounting-unset",a.prior_accounting.prior_consumed_seconds===null&&a.prior_accounting.all_column50_seconds===null&&a.prior_accounting.all_column50_known_lower_bound_seconds===null&&account.fresh_activation_ledger===null&&account.pending_230_target_charge===null);
const dec=s=>{const p=s.split(".");return BigInt(p[0])*10n**13n+BigInt((p[1]||"").padEnd(13,"0"));};
const added=account.new_actual_closed_events.reduce((v,x)=>v+dec(x.actual_added_seconds),0n);
add("exact-known5779-decimal-join",dec(account.prior_original228_failure_observation)+added===dec("5779.5967993129926")&&account.known_lower_bound_seconds==="5779.5967993129926"&&D.known_lower_bound_observation_seconds===account.known_lower_bound_seconds);
for(const [scope,path,charge]of [["224","history/closed224/ROOT_COMPONENT_ADMISSION.json","29.145367693"],["227","history/closed227/ROOT_COMPONENT_ADMISSION.json","40.714909324"],["228r1t2","accepted228/ROOT_COMPONENT_ADMISSION.json","92.621486415"]]){
 const admission=JSON.parse(f[path]),event=account.new_actual_closed_events.find(x=>x.scope===scope),events=hist.events.filter(x=>x.kind===event.kind);
 add("actual-cost-"+scope,admission.cost.actual_whole_wrapper_seconds===charge&&event.actual_added_seconds===charge&&event.already_included_once===true&&events.length===1&&events[0].actual_added_seconds===charge);
}
add("original-failure63-and-not-leaf36",account.original_failed228_charge_already_counted_once==="63.810028137"&&account.failed_leaf_not_separately_added==="36.694869217"&&f["reference/failed228/LEAN_VERIFICATION.redacted.json"]===P.failedReceipt&&f["reference/failed228/compile.log"]===P.failedLog);
add("raw-history-not-reserialized",hist.raw_native_receipts_reserialized===false&&hist.original153_unchanged===true);
add("bootstrap-failure-unknown-preserved",f["transport02/candidate/failure/ROOT_BOOTSTRAP_FAILURE.json"].includes('"bootstrap_transport_charge_seconds": null')||f["transport02/INDEPENDENT_CURRENT_CONTROL_REVIEW.json"].includes('"bootstrap_transport_charge_seconds": null'));
add("120-is-eligibility-only",i.transport02.qualification120.includes("Opening/retry eligibility")&&i.transport02.qualification120.includes("no independent hard120")&&i.transport02.old_suite_rerun===0);
add("DATA-parser-fix-not-new-native-event",account.DATA_decode_correction.not_a_new_native_event===true&&account.DATA_decode_correction.native_unchanged===true);
const obs=JSON.parse(f["CURRENT_PREFREEZE_OBSERVATIONS.json"]);
add("author-draft-status-finding-retained",obs.observations.some(x=>x.kind==="PREFREEZE_AUTHOR_SCOPE_LABEL_CORRECTION"&&x.old_label==="PASS_SMALL_LOW110_SURVIVOR_SUCCESSOR_REPAIR01_CORE"&&x.new_label==="PASS_UPPER_TWELVE_POSITIVE_RETURN_CORE"));
const currentPaths=["SCOPE.json","INPUT_BINDINGS.json","ACTIVATION.TEMPLATE.json","CURRENT_ACCOUNTING_OBSERVATION.json","HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt"];
add("no-misbound-current-transport-publication-field",currentPaths.every(p=>!/"transport_publication"\s*:/.test(f[p]))&&!/"transport_publication"\s*:/.test(JSON.stringify(D)),{actual_transport02_preparation:"b4c01d10969fdb29dc44b62874eb674b1fdd73a7",historical_immutable_acf9_references_preserved:true});
add("candidate-author197-not-executed",P.author_suite_runs===0);
return {schema:"p196-sole230-independent-data-C-v1",comparisons:rows.length,failed:rows.filter(x=>!x.pass),rows};
}
