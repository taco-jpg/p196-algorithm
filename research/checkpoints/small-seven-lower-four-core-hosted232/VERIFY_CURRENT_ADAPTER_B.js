function verify232B(f,B,H,C){
 const rows=[],add=(id,p,detail)=>rows.push({id,pass:!!p,...(detail===undefined?{}:{detail})}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinok=(body,p)=>{if(typeof body!=="string")return false;const h=H.fingerprint(body);return["bytes","sha256","git_blob_sha1"].every(k=>h[k]===p[k]);};
 const r=f["HOSTED_RUNNER.py"],w=f["HOSTED_WORKFLOW.yml.txt"],i=JSON.parse(f["INPUT_BINDINGS.json"]),a=JSON.parse(f["ACTIVATION.TEMPLATE.json"]),g=JSON.parse(f["SOURCE_IMPORT_CLOSURE.json"]),m=JSON.parse(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),ids=JSON.parse(f["ACCEPTED_OBJECT_IDENTITIES_52.json"]),scope=JSON.parse(f["PREPARATION_SCOPE.json"]);
 const selected=JSON.parse(r.match(/^SELECTED_PROVIDERS = (.+)$/m)[1]),t=i.ordered_targets[0],oldM=JSON.parse(B["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),oldG=JSON.parse(B["SOURCE_IMPORT_CLOSURE.json"]);
 add("historical52-whole-unchanged",f["ACCEPTED_OBJECT_IDENTITIES_52.json"]===B["ACCEPTED_OBJECT_IDENTITIES_52.json"]&&ids.objects.length===52);
 add("all36-provider-records-whole",same(m.objects,oldM.objects)&&m.objects.length===36);
 add("all36-provider-import-rows-whole",same(g.accepted_imports,oldG.accepted_imports)&&same(m.accepted_imports,oldM.accepted_imports));
 add("one-direct228-import",same(t.source_imports,["OneEightLow111SmallSurvivorSuccessor"])&&same(g.direct_imports,t.source_imports));
 const seen=new Set(),active=new Set(),order=[];function visit(n){if(n==="Std")return;if(active.has(n))throw Error("cycle");if(seen.has(n))return;active.add(n);if(!Array.isArray(g.accepted_imports[n]))throw Error("missing "+n);g.accepted_imports[n].forEach(visit);active.delete(n);seen.add(n);order.push(n);}t.source_imports.forEach(visit);
 add("minimal36-source-derived-closure",seen.size===36&&same(order,selected)&&same(selected,m.objects.map(o=>o.module)));
 add("no-231-or-new-target-as-provider",!selected.includes(t.module)&&!selected.includes("OneEightLow111SmallFourFiniteExit"));
 add("72-parts-81937768-bytes",m.objects.reduce((n,o)=>n+o.parts.length,0)===72&&m.objects.reduce((n,o)=>n+o.expected_object.bytes,0)===81937768);
 for(const[k,v]of Object.entries({historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}))add("count-"+k,i.count_joins[k]===v&&scope.counts[k]===v);
 for(const [name,fragment]of [["historical","len(recorded) == 52"],["selected","len(SELECTED_PROVIDERS) == 36"],["carriers","len(carriers) == 36"],["restored","len(self.provider_paths) == 36"],["finalized",'len(self.report["restored_accepted_objects"]) == 36'],["authority",'"accepted_modules": 36']])add("live-"+name,r.includes(fragment));
 add("success-and-authority-labels",r.includes("PASS_SMALL_SEVEN_LOWER_FOUR_CORE")&&r.includes("ROOT_APPROVED_SMALL_SEVEN_LOWER_FOUR_CORE_ACCEPTED_OBJECTS_ONLY")&&r.includes("return len(admitted) == 1"));
 add("scope-paths",i.proposed_root===C.root&&scope.root===C.root&&i.proposed_workflow===C.workflowPath&&scope.workflow===C.workflowPath&&w.includes(C.workflowPath));
 add("workflow-two-runner-pins",w.split(H.fingerprint(r).sha256).length-1===2&&a.approved_runner_sha256===H.fingerprint(r).sha256&&a.approved_workflow_sha256===H.fingerprint(w).sha256);
 add("artifact-current-name",i.artifact_name_pattern==="p196-small-seven-lower-four-core-native-{run_id}-{run_attempt}"&&w.includes("name: p196-small-seven-lower-four-core-native-"));
 add("new-result-schema",r.includes(i.native_result_schema)&&i.native_result_schema==="p196-small-seven-lower-four-native232-result-v1");
 add("disabled-and-no-activation",a.enabled===false&&!Object.keys(f).includes("ACTIVATION.json")&&a.current_control_review_pin===null&&a.activation_id===null&&a.task===null&&a.approved_task_id===null&&a.approved_preparation_commit===null);
 add("current797-fence-and-expiry",r.includes('task["agentNumber"] == 797')&&r.includes('task["fence"] >= 1')&&r.includes('int(time.time() * 1000) < task["expiresAt"]'));
 add("fresh-authority-unset",Object.values(i.authority).every(x=>x===null)&&a.prior_accounting.all_column50_known_lower_bound_seconds===null);
 add("unchanged600-resources",same(a.limits,JSON.parse(B["ACTIVATION.TEMPLATE.json"]).limits)&&a.limits.cpu_seconds===600&&a.limits.wall_seconds===600&&a.runner_budget_seconds===750&&i.final_reserve_seconds===30);
 add("outer14-13-and-full-artifact",w.includes("    timeout-minutes: 14")&&w.includes("        timeout-minutes: 13")&&w.includes("if: always()")&&w.includes("if-no-files-found: error"));
 add("helper-post-finalization",r.indexOf("emit_public_admitted_evidence(",r.indexOf("def main():"))>r.indexOf("complete = run.finalize()",r.indexOf("def main():")));
 for(const path of ["accepted228/ROOT_COMPONENT_ADMISSION.json","accepted228/LEAN_VERIFICATION.redacted.json","accepted228/OBJECT_TRANSPORT.json","failure/original228/LEAN_VERIFICATION.redacted.json","failure/original228/compile.log"])add("opaque-actual-history-"+path,f[path]===B[path]);
 add("parent-custody-report-whole",f["PARENT_CUSTODY_BINDINGS.json"]===B["PARENT_CUSTODY_BINDINGS.json"]);
 const account=JSON.parse(f["CURRENT_PREPARATION_ACCOUNTING.json"]);
 add("5779-observation-not-exact-total",account.known_lower_bound_seconds==="5779.5967993129926"&&account.exact_total_seconds===null&&account.old70705==="INTERRUPTED_UNKNOWN"&&account.unknown_remainder==="UNQUANTIFIED"&&account.fresh_activation_ledger===null);
 add("actual-parent-cost-once",account.actual228.wrapper_seconds==="92.621486415"&&account.actual228.charge_must_not_be_added_again===true&&account.previous_baseline_observation.actual228_whole_wrapper_charge_once==="63.810028137");
 const dec=s=>{const p=s.split(".");return BigInt(p[0])*10n**13n+BigInt((p[1]||"").padEnd(13,"0"));};
 add("all-new-closed-costs-once",dec(account.previous_baseline_observation.known_lower_bound_seconds)+dec(account.actual228.wrapper_seconds)+account.current_other_closed_events.reduce((x,e)=>x+dec(e.actual_added_seconds),0n)===dec(account.known_lower_bound_seconds));
 add("source-peer-pending-parent-qualified",JSON.parse(f["ACCEPTED_PARENT_STATUS_JOIN.json"]).original_pending_parent_notes_historical===true&&JSON.parse(f["ACCEPTED_PARENT_STATUS_JOIN.json"]).current_actual228_admission.git_blob_sha1==="90c0e2b005f8568e6dbef48e29d0daeea483b4d5");
 const pending=JSON.parse(f["ADAPTATION_BASELINE_STATUS.json"]),late=JSON.parse(f["LATE_231_CONTROL_PEER_JOIN.json"]);
 add("pending231-assembly-snapshot-retained",pending.current231_peer===null&&pending.native231_acceptance_claim===false&&pending.actual_executed_baseline.scope==="228r1t2");
 add("completed231-peer-currently-joined",late.comparisons===509&&late.assessments===16&&late.current232_peer_still_required===true&&late.native231_admission_claim===false&&same(a.late_intermediate231_genuine_peer,late)&&same(i.late_intermediate231_genuine_peer,late));
 const docs=JSON.parse(f["EXACT_METADATA_DELTA.json"]).documents,ldocs=JSON.parse(f["LATE_231_PEER_EXACT_DELTA.json"]).documents;
 for(const doc of [...docs,...ldocs]){
  const old=f[doc.before_path],current=f[doc.after_path];add("metadata-pin-"+doc.id,pinok(old,doc.before_pin)&&pinok(current,doc.after_pin));
  for(const reverse of [false,true]){const obj=JSON.parse(reverse?current:old);let ok=true;for(const op of reverse?[...doc.operations].reverse():doc.operations){const kind=reverse?(op.kind==="add"?"remove":op.kind==="remove"?"add":op.kind):op.kind,pre=reverse?op.after:op.before,post=reverse?op.before:op.after;if(kind==="add"){if(Object.prototype.hasOwnProperty.call(obj,op.key))ok=false;obj[op.key]=post;}else{if(!same(obj[op.key],pre))ok=false;if(kind==="remove")delete obj[op.key];else obj[op.key]=post;}}const ordered={};(reverse?doc.before_key_order:doc.after_key_order).forEach(k=>ordered[k]=obj[k]);add("metadata-whole-"+(reverse?"inverse-":"forward-")+doc.id,ok&&JSON.stringify(ordered,null,2)+"\n"===(reverse?old:current));}
 }
 add("metadata8groups65operations",docs.length===8&&docs.reduce((n,x)=>n+x.operations.length,0)===65);
 add("late-peer2groups4operations",ldocs.length===2&&ldocs.reduce((n,x)=>n+x.operations.length,0)===4);
 return {schema:"p196-sole232-current-author-data-B-v1",comparisons:rows.length,failed:rows.filter(x=>!x.pass),rows};
}
return {verify232B};