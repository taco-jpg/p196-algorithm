function verify237repair01Current(F,B,I0,oldIndex,built,md,H,actual){
 const rows=[];const ck=(name,pass,detail)=>rows.push({name,pass:!!pass,...(!pass&&detail!==undefined?{detail}: {})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),eqpin=(a,b)=>["bytes","sha256","git_blob_sha1"].every(k=>a?.[k]===b?.[k]);
 const r=F["HOSTED_RUNNER.py"],w=F["HOSTED_WORKFLOW.yml.txt"],I=JSON.parse(F["INPUT_BINDINGS.json"]),T=JSON.parse(F["ACTIVATION.TEMPLATE.json"]),G=JSON.parse(F["SOURCE_IMPORT_CLOSURE.json"]),Q=JSON.parse(F["QUERY_INVENTORY.json"]),SA=JSON.parse(F["CURRENT_SOURCE_AUTHORITY.json"]),FC=JSON.parse(F["CURRENT_FAILURE_CUSTODY.json"]),AC=JSON.parse(F["CURRENT_PREPARATION_ACCOUNTING.json"]),BA=JSON.parse(F["BASELINE_ACTUAL_CONTROL_BINDINGS.json"]),req=JSON.parse(F["ROOT_ACTIVATION_REQUIREMENTS.json"]);
 ck("actual executed head runner exact",actual.runner.text===B["HOSTED_RUNNER.py"].text);
 ck("actual executed head workflow exact",actual.workflow.text===B["HOSTED_WORKFLOW.yml.txt"].text);
 for(const[label,groups,before,after,expected]of [["runner",built.runner_groups,B["HOSTED_RUNNER.py"].text,r,6],["workflow",built.workflow_groups,B["HOSTED_WORKFLOW.yml.txt"].text,w,8]]){
  ck(label+" exact group count",groups.length===expected);let f=before,back=after;
  for(const[gidx,g]of groups.entries()){const n=f.split(g.before).length-1;ck(label+" forward unique group "+gidx,n===g.occurrences);if(n===g.occurrences)f=f.split(g.before).join(g.after);}
  ck(label+" full forward",f===after);
  for(const[gidx,g]of [...groups].reverse().entries()){const n=back.split(g.after).length-1;ck(label+" inverse unique group "+gidx,n===g.occurrences);if(n===g.occurrences)back=back.split(g.after).join(g.before);}
  ck(label+" whole inverse",back===before);
 }
 ck("current target object exact",same(JSON.parse(F["TARGET_SPECIFICATION.json"]),built.target));
 const strippedTargets=r.match(/^TARGETS = (.*)$/m)[1].replace(/"(?:\\.|[^"\\])*"/g,'""');
 ck("no Python-invalid JSON literal tokens",!/\b(null|true|false)\b/.test(strippedTargets));
 ck("current source15104/ec6 exact",eqpin(H.fingerprint(F["source/OneEightLow111ThirteenCompleteSuccessor.lean.txt"]),SA.source)&&SA.source.bytes===15104&&SA.source.git_blob_sha1==="ec6ff5ab5b93b21bd5f084562345af0c175b74bc");
 ck("whole audit27974/273885 exact",eqpin(H.fingerprint(F["source/OneEightLow111ThirteenCompleteSuccessorAudit.lean.txt"]),SA.full_audit)&&SA.full_audit.git_blob_sha1==="27388573e77d3b027356844cd71e484deeddb5fd");
 const peer=JSON.parse(F["source_peer/CURRENT_SOURCE_REVIEW.json"]);
 ck("whole genuine Root22/8 source peer exact",eqpin(H.fingerprint(F["source_peer/CURRENT_SOURCE_REVIEW.json"]),SA.current_genuine_review.main));
 ck("genuine peer exact current source and audit",eqpin(peer.source,SA.source)&&eqpin(peer.full_audit,SA.full_audit));
 ck("genuine current source assessment counts bound",peer.current_focused_comparisons===22&&peer.current_mathematical_assessments===8&&peer.current_failed===0);
 ck("prior source108/22 retained without rerun",peer.retained_original_source_comparisons===108&&peer.retained_original_assessments===22&&peer.old_suites_rerun===0);
 const commands=t=>t.split("\n").map(x=>x.trim()).filter(x=>/^#(check|print axioms)\b/.test(x));
 ck("complete2 source queries exactly ordered",same(commands(F["source/OneEightLow111ThirteenCompleteSuccessor.lean.txt"]),Q.source_commands)&&Q.source_output_count===2);
 ck("complete2 audit queries exactly ordered",same(commands(F["source/OneEightLow111ThirteenCompleteSuccessorAudit.lean.txt"]),Q.audit_commands)&&Q.audit_output_count===2);
 ck("full17 public and literal one declaration",Q.public_arity===17&&Q.full_literal_arity===17&&Q.literal_declarations===1&&Q.total_ordered_outputs===4);
 ck("descriptive source byte count current",Q.compile_gate.includes("15104-byte")&&!Q.compile_gate.includes("14965-byte"));
 ck("source direct imports unchanged",same(F["source/OneEightLow111ThirteenCompleteSuccessor.lean.txt"].split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim()),built.target.source_imports));
 ck("all provider edges exact baseline",same(G.accepted_imports,JSON.parse(B["SOURCE_IMPORT_CLOSURE.json"].text).accepted_imports));
 ck("all provider topological entries exact baseline",same(G.required_topological_order,JSON.parse(B["SOURCE_IMPORT_CLOSURE.json"].text).required_topological_order));
 ck("graph exact current source and whole audit",eqpin(G.source,SA.source)&&eqpin(G.audit,SA.full_audit));
 ck("graph39/55/92 complete",G.required_provider_count===39&&G.known_accepted_provider_count===39&&G.historical_identity_count_available===55&&G.final_encoded_parts===92&&G.final_decoded_object_bytes===88785968&&G.unresolved.length===0);
 const ids=JSON.parse(B["ACCEPTED_OBJECT_IDENTITIES_55.json"].text),manifest=JSON.parse(B["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"].text),selected=I.provider_selection.selected39;
 ck("55 actual historical identity rows",ids.objects.length===55);
 ck("39 unchanged accepted carrier rows",manifest.objects.length===39);
 ck("92 actual ordered carrier parts",manifest.objects.reduce((n,x)=>n+x.parts.length,0)===92);
 ck("actual selected carrier membership39",same(manifest.objects.map(x=>x.module).sort(),[...selected].sort())&&new Set(selected).size===39);
 ck("target absent from providers",!selected.includes(built.target.module));
 ck("actual decoded provider bytes88785968",ids.objects.filter(x=>selected.includes(x.module)).reduce((n,x)=>n+x.bytes,0)===88785968);
 ck("live identity55 gate",r.includes("require(len(recorded) == 55"));
 ck("live selected39 gate",r.includes("require(len(SELECTED_PROVIDERS) == 39"));
 ck("live carrier39 gate",r.includes("require(len(carriers) == 39"));
 ck("live restored39 gate",r.includes("require(len(self.provider_paths) == 39"));
 ck("live finalization39 gate",r.includes('len(self.report["restored_accepted_objects"]) == 39'));
 ck("live authority39 gate",r.includes('"accepted_modules": 39,'));
 ck("input all6 count joins exact",same(I.count_joins,{historical:55,selected:39,carriers:39,restored:39,finalized:39,authority:39}));
 const oldRows=new Map(oldIndex.members.map(x=>[x.path,x.pin]));
 for(const[k,p]of Object.entries(I.pins)){const path=I.pin_paths[k],found=F[path]!==undefined?H.fingerprint(F[path]):oldRows.get(path);ck("input pin "+k+" exact current or retained origin",eqpin(p,found),{path,p,found});}
 ck("template current runner SHA",T.approved_runner_sha256===H.fingerprint(r).sha256);
 ck("template current workflow SHA",T.approved_workflow_sha256===H.fingerprint(w).sha256);
 ck("workflow exact current runner SHA twice",w.split(H.fingerprint(r).sha256).length-1===2);
 ck("dedicated workflow path bound",w.includes(built.workflow));
 ck("dedicated packet path twice",w.split(built.root).length-1===2);
 ck("template disabled",T.enabled===false);
 for(const k of ["activation_id","approved_preparation_commit","approved_task_id","task","current_control_review_pin"])ck("template fresh "+k+" null",T[k]===null);
 for(const k of ["current_control_peer","approved_task_id","task","fence","expiresAt","activation_id","reviewed_preparation_commit","operative_ledger"])ck("input fresh "+k+" null",I.authority[k]===null);
 ck("exact mandatory operative current-peer alias",T.required_current_control_review.path===built.root+"/CURRENT_CONTROL_REVIEW.json"&&I.authority.required_peer_alias===T.required_current_control_review.path&&req.current_control_peer_alias===T.required_current_control_review.path);
 ck("fresh797 guard preserved",r.includes('task["owner"] == "bowen" and task["agentNumber"] == 797')&&r.includes('task["fence"] >= 1'));
 ck("nonempty task guards retained",r.includes('bool(task["taskId"].strip())')&&r.includes('bool(activation["approved_task_id"].strip())'));
 ck("600/600/8GiB resource metadata unchanged",same(I.resources,I0.resources)&&same(T.limits,JSON.parse(B["ACTIVATION.TEMPLATE.json"].text).limits)&&I.resources.cpu_seconds===600&&I.resources.wall_seconds===600&&I.resources.memory_bytes===8589934592);
 ck("original750 wrapper/30 reserve retained",r.includes("RUNNER_BUDGET_NS = 750 * 10**9")&&r.includes("FINAL_RESERVE_NS = 30 * 10**9")&&I.runner_budget_seconds===750&&I.final_reserve_seconds===30);
 ck("same14/13 outer gates",w.includes("timeout-minutes: 14")&&w.includes("timeout-minutes: 13"));
 ck("one target finalization still exact",r.includes('return len(admitted) == 1')&&T.maximum_new_targets===1&&T.target_order.length===1);
 ck("original public helper whole suffix unchanged",r.slice(r.indexOf("def emit_leaf_failure_excerpt("))===B["HOSTED_RUNNER.py"].text.slice(B["HOSTED_RUNNER.py"].text.indexOf("def emit_leaf_failure_excerpt(")));
 ck("same complete approved retry method retained",r.includes(actual.downloadMethod));
 ck("old baseline complete and transport peers retained",eqpin(H.fingerprint(F["reference/prior237/CURRENT_CONTROL_REVIEW.json"]),BA.retained_complete_control_peer)&&eqpin(H.fingerprint(F["reference/baseline237transport01/CURRENT_CONTROL_REVIEW.json"]),BA.current_joint_transport_peer));
 ck("old1228/16 plus177/14 retained no rerun",BA.retained_control_comparisons===1228&&BA.retained_control_assessments===16&&BA.current_joint_transport_comparisons===177&&BA.current_joint_transport_assessments===14&&BA.old_suites_rerun===0);
 ck("failure exact fixed run artifact digest",FC.run_id===52618671470&&FC.job_id===162827244351&&FC.head==="3b86a5fb569b01c85449776013f1083ad9d43652"&&FC.artifact_id===18186756242&&FC.artifact_bytes===1562333&&FC.artifact_sha256==="5534080291d401c2966259d34038649b517f8348448e70675b83a175dab449ea");
 ck("sanitized visibility3419 exact",eqpin(H.fingerprint(F["failure/237transport01/COMPILE_VISIBILITY.log"]),FC.sanitized_visibility)&&FC.sanitized_visibility.bytes===3419);
 ck("original3420 log and receipt remain unfilled",FC.expected_raw_log_bytes===3420&&FC.complete_raw_log===null&&FC.complete_original_receipt===null);
 ck("whole charge unknown not zero and leaf not added",FC.whole_wrapper_seconds===null&&FC.cost_unknown_not_zero===true&&FC.leaf_charge_added===false&&FC.observed_compile_seconds==="0.873744899");
 ck("original failure mandatory before activation",T.required_original_failure_before_activation.required===true&&T.required_original_failure_before_activation.satisfied===false&&req.complete_failure_custody_satisfied===false);
 ck("current known lower frozen exact, totals unknown",AC.known_lower_bound_seconds==="10114.4518298969926"&&AC.exact_total===null&&AC.old70705==="INTERRUPTED_UNKNOWN"&&AC.unknown_remainder==="UNQUANTIFIED"&&AC.operative_ledger===null);
 ck("eight whole metadata forward/inverses retained",md.document_count===8&&md.documents.every(x=>x.whole_forward===true&&x.whole_inverse===true));
 for(const d of md.documents){ck("metadata "+d.path+" exact before",eqpin(H.fingerprint(B[d.path].text),d.before));ck("metadata "+d.path+" exact after",eqpin(H.fingerprint(F[d.path]),d.after));}
 ck("current input qualification describes failed237transport01",I.qualification.includes("actually executed failed237transport01")&&!I.qualification.includes("Final custody closes only"));
 ck("no operative activation file",!Object.keys(F).some(p=>/(^|\/)ACTIVATION\.json$/.test(p)));
 return {schema:"p196-native237repair01-current-author-data-v1",status:rows.every(x=>x.pass)?"PASS":"CURRENT_DATA_FINDING",count:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),rows,old_source_or_control_suites_rerun:0,native_or_provider_execution:0};
}
