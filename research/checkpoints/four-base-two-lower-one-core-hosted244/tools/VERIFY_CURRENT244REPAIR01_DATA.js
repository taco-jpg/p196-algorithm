function verifyCurrent244Repair01(C,H) {
 const out=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),fp=t=>H.fingerprint(t),pin=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
 const ck=(label,pass,detail)=>out.push({label,pass:!!pass,detail});
 const O=C.old,F=C.files,J=p=>JSON.parse(F[p]),OJ=p=>JSON.parse(O[p]);
 const r=F["HOSTED_RUNNER.py"],w=F["HOSTED_WORKFLOW.yml.txt"],d=C.delta,md=C.metadata;
 const target=J("TARGET_SPECIFICATION.json"),input=J("INPUT_BINDINGS.json"),act=J("ACTIVATION.TEMPLATE.json"),req=J("ROOT_ACTIVATION_REQUIREMENTS.json"),base=J("BASELINE_ACTUAL_BINDINGS.json"),auth=J("CURRENT_SOURCE_AUTHORITY.json"),q=J("QUERY_INVENTORY.json"),graph=J("SOURCE_IMPORT_CLOSURE.json"),failure=J("ORIGINAL244_FAILURE_REQUIREMENT.json"),plan=J("PUBLICATION_PLAN.json"),account=J("CURRENT_PREPARATION_ACCOUNTING.json");
 function py(v){if(v===null)return"None";if(typeof v==="boolean")return v?"True":"False";if(Array.isArray(v))return"["+v.map(py).join(",")+"]";if(typeof v==="object")return"{"+Object.entries(v).map(([k,x])=>JSON.stringify(k)+":"+py(x)).join(",")+"}";return JSON.stringify(v);}
 ck("actual original244 baseline",base.actual_head==="7a3550d4ca549c018d5f162eeaddb5f0c898c7e9"&&base.actual_run===52645162643&&base.actual_job===162916464604);
 ck("original baseline runner pin",fp(O["HOSTED_RUNNER.py"]).git_blob_sha1==="7ce3bf6e53820013b87a5895072767e5ace9db6c");
 ck("original baseline workflow pin",fp(O["HOSTED_WORKFLOW.yml.txt"]).git_blob_sha1==="1d6062b3a9b5e85500645f28d75c890e741ce8a4");
 ck("original452/16 genuine authority",fp(C.priorPeer).git_blob_sha1==="ae37c690e062895cc5172a06a3d793221368004a"&&base.genuine_control_peer.comparisons===452&&base.genuine_control_peer.assessments===16);
 ck("failed baseline not admitted or diagnostic",base.status==="ACTUALLY_EXECUTED_ORIGINAL244_STRICT_SOURCE_FAILED_NO_ADMISSION"&&base.native_admission_claim===false&&base.diagnostic_mode===false);
 ck("exact1 runner and2 workflow groups",d.runner_groups.length===1&&d.workflow_groups.length===2);
 for(const [kind,path,groups]of[["runner","HOSTED_RUNNER.py",d.runner_groups],["workflow","HOSTED_WORKFLOW.yml.txt",d.workflow_groups]]){
  let f=O[path],b=F[path];
  for(const [i,g]of groups.entries()){ck(kind+" unique forward"+i,f.split(g.before).length===2&&g.occurrences===1);f=f.replace(g.before,g.after);}
  for(const [i,g]of [...groups].reverse().entries()){ck(kind+" unique inverse"+i,b.split(g.after).length===2);b=b.replace(g.after,g.before);}
  ck(kind+" complete forward",f===F[path]);ck(kind+" complete inverse",b===O[path]);
 }
 ck("all engine after TARGETS exact",r.slice(r.indexOf("\nSTANDARD_PINS ="))===O["HOSTED_RUNNER.py"].slice(O["HOSTED_RUNNER.py"].indexOf("\nSTANDARD_PINS =")));
 ck("all runner prefix exact",r.slice(0,r.indexOf("\nTARGETS ="))===O["HOSTED_RUNNER.py"].slice(0,O["HOSTED_RUNNER.py"].indexOf("\nTARGETS =")));
 ck("complete TARGETS literal equals target spec",r.match(/^TARGETS = .+$/m)[0]==="TARGETS = "+py([target]));
 ck("whole input target row equals target spec",eq(input.ordered_targets,[target]));
 ck("sole original target",target.module==="OneEightLow111FourBaseTwoLowerOne"&&eq(act.target_order,[target.module])&&act.maximum_new_targets===1);
 ck("current repaired source whole pin",fp(F["source/OneEightLow111FourBaseTwoLowerOne.lean.txt"]).git_blob_sha1==="5d3334f308c7cfe1424e5a88f063597bac574d79"&&target.source_git_sha1==="5d3334f308c7cfe1424e5a88f063597bac574d79"&&eq(target.source_pin,[18780,"50c9e6324db31c8e5beee2f7ce7e0cf6f13fe18d095f16c88f7a7815d6ee20bc"]));
 ck("complete full audit unchanged",F["source/OneEightLow111FourBaseTwoLowerOneAudit.lean.txt"]===O["source/OneEightLow111FourBaseTwoLowerOneAudit.lean.txt"]);
 for(const key of["source_imports","source_commands","source_queries","audit_pin","audit_git_sha1","audit_imports","audit_commands","audit_queries","literal_declarations"])ck("unchanged target field "+key,eq(target[key],OJ("TARGET_SPECIFICATION.json")[key]));
 ck("current genuine source peer",fp(F["source_peer/CURRENT_SOURCE_REVIEW.json"]).git_blob_sha1==="81d262cf2e03046bfd7d339bf82ee3d2f7b46b37"&&pin(auth.genuine_peer,fp(F["source_peer/CURRENT_SOURCE_REVIEW.json"])));
 ck("actual published source peer bytes",C.publishedPeer===F["source_peer/CURRENT_SOURCE_REVIEW.json"]);
 ck("actual current source publication",target.source_review_publication==="d19db86abcc710f82ef14ccb182b235ccf848f4c"&&target.source_review_path==="research/checkpoints/four-base-two-lower-one-source244-repair01/review/INDEPENDENT_SOURCE_REVIEW.json");
 ck("prior189/21 retained no repeat",auth.prior_full_source_authority.comparisons===189&&auth.prior_full_source_authority.assessments===21&&auth.source_review_or_scalar_suite_repeated===false);
 ck("current105/10 source-only",auth.comparisons===105&&auth.assessments===10&&auth.no_current_target_native_success_claim===true);
 ck("query source byte description",q.compile_gate.includes("18780-byte")&&!q.compile_gate.includes("18356-byte"));
 for(const key of["source_commands","source_queries","audit_commands","audit_queries"])ck("query inventory "+key,eq(q[key],target[key]));
 ck("full17/17 four plus four",eq(q.public_arities,[17,17])&&eq(q.full_literal_arities,[17,17])&&q.source_output_count===4&&q.audit_output_count===4&&q.literal_declarations===2);
 ck("LiteralAudit namespace retained",q.audit_namespace===OJ("QUERY_INVENTORY.json").audit_namespace&&q.physical_native_audit_filename===OJ("QUERY_INVENTORY.json").physical_native_audit_filename);
 const m=OJ("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),id=OJ("ACCEPTED_OBJECT_IDENTITIES_54.json"),og=OJ("SOURCE_IMPORT_CLOSURE.json");
 ck("exact38 manifest and54 identities",m.objects.length===38&&id.objects.length===54);
 ck("closed complete accepted manifest",m.complete===true&&m.unresolved.length===0&&eq(m.target_order,[target.module]));
 ck("all provider graph/order unchanged",eq(graph.accepted_imports,og.accepted_imports)&&eq(graph.topological_order,og.topological_order));
 ck("closure source pin is current",pin(graph.source,auth.source));
 ck("exact38/54/94/90095816 counts",graph.selected_total===38&&graph.historical_identity_count===54&&graph.encoded_parts===94&&graph.total_object_bytes===90095816);
 ck("six live joins remain exact",eq(input.count_joins,{historical:54,selected:38,carriers:38,restored:38,finalized:38,authority:38})&&eq(req.counts,input.count_joins));
 ck("target excluded from providers",graph.target_is_provider===false&&m.objects.every(x=>x.module!==target.module));
 ck("actual accepted242 supplier unchanged",eq(graph.actual_added_supplier,og.actual_added_supplier));
 ck("original provider metadata unchanged",eq(input.provider_selection,OJ("INPUT_BINDINGS.json").provider_selection));
 ck("provider authority unchanged",eq(act.provider_restoration,OJ("ACTIVATION.TEMPLATE.json").provider_restoration));
 ck("limits unchanged600/600/8GiB",eq(act.limits,OJ("ACTIVATION.TEMPLATE.json").limits)&&act.limits.cpu_seconds===600&&act.limits.wall_seconds===600&&act.limits.memory_bytes===8589934592);
 ck("wrapper750 reserve30",act.runner_budget_seconds===750&&input.runner_budget_seconds===750&&input.final_reserve_seconds===30);
 for(const key of["runtime","shared_failure_hook","approved_public_evidence_helper","bootstrap_retry_qualification","runner_http429_transport"])ck("protected metadata "+key,eq(input[key],OJ("INPUT_BINDINGS.json")[key]));
 ck("scope244r1 metadata244repair01",input.scope_id==="244r1"&&act.scope_id==="244r1"&&req.scope_key==="244r1"&&input.metadata_scope==="244repair01"&&req.scope==="244repair01");
 ck("original packet/workflow paths",input.proposed_root===OJ("INPUT_BINDINGS.json").proposed_root&&input.proposed_workflow===OJ("INPUT_BINDINGS.json").proposed_workflow);
 ck("original activation opaque pin",pin(fp(C.originalACT),C.originalACTPin)&&C.originalACTPin.git_blob_sha1==="94e1894df40f0cfc3a4d2756ba81474d3aea3575"&&C.originalACTPin.bytes===100015);
 ck("no operative ACT in current files",!Object.keys(F).some(p=>p==="ACTIVATION.json"||p.endsWith("/ACTIVATION.json")));
 ck("explicit no ACT write or deletion",plan.no_preparation_write_or_delete_of_ACTIVATION_json===true&&req.preparation_must_not_write_or_delete_operative_ACTIVATION_json===true);
 ck("preserved actual ACT in plan/template",pin(plan.preserve_original_ACTIVATION_json_byte_for_byte,C.originalACTPin)&&pin(act.preparation_preserves_original_ACTIVATION_json,C.originalACTPin));
 ck("all current source authority joins",eq(input.reused_source_peer.main,auth.genuine_peer)&&eq(act.current_target_source_peer,auth.genuine_peer)&&eq(req.current_source_peer,auth.genuine_peer));
 ck("two current workflow runner hashes",w.split(fp(r).sha256).length-1===2&&act.approved_runner_sha256===fp(r).sha256);
 ck("current approved workflow hash",act.approved_workflow_sha256===fp(w).sha256);
 for(const [name,path]of Object.entries(input.pin_paths)){const t=F[path]??O[path];ck("current input pin "+name,typeof t==="string"&&pin(fp(t),input.pins[name]),{path});}
 ck("disabled current template",act.enabled===false&&act.status.startsWith("DISABLED_")&&input.authority.enabled===false);
 for(const key of["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task","required_current_control_review"])ck("template fresh null "+key,act[key]===null);
 for(const key of["current_control_peer","approved_task_id","task","fence","expiresAt","activation_id","reviewed_preparation_commit","operative_ledger"])ck("input fresh null "+key,input.authority[key]===null);
 ck("required current peer alias",req.current_control_review_alias===input.proposed_root+"/CURRENT_CONTROL_REVIEW.json"&&input.authority.required_peer_alias===req.current_control_review_alias);
 ck("current independent reviewer Cap",req.expected_current_control_reviewer==="/root/cap_continuation"&&input.authority.expected_current_control_reviewer==="/root/cap_continuation");
 ck("exact797 owner fresh fields",act.required_actual_actor.owner==="bowen"&&act.required_actual_actor.agentNumber===797&&act.required_actual_actor.task===null&&act.required_actual_actor.fence===null&&act.required_actual_actor.expiresAt===null);
 ck("fresh dedup unresolved",act.deduplication.no_other_selected_target_launch_active===false&&act.deduplication.no_observed_selected_target_acceptance===false&&act.deduplication.selected_target_scope_checked===false);
 ck("original failure exact scope",failure.run_id===52645162643&&failure.job_id===162916464604&&failure.head===base.actual_head&&failure.original_scope==="244");
 ck("full failure closure mandatory/unresolved",failure.required_before_fresh_activation===true&&failure.raw_original_log===null&&failure.complete_original_receipt===null&&failure.whole_wrapper_seconds===null&&failure.unique_cost_closure===null);
 ck("compile leaf not whole cost",failure.Root_reported_compile_leaf_seconds==="4.718312296"&&failure.leaf_added_separately===false&&account.original244_failed_cost.whole_wrapper_seconds===null);
 ck("Root current failure mapping",failure.Root_activation_scope_mapping==="244r1 -> original244 complete failure closure"&&act.original244_complete_failure_and_cost_closure===null);
 ck("external832 recovery ownership",failure.recovery_request===19854&&failure.recovery_owner.includes("External832"));
 ck("unknown70705 never zero/exact",account.exact_total_seconds===null&&account.prior_consumed_seconds===null&&account.old70705_status==="INTERRUPTED_UNKNOWN"&&account.unknown_historical_remainder==="UNQUANTIFIED");
 ck("known Root observation only",account.known_lower_bound_seconds==="10649.7066883799926"&&account.fresh_operative_ledger===null&&account.no_new_execution_or_cost_addition===true);
 ck("operative current ledger remains null",act.prior_accounting.all_column50_known_lower_bound_seconds===null&&act.prior_accounting.all_column50_seconds===null&&act.prior_accounting.prior_consumed_seconds===null);
 ck("13 documents352 operations30 orders",md.document_count===13&&md.operation_count===352&&md.order_group_count===30&&md.documents.every(x=>x.whole_forward&&x.whole_inverse));
 for(const doc of md.documents)ck("exact metadata document binding "+doc.path,(doc.before===null||pin(doc.before,fp(O[doc.path])))&&pin(doc.after,fp(F[doc.path])));
 return {schema:"p196-native244repair01-author-current-comparisons-v1",status:out.every(x=>x.pass)?"PASS_CURRENT_AUTHOR_DATA":"FAIL_CURRENT_AUTHOR_DATA",total:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,checks:out,qualification:"Author current DATA only. Prior452/16 controls and105/10 source authorities are retained without rerun; genuine current review is Cap-owned.",native:0,provider:0,source_suite:0,old_suite:0,ref:0};
}