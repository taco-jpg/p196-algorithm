return function check242RepairPreparation(H,F,B,A,P) {
 const rows=[],ck=(id,v)=>rows.push({id,pass:v===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),j=p=>JSON.parse(F[p]);
 const pin=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
 const d=j("EXACT_CONTROLLER_DELTA.json"),md=j("EXACT_METADATA_DELTA.json"),t=j("TARGET_SPECIFICATION.json"),old=JSON.parse(B["TARGET_SPECIFICATION.json"]),i=j("INPUT_BINDINGS.json"),a=j("ACTIVATION.TEMPLATE.json"),q=j("QUERY_INVENTORY.json"),g=j("SOURCE_IMPORT_CLOSURE.json"),m=j("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),ids=j("ACCEPTED_OBJECT_IDENTITIES_53.json"),failure=j("ORIGINAL_FAILURE_PREREQUISITES.json"),account=j("CURRENT_PREPARATION_ACCOUNTING.json"),req=j("ROOT_ACTIVATION_REQUIREMENTS.json"),sa=j("CURRENT_SOURCE_AUTHORITY.json");
 const r=F["HOSTED_RUNNER.py"],w=F["HOSTED_WORKFLOW.yml.txt"],py=x=>x===null?"None":x===true?"True":x===false?"False":Array.isArray(x)?"["+x.map(py).join(",")+"]":typeof x==="object"?"{"+Object.entries(x).map(([k,v])=>JSON.stringify(k)+":"+py(v)).join(",")+"}":JSON.stringify(x);
 ck("actual executed baseline runner exact",A.runner.raw===B["HOSTED_RUNNER.py"]&&A.runner.pin.git_blob_sha1==="cd5dc8ce3aff089082f9a3e672a65baa7c1183ce");
 ck("actual executed baseline workflow exact",A.workflow.raw===B["HOSTED_WORKFLOW.yml.txt"]&&A.workflow.pin.git_blob_sha1==="93873fc7c9128f266f414b3a9190773b04478f86");
 ck("actual executed current peer exact",A.current_control_review.pin.git_blob_sha1==="224e95338e3df89403d164948a101b3a395d1998");
 ck("prior459/16 authority reused",JSON.parse(A.current_control_review.raw).comparisons.total_passing===459&&JSON.parse(A.current_control_review.raw).assessments===16);
 for(const [kind,path] of [["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"]]){
  const groups=d[kind+"_groups"];let fw=B[path];
  for(let n=0;n<groups.length;n++){const x=groups[n];ck(kind+" forward span "+n,fw.split(x.before).length-1===x.occurrences);fw=fw.split(x.before).join(x.after);}
  ck(kind+" whole forward",fw===F[path]);let back=F[path];
  for(let n=groups.length-1;n>=0;n--){const x=groups[n];ck(kind+" inverse span "+n,back.split(x.after).length-1===x.occurrences);back=back.split(x.after).join(x.before);}
  ck(kind+" whole inverse",back===B[path]);
  ck(kind+" current pin",pin(H.fingerprint(F[path]),d["current_"+kind]));
 }
 ck("exact6/8 groups",d.runner_group_count===6&&d.workflow_group_count===8);
 ck("runner exact current target",r.includes("TARGETS = "+py([t])+"\nSTANDARD_PINS ="));
 ck("input exact current target",eq(i.ordered_targets,[t]));
 const allowed=["source_pin","source_git_sha1","source_review_blob","source_review_publication","source_review_path","source_review_origin","source_review_scope","source_origin_publication","source_origin_root","source_status"];
 for(const k of Object.keys(old))if(!allowed.includes(k))ck("unchanged target field:"+k,eq(old[k],t[k]));
 ck("current source exact published repair",H.fingerprint(F["source/OneEightLow111FourLowerFiniteExit.lean.txt"]).git_blob_sha1==="c48fe9d5bce031b5a0e61c6cc5ac5ed03427bfa6");
 ck("current source target bytes and SHA",eq(t.source_pin,[18637,H.fingerprint(F["source/OneEightLow111FourLowerFiniteExit.lean.txt"]).sha256]));
 ck("whole full audit unchanged",F["source/OneEightLow111FourLowerFiniteExitAudit.lean.txt"]===B["source/OneEightLow111FourLowerFiniteExitAudit.lean.txt"]&&t.audit_git_sha1==="9863d0448f8d9a08f93f9981ccc2a5afb8ff3365");
 ck("source peer exact genuine85/9",H.fingerprint(F["source_peer/CURRENT_SOURCE_REVIEW.json"]).git_blob_sha1==="f7d9a11e7801cc290680a6fefa169c8c6921927f"&&JSON.parse(F["source_peer/CURRENT_SOURCE_REVIEW.json"]).current_comparisons===85&&JSON.parse(F["source_peer/CURRENT_SOURCE_REVIEW.json"]).manual_assessments===9);
 ck("actual Root source publication",t.source_review_publication===P.commit&&t.source_review_path===P.path&&P.whole_readback===true);
 ck("source authority joins actual publication",sa.peer_publication===P.commit&&sa.published_main.git_blob_sha1===P.git_blob_sha1);
 ck("query source and peer joins",pin(q.source_pin,H.fingerprint(F["source/OneEightLow111FourLowerFiniteExit.lean.txt"]))&&q.source_peer_publication===P.commit);
 ck("source description18637 corrected",q.compile_gate.includes("18637")&&!q.compile_gate.includes("18600"));
 ck("full literal description remains17475",q.full_literal_audit_gate===JSON.parse(B["QUERY_INVENTORY.json"]).full_literal_audit_gate);
 ck("full17/17 and4+4 retained",eq(q.public_arities,[17,17])&&eq(q.full_literal_arities,[17,17])&&q.source_output_count===4&&q.audit_output_count===4);
 ck("manifest exact d76",F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]===B["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]&&H.fingerprint(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).git_blob_sha1==="d76c6e793b80a1abfbb42aa96a542de16e27a744");
 ck("identity53 exact",F["ACCEPTED_OBJECT_IDENTITIES_53.json"]===B["ACCEPTED_OBJECT_IDENTITIES_53.json"]&&ids.objects.length===53);
 ck("same37 carriers and82 parts",m.objects.length===37&&m.objects.reduce((s,x)=>s+x.parts.length,0)===82);
 ck("same85535160 decoded bytes",m.objects.reduce((s,x)=>s+x.expected_object.bytes,0)===85535160);
 ck("unchanged accepted imports",eq(g.accepted_imports,JSON.parse(B["SOURCE_IMPORT_CLOSURE.json"]).accepted_imports));
 ck("unchanged topological provider order",eq(g.topological_order,JSON.parse(B["SOURCE_IMPORT_CLOSURE.json"]).topological_order));
 ck("same source direct import",eq(t.source_imports,["OneEightLow111FourMiddleSuccessor"])&&eq(g.direct_imports,t.source_imports));
 ck("provider target exclusion",!g.topological_order.includes(t.module));
 ck("all six count joins exact",eq(i.count_joins,{historical:53,selected:37,carriers:37,restored:37,finalized:37,authority:37}));
 ck("resources unchanged",eq(a.limits,JSON.parse(B["ACTIVATION.TEMPLATE.json"]).limits)&&eq(i.resources,JSON.parse(B["INPUT_BINDINGS.json"]).resources));
 ck("budgets unchanged750/30 and14/13",a.runner_budget_seconds===750&&i.runner_budget_seconds===750&&i.final_reserve_seconds===30&&i.job_minutes===14&&i.step_minutes===13);
 ck("failure hook metadata unchanged",eq(i.shared_failure_hook,JSON.parse(B["INPUT_BINDINGS.json"]).shared_failure_hook));
 ck("public exporter metadata unchanged",eq(i.approved_public_evidence_helper,JSON.parse(B["INPUT_BINDINGS.json"]).approved_public_evidence_helper));
 ck("runtime and restoration transport unchanged",eq(i.runtime,JSON.parse(B["INPUT_BINDINGS.json"]).runtime)&&eq(i.runner_http429_transport,JSON.parse(B["INPUT_BINDINGS.json"]).runner_http429_transport));
 for(const [key,path] of Object.entries(i.pin_paths))ck("current input pin:"+key,typeof F[path]==="string"&&pin(H.fingerprint(F[path]),i.pins[key]));
 ck("root review alias exact",req.current_control_review_alias===i.proposed_root+"/CURRENT_CONTROL_REVIEW.json"&&i.authority.required_peer_alias===req.current_control_review_alias&&w.includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")'));
 ck("current scope root and workflow",i.scope_id==="242repair01"&&i.proposed_root==="research/checkpoints/four-lower-finite-exit-core-hosted242-repair01"&&i.proposed_workflow===".github/workflows/p196-four-lower-finite-exit-repair01-core.yml");
 ck("disabled fresh authority",a.enabled===false&&a.task===null&&a.activation_id===null&&a.approved_task_id===null&&a.approved_preparation_commit===null&&a.current_control_review_pin===null&&a.required_current_control_review===null);
 ck("fresh Root797 guard retained",a.required_actual_actor.owner==="bowen"&&a.required_actual_actor.agentNumber===797&&a.required_actual_actor.task===null&&a.required_actual_actor.fence===null&&a.required_actual_actor.expiresAt===null&&r.includes('task["agentNumber"] == 797'));
 ck("template exact current executable pins",a.approved_runner_sha256===H.fingerprint(r).sha256&&a.approved_workflow_sha256===H.fingerprint(w).sha256);
 ck("workflow current runner hash two joins",w.split(H.fingerprint(r).sha256).length-1===2);
 ck("original failure closure remains mandatory",failure.required_before_activation===true&&req.original_failure_closure_required===true&&req.original_failure_closure===null&&a.required_original_failure_closure===null);
 ck("original actual tuple retained",failure.original_native.run_id===52635306326&&failure.original_native.job_id===162883485765&&failure.original_native.head==="a3f8f5f48b821b93f422e0b7fb6698e18e2248e7"&&failure.original_native.artifact_id===18191919254);
 ck("no invented full receipt/cost/raw log",failure.complete_original_public_receipt===null&&failure.unique_whole_cost===null&&failure.whole_wrapper_seconds===null&&failure.raw_log_identity===null);
 ck("rendered/raw distinction retained",failure.rendered_bytes===2385&&failure.reported_raw_bytes===2386&&failure.raw_log_not_reconstructed===true);
 ck("leaf not recharged",failure.leaf_seconds==="25.850446370"&&failure.leaf_seconds_not_a_whole_charge===true&&account.original242_failure.whole_wrapper_seconds===null&&account.original242_failure.leaf_not_added_separately===true);
 ck("historical observation is not operative",account.known_lower_bound_seconds==="10399.4826583509926"&&account.fresh_operative_ledger===null&&account.exact_total_seconds===null&&req.operative_ledger===null);
 ck("unknown70705 preserved",account.old70705_status==="INTERRUPTED_UNKNOWN"&&account.unknown_historical_remainder==="UNQUANTIFIED");
 ck("input and template accounting exact",eq(i.accounting,account)&&eq(a.latest_root_accounting_observation,account));
 for(const doc of md.documents){
  ck("metadata current pin:"+doc.path,pin(H.fingerprint(F[doc.path]),doc.after));
  ck("metadata preimage pin:"+doc.path,pin(H.fingerprint(B[doc.path]),doc.before));
  ck("recorded actual metadata inverse:"+doc.path,doc.whole_forward===true&&doc.whole_inverse===true);
 }
 ck("nine metadata documents",md.document_count===9&&md.documents.length===9);
 ck("322 operations and17 orders retained",md.operation_count===322&&md.order_group_count===17);
 const binding=j("SOURCE_PEER_PUBLICATION_BINDING.json");
 ck("late publication exact binding inverses",binding.whole_runner_inverse===true&&binding.whole_workflow_inverse===true&&binding.actual_publication.commit===P.commit);
 ck("provider execution zero",i.execution.provider_compile===0&&i.execution.provider_replay===0&&i.execution.physical_provider_restore===0);
 ck("native/controller/ref execution zero",i.execution.native===0&&i.execution.controller===0&&i.execution.ref_mutation===0);
 return {schema:"p196-native242repair01-author-current-data-v1",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,metadata_inverse_qualification:"Nine whole forward/inverse reconstructions were actually checked by saved BUILD_METADATA_DELTA.js before this report; current pins join those exact bodies.",old459_suite_repeated:false,source85_or132_suites_repeated:false,execution:{native:0,controller:0,provider:0,helper:0,ref_mutations:0}};
};