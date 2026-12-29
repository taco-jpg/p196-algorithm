function verify234RepairAdapter(F,B,C,H){
 const rows=[],add=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=s=>H.fingerprint(s),json=p=>JSON.parse(F[p]);
 const I=json("INPUT_BINDINGS.json"),A=json("ACTIVATION.TEMPLATE.json"),D=json("EXACT_CONTROLLER_DELTA.json"),M=json("EXACT_METADATA_DELTA.json"),Q=json("QUERY_INVENTORY.json"),G=json("SOURCE_IMPORT_CLOSURE.json"),X=json("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),ID=json("ACCEPTED_OBJECT_IDENTITIES_52.json"),AC=json("CURRENT_PREPARATION_ACCOUNTING.json"),REQ=json("ORIGINAL234_COST_CLOSURE.REQUIRED.json"),BASE=json("BASELINE_ACTUAL_CONTROL_BINDINGS.json"),S=json("PREPARATION_SCOPE.json"),MAP=json("BASELINE234_COMPLETE_PATH_MAP.json");
 const R=F["HOSTED_RUNNER.py"],W=F["HOSTED_WORKFLOW.yml.txt"],T=JSON.parse(R.split("\n").find(s=>s.startsWith("TARGETS = ")).slice(10)),OT=JSON.parse(B["HOSTED_RUNNER.py"].split("\n").find(s=>s.startsWith("TARGETS = ")).slice(10));
 add("actual_failed_original234_runner",pin(B["HOSTED_RUNNER.py"]).git_blob_sha1==="945ca4cf345e909aacfd0102d9ab63976796cd4d");
 add("actual_failed_original234_workflow",pin(B["HOSTED_WORKFLOW.yml.txt"]).git_blob_sha1==="d3981b034895ec43a81401f65d3e8a6fa4886150");
 add("original234_actual_head_run",BASE.native_head===C.baseline_head&&BASE.native_run_id===52552285774&&BASE.native_job_id===162597471848&&BASE.original_admission===false);
 add("complete_original234_path_count",MAP.entries.length===141&&Object.keys(B).length===141);
 for(const row of MAP.entries)add("baseline_body:"+row.path,F[row.current_carrier_path]===B[row.path]&&pin(B[row.path]).git_blob_sha1===row.git_blob_sha1);
 function inverse(text,ops,name){let t=text;for(const op of [...ops].reverse()){const count=t.split(op.after).length-1;add(name+":"+op.id,count===op.count);if(count!==op.count)return null;t=t.split(op.after).join(op.before);}return t;}
 add("runner_whole_six_group_inverse",D.runner.length===6&&inverse(R,D.runner,"runner_span")===B["HOSTED_RUNNER.py"]);
 add("workflow_whole_eight_group_inverse",D.workflow.length===8&&inverse(W,D.workflow,"workflow_span")===B["HOSTED_WORKFLOW.yml.txt"]);
 add("current_controller_delta_pins",eq(pin(R),D.current.runner)&&eq(pin(W),D.current.workflow));
 add("metadata_document_count",M.documents.length===10&&M.operation_count===359);
 for(const doc of M.documents){
  add("metadata_whole_bindings:"+doc.path,eq(pin(B[doc.path]),doc.before)&&eq(pin(F[doc.path]),doc.after)&&F[doc.before_path]===B[doc.path]&&doc.whole_byte_inverse_with_retained_key_order===true);
  const a=JSON.parse(B[doc.path]),b=JSON.parse(F[doc.path]);
  function apply(input,inverse){let v=JSON.parse(JSON.stringify(input));for(const o of inverse?[...doc.operations].reverse():doc.operations){let k=o.op,from=o.before,to=o.after;if(inverse){k=k==="add"?"remove":k==="remove"?"add":"replace";from=o.after;to=o.before;}if(o.path.length===0){if(!eq(v,from))return null;v=to;continue;}let p=v;for(const x of o.path.slice(0,-1))p=p[x];const last=o.path[o.path.length-1];if(k==="add"){if(last in p)return null;p[last]=to;}else{if(!eq(p[last],from))return null;if(k==="remove")delete p[last];else p[last]=to;}}return v;}
  function order(v,t){if(Array.isArray(t))return v.map((x,i)=>order(x,t[i]));if(t!==null&&typeof t==="object")return Object.fromEntries(Object.keys(t).map(k=>[k,order(v[k],t[k])]));return v;}
  add("metadata_forward_inverse_bytes:"+doc.path,JSON.stringify(order(apply(a,false),b),null,2)+"\n"===F[doc.path]&&JSON.stringify(order(apply(b,true),a),null,2)+"\n"===B[doc.path]);
 }
 for(const [k,p] of Object.entries(I.pin_paths))add("current_input_pin:"+k,typeof F[p]==="string"&&eq(pin(F[p]),I.pins[k]),p);
 add("single_target_same_module",T.length===1&&T[0].module===OT[0].module&&T[0].module==="OneEightLow111FiveThirteenNineSuccessor");
 add("target_JSON_is_Python_literal_safe",!/\b(null|true|false)\b/.test(JSON.stringify(T)));
 add("target_current_source",eq(T[0].source_pin,[C.current_source.bytes,C.current_source.sha256])&&T[0].source_git_sha1===C.current_source.git_blob_sha1&&pin(F["source/"+T[0].module+".lean.txt"]).git_blob_sha1===C.current_source.git_blob_sha1);
 add("full_audit_byte_exact",F["source/"+T[0].module+"Audit.lean.txt"]===B["source/"+T[0].module+"Audit.lean.txt"]&&T[0].audit_git_sha1===C.full_audit.git_blob_sha1&&eq(T[0].audit_pin,OT[0].audit_pin));
 const queryFields=["source_commands","source_queries","audit_commands","audit_queries","source_imports","audit_imports","literal_declarations"];
 for(const field of queryFields)add("unchanged_target_contract_metadata:"+field,eq(T[0][field],OT[0][field])&&eq(T[0][field],Q[field]));
 const commands=text=>text.split("\n").map(x=>x.trim()).filter(x=>/^#(?:check|print axioms)\b/.test(x));
 add("source_commands_exact_four",eq(commands(F["source/"+T[0].module+".lean.txt"]),T[0].source_commands)&&T[0].source_queries.length===4);
 add("full_audit_commands_exact_four",eq(commands(F["source/"+T[0].module+"Audit.lean.txt"]),T[0].audit_commands)&&T[0].audit_queries.length===4);
 add("full18_17_literal_metadata",eq(S.public_arities,[18,17])&&eq(S.full_literal_arities,[18,17])&&eq(Q.full_literal_arities,[18,17])&&Q.literal_declarations===2);
 add("current61_9_source_peer",T[0].source_review_blob===C.repair_peer.git_blob_sha1&&T[0].source_peer_descriptor===C.repair_peer_descriptor.git_blob_sha1&&T[0].source_peer_readback===C.repair_peer_readback.git_blob_sha1&&T[0].source_review_publication===C.repair_peer_publication&&I.reused_source_peer.comparisons===61&&I.reused_source_peer.assessments===9);
 add("original141_18_peer_retained",F["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]===B["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]&&I.prior_141_18_source_peer.comparisons===141&&I.prior_141_18_source_peer.assessments===18);
 add("closed_provider_manifest_whole_exact",F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]===B["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
 add("historical_identity_whole_exact",F["ACCEPTED_OBJECT_IDENTITIES_52.json"]===B["ACCEPTED_OBJECT_IDENTITIES_52.json"]);
 add("same_provider_graph",eq(G.accepted_imports,JSON.parse(B["SOURCE_IMPORT_CLOSURE.json"]).accepted_imports)&&eq(G.topological_order,JSON.parse(B["SOURCE_IMPORT_CLOSURE.json"]).topological_order));
 add("actual_closure36_52_72_bytes",ID.objects.length===52&&X.objects.length===36&&Object.keys(X.accepted_imports).length===36&&X.objects.reduce((n,x)=>n+x.parts.length,0)===72&&X.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===81937768);
 const selected=JSON.parse(R.split("\n").find(s=>s.startsWith("SELECTED_PROVIDERS = ")).slice("SELECTED_PROVIDERS = ".length));
 add("selected36_exact",eq(selected,I.provider_selection.selected36)&&selected.length===36&&new Set(selected).size===36&&eq(selected,G.topological_order));
 for(const [name,span] of Object.entries({historical:'len(recorded) == 52',selected:'len(SELECTED_PROVIDERS) == 36',carriers:'len(carriers) == 36',restored:'len(self.provider_paths) == 36',finalized:'len(self.report["restored_accepted_objects"]) == 36',authority:'"accepted_modules": 36'}))add("live_count_gate:"+name,R.includes(span)&&I.count_joins[name]===(name==="historical"?52:36));
 add("one_target_finalization_exact",R.includes("return len(admitted) == 1")&&A.maximum_new_targets===1&&eq(A.target_order,[T[0].module])&&eq(X.target_order,[T[0].module]));
 add("sole_admitted228_import",eq(T[0].source_imports,["OneEightLow111SmallSurvivorSuccessor"])&&eq(G.direct_imports,["OneEightLow111SmallSurvivorSuccessor"]));
 add("no_new_provider_or_wrapper",!selected.includes(T[0].module)&&!selected.includes("OneEightLow111SmallSevenLowerFour")&&I.source_scope.wrapper26_selected===false);
 add("runtime_and_helpers_exact",F["STANDARD_LIBRARY_PINS.json"]===B["STANDARD_LIBRARY_PINS.json"]&&F["PUBLIC_EVIDENCE_EXPORT.py"]===B["PUBLIC_EVIDENCE_EXPORT.py"]&&F["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]===B["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]);
 add("resource_metadata_exact",eq(I.resources,JSON.parse(B["INPUT_BINDINGS.json"]).resources)&&eq(A.limits,JSON.parse(B["ACTIVATION.TEMPLATE.json"]).limits)&&I.runner_budget_seconds===750&&I.final_reserve_seconds===30&&I.job_minutes===14&&I.step_minutes===13);
 add("fresh_paths_and_pins",I.proposed_root===C.root&&I.proposed_workflow===C.workflow&&R.includes('PACKET = "'+C.root+'"')&&W.includes(C.workflow)&&W.split(pin(R).sha256).length-1===2&&A.approved_runner_sha256===pin(R).sha256&&A.approved_workflow_sha256===pin(W).sha256);
 add("disabled_template",A.enabled===false&&A.activation_id===null&&A.task===null&&A.approved_task_id===null&&A.approved_preparation_commit===null&&A.current_control_review_pin===null);
 add("fresh_authority_unset",Object.values(I.authority).every(x=>x===null)&&I.required_actual_actor.agentNumber===797&&I.required_actual_actor.task===null&&I.required_actual_actor.fence===null&&I.required_actual_actor.expiresAt===null);
 add("exact797_runtime_guard",R.includes('task["owner"] == "bowen" and task["agentNumber"] == 797 and')&&R.includes('task["taskId"] == activation["approved_task_id"]')&&R.includes('int(time.time() * 1000) < task["expiresAt"]'));
 add("no_activation_json_created",!Object.keys(F).includes("ACTIVATION.json"));
 add("original234_cost_required",REQ.required_before_activation===true&&REQ.original_run===52552285774&&REQ.original_head===C.baseline_head&&REQ.full_original_receipt===null&&REQ.unique_whole_wrapper_cost===null&&REQ.actual_raw_compile_log===null&&REQ.ledger_updated_once===false&&A.required_original234_receipt_before_activation.required_before_activation===true);
 add("hook_not_raw_reconstruction",REQ.failed_leaf_seconds_not_whole==="7.527931779"&&REQ.rendered_hook_is_not_raw_log===true&&!Object.keys(F).includes("failure/original234/compile.log"));
 add("known_lower_not_exact",AC.known_lower_bound_seconds==="6733.5973949069926"&&AC.exact_total_seconds===null&&AC.old70705==="INTERRUPTED_UNKNOWN"&&AC.unknown_remainder==="UNQUANTIFIED"&&AC.fresh_activation_ledger===null&&A.prior_accounting.all_column50_known_lower_bound_seconds===null);
 add("original231_root_closed_observation",AC.new_closed_observations[0].whole_wrapper_seconds==="625.078345715"&&AC.new_closed_observations[0].included_once_in_Root_lower===true&&AC.new_closed_observations[0].receipt_not_reconstructed===true);
 add("old_accounting_retained_exact_semantics",eq(AC.retained_original234_preparation_observation,JSON.parse(B["CURRENT_PREPARATION_ACCOUNTING.json"])));
 add("original335_recovery_qualification",BASE.original_review_comparisons===335&&BASE.original_review_assessments===12&&BASE.original_review_detail_rows_unpublished_and_lost===true&&BASE.original335_suite_repeated===false);
 add("actual_consumed_activation_preserved_as_history",pin(F["reference/original234/ACTUAL_CONSUMED_ACTIVATION.json"]).git_blob_sha1==="9f52e9792705410e690fb6123954ef1f1175fba1");
 add("current_native_none",Object.values(I.execution).every(x=>x===0)&&S.native_authority===false);
 return {schema:"p196-sole234repair01-current-author-DATA-checks-v1",author:"/root/audit_existing",status:rows.every(x=>x.pass)?"PASS":"FAIL",count:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,source_or_old_suite_reexecuted:false,native_or_controller_or_provider_execution:0,independent_peer_claim:false};
}