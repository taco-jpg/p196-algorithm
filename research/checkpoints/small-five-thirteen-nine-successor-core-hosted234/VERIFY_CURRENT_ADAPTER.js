function verify234Adapter(F,B,C,R,H){
 const rows=[],add=(name,pass,detail)=>rows.push({name,pass:!!pass,detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=s=>H.fingerprint(s);
 const input=JSON.parse(F["INPUT_BINDINGS.json"]),act=JSON.parse(F["ACTIVATION.TEMPLATE.json"]),graph=JSON.parse(F["SOURCE_IMPORT_CLOSURE.json"]),closed=JSON.parse(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),oldClosed=JSON.parse(B["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),ids=JSON.parse(F["ACCEPTED_OBJECT_IDENTITIES_52.json"]),query=JSON.parse(F["QUERY_INVENTORY.json"]),scope=JSON.parse(F["PREPARATION_SCOPE.json"]),account=JSON.parse(F["CURRENT_PREPARATION_ACCOUNTING.json"]);
 add("whole_executed232_runner_preimage",F["reference/baseline232/HOSTED_RUNNER.py"]===B["HOSTED_RUNNER.py"]&&pin(B["HOSTED_RUNNER.py"]).git_blob_sha1==="685f79199356b08dc1926e31fd1834199f95f26c",pin(B["HOSTED_RUNNER.py"]));
 add("whole_executed232_workflow_preimage",F["reference/baseline232/HOSTED_WORKFLOW.yml.txt"]===B["HOSTED_WORKFLOW.yml.txt"]&&pin(B["HOSTED_WORKFLOW.yml.txt"]).git_blob_sha1==="9229d00cb6889cfabb311631f983d2f7f10423d7",pin(B["HOSTED_WORKFLOW.yml.txt"]));
 function inv(text,ops,label){
  let s=text;for(const o of [...ops].reverse()){const n=s.split(o.after).length-1;add(label+":"+o.id,n===o.count,{actual:n,expected:o.count});s=s.split(o.after).join(o.before);}return s;
 }
 add("six_runner_groups",R.runner_operations.length===6,R.runner_operations.map(x=>x.id));
 add("five_workflow_groups",R.workflow_operations.length===5,R.workflow_operations.map(x=>x.id));
 add("whole_runner_inverse",inv(F["HOSTED_RUNNER.py"],R.runner_operations,"runner_inverse")===B["HOSTED_RUNNER.py"],pin(B["HOSTED_RUNNER.py"]));
 add("whole_workflow_inverse",inv(F["HOSTED_WORKFLOW.yml.txt"],R.workflow_operations,"workflow_inverse")===B["HOSTED_WORKFLOW.yml.txt"],pin(B["HOSTED_WORKFLOW.yml.txt"]));
 for(const d of JSON.parse(F["EXACT_METADATA_DELTA.json"]).documents){
  const before=F[d.baseline_path],after=F[d.path],p=d.operation.offset_utf16_code_units;
  add("metadata_preimage:"+d.path,before===B[d.path]&&eq(pin(before),d.before),d.before);
  add("metadata_forward:"+d.path,before.slice(0,p)+d.operation.after+before.slice(p+d.operation.before.length)===after,d.after);
  add("metadata_inverse:"+d.path,after.slice(0,p)+d.operation.before+after.slice(p+d.operation.after.length)===before,d.before);
 }
 for(const [name,path]of Object.entries(input.pin_paths))add("current_input:"+name,typeof F[path]==="string"&&eq(pin(F[path]),input.pins[name]),{path,pin:input.pins[name]});
 add("source_exact_genuine_peer_pin",pin(F["source/"+C.moduleName+".lean.txt"]).git_blob_sha1==="90e303ba76367e9b06dd3dc5a65dab1a5a927c68",C.source);
 add("full_audit_exact_genuine_peer_pin",pin(F["source/"+C.moduleName+"Audit.lean.txt"]).git_blob_sha1==="b5f43db181900c69c02a05058c7baede445c9b95",C.audit);
 add("top_level_source_pair_only",eq(Object.keys(F).filter(x=>x.startsWith("source/")).sort(),["source/"+C.moduleName+".lean.txt","source/"+C.moduleName+"Audit.lean.txt"].sort()),Object.keys(F).filter(x=>x.startsWith("source/")));
 const commands=s=>[...s.matchAll(/^#(?:check|print axioms)\s+\S+\s*$/gm)].map(m=>m[0].trim());
 add("source_four_commands",eq(commands(F["source/"+C.moduleName+".lean.txt"]),C.target.source_commands)&&C.target.source_commands.length===4,C.target.source_commands);
 add("audit_four_commands",eq(commands(F["source/"+C.moduleName+"Audit.lean.txt"]),C.target.audit_commands)&&C.target.audit_commands.length===4,C.target.audit_commands);
 add("exact_query_inventory",eq(query,C.query)&&eq(query.source_queries,C.target.source_queries)&&eq(query.audit_queries,C.target.audit_queries),{source:query.source_queries,audit:query.audit_queries});
 add("full18_17_literal_scope",eq(query.public_arities,[18,17])&&eq(query.full_literal_arities,[18,17])&&query.literal_declarations===2&&query.ordered_outputs===8,query.public_arities);
 add("actual_source_import_only228",eq([...F["source/"+C.moduleName+".lean.txt"].matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["OneEightLow111SmallSurvivorSuccessor"]),C.target.source_imports);
 add("current_target_only",eq(input.ordered_targets,[C.target])&&eq(closed.target_order,[C.moduleName])&&eq(act.target_order,[C.moduleName])&&act.maximum_new_targets===1,input.ordered_targets.map(x=>x.module));
 add("no_original26_or235_target",input.source_scope.wrapper26_selected===false&&input.source_scope.additional_target_selected===false&&!closed.objects.some(x=>x.module===C.moduleName||x.module.includes("SmallSevenLowerFour")),input.source_scope);
 const py=x=>x===null?"None":typeof x==="boolean"?(x?"True":"False"):typeof x==="string"||typeof x==="number"?JSON.stringify(x):Array.isArray(x)?"["+x.map(py).join(", ")+"]":"{"+Object.entries(x).map(([k,v])=>JSON.stringify(k)+": "+py(v)).join(", ")+"}";
 add("exact_python_targets_literal",F["HOSTED_RUNNER.py"].includes("TARGETS = "+py([C.target])+"\n"),"Typed Python literals; no unquoted JSON null/false");
 add("source_peer_current_main",pin(F["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1==="270c413c782e996a20c1268b63dfb25d1ffd89f3",pin(F["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]));
 add("source_peer_current_descriptor",pin(F["reference/source_peer/PEER_COMPLETE.json"]).git_blob_sha1==="e4b6a29d81f8bfce5a7aa71a73feed97c1905afd",pin(F["reference/source_peer/PEER_COMPLETE.json"]));
 add("source_peer_current_readback",pin(F["reference/source_peer/PEER_READBACK.json"]).git_blob_sha1==="c52ee38d123f3be8831451ac5f844804563f183d",pin(F["reference/source_peer/PEER_READBACK.json"]));
 add("published141_18_source_authority",act.reused_genuine_source_peer.publication==="36abd3e8a9f83a19a670e4df6ad9af7c1a09a0d9"&&act.reused_genuine_source_peer.comparisons===141&&act.reused_genuine_source_peer.assessments===18&&scope.source_author_same_agent_disclosed===false,act.reused_genuine_source_peer);
 add("whole52_identity_bytes",F["ACCEPTED_OBJECT_IDENTITIES_52.json"]===B["ACCEPTED_OBJECT_IDENTITIES_52.json"]&&ids.objects.length===52,pin(F["ACCEPTED_OBJECT_IDENTITIES_52.json"]));
 add("36_provider_rows",closed.objects.length===36&&eq(closed.objects,oldClosed.objects),closed.objects.map(x=>x.module));
 add("accepted_import_graph_unchanged",eq(closed.accepted_imports,oldClosed.accepted_imports)&&eq(graph.accepted_imports,JSON.parse(B["SOURCE_IMPORT_CLOSURE.json"]).accepted_imports),"Complete accepted adjacency retained");
 for(let i=0;i<closed.objects.length;i++)add("provider_row:"+closed.objects[i].module,eq(closed.objects[i],oldClosed.objects[i]),pin(JSON.stringify(closed.objects[i])));
 const seen=new Set(),active=new Set();
 function visit(m){if(m==="Std")return;if(active.has(m))throw Error("Import cycle");if(seen.has(m))return;if(!Object.hasOwn(graph.accepted_imports,m))throw Error("Missing provider imports "+m);active.add(m);for(const p of graph.accepted_imports[m])visit(p);active.delete(m);seen.add(m);}
 for(const m of C.target.source_imports)visit(m);
 add("minimal36_reachable_closure",seen.size===36&&eq([...seen].sort(),closed.objects.map(x=>x.module).sort()),[...seen]);
 const selectedLine=F["HOSTED_RUNNER.py"].split("\n").find(x=>x.startsWith("SELECTED_PROVIDERS = "));
 const selected=JSON.parse(selectedLine.slice("SELECTED_PROVIDERS = ".length));
 add("selected36_matches_closure",selected.length===36&&eq([...selected].sort(),[...seen].sort()),selected);
 const order=graph.topological_order;
 add("actual_topological_order",order.length===36&&order.every((m,i)=>graph.accepted_imports[m].filter(x=>x!=="Std").every(x=>order.indexOf(x)>=0&&order.indexOf(x)<i)),order);
 add("72_parts_and_original_bytes",closed.objects.reduce((n,x)=>n+x.parts.length,0)===72&&graph.total_object_bytes===81937768&&graph.encoded_parts===72,{parts:closed.objects.reduce((n,x)=>n+x.parts.length,0),bytes:graph.total_object_bytes});
 add("52_36_count_metadata",eq(input.count_joins,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36})&&scope.counts.historical===52&&scope.counts.selected===36&&scope.counts.carriers===36&&scope.counts.restored===36&&scope.counts.finalized===36&&scope.counts.authority===36,input.count_joins);
 const countAnchors=['len(recorded) == 52','len(SELECTED_PROVIDERS) == 36','len(carriers) == 36','len(self.provider_paths) == 36','len(self.report["restored_accepted_objects"]) == 36','"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 36'];
 for(const a of countAnchors)add("live_count_gate:"+a,F["HOSTED_RUNNER.py"].includes(a)&&B["HOSTED_RUNNER.py"].includes(a),a);
 add("same_identity_bootstrap_pin",F["HOSTED_RUNNER.py"].includes('PHYSICAL_CUSTODY = (53860, "c2ed72a5a5f35ed0f20cea72efc669e1c43b01fbfb3e459f51757f9043d67a95")'),pin(F["ACCEPTED_OBJECT_IDENTITIES_52.json"]));
 for(const path of ["STANDARD_LIBRARY_PINS.json","PUBLIC_EVIDENCE_EXPORT.py","reference/SHARED_LEAF_FAILURE_EXCERPT.py","PARENT_CUSTODY_BINDINGS.json","accepted228/ROOT_COMPONENT_ADMISSION.json","accepted228/LEAN_VERIFICATION.redacted.json","accepted228/OBJECT_TRANSPORT.json","accepted228/source/OneEightLow111SmallSurvivorSuccessor.lean.txt","accepted228/source/OneEightLow111SmallSurvivorSuccessorAudit.lean.txt"])add("unchanged_shared_or_parent:"+path,F[path]===B[path],pin(F[path]));
 const oldAct=JSON.parse(B["ACTIVATION.TEMPLATE.json"]),oldInput=JSON.parse(B["INPUT_BINDINGS.json"]);
 add("unchanged_resource_limits",eq(act.limits,oldAct.limits)&&eq(input.resources,oldInput.resources)&&act.limits.cpu_seconds===600&&act.limits.wall_seconds===600&&act.limits.memory_bytes===8589934592&&act.limits.cpu_count===1,act.limits);
 add("unchanged_outer_budgets",input.job_minutes===14&&input.step_minutes===13&&input.runner_budget_seconds===750&&input.final_reserve_seconds===30,{job:input.job_minutes,step:input.step_minutes,budget:input.runner_budget_seconds,reserve:input.final_reserve_seconds});
 add("unchanged_bootstrap_retry_qualification",eq(input.bootstrap_retry_qualification,oldInput.bootstrap_retry_qualification),input.bootstrap_retry_qualification);
 add("same_runtime_metadata",eq(input.runtime,oldInput.runtime),input.runtime);
 add("exact_current797_guard",F["HOSTED_RUNNER.py"].includes('task["agentNumber"] == 797')&&JSON.parse(F["ROOT_CURRENT_ACTOR_REQUIREMENT.json"]).agentNumber===797,"Actual797 required; owner/task/fence/expiry guard preserved");
 add("current_runner_workflow_pins",act.approved_runner_sha256===pin(F["HOSTED_RUNNER.py"]).sha256&&act.approved_workflow_sha256===pin(F["HOSTED_WORKFLOW.yml.txt"]).sha256&&F["HOSTED_WORKFLOW.yml.txt"].split(pin(F["HOSTED_RUNNER.py"]).sha256).length-1===2,{runner:pin(F["HOSTED_RUNNER.py"]),workflow:pin(F["HOSTED_WORKFLOW.yml.txt"])});
 add("closed_manifest_activation_pin",eq(act.closed_manifest_pin,[pin(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,pin(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]),act.closed_manifest_pin);
 add("fresh_authority_unset",act.enabled===false&&act.activation_id===null&&act.task===null&&act.approved_task_id===null&&act.approved_preparation_commit===null&&act.current_control_review_pin===null&&input.authority.task===null&&input.authority.current_control_review===null&&input.authority.operative_ledger===null,input.authority);
 add("fresh_operative_accounting_unset",act.prior_accounting.prior_consumed_seconds===null&&act.prior_accounting.all_column50_seconds===null&&act.prior_accounting.all_column50_known_lower_bound_seconds===null&&account.fresh_activation_ledger===null,"Root must bind latest actual history");
 add("disabled_fresh_dedup",act.deduplication.no_other_selected_target_launch_active===false&&act.deduplication.no_observed_selected_target_acceptance===false&&act.deduplication.selected_target_scope_checked===false,act.deduplication);
 add("no_operative_activation_body",!Object.hasOwn(F,"ACTIVATION.json"),"No operative activation");
 add("complete_actual232_receipt_opaque",pin(F["reference/baseline232/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1==="6eb051fe76b8fc3787eeb36386f197d7011317f3",pin(F["reference/baseline232/LEAN_VERIFICATION.redacted.json"]));
 add("complete_original229_receipt_opaque",pin(F["history/original229/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1==="494d132c6896dfd124f1da0000cf0e9da4a4c896",pin(F["history/original229/LEAN_VERIFICATION.redacted.json"]));
 const fixed=s=>{const [a,b=""]=s.split(".");return BigInt(a)*10n**13n+BigInt(b.padEnd(13,"0"));};
 add("exact_unique_current_cost_join",fixed("5779.5967993129926")+fixed("49.826633177")+fixed("39.075948888")+fixed("198.223804396")+fixed("41.795863418")===fixed("6108.5190491919926"),"Integer decimal calculation; no floating point");
 add("latest_known_cost_and_permanent_unknown",account.known_lower_bound_seconds==="6108.5190491919926"&&account.exact_total_seconds===null&&account.old70705==="INTERRUPTED_UNKNOWN"&&account.unknown_remainder==="UNQUANTIFIED",account.known_lower_bound_seconds);
 add("231_233_whole_unknown_not_zero",account.pending_new_failures.length===2&&account.pending_new_failures.every(x=>x.whole_wrapper_seconds===null&&x.cost_unknown_not_zero===true),account.pending_new_failures.map(x=>({scope:x.scope,leaf:x.leaf_seconds,whole:x.whole_wrapper_seconds})));
 add("historical_activation_evidence_prefix_preserved",eq(act.prior_accounting.historical_evidence.slice(0,oldAct.prior_accounting.historical_evidence.length),oldAct.prior_accounting.historical_evidence),{old_count:oldAct.prior_accounting.historical_evidence.length,new_count:act.prior_accounting.historical_evidence.length});
 add("prior_author_source_suite_not_run",scope.source_proof_review_repeated===false&&input.execution.source_proof_suite===0,"Reuse genuine141/18; no source proof suite");
 return {schema:"p196-sole234-author-current-control-comparisons-v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",comparisons:rows.length,failed:rows.filter(x=>!x.pass),records:rows,execution:{native:0,controller:0,helper:0,provider:0,source_suite:0,old_control_suite:0,environment_probe:0,ref_mutation:0}};
}
return {verify234Adapter};