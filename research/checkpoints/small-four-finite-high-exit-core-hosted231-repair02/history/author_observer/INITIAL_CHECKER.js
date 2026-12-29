function verify231RepairControls(F,H){
 const R=[],add=(name,pass,detail)=>R.push({name,pass:!!pass,...(detail?{detail}: {})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=p=>JSON.parse(F[p]),pin=t=>H.fingerprint(t),exact=(p,w)=>{const h=pin(F[p]);return ["bytes","sha256","git_blob_sha1"].every(k=>h[k]===w[k]);};
 const D=J("EXACT_CONTROLLER_DELTA.json"),M=J("EXACT_METADATA_DELTA.json"),I=J("INPUT_BINDINGS.json"),T=J("ACTIVATION.TEMPLATE.json"),C=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),G=J("SOURCE_IMPORT_CLOSURE.json"),O=J("ACCEPTED_OBJECT_IDENTITIES_52.json"),B=J("BASELINE_ACTUAL_CONTROL_BINDINGS.json"),A=J("CURRENT_PREPARATION_ACCOUNTING.json"),Q=J("QUERY_EXPECTATIONS.json"),S=J("CURRENT_SOURCE_AUTHORITY.json"),FH=J("CLOSED_231_FAILURE_HISTORY.json");
 const runner=F["HOSTED_RUNNER.py"],wf=F["HOSTED_WORKFLOW.yml.txt"],oldRunner=F["history/original231_inputs/HOSTED_RUNNER.py"],oldWf=F["history/original231_inputs/HOSTED_WORKFLOW.yml.txt"];
 function apply(text,groups,direction){let out=text;const gs=direction==="forward"?groups:[...groups].reverse();for(const g of gs){const from=direction==="forward"?g.before:g.after,to=direction==="forward"?g.after:g.before;const count=out.split(from).length-1;if(count!==g.occurrences)throw Error("span count "+g.label);out=out.split(from).join(to);}return out;}
 add("baseline.actual_original231_head",B.actual_head==="4dc14ebd313e94c5a01eec0aac34a47b38b7ef69");
 add("baseline.full_three_gate_not_diagnostic",B.original_complete_three_gate_engine===true&&B.diagnostic_mode_used_as_admission_baseline===false);
 add("runner.six_groups",D.runner.groups.length===6);add("workflow.eight_groups",D.workflow.groups.length===8);
 for(const [kind,before,after] of [["runner",oldRunner,runner],["workflow",oldWf,wf]]){
  add(kind+".before_pin",eq(pin(before),D[kind].before));add(kind+".after_pin",eq(pin(after),D[kind].after));
  add(kind+".whole_forward",apply(before,D[kind].groups,"forward")===after);add(kind+".whole_inverse",apply(after,D[kind].groups,"inverse")===before);
 }
 function applyMetadata(raw,doc,direction){let value=JSON.parse(raw);const e=direction==="forward"?"before":"after",s=direction==="forward"?"after":"before";for(const op of direction==="forward"?doc.operations:[...doc.operations].reverse()){if(!op.path.length){if(!op[e+"_present"]||!eq(value,op[e]))throw Error("metadata root preimage");value=op[s];continue;}let parent=value;for(const k of op.path.slice(0,-1))parent=parent[k];const k=op.path.at(-1),present=Object.hasOwn(parent,k);if(present!==op[e+"_present"]||(present&&!eq(parent[k],op[e])))throw Error("metadata preimage "+op.path.join("."));if(op[s+"_present"])parent[k]=op[s];else delete parent[k];}
  for(const order of [...doc.key_order_groups].sort((a,b)=>b.path.length-a.path.length)){let item=value;for(const k of order.path)item=item[k];const keys=order[direction==="forward"?"after_keys":"before_keys"];if(!eq(Object.keys(item).sort(),[...keys].sort()))throw Error("metadata keyset");const next=Object.fromEntries(keys.map(k=>[k,item[k]]));if(!order.path.length)value=next;else{let parent=value;for(const k of order.path.slice(0,-1))parent=parent[k];parent[order.path.at(-1)]=next;}}
  return JSON.stringify(value,null,2)+"\n";
 }
 add("metadata.nine_documents",M.documents.length===9);add("metadata.433_operations",M.documents.reduce((n,x)=>n+x.operations.length,0)===433);add("metadata.24_order_groups",M.documents.reduce((n,x)=>n+x.key_order_groups.length,0)===24);
 for(const d of M.documents){add("metadata.before."+d.path,exact(d.before_path,d.before));add("metadata.after."+d.path,exact(d.path,d.after));add("metadata.forward."+d.path,applyMetadata(F[d.before_path],d,"forward")===F[d.path]);add("metadata.inverse."+d.path,applyMetadata(F[d.path],d,"inverse")===F[d.before_path]);}
 add("inputs.pin_names_paths_same",eq(Object.keys(I.pins),Object.keys(I.pin_paths)));
 add("inputs.67_named",Object.keys(I.pins).length===67);
 for(const [n,p]of Object.entries(I.pin_paths))add("input."+n,typeof F[p]==="string"&&exact(p,I.pins[n]));
 const reuse=J("BASELINE_INPUT_REUSE_MAP.json");add("baseline36.count",reuse.entries.length===36);
 for(const row of reuse.entries)add("baseline_preimage."+row.name,exact(row.current_body_path,row));
 const targets=JSON.parse(runner.match(/^TARGETS = (.*)$/m)[1]),oldTargets=JSON.parse(oldRunner.match(/^TARGETS = (.*)$/m)[1]),target=targets[0];
 add("target.exactly_one",targets.length===1&&target.module==="OneEightLow111SmallFourFiniteExit");
 add("target.no_python_json_tokens",function safe(x){if(x===null||typeof x==="boolean")return false;if(Array.isArray(x))return x.every(safe);if(typeof x==="object")return Object.values(x).every(safe);return ["string","number"].includes(typeof x);}(targets));
 add("target.final_source",target.source_git_sha1==="a1e97249ff152636b73c38f67d574e0e5677bf2e"&&exact("source/"+target.module+".lean.txt",{bytes:target.source_pin[0],sha256:target.source_pin[1],git_blob_sha1:target.source_git_sha1}));
 add("target.unchanged_full_audit",target.audit_git_sha1==="65c19c0485990942bab6c94a4d57dda036647a63"&&exact("source/"+target.module+"Audit.lean.txt",{bytes:target.audit_pin[0],sha256:target.audit_pin[1],git_blob_sha1:target.audit_git_sha1}));
 for(const k of ["module","source_imports","audit_imports","source_commands","audit_commands","source_queries","audit_queries","literal_declarations"])add("target.unchanged_"+k,eq(target[k],oldTargets[0][k]));
 for(const kind of ["source","audit"]){const p="source/"+target.module+(kind==="audit"?"Audit":"")+".lean.txt";const cmds=F[p].split(/\r?\n/).filter(x=>/^#(?:check|print axioms)\b/.test(x));add(kind+".commands_whole",eq(cmds,target[kind+"_commands"]));add(kind+".six_outputs",target[kind+"_queries"].length===6);add(kind+".query_table",eq(Q[kind+"_queries"],target[kind+"_queries"])&&eq(Q[kind+"_commands"],target[kind+"_commands"]));}
 add("target.three_literals",target.literal_declarations===3&&Q.full_literals===3);
 add("source_authority.genuine176_18",S.current_genuine_peer.comparisons===176&&S.current_genuine_peer.assessments===18);
 add("source_authority.current_source",S.source.git_blob_sha1===target.source_git_sha1&&S.audit.git_blob_sha1===target.audit_git_sha1);
 add("source_authority.not_admitted",S.current_native_admission===false);
 add("source_authority.public_arities",eq(S.public_arities,[18,18,17])&&eq(S.full_literal_arities,[18,18,17]));
 add("closed.manifest_unchanged",F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]===F["reference/baseline228r1/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]?false:pin(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).git_blob_sha1==="a466c54280cdc45914a67b4a02cd96fcc2800535");
 add("identity.52",O.objects.length===52&&new Set(O.objects.map(x=>x.module)).size===52);
 add("selected.36",C.objects.length===36&&new Set(C.objects.map(x=>x.module)).size===36);
 add("parts.72",C.objects.reduce((n,x)=>n+x.parts.length,0)===72);
 add("objects.81937768",C.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===81937768);
 add("closure.complete",C.complete===true&&C.unresolved.length===0&&C.activation_enabled===false);
 const selected=JSON.parse(runner.match(/^SELECTED_PROVIDERS = (.*)$/m)[1]);add("selected.runner_order",eq(selected,C.objects.map(x=>x.module)));add("graph.36_order",eq(selected,G.topological_order));add("graph.direct_import_228",eq(G.direct_imports,["OneEightLow111SmallSurvivorSuccessor"]));add("target.import228",eq(target.source_imports,G.direct_imports));
 const identity=new Map(O.objects.map(x=>[x.module,x]));
 for(const row of C.objects){const x=identity.get(row.module),e=row.expected_object;add("provider_identity."+row.module,!!x&&["bytes","sha256","git_blob_sha1"].every(k=>x[k]===e[k])&&x.permissions===e.permissions);}
 const seen=new Set();function reach(name){if(seen.has(name))return;seen.add(name);const deps=C.accepted_imports[name];if(!Array.isArray(deps))throw Error("missing import "+name);for(const d of deps)reach(d);}for(const d of target.source_imports)reach(d);
 add("closure.full_reachable",eq([...seen].sort(),[...selected].sort()));
 add("counts.all_six",eq(I.count_joins,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}));
 for(const [n,s]of [["historical","len(recorded) == 52"],["selected","len(SELECTED_PROVIDERS) == 36"],["carrier","len(carriers) == 36"],["restore","len(self.provider_paths) == 36"],["finalize",'len(self.report["restored_accepted_objects"]) == 36'],["authority",'"accepted_modules": 36']])add("runner.count_"+n,runner.includes(s));
 add("template.target_order",eq(T.target_order,targets.map(x=>x.module))&&T.maximum_new_targets===1);
 add("template.disabled",T.enabled===false&&T.status.startsWith("DISABLED_"));
 for(const k of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"])add("template.null_"+k,T[k]===null);
 add("template.prior_ledger_unset",T.prior_accounting.prior_consumed_seconds===null&&T.prior_accounting.all_column50_seconds===null&&T.prior_accounting.all_column50_known_lower_bound_seconds===null);
 add("template.owner797",T.required_actual_actor.owner==="bowen"&&T.required_actual_actor.agentNumber===797&&T.required_actual_actor.task===null&&T.required_actual_actor.fence===null&&T.required_actual_actor.expiresAt===null);
 add("runner.owner797",runner.includes('task["owner"] == "bowen" and task["agentNumber"] == 797'));
 add("template.runner_pin",T.approved_runner_sha256===pin(runner).sha256);add("template.workflow_pin",T.approved_workflow_sha256===pin(wf).sha256);
 add("workflow.runner_pin_occurrences",wf.split(pin(runner).sha256).length-1===2);
 add("template.closed_pin",eq(T.closed_manifest_pin,[pin(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,pin(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
 add("template.restore36_zero",eq(T.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:36,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
 add("inputs.null_authority",Object.values(I.authority).every(v=>v===null));
 add("resources.unchanged",eq(T.limits,I.resources)&&eq(I.resources,{memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1}));
 add("resources.outer_limits",I.runner_budget_seconds===750&&I.final_reserve_seconds===30&&I.job_minutes===14&&I.step_minutes===13);
 add("helper.exact",pin(F["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="13b175237f43a0599a6207560144fa0b198273df"&&runner.includes(F["PUBLIC_EVIDENCE_EXPORT.py"].trim()));
 add("failure_hook.exact",pin(F["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]).git_blob_sha1==="accb9c193392ce15d807f16fe6f70cf7e31e1fa7"&&runner.includes(F["reference/SHARED_LEAF_FAILURE_EXCERPT.py"].trim()));
 add("helper.after_finalize",runner.indexOf("complete = run.finalize()")<runner.lastIndexOf("emit_public_admitted_evidence("));
 add("native.ordered_stage_calls",runner.indexOf('self.stage(base + "_compile"')<runner.indexOf('self.stage(base + "_default_same_object_replay"')&&runner.indexOf('self.stage(base + "_default_same_object_replay"')<runner.indexOf('self.stage(base + "_full_literal_audit"'));
 add("native.one_target_finalize",runner.includes("return len(admitted) == 1")&&!runner.includes("return len(admitted) == 3"));
 add("native.no_diagnostic_marker",!runner.includes("BEFORE_DECLARATION")&&!F["source/"+target.module+".lean.txt"].includes("BEFORE_DECLARATION"));
 add("no_ACTIVATION_body",!Object.keys(F).some(p=>p==="ACTIVATION.json"));
 add("accounting.observed_only",A.known_lower_bound_seconds==="7607.8796927499926"&&A.exact_total_seconds===null&&A.current_operative_ledger===null);
 add("accounting.old_unknown",A.old70705==="INTERRUPTED_UNKNOWN"&&A.unknown_remainder==="UNQUANTIFIED");
 add("accounting.three_separate_charges",eq(A.closed_231_events,{original231:"625.078345715",first_preleaf231diag1:"20.164131664",diagnostic_transport02:"634.730527989",all_already_included_once:true,charges_added_by_preparer:0}));
 add("accounting.later236_pending_not_zero",A.latest_Root_message_observation.scope==="236"&&A.latest_Root_message_observation.whole_wrapper_seconds===null&&A.latest_Root_message_observation.not_zero===true);
 add("failure.all_three_closed",FH.events_distinct===true&&FH.all_three_already_counted_once===true&&FH.all_three_231_receipts_closed_before_this_proposal===true&&FH.raw_native_receipts_preserved_opaque===true);
 for(const [p,g]of [["failure/original231/LEAN_VERIFICATION.redacted.json","90e9956ecb352d25da5334d65b0e0f8155252f85"],["failure/preleaf231diag1/LEAN_VERIFICATION.original-public.json","0273592369db93d9c4b92ac960c269179c505b17"],["failure/diagnostic231transport02/LEAN_VERIFICATION.redacted.json","0a6af5e052178e287227e87b18cc2b428c9cb69c"]])add("opaque_receipt."+p,pin(F[p]).git_blob_sha1===g);
 add("preleaf.runtime_null_retained",/"runtime_inputs_unchanged"\s*:\s*null/.test(F["failure/preleaf231diag1/LEAN_VERIFICATION.original-public.json"]));
 add("diagnostic.no_admission_credit",FH.diagnostic_retry.marked_object_admitted===false||FH.diagnostic_retry.admitted===false);
 return R;
}
