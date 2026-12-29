function verifyFinal236Controls(F,PF,Idx,PrevIdx,RB,D,M,Desc,H,applyMetadata){
 const out=[],add=(id,pass,detail)=>out.push({id,pass:!!pass,...(detail?{detail}: {})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=p=>JSON.parse(F[p]),pin=t=>H.fingerprint(t),samePin=(a,b)=>["bytes","sha256","git_blob_sha1"].every(k=>a?.[k]===b?.[k]),by=new Map(Idx.members.map(x=>[x.path,x])),rby=new Map(RB.members.map(x=>[x.path,x]));
 add("index420",Idx.members.length===420&&new Set(Idx.members.map(x=>x.path)).size===420);
 add("readback420",RB.members.length===420&&rby.size===420);
 add("index22fresh398retained",Idx.members.filter(x=>x.current_standalone_create).length===22&&Idx.members.filter(x=>!x.current_standalone_create).length===398);
 for(const row of Idx.members){const rb=rby.get(row.path),origin=row.origin;
  add("index_readback."+row.path,!!rb&&samePin(row,rb)&&eq(origin,rb.origin)&&rb.pin_match===true&&rb.whole_text_held===true);
  const legal=origin?.kind==="carrier_member"?/^[0-9a-f]{40}$/.test(origin.carrier)&&typeof origin.member==="string"&&origin.member.length>0:/^[0-9a-f]{40}$/.test(origin?.blob_sha||origin?.blob||origin?.git_blob_sha1||"");
  add("origin."+row.path,legal);
 }
 const shaRows=new Map();for(const row of Idx.members){const xs=shaRows.get(row.git_blob_sha1)||[];xs.push(row);shaRows.set(row.git_blob_sha1,xs);}
 for(const old of PrevIdx.members){const found=(shaRows.get(old.git_blob_sha1)||[]).some(x=>samePin(x,old)&&x.mode===old.mode);add("preserved365."+old.path,found);}
 for(const [path,t]of Object.entries(F))add("whole_current_input."+path,by.has(path)&&samePin(pin(t),by.get(path)));
 const applySpan=(text,gs,reverse)=>{let t=text;for(const g of reverse?[...gs].reverse():gs){const from=reverse?g.after:g.before,to=reverse?g.before:g.after;if(t.split(from).length-1!==g.occurrences)throw Error("span count "+g.id);t=t.split(from).join(to);}return t;};
 add("one_TARGETS_group",D.runner_groups.length===1&&D.runner_groups[0].before.startsWith("TARGETS = ")&&D.runner_groups[0].after.startsWith("TARGETS = "));
 add("one_workflow_hash_group_two_occurrences",D.workflow_groups.length===1&&D.workflow_groups[0].occurrences===2);
 for(const [kind,path,groups]of [["runner","HOSTED_RUNNER.py",D.runner_groups],["workflow","HOSTED_WORKFLOW.yml.txt",D.workflow_groups]]){
  add(kind+".before_pin",samePin(pin(PF[path]),D["baseline_"+kind]));add(kind+".after_pin",samePin(pin(F[path]),D["current_"+kind]));
  add(kind+".whole_forward",applySpan(PF[path],groups,false)===F[path]);add(kind+".whole_inverse",applySpan(F[path],groups,true)===PF[path]);
 }
 add("metadata10",M.documents.length===10);add("metadata302ops",M.documents.reduce((n,x)=>n+x.operations.length,0)===302);add("metadata18orders",M.documents.reduce((n,x)=>n+x.order_groups.length,0)===18);
 for(const d of M.documents){add("metadata.before."+d.path,samePin(pin(PF[d.path]),d.before_pin));add("metadata.after."+d.path,samePin(pin(F[d.path]),d.after_pin));add("metadata.forward."+d.path,applyMetadata(PF[d.path],d,"forward")===F[d.path]);add("metadata.inverse."+d.path,applyMetadata(F[d.path],d,"inverse")===PF[d.path]);}
 const I=J("INPUT_BINDINGS.json"),T=J("ACTIVATION.TEMPLATE.json"),Q=J("QUERY_INVENTORY.json"),S=J("CURRENT_SOURCE_AUTHORITY.json"),A=J("CURRENT_PREPARATION_ACCOUNTING.json"),FC=J("ORIGINAL236_FAILURE_CLOSURE.REQUIRED.json"),CC=J("CURRENT_CONTROL_REVIEW.REQUIRED.json"),G=J("SOURCE_IMPORT_CLOSURE.json"),C=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),O=J("ACCEPTED_OBJECT_IDENTITIES_52.json"),B=J("BASELINE_ACTUAL_CONTROL_BINDINGS.json");
 add("inputs73slots70pins",Object.keys(I.pins).length===73&&Object.values(I.pins).filter(Boolean).length===70);
 add("input_names_paths",eq(Object.keys(I.pins),Object.keys(I.pin_paths)));
 for(const[name,expected]of Object.entries(I.pins)){const path=I.pin_paths[name];if(expected===null){add("honest_absent_pin."+name,["source_peer_descriptor","source_peer_readback","source_peer_member_index"].includes(name));continue;}add("current_pin."+name,typeof F[path]==="string"&&samePin(pin(F[path]),expected)&&samePin(expected,by.get(path)));}
 const runner=F["HOSTED_RUNNER.py"],wf=F["HOSTED_WORKFLOW.yml.txt"],targets=JSON.parse(runner.match(/^TARGETS = (.*)$/m)[1]),oldTargets=JSON.parse(PF["HOSTED_RUNNER.py"].match(/^TARGETS = (.*)$/m)[1]),t=targets[0];
 add("sole_target",targets.length===1&&t.module==="OneEightLow111ThirteenSevenContraction");
 add("Python_TARGETS_data_no_null_boolean_tokens",function safe(x){if(x===null||typeof x==="boolean")return false;if(Array.isArray(x))return x.every(safe);return typeof x!=="object"||Object.values(x).every(safe);}(targets));
 for(const k of ["module","source_imports","audit_imports","source_commands","audit_commands","source_queries","audit_queries","audit_pin","audit_git_sha1","literal_declarations"])add("retained_target."+k,eq(t[k],oldTargets[0][k]));
 const sp="source/"+t.module+".lean.txt",ap="source/"+t.module+"Audit.lean.txt";
 add("source.final_d52",pin(F[sp]).git_blob_sha1==="d52c08bb4f8aa791551ca066ccca2d40afc4aefd"&&eq(t.source_pin,[pin(F[sp]).bytes,pin(F[sp]).sha256])&&t.source_git_sha1===pin(F[sp]).git_blob_sha1);
 add("audit.full813",pin(F[ap]).git_blob_sha1==="813c6a50a9159fb84e5631ce18433019fdfb3aa6"&&eq(t.audit_pin,[pin(F[ap]).bytes,pin(F[ap]).sha256]));
 for(const[kind,path]of [["source",sp],["audit",ap]]){add(kind+".literal_query_stream",eq(F[path].split(/\r?\n/).filter(x=>/^#(?:check|print axioms)\b/.test(x)),t[kind+"_commands"]));add(kind+".four_queries",t[kind+"_queries"].length===4);add(kind+".inventory_queries",eq(Q[kind+"_queries"],t[kind+"_queries"]));add(kind+".imports",eq(F[path].split(/\r?\n/).filter(x=>/^import /.test(x)).map(x=>x.slice(7)),t[kind+"_imports"]));}
 add("literal_count_two",t.literal_declarations===2&&Q.literal_declarations===2);
 add("full17_17",eq(Q.public_arities,[17,17])&&eq(Q.full_literal_arities,[17,17]));
 add("new_source_authority4486",t.source_review_blob==="4486bf2d8278dd1e2466c3d4f2863ccc4e4d8f50"&&S.genuine_peer.git_blob_sha1===t.source_review_blob&&samePin(S.source,pin(F[sp]))&&samePin(S.full_literal_audit,pin(F[ap])));
 add("source_publication6914",t.source_review_publication==="6914934048ef1508c4694e26836a0d90e6a98de7"&&S.source_publication===t.source_review_publication);
 add("source_chain15_8_68_9_161_20",S.current_source_comparisons===15&&S.proof_interface_assessments===8&&S.prior_repair_authority.current_source_comparisons===68&&S.prior_repair_authority.proof_interface_assessments===9&&S.prior_repair_authority.prior_full_source_authority.current_source_comparisons===161&&S.prior_repair_authority.prior_full_source_authority.proof_interface_assessments===20);
 add("source_not_native_admission",S.native236repair01===false&&S.native236_original_admitted===false);
 add("no_invented_separate_peer_locator",t.source_peer_descriptor===""&&t.source_peer_readback===""&&t.source_peer_carrier===""&&S.peer_descriptor===null&&S.peer_readback===null);
 const selected=JSON.parse(runner.match(/^SELECTED_PROVIDERS = (.*)$/m)[1]),identity=new Map(O.objects.map(x=>[x.module,x]));
 add("identity52_selected36",O.objects.length===52&&selected.length===36&&new Set(selected).size===36);
 add("manifest36_72_81937768",C.objects.length===36&&C.objects.reduce((n,x)=>n+x.parts.length,0)===72&&C.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===81937768);
 add("manifest_complete",C.complete===true&&C.unresolved.length===0);
 add("unchanged_selected_carriers",pin(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).git_blob_sha1==="6e8f53f580020780fb9040f38f7812bac747f53f");
 add("actual_selected_order",eq(selected,C.objects.map(x=>x.module))&&eq(selected,G.topological_order));
 const reached=new Set();function visit(n){if(n==="Std"||reached.has(n))return;reached.add(n);if(!Array.isArray(C.accepted_imports[n]))throw Error("missing provider node");for(const d of C.accepted_imports[n])visit(d);}for(const d of t.source_imports)visit(d);
 add("minimal_reachable_closure",eq([...reached].sort(),[...selected].sort())&&eq(t.source_imports,["OneEightLow111SmallSurvivorSuccessor"]));
 for(const row of C.objects){const x=identity.get(row.module),e=row.expected_object;add("provider_identity."+row.module,!!x&&samePin(x,e)&&x.permissions===e.permissions);}
 add("six_count_joins",eq(I.count_joins,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}));
 for(const[k,s]of [["historical","len(recorded) == 52"],["selected","len(SELECTED_PROVIDERS) == 36"],["carrier","len(carriers) == 36"],["restored","len(self.provider_paths) == 36"],["finalized",'len(self.report["restored_accepted_objects"]) == 36'],["authority",'"accepted_modules": 36']])add("actual_count_guard."+k,runner.includes(s));
 add("no236_provider",!selected.includes(t.module));add("235_not_provider",!selected.includes("OneEightLow111ThirteenEightSuccessor"));
 add("template_disabled",T.enabled===false&&T.status.startsWith("DISABLED_"));
 for(const k of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"])add("fresh_template_null."+k,T[k]===null);
 for(const k of ["task","grant","activation_id","current_control_review","operative_ledger"])add("fresh_inputs_null."+k,I.authority[k]===null);
 add("template_fresh_ledger_null",T.prior_accounting.prior_consumed_seconds===null&&T.prior_accounting.all_column50_seconds===null&&T.prior_accounting.all_column50_known_lower_bound_seconds===null);
 add("actor797",T.required_actual_actor.owner==="bowen"&&T.required_actual_actor.agentNumber===797&&T.required_actual_actor.task===null&&T.required_actual_actor.fence===null&&T.required_actual_actor.expiresAt===null&&runner.includes('task["owner"] == "bowen" and task["agentNumber"] == 797'));
 add("template_control_hashes",T.approved_runner_sha256===pin(runner).sha256&&T.approved_workflow_sha256===pin(wf).sha256);
 add("workflow_exact_two_runner_hashes",wf.split(pin(runner).sha256).length-1===2);
 add("template_closed_pin",eq(T.closed_manifest_pin,[pin(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,pin(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
 add("provider_zero_repeat",eq(T.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:36,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
 add("resources_exact",eq(I.resources,{memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1})&&eq(T.limits,I.resources));
 add("outer_resources_exact",I.runner_budget_seconds===750&&I.final_reserve_seconds===30&&I.job_minutes===14&&I.step_minutes===13);
 add("approved_helper_exact",pin(F["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="13b175237f43a0599a6207560144fa0b198273df"&&runner.includes(F["PUBLIC_EVIDENCE_EXPORT.py"].trim()));
 add("helper_after_finalize",runner.indexOf("complete = run.finalize()")<runner.lastIndexOf("emit_public_admitted_evidence("));
 add("complete_three_stages",runner.indexOf('self.stage(base + "_compile"')<runner.indexOf('self.stage(base + "_default_same_object_replay"')&&runner.indexOf('self.stage(base + "_default_same_object_replay"')<runner.indexOf('self.stage(base + "_full_literal_audit"'));
 add("final_single_target",runner.includes("return len(admitted) == 1"));
 add("fresh_scope_paths",runner.includes('PACKET = "'+Desc.proposed_root+'"')&&wf.includes(Desc.proposed_root+"/ACTIVATION.json")&&wf.includes(Desc.proposed_workflow));
 add("original236_not_admitted",FC.admission===false&&FC.Root_reported_source_returncode===1&&FC.replay==="UNRUN_AFTER_FAILED_SOURCE"&&FC.full_literal_audit==="UNRUN_AFTER_FAILED_SOURCE");
 for(const [key,path,git]of [["whole_original_receipt","failure/original236/LEAN_VERIFICATION.redacted.json","43b6d225fc731270f525ef5574f3747469a289a5"],["whole_original_log","failure/original236/compile.log","4b76925766f83bec0cdbacb1a08e5277b1b149c4"],["Root_failed_native_intake","failure/original236/ROOT_FAILURE_INTAKE.json","7bb961b38abb073187b30b2a7ac487504ffc9131"],["unique_cost_event","failure/original236/UNIQUE_RUN_COST.json","a095e51baea6d5c70c7d367823d8529ef37bd302"]])add("actual_failure_binding."+key,pin(F[path]).git_blob_sha1===git&&samePin(FC[key],pin(F[path])));
 add("all_actual_error_locations",eq(FC.full_log_distinct_error_locations,[[109,4],[135,4],[199,5],[199,18]])&&FC.full_original_log_recovered===true);
 const cost=J("failure/original236/UNIQUE_RUN_COST.json");
 add("unique_whole_charge",FC.whole_wrapper_seconds==="30.758123839"&&FC.whole_wrapper_seconds===cost.whole_original_charge_seconds&&FC.leaf_seconds==="4.969645132"&&FC.leaf_added_separately===false&&FC.whole_cost_already_counted_once===true);
 add("DATA_cost_separate",FC.DATA_transport_seconds_separate==="0.857126432");
 add("failure_closure_resolved",FC.status==="COMPLETE_ORIGINAL_FAILED_RECEIPT_ZERO_ADMISSION_BOUND"&&FC.unknown_cost_not_zero===false&&FC.additional_source_errors_not_excluded===false&&S.full_original_failure_recovery_pending===false);
 add("template_failure_pin",samePin(T.original236_failure_closure_pin,pin(F["ORIGINAL236_FAILURE_CLOSURE.REQUIRED.json"]))&&eq(T.original236_failed_run,FC));
 add("no_source_or_failure_grant",CC.current_independent_control_peer===null&&CC.source_peer_is_not_current_controls_review===true&&CC.no_native_authority===true);
 add("current_accounting",A.known_lower_bound_seconds==="7638.6378165889926"&&A.exact_total_seconds===null&&A.old70705==="INTERRUPTED_UNKNOWN"&&A.unknown_remainder==="UNQUANTIFIED"&&A.current_operative_ledger===null);
 add("current_cost_not_added_again",A.original236.Root_counted_once===true&&A.original236.added_again_by_this_preparation===false&&A.original236.leaf_seconds_added===false);
 add("baseline_failed236_execution",B.actual_head==="ee97c7491c52c5e827a8f3850f8023f046caacfe"&&B.run_id===52566220200&&B.admission===null&&B.original_source_accepted===false&&B.activation_reused===false);
 add("original_source_review_not_rerun",I.execution.source_suite===0||I.execution.source_proof_suite===0||I.execution.source_review===0);
 return out;
}