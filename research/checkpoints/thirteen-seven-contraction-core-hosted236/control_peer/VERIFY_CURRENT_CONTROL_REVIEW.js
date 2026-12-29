function reviewSole236Controls(F,D,I,RB,External,H){
 const out=[],add=(name,pass,detail)=>out.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clone=x=>JSON.parse(JSON.stringify(x));
 const fp=t=>H.fingerprint(t),pinEq=(a,b)=>["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 const parsed=p=>JSON.parse(F[p]);
 const R=F["HOSTED_RUNNER.py"],W=F["HOSTED_WORKFLOW.yml.txt"],BR=F["reference/baseline235/HOSTED_RUNNER.py"],BW=F["reference/baseline235/HOSTED_WORKFLOW.yml.txt"];
 const A=parsed("ACTIVATION.TEMPLATE.json"),Inputs=parsed("INPUT_BINDINGS.json"),Delta=parsed("EXACT_CONTROLLER_DELTA.json"),MD=parsed("EXACT_METADATA_DELTA.json");
 const C=parsed("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),BC=parsed("reference/baseline235/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),G=parsed("SOURCE_IMPORT_CLOSURE.json"),BG=parsed("reference/baseline235/SOURCE_IMPORT_CLOSURE.json");
 const Id=parsed("ACCEPTED_OBJECT_IDENTITIES_52.json"),Q=parsed("QUERY_INVENTORY.json"),SA=parsed("CURRENT_SOURCE_AUTHORITY.json"),Base=parsed("BASELINE_ACTUAL_CONTROL_BINDINGS.json");
 const Acct=parsed("CURRENT_PREPARATION_ACCOUNTING.json"),Peer=parsed("reference/peer236/INDEPENDENT_SOURCE_REVIEW.json"),Admit=parsed("reference/actual235/ROOT_COMPONENT_ADMISSION.json");
 const oldIndex=parsed("reference/baseline235/COMPLETE_MEMBER_INDEX.json"),peerIndex=parsed("reference/peer236/COMPLETE_MEMBER_INDEX.json");
 const byPath=Object.fromEntries(I.members.map(r=>[r.path,r])),rbBy=Object.fromEntries(RB.members.map(r=>[r.path,r]));
 const targets=JSON.parse(R.split("\n").find(l=>l.startsWith("TARGETS = ")).slice(10));
 const selected=JSON.parse(R.split("\n").find(l=>l.startsWith("SELECTED_PROVIDERS = ")).slice("SELECTED_PROVIDERS = ".length));
 add("candidate_fixed_descriptor",D.scope_id==="236"&&D.target==="OneEightLow111ThirteenSevenContraction"&&D.status.includes("DISABLED"));
 add("member_index_310",I.body_count===310&&I.members.length===310&&Object.keys(byPath).length===310&&RB.body_count===310&&RB.members.length===310);
 add("member_index_total_bytes",I.raw_body_bytes===I.members.reduce((s,r)=>s+r.bytes,0));
 add("new22_and_reused288",RB.new_standalone_bodies===22&&RB.reused_exact_bodies===288&&RB.members.filter(r=>r.current_author_standalone_whole_readback===true).length===22);
 for(const r of I.members){
   const b=rbBy[r.path],o=r.origin;
   const originOK=o.kind==="standalone_blob"?o.blob===r.git_blob_sha1:o.kind==="carrier_member"&&/^[0-9a-f]{40}$/.test(o.carrier)&&typeof o.member==="string"&&o.member.length>0&&(!o.parts_index||/^[0-9a-f]{40}$/.test(o.parts_index));
   add("current_origin_and_readback:"+r.path,!!b&&pinEq(r,b)&&r.mode===b.mode&&eq(r.origin,b.origin)&&b.exact_whole_body_binding===true&&originOK);
 }
 add("baseline235_index_220",oldIndex.body_count===220&&oldIndex.members.length===220);
 for(const r of oldIndex.members){const x=byPath["reference/baseline235/"+r.path];add("retained235:"+r.path,!!x&&pinEq(x,r)&&x.mode===r.mode&&eq(x.origin,r.origin));}
 add("source236_peer_index_49",peerIndex.body_count===49&&peerIndex.members.length===49);
 for(const r of peerIndex.members){const x=byPath["reference/peer236/"+r.path];add("retained236sourcepeer:"+r.path,!!x&&pinEq(x,r)&&x.mode===r.mode&&eq(x.origin,r.origin));}
 for(const[path,body]of Object.entries(F)){const r=byPath[path];if(r)add("whole_selected_text:"+path,pinEq(fp(body),r));}
 add("actual235_head_reads",External.actual_head_bindings.length===2&&External.actual_head_bindings.every(x=>x.ref===Base.actual_head&&x.whole_raw_equal_to_baseline));
 add("actual235_admission",Admit.scope==="235"&&Admit.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&Admit.native.run_id===Base.run_id&&Admit.native.head===Base.actual_head);
 add("actual235_complete_receipt_opaque",pinEq(fp(F["reference/actual235/LEAN_VERIFICATION.redacted.json"]),Base.opaque_receipt)&&Admit.transport.manifest.public_receipt.git_blob_sha1===Base.opaque_receipt.git_blob_sha1);
 add("actual235_current_control_authority",pinEq(fp(F["reference/actual235/ROOT_CURRENT_CONTROL_REVIEW.json"]),Base.genuine_control_peer)&&parsed("reference/actual235/ROOT_CURRENT_CONTROL_REVIEW.json").current_observations.comparisons===378);
 add("actual235_consumed_activation_held_not_reused",pinEq(fp(F["reference/actual235/ORIGINAL_ACTIVATION.json"]),Base.original_activation)&&Base.activation_reused===false);
 function replaceGroups(before,after,groups,label){
   let work=before;
   for(const g of groups){
     const n=work.split(g.before).length-1;add(label+"_forward_occurrences:"+g.id,n===g.occurrences);
     work=work.split(g.before).join(g.after);
   }
   add(label+"_whole_forward",work===after);
   work=after;
   for(const g of [...groups].reverse()){
     const n=work.split(g.after).length-1;add(label+"_inverse_occurrences:"+g.id,n===g.occurrences);
     work=work.split(g.after).join(g.before);
   }
   add(label+"_whole_inverse",work===before);
 }
 add("delta_group_counts",Delta.runner_groups.length===6&&Delta.workflow_groups.length===4);
 add("delta_runner_pins",pinEq(fp(BR),Delta.baseline_runner)&&pinEq(fp(R),Delta.current_runner)&&pinEq(fp(R),D.runner));
 add("delta_workflow_pins",pinEq(fp(BW),Delta.baseline_workflow)&&pinEq(fp(W),Delta.current_workflow)&&pinEq(fp(W),D.workflow));
 replaceGroups(BR,R,Delta.runner_groups,"runner6");replaceGroups(BW,W,Delta.workflow_groups,"workflow4");
 function endpoint(root,path){let x=root;for(const k of path){if(x===null||typeof x!=="object"||!Object.hasOwn(x,k))return{present:false,value:null};x=x[k];}return{present:true,value:x};}
 function assign(root,path,present,value){
   if(!path.length)return present?clone(value):undefined;
   let parent=root;for(const k of path.slice(0,-1)){if(parent===null||typeof parent!=="object"||!Object.hasOwn(parent,k))throw Error("Missing metadata parent");parent=parent[k];}
   const key=path[path.length-1];if(present)parent[key]=clone(value);else delete parent[key];return root;
 }
 function reorder(root,groups,direction){
   for(const g of groups){const e=endpoint(root,g.path);if(!e.present||!e.value||Array.isArray(e.value)||typeof e.value!=="object")throw Error("Bad order target");
     const keys=g[direction];if(!eq([...Object.keys(e.value)].sort(),[...keys].sort()))throw Error("Order key set differs");
     const value=Object.fromEntries(keys.map(k=>[k,e.value[k]]));root=assign(root,g.path,true,value);
   }return root;
 }
 add("metadata_counts",MD.documents.length===10&&MD.document_count===10&&MD.operation_count===336&&MD.order_group_count===16&&MD.documents.reduce((s,d)=>s+d.operations.length,0)===336&&MD.documents.reduce((s,d)=>s+d.order_groups.length,0)===16);
 for(const d of MD.documents){
   const bt=F[d.baseline_path],ct=F[d.path],b=JSON.parse(bt),c=JSON.parse(ct);
   add("metadata_raw_pins:"+d.path,pinEq(fp(bt),d.baseline)&&pinEq(fp(ct),d.current));
   for(let n=0;n<d.operations.length;n++){
     const o=d.operations[n],be=endpoint(b,o.path),ce=endpoint(c,o.path);
     add("metadata_endpoints:"+d.path+":"+n,be.present===o.before_present&&ce.present===o.after_present&&(!be.present||eq(be.value,o.before))&&(!ce.present||eq(ce.value,o.after)));
   }
   for(let n=0;n<d.order_groups.length;n++){
     const o=d.order_groups[n],be=endpoint(b,o.path),ce=endpoint(c,o.path);
     add("metadata_order:"+d.path+":"+n,be.present&&ce.present&&eq(Object.keys(be.value),o.before)&&eq(Object.keys(ce.value),o.after));
   }
   try{
     let forward=clone(b);for(const o of d.operations)forward=assign(forward,o.path,o.after_present,o.after);
     forward=reorder(forward,d.order_groups,"after");
     add("metadata_complete_forward:"+d.path,JSON.stringify(forward,null,2)+"\n"===ct);
     let reverse=clone(c);for(const o of [...d.operations].reverse())reverse=assign(reverse,o.path,o.before_present,o.before);
     reverse=reorder(reverse,[...d.order_groups].reverse(),"before");
     add("metadata_complete_inverse:"+d.path,JSON.stringify(reverse,null,2)+"\n"===bt);
   }catch(e){add("metadata_reconstruction:"+d.path,false,String(e));}
 }
 add("current_named_inputs62",Object.keys(Inputs.pins).length===62&&Object.keys(Inputs.pin_paths).length===62);
 for(const[key,path]of Object.entries(Inputs.pin_paths)){
   const pin=Inputs.pins[key],body=F[path],r=byPath[path];
   add("named_input:"+key,typeof body==="string"&&!!r&&pinEq(fp(body),pin)&&pinEq(pin,r));
 }
 const source=F["source/OneEightLow111ThirteenSevenContraction.lean.txt"],audit=F["source/OneEightLow111ThirteenSevenContractionAudit.lean.txt"];
 const commands=s=>s.split("\n").map(x=>x.trim()).filter(l=>/^#(?:check |print axioms )/.test(l));
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const queries=s=>{const name=s.match(/^namespace ([A-Za-z0-9_.]+)$/m)[1];return commands(s).map(x=>x.startsWith("#check ")?["check",name+"."+x.slice(7)]:["axioms",name+"."+x.slice(14)]);};
 add("sole236_target",targets.length===1&&targets[0].module===D.target);
 const T=targets[0];
 add("source_and_full_audit_exact",pinEq(fp(source),D.source)&&pinEq(fp(audit),D.full_literal_audit)&&pinEq(D.source,Peer.candidate.source)&&pinEq(D.full_literal_audit,Peer.candidate.audit));
 add("source161_20_genuine_authority",Peer.current_comparisons===161&&Peer.proof_type_assessments===20&&Peer.status==="PASS_SOURCE_ONLY_NATIVE_PENDING"&&SA.source_suite_rerun===0);
 add("source_public17_17_literally_reused",eq(Peer.public_arities,[17,17])&&eq(Peer.full_literal_arities,[17,17])&&eq(Q.public_arities,[17,17])&&eq(Q.full_literal_arities,[17,17])&&Q.literal_declarations===2&&T.literal_declarations===2);
 add("source_pin_in_target",eq(T.source_pin,[D.source.bytes,D.source.sha256])&&T.source_git_sha1===D.source.git_blob_sha1);
 add("audit_pin_in_target",eq(T.audit_pin,[D.full_literal_audit.bytes,D.full_literal_audit.sha256])&&T.audit_git_sha1===D.full_literal_audit.git_blob_sha1);
 add("source_import_sole228",eq(imports(source),["OneEightLow111SmallSurvivorSuccessor"])&&eq(imports(source),T.source_imports)&&eq(T.source_imports,G.direct_imports));
 add("audit_import_sole236",eq(imports(audit),[T.module])&&eq(imports(audit),T.audit_imports));
 add("source_four_commands",eq(commands(source),T.source_commands)&&eq(commands(source),Q.source_commands)&&commands(source).length===4);
 add("audit_four_commands",eq(commands(audit),T.audit_commands)&&eq(commands(audit),Q.audit_commands)&&commands(audit).length===4);
 add("source_four_full_names",eq(queries(source),T.source_queries)&&eq(T.source_queries,Q.source_queries));
 add("audit_four_full_names",eq(queries(audit),T.audit_queries)&&eq(T.audit_queries,Q.audit_queries));
 add("all_eight_ordered_outputs",Q.ordered_outputs===8&&T.source_queries.length===4&&T.audit_queries.length===4);
 add("genuine_peer_current_pins",T.source_review_blob===SA.genuine_peer.git_blob_sha1&&T.source_peer_descriptor===SA.peer_descriptor.git_blob_sha1&&T.source_peer_readback===SA.peer_readback.git_blob_sha1&&T.source_peer_carrier===SA.peer_complete_member_index.git_blob_sha1);
 add("identities52_unchanged",Id.objects.length===52&&F["ACCEPTED_OBJECT_IDENTITIES_52.json"]===F["reference/baseline235/ACCEPTED_OBJECT_IDENTITIES_52.json"]);
 add("providers36_rows_unchanged",C.objects.length===36&&eq(C.objects,BC.objects));
 add("provider_graph36_unchanged",Object.keys(C.accepted_imports).length===36&&eq(C.accepted_imports,BC.accepted_imports)&&eq(C.accepted_imports,G.accepted_imports)&&eq(G.accepted_imports,BG.accepted_imports));
 add("provider_selection36_unchanged",selected.length===36&&new Set(selected).size===36&&eq(selected,G.topological_order)&&eq(selected,Inputs.provider_selection.selected36));
 add("no235_or_new236_provider",!selected.includes("OneEightLow111ThirteenEightSuccessor")&&!selected.includes(T.module));
 add("all_six_count_joins",eq(Inputs.count_joins,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}));
 const visited=new Set(),active=new Set();let graphError=null;
 function visit(n){if(n==="Std")return;if(active.has(n))throw Error("Import cycle");if(visited.has(n))return;if(!Object.hasOwn(C.accepted_imports,n))throw Error("Missing import "+n);active.add(n);for(const d of C.accepted_imports[n])visit(d);active.delete(n);visited.add(n);}
 try{for(const n of T.source_imports)visit(n);}catch(e){graphError=String(e);}
 add("minimal_reachable36",graphError===null&&visited.size===36&&selected.every(n=>visited.has(n)),graphError);
 add("provider_topology",selected.every((n,i)=>C.accepted_imports[n].every(d=>d==="Std"||selected.indexOf(d)<i)));
 const map=Object.fromEntries(Id.objects.map(o=>[o.module,o]));
 for(const row of C.objects){
   const expected=map[row.module],p=row.expected_object;
   add("provider_identity:"+row.module,!!expected&&pinEq(p,expected)&&p.permissions===expected.permissions&&row.parts.every(x=>/^[0-9a-f]{40}$/.test(x.commit)&&/^[0-9a-f]{64}$/.test(x.sha256)&&/^[0-9a-f]{40}$/.test(x.git_blob_sha1)));
 }
 add("parts72_and_bytes81937768",C.objects.reduce((s,o)=>s+o.parts.length,0)===72&&C.objects.reduce((s,o)=>s+o.expected_object.bytes,0)===81937768&&Inputs.provider_selection.encoded_parts===72&&Inputs.provider_selection.total_object_bytes===81937768);
 add("closed_ready_no_fresh_presence",C.complete===true&&eq(C.unresolved,[])&&C.activation_enabled===false&&Inputs.provider_selection.current_physical_presence_claimed===false);
 const guards=[
 'len(recorded) == 52','len(SELECTED_PROVIDERS) == 36','len(carriers) == 36',
 'len(self.provider_paths) == 36','len(self.report["restored_accepted_objects"]) == 36',
 '"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 36'
 ];
 guards.forEach((s,n)=>add("executable_count_gate:"+n,R.includes(s)));
 const engineAnchor="class VerificationError(RuntimeError):";
 let normalized=R;for(const g of [...Delta.runner_groups].reverse())normalized=normalized.split(g.after).join(g.before);
 add("whole_native_engine_same_as_actual235",normalized.slice(normalized.indexOf(engineAnchor))===BR.slice(BR.indexOf(engineAnchor)));
 add("strict_compilation_gates",R.includes('strict = [*common, "-DwarningAsError=true", "-DautoImplicit=false"]')&&R.includes('common = [str(lean), "-j1", "-s65536", "-DElab.async=false"]'));
 add("default_same_object_replay",R.includes('[str(checker), module], source_root, env,')&&R.includes('require(fingerprint(target) == pin, "New object changed after default replay")'));
 add("full_audit_same_object",R.includes('[*strict, module + "Audit.lean"], source_root, env,')&&R.includes('require(fingerprint(target) == pin, "New object changed after full literal audit")'));
 add("single_target_finalization",R.includes('return len(admitted) == 1')&&R.includes('"PASS_THIRTEEN_SEVEN_CONTRACTION_CORE" if len(admitted) == 1'));
 add("resources_exact_baseline",eq(Inputs.resources,{memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1})&&eq(A.limits,Inputs.resources)&&Inputs.runner_budget_seconds===750&&Inputs.final_reserve_seconds===30);
 add("native_runtime1476",Inputs.runtime.standard_objects===1471&&Inputs.runtime.native_runtime_records===5&&R.includes('require(len(standard_pins) == 1471'));
 add("bootstrap_transport_limits_unchanged",W.includes("timeout-minutes: 14")&&W.includes("timeout-minutes: 13")&&W.includes("started+120*10**9")&&W.includes("error.code not in (429,502,503,504)")&&W.includes('if delay>=remaining:'));
 add("artifact_preservation_unchanged",W.includes("if: always()")&&W.includes("if-no-files-found: error")&&W.includes("compression-level: 0")&&W.includes("retention-days: 90")&&W.includes("permissions: {}"));
 add("fresh236_paths",W.includes("research/checkpoints/thirteen-seven-contraction-core-hosted236/ACTIVATION.json")&&R.includes('PACKET = "research/checkpoints/thirteen-seven-contraction-core-hosted236"')&&!W.includes("thirteen-eight-successor"));
 add("workflow_runner_sha_and_template",W.split(D.runner.sha256).length-1===2&&A.approved_runner_sha256===D.runner.sha256&&A.approved_workflow_sha256===D.workflow.sha256);
 const helper=F["PUBLIC_EVIDENCE_EXPORT.py"];
 add("approved_helper_exact_embedding",R.includes(helper.trimEnd())&&fp(helper).git_blob_sha1==="13b175237f43a0599a6207560144fa0b198273df");
 const finallyPart=R.slice(R.lastIndexOf("    finally:"));
 add("failure_before_finalize_public_after",finallyPart.indexOf("emit_leaf_failure_excerpt")<finallyPart.indexOf("run.finalize()")&&finallyPart.indexOf("run.finalize()")<finallyPart.indexOf("emit_public_admitted_evidence"));
 add("cancellation_preserved",finallyPart.includes('if type(export_error).__name__ == "StoppedBySignal":')&&R.includes('if type(fallback_error).__name__ == "StoppedBySignal":'));
 add("current797_owner_task_guards",R.includes('task["owner"] == "bowen" and task["agentNumber"] == 797')&&R.includes('bool(task["taskId"].strip())')&&R.includes('bool(activation["approved_task_id"].strip())')&&R.includes('task["taskId"] == activation["approved_task_id"]')&&R.includes('task["resultEventId"] is None'));
 add("no_stale_actor516_guard",!R.includes('task["agentNumber"] == 516'));
 add("fresh_lease_fence_dedup",R.includes('task["fence"] >= 1')&&R.includes('int(time.time() * 1000) < task["expiresAt"]')&&R.includes('dedup["no_other_selected_target_launch_active"] is True')&&R.includes('dedup["no_observed_selected_target_acceptance"] is True'));
 add("activation_disabled",A.enabled===false&&A.activation_id===null&&A.approved_preparation_commit===null&&A.current_control_review_pin===null&&A.approved_task_id===null&&A.task===null);
 add("operative_ledger_unset",A.prior_accounting.prior_consumed_seconds===null&&A.prior_accounting.all_column50_seconds===null&&A.prior_accounting.all_column50_known_lower_bound_seconds===null&&Inputs.authority.operative_ledger===null&&Acct.current_operative_ledger===null);
 add("fresh_scope_only",eq(A.target_order,[T.module])&&A.maximum_new_targets===1&&A.scope_id==="236");
 add("provider_no_replay_authority",A.provider_restoration.accepted_modules===36&&A.provider_restoration.provider_compile_count===0&&A.provider_restoration.provider_replay_count===0);
 add("historical235_activation_only",Base.activation_reused===false&&Base.unique_whole_seconds==="39.672158636"&&Base.added_again===false&&D.baseline_actual235.provider235_selected===false);
 function fixed(s,places){const a=s.split(".");return BigInt(a[0]+(a[1]||"").padEnd(places,"0"));}
 add("known_lower_exact235_increment",fixed("6733.5973949069926",13)+fixed("39.672158636",13)===fixed(Acct.known_lower_bound_seconds,13)&&Acct.known_lower_bound_seconds==="6773.2695535429926");
 add("unknown_permanent_accounting",Acct.exact_total_seconds===null&&Acct.old70705==="INTERRUPTED_UNKNOWN"&&Acct.unknown_remainder==="UNQUANTIFIED"&&Inputs.accounting.exact_total_seconds===null);
 add("unknown_costs_at_freeze_preserved",Acct.pending_at_assembly.length===3&&Acct.pending_at_assembly.every(e=>e.whole_cost===null)&&D.current_accounting.pending_whole_costs_at_freeze.length===3);
 add("author_observation_preserved",parsed("AUTHOR_PREPARATION_OBSERVATIONS.json").prefreeze_prose_adjustment.current==="Root's46 intake comparisons and three-gate admission");
 add("no_author_or_old_suite_credit",D.author_current.comparisons===254&&D.source_authority.comparisons===161&&D.baseline_actual235.prior_control_comparisons===378&&D.execution.source_suite===0&&D.execution.old_control_suite===0);
 return{schema:"p196-sole236-genuine-independent-current-control-comparisons-v1",reviewer:"/root/audit_existing",count:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,all_pass:out.every(x=>x.pass),checks:out,old_author_source_or_control_suite_run:false,native_provider_helper_API_artifact_probe_or_ref_execution:0};
}
