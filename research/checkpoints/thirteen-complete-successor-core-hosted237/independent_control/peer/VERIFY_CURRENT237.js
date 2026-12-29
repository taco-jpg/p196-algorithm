const F=ctx.files,I=ctx.intake,H=ctx.hash;
const observations=[], failures=[];
const fpCache=new Map(), fp=s=>{if(!fpCache.has(s))fpCache.set(s,H.fingerprint(s));return fpCache.get(s);};
const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
const eq=(a,b)=>canon(a)===canon(b),clone=v=>JSON.parse(JSON.stringify(v));
const record=(id,pass,evidence={})=>{const r={id,pass:!!pass,evidence};observations.push(r);if(!r.pass)failures.push(r);return r.pass;};
const pin=(id,raw,expected)=>record(id,typeof raw==="string"&&["bytes","sha256","git_blob_sha1"].every(k=>expected[k]===fp(raw)[k]),{expected,actual:typeof raw==="string"?fp(raw):null});
const J=p=>{if(/(?:LEAN_VERIFICATION|PUBLIC_RECEIPT)/.test(p))throw Error("Opaque receipt parse forbidden: "+p);return JSON.parse(F[p]);};
for(const x of ctx.intakeChecks)record(x.id,x.pass,x.detail);
for(const x of ctx.memberChecks)record(x.id,x.pass,x.detail);
const descriptor=JSON.parse(I["COMPLETE_DESCRIPTOR.json"]),index=JSON.parse(I["COMPLETE_MEMBER_INDEX.json"]),rb=JSON.parse(I["WHOLE_READBACK.json"]);
record("current_new_reused_history_partition",index.current_new_member_count===30&&index.current_reused_member_count===31&&index.historical_pending_member_count===52&&index.member_count===113,{counts:[index.current_new_member_count,index.current_reused_member_count,index.historical_pending_member_count,index.member_count]});
const count=(s,t)=>t.length?s.split(t).length-1:0;
const flatten=g=>g.flatMap(x=>x.edits?x.edits.map((e,i)=>({...e,label:x.label+"#"+(i+1)})):[x]);
function textDelta(label,before,after,groups){
 let s=before;const es=flatten(groups);
 for(const e of es){const n=count(s,e.before);record(label+":forward_span:"+e.label,n===e.occurrences,{occurrences:n,expected:e.occurrences,before:fp(e.before),after:fp(e.after)});s=s.split(e.before).join(e.after);}
 record(label+":whole_forward",s===after,{before:fp(before),after:fp(after)});
 s=after;for(const e of [...es].reverse()){const n=count(s,e.after);record(label+":inverse_span:"+e.label,n===e.occurrences,{occurrences:n,expected:e.occurrences});s=s.split(e.after).join(e.before);}
 record(label+":whole_inverse",s===before,{recovered:fp(s),baseline:fp(before)});
}
const D=J("EXACT_CONTROLLER_DELTA.json"),PD=J("EXACT_PENDING_FINAL_CONTROLLER_DELTA.json");
record("actual_baseline_16_7_groups",D.runner_groups.length===16&&D.workflow_groups.length===7,{runner:D.runner_groups.length,workflow:D.workflow_groups.length});
record("pending_3_3_groups",PD.runner_groups.length===3&&PD.workflow_groups.length===3,{runner:PD.runner_groups.length,workflow:PD.workflow_groups.length});
pin("actual_baseline_runner_pin",F["baseline/HOSTED_RUNNER.py"],D.baseline_runner);pin("actual_baseline_workflow_pin",F["baseline/HOSTED_WORKFLOW.yml.txt"],D.baseline_workflow);
pin("current_runner_pin",F["HOSTED_RUNNER.py"],D.current_runner);pin("current_workflow_pin",F["HOSTED_WORKFLOW.yml.txt"],D.current_workflow);
textDelta("actual_runner",F["baseline/HOSTED_RUNNER.py"],F["HOSTED_RUNNER.py"],D.runner_groups);
textDelta("actual_workflow",F["baseline/HOSTED_WORKFLOW.yml.txt"],F["HOSTED_WORKFLOW.yml.txt"],D.workflow_groups);
pin("pending_runner_pin",F["history/pending237/draft/HOSTED_RUNNER.py.txt"],PD.baseline_runner);
pin("pending_workflow_pin",F["history/pending237/draft/HOSTED_WORKFLOW.yml.txt"],PD.baseline_workflow);
textDelta("pending_runner",F["history/pending237/draft/HOSTED_RUNNER.py.txt"],F["HOSTED_RUNNER.py"],PD.runner_groups);
textDelta("pending_workflow",F["history/pending237/draft/HOSTED_WORKFLOW.yml.txt"],F["HOSTED_WORKFLOW.yml.txt"],PD.workflow_groups);
const MD=J("EXACT_METADATA_DELTA.json");let totalOps=0,totalOrders=0;
const at=(obj,path)=>path.reduce((o,k)=>o[k],obj);
function applyOps(initial,ops,reverse,label){
 let obj=clone(initial),ordered=reverse?[...ops].reverse():ops;
 for(let n=0;n<ordered.length;n++){const o=ordered[n],path=o.path,par=path.length?at(obj,path.slice(0,-1)):null,key=path.at(-1),has=path.length?Object.prototype.hasOwnProperty.call(par,key):true;
  const type=reverse?({add:"remove",remove:"add",replace:"replace"}[o.op]):o.op;
  const old=reverse?o.after:o.before,val=reverse?o.before:o.after;
  const valid=type==="add"?!has:has&&eq(path.length?par[key]:obj,old);
  record(label+":"+(reverse?"inverse":"forward")+":operation:"+n,valid,{type,path});
  if(!path.length){if(type!=="replace")throw Error("Unsupported root metadata op");obj=clone(val);}
  else if(type==="remove"){delete par[key];}else par[key]=clone(val);
 }return obj;
}
function orderKeys(obj,orders,label){for(let n=0;n<orders.length;n++){const o=orders[n],v=at(obj,o.path);record(label+":key_order:"+n,eq(Object.keys(v).sort(),[...o.keys].sort()),{path:o.path,keys:o.keys});const nv=Object.fromEntries(o.keys.map(k=>[k,v[k]]));if(o.path.length)at(obj,o.path.slice(0,-1))[o.path.at(-1)]=nv;else obj=nv;}return obj;}
for(const d of MD.documents){totalOps+=d.operations.length;totalOrders+=d.forward_key_order_corrections.length+d.inverse_key_order_corrections.length;
 const b=F[d.before_path],a=F[d.after_path];pin("metadata_before:"+d.before_path,b,d.before_pin);pin("metadata_after:"+d.after_path,a,d.after_pin);
 let x=applyOps(JSON.parse(b),d.operations,false,d.after_path);x=orderKeys(x,d.forward_key_order_corrections,d.after_path+":forward");
 record("metadata_whole_forward:"+d.after_path,JSON.stringify(x,null,2)+"\n"===a,{operations:d.operations.length});
 x=applyOps(JSON.parse(a),d.operations,true,d.after_path);x=orderKeys(x,d.inverse_key_order_corrections,d.after_path+":inverse");
 record("metadata_whole_inverse:"+d.after_path,JSON.stringify(x,null,2)+"\n"===b,{operations:d.operations.length});
}
record("metadata_7_documents_393_operations_18_orders",MD.documents.length===7&&totalOps===393&&totalOrders===18,{documents:MD.documents.length,operations:totalOps,orders:totalOrders});

const R=F["HOSTED_RUNNER.py"],W=F["HOSTED_WORKFLOW.yml.txt"],T=J("TARGET_SPECIFICATION.json"),IB=J("INPUT_BINDINGS.json"),A=J("ACTIVATION.TEMPLATE.json"),G=J("SOURCE_IMPORT_CLOSURE.json"),M=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),C=J("ACCEPTED_OBJECT_IDENTITIES_55.json"),Q=J("QUERY_INVENTORY.json");
const lineValue=name=>JSON.parse(R.split("\n").find(l=>l.startsWith(name+" = ")).slice(name.length+3));
const targets=lineValue("TARGETS"),selected=lineValue("SELECTED_PROVIDERS"),names=M.objects.map(r=>r.module),idNames=C.objects.map(r=>r.module);
record("one_exact_target",targets.length===1&&eq(targets[0],T)&&eq(IB.ordered_targets,targets),{module:T.module,targets:targets.length});
record("sole237_original17",T.module==="OneEightLow111ThirteenCompleteSuccessor"&&T.public_arity===17&&T.full_literal_arity===17&&T.literal_declarations===1&&T.expanded_definitions===26,{arity:T.public_arity,expanded:T.expanded_definitions});
const src=F["source/"+T.module+".lean.txt"],aud=F["source/"+T.module+"Audit.lean.txt"];
const SP=J("source_peer/ROOT_SOURCE_REVIEW.json");
pin("source_exact_root108_authority",src,SP.source);pin("audit_exact_root108_authority",aud,SP.full_audit);
record("root108_22_reused_only",SP.comparisons===108&&SP.failed===0&&SP.status==="PASS_SOURCE_ONLY_NATIVE_REQUIRED",{comparisons:SP.comparisons,failed:SP.failed,assessments:SP.assessments.length});
record("target_source_raw_pins",T.source_git_sha1===fp(src).git_blob_sha1&&eq(T.source_pin,[fp(src).bytes,fp(src).sha256]),fp(src));
record("target_full_audit_raw_pins",T.audit_git_sha1===fp(aud).git_blob_sha1&&eq(T.audit_pin,[fp(aud).bytes,fp(aud).sha256]),fp(aud));
const imports=s=>s.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim());
const commands=s=>s.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l));
record("exact_source_direct_imports",eq(imports(src),T.source_imports)&&eq(T.source_imports,G.direct_imports),imports(src));
record("exact_audit_imports",eq(imports(aud),[T.module])&&eq(imports(aud),T.audit_imports),imports(aud));
for(const [kind,s] of [["source",src],["audit",aud]]){record(kind+"_ordered_commands",eq(commands(s),T[kind+"_commands"])&&eq(commands(s),Q[kind+"_commands"]),commands(s));record(kind+"_ordered_queries",T[kind+"_queries"].length===2&&eq(T[kind+"_queries"],Q[kind+"_queries"]),T[kind+"_queries"]);}
record("full_literal_inventory_not_reduced",Q.total_ordered_outputs===4&&Q.source_output_count===2&&Q.audit_output_count===2&&Q.literal_declarations===1&&Q.full_literal_arity===17,{outputs:4,full_arity:17,literals:1});
record("four_queries_allowed_axioms",eq(Q.allowed_axioms,["propext","Classical.choice","Quot.sound"])&&eq(Q.forbidden_axioms,["sorryAx"]),Q.allowed_axioms);
for(const [name,p] of Object.entries(IB.pins)){record("input_pin_path_present:"+name,typeof IB.pin_paths[name]==="string"&&typeof F[IB.pin_paths[name]]==="string",{path:IB.pin_paths[name]});pin("input_pin_exact:"+name,F[IB.pin_paths[name]],p);}
record("counts_all_55_39",eq(IB.count_joins,{historical:55,selected:39,carriers:39,restored:39,finalized:39,authority:39}),IB.count_joins);
record("closure39_order_exact",selected.length===39&&new Set(selected).size===39&&eq(selected,names)&&eq(selected,G.required_topological_order)&&eq(selected,M.required_topological_order),{providers:selected.length});
record("historical55_unique",C.objects.length===55&&new Set(idNames).size===55,{identities:C.objects.length});
record("closed_no_unresolved_or_execution",M.complete===true&&M.activation_enabled===false&&eq(M.unresolved,[])&&G.execution_ready===false&&G.all_fresh_authority===null&&eq(G.unresolved,[]),{status:G.status});
const oldM=J("baseline/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),oldC=J("baseline/ACCEPTED_OBJECT_IDENTITIES_52.json"),oldPM=J("history/pending237/KNOWN_ACCEPTED_PROVIDER_RECORDS.json"),oldPC=J("history/pending237/KNOWN_HISTORICAL_IDENTITIES_54.json");
record("original36_carriers_exact",oldM.objects.length===36&&eq(M.objects.slice(0,36),oldM.objects),{count:36});
record("pending38_carriers_exact",oldPM.objects.length===38&&eq(M.objects.slice(0,38),oldPM.objects),{count:38});
record("original52_identities_exact",oldC.objects.length===52&&eq(C.objects.slice(0,52),oldC.objects),{count:52});
record("pending54_identities_exact",oldPC.objects.length===54&&eq(C.objects.slice(0,54),oldPC.objects),{count:54});

const reachable=new Set(),missing=[];function visit(n){if(n==="Std")return;if(reachable.has(n))return;if(!Object.hasOwn(G.accepted_imports,n)){missing.push(n);return;}reachable.add(n);for(const d of G.accepted_imports[n])visit(d);}for(const n of G.direct_imports)visit(n);
record("minimal_provider_transitive_closure",missing.length===0&&eq([...reachable].sort(),[...selected].sort()),{reachable:reachable.size,missing});
for(const n of selected){record("topological_edges:"+n,(G.accepted_imports[n]||[]).every(d=>d==="Std"||(selected.indexOf(d)>=0&&selected.indexOf(d)<selected.indexOf(n))),{imports:G.accepted_imports[n]});const mr=M.objects.find(x=>x.module===n),ir=C.objects.find(x=>x.module===n);record("original_object_join:"+n,!!ir&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>mr.expected_object[k]===ir[k]),mr.expected_object);}
record("source237_no_provider_object",!selected.includes(T.module)&&!idNames.includes(T.module),{module:T.module});
const partCount=M.objects.reduce((n,r)=>n+r.parts.length,0),byteCount=M.objects.reduce((n,r)=>n+r.expected_object.bytes,0);
record("closure92parts88785968bytes",partCount===92&&byteCount===88785968&&G.final_encoded_parts===92&&G.final_decoded_object_bytes===88785968,{parts:partCount,raw_bytes:byteCount});
const cur=M.objects.at(-1),na=J("accepted236/ROOT_COMPONENT_ADMISSION.json"),nt=J("accepted236/OBJECT_TRANSPORT.json"),ni=C.objects.at(-1);
record("new236_original_object_exact",eq(nt.original_object,na.actual_generated_object)&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>cur.expected_object[k]===nt.original_object[k]&&ni[k]===nt.original_object[k]),nt.original_object);
record("new236_actual_three_gates",na.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&na.native.run_id===52604969563&&eq(na.actual_gate_commands.map(x=>[x.kind,x.returncode]),[["compile",0],["default_replay",0],["full_literal_audit",0]]),{run:na.native.run_id,object:na.actual_generated_object.git_blob_sha1});
record("new236_actual_source_audit",fp(F["accepted236/source/OneEightLow111ThirteenSevenContraction.lean.txt"]).git_blob_sha1===na.exact_source&&fp(F["supplier236/FULL_AUDIT_UNADMITTED.lean.txt"]).git_blob_sha1===na.exact_audit,{source:na.exact_source,audit:na.exact_audit,historical_audit_filename:true});
record("new236_parts_transport_exact",nt.parts.length===8&&eq(cur.parts.map(({commit,...x})=>x),nt.parts)&&cur.parts.every(p=>p.commit==="31696232b33f89d04b0da0c52f5bbdf2a7faa687"),{parts:nt.parts.length,encoding:cur.encoding});
for(const [k,p] of [["root_admission","accepted236/ROOT_COMPONENT_ADMISSION.json"],["actual_receipt","accepted236/LEAN_VERIFICATION.redacted.json"],["transport","accepted236/OBJECT_TRANSPORT.json"]])pin("new236_original_custody:"+k,F[p],cur.admission[k]);
const BB=J("BASELINE_ACTUAL_CONTROL_BINDINGS.json"),BA=J("baseline/BASELINE_ACTUAL_ADMISSION.json"),BR=J("baseline/CURRENT_CONTROL_REVIEW.json");
pin("baseline_genuine_peer_bound",F["baseline/CURRENT_CONTROL_REVIEW.json"],BB.genuine_current_control_peer);
pin("baseline_actual_admission_bound",F["baseline/BASELINE_ACTUAL_ADMISSION.json"],BB.actual_admission);
pin("baseline_actual_opaque_receipt_bound",F["baseline/BASELINE_ACTUAL_PUBLIC_RECEIPT.json"],BB.actual_public_receipt);
pin("baseline_actual_unique_cost_bound",F["baseline/BASELINE_ACTUAL_UNIQUE_COST.json"],BB.actual_unique_cost);
record("baseline_actually_executed_and_admitted",BB.status==="ACTUALLY_ADMITTED_THREE_GATE_ENGINE"&&BA.native.run_id===52563775729&&BA.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&eq(BA.actual_gate_commands.map(x=>x.returncode),[0,0,0]),{run:BA.native.run_id,publication:BB.publication});
record("baseline_current_peer_approves_same_runner",BR.approved_runner.git_blob_sha1===fp(F["baseline/HOSTED_RUNNER.py"]).git_blob_sha1&&BR.approved_workflow.git_blob_sha1===fp(F["baseline/HOSTED_WORKFLOW.yml.txt"]).git_blob_sha1,{peer:fp(F["baseline/CURRENT_CONTROL_REVIEW.json"])});

const authority=IB.authority,req=J("ROOT_ACTIVATION_REQUIREMENTS.json"),AC=J("CURRENT_PREPARATION_ACCOUNTING.json");
record("all_current_authority_fields_disabled",authority.enabled===false&&Object.entries(authority).filter(([k])=>!["enabled","required_peer_alias"].includes(k)).every(([,v])=>v===null),authority);
record("activation_template_disabled",A.enabled===false&&["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"].every(k=>A[k]===null)&&A.no_actual_activation_created===true,{status:A.status});
record("fresh797_exact_actor",eq(A.required_actual_actor,{owner:"bowen",agentNumber:797,task:null,fence:null,expiresAt:null})&&IB.required_actual_actor.owner==="bowen"&&IB.required_actual_actor.agentNumber===797,A.required_actual_actor);
record("fresh_current_peer_alias",req.current_control_review===null&&req.required_review_alias==="research/checkpoints/thirteen-complete-successor-core-hosted237/CURRENT_CONTROL_REVIEW.json"&&authority.required_peer_alias===req.required_review_alias&&W.includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")'),{alias:req.required_review_alias});
record("single_fresh_target_restoration_only",eq(A.target_order,[T.module])&&A.maximum_new_targets===1&&eq(A.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:39,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}),A.provider_restoration);
const limit={memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1};
record("limits_equal_actual_baseline",eq(A.limits,limit)&&eq(IB.resources,limit)&&eq(A.limits,J("baseline/ACTIVATION.TEMPLATE.json").limits),limit);
record("750_wrapper_30_reserve_14_13_gates",R.includes("RUNNER_BUDGET_NS = 750 * 10**9")&&R.includes("FINAL_RESERVE_NS = 30 * 10**9")&&A.runner_budget_seconds===750&&IB.runner_budget_seconds===750&&IB.final_reserve_seconds===30&&W.includes("timeout-minutes: 14")&&W.includes("timeout-minutes: 13"),{wrapper:750,reserve:30,job_minutes:14,step_minutes:13});
const section=(s,start,end)=>{let a=s.indexOf(start),b=s.indexOf(end,a+start.length);if(a<0||b<0)throw Error("Missing section "+start);return s.slice(a,b);};
const baseR=F["baseline/HOSTED_RUNNER.py"];
for(const [name,start,end] of [
 ["paired_full_query_parser","def parse_queries","\nclass "],
 ["stage_process_resources","    def stage(","\n    def fetch_source("],
 ["download_opening_policy","    def download(","\n    def native_environment("],
 ["strict_three_native_gates","    def execute(","\n    def finalize("],
 ["failure_excerpt","def emit_leaf_failure_excerpt(","\ndef emit_public_admitted_evidence("]
])record("unchanged_engine:"+name,section(R,start,end)===section(baseR,start,end),{current:fp(section(R,start,end)),baseline:fp(section(baseR,start,end))});
record("real_fence_expiry_and_no_rerun_checks",R.includes('task["agentNumber"] == 797')&&R.includes('task["taskId"] == activation["approved_task_id"]')&&R.includes('task["status"] == "active"')&&R.includes('task["resultEventId"] is None')&&R.includes('int(time.time() * 1000) < task["expiresAt"]')&&R.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'),{actor:797,lease_and_fence_preserved:true});
record("actual_wait_and_cpu_acceptance_guards",R.includes('row["measured_wall_overrun"] = row["wait_elapsed_ns"] > wall_ns')&&R.includes('row["measured_cpu_overrun"] = usage.ru_utime + usage.ru_stime > 600')&&R.includes('for key in ("timed_out", "measured_wall_overrun", "measured_cpu_overrun", "output_limit_exceeded")'),{post_exit_rejections_retained:true});
record("same_object_and_serial_stop",R.includes('require(fingerprint(target) == pin, "New object changed after default replay")')&&R.includes('require(fingerprint(target) == pin, "New object changed after full literal audit")')&&R.includes('component["status"] = "FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED"')&&R.includes('self.report["component_verified_prefix"].append(module)'),{compile_replay_audit_order_unchanged:true});
record("runtime1471_plus5_unchanged",IB.runtime.standard_objects===1471&&IB.runtime.native_runtime_records===5&&R.includes('require(len(standard_pins) == 1471')&&R.includes('"e11f65c651edd58d68ba260015d2bfde5102cd7f"')&&F["STANDARD_LIBRARY_PINS.json"]===F["history/pending237/STANDARD_LIBRARY_PINS.json"],IB.runtime);
record("current_accounting_observation_only",AC.status==="ROOT_OBSERVATION_ONLY_FRESH_OPERATIVE_LEDGER_REQUIRED"&&AC.latest_reported_known_lower_bound_seconds==="10015.0597478219926"&&AC.exact_total_seconds===null&&AC.fresh_operative_ledger===null&&AC.old70705==="INTERRUPTED_UNKNOWN"&&AC.unknown_remainder==="UNQUANTIFIED"&&AC.new_cost_added_by_preparation===false,{known:AC.latest_reported_known_lower_bound_seconds,exact:null,unknown:AC.unknown_remainder});
record("activation_operational_ledger_unbound",A.prior_accounting.prior_consumed_seconds===null&&A.prior_accounting.all_column50_seconds===null&&A.prior_accounting.all_column50_known_lower_bound_seconds===null&&A.latest_root_accounting_observation.operative_ledger===null,{no_fabricated_launch_ledger:true});
const UC=J("accepted236/UNIQUE_RUN_COST.json");
record("latest_unique_cost_whole_receipt_join",eq(AC.actual_latest_unique_event,UC)&&UC.actual_whole_wrapper_seconds==="49.736121019"&&UC.new_known_lower_bound_seconds===AC.latest_reported_known_lower_bound_seconds&&UC.all_leaf_seconds_included_not_added_separately===true,{whole:UC.actual_whole_wrapper_seconds,run:UC.run_id});
const decimal=s=>{let[a,b=""]=s.split(".");return BigInt(a)*10n**13n+BigInt(b.padEnd(13,"0"));};
record("known_lower_bound_exact_decimal_join",decimal(UC.prior_known_lower_bound_seconds)+decimal(UC.actual_whole_wrapper_seconds)===decimal(UC.new_known_lower_bound_seconds),{prior:UC.prior_known_lower_bound_seconds,whole:UC.actual_whole_wrapper_seconds,current:UC.new_known_lower_bound_seconds});
record("three_actual236_failures_retained",eq(AC.retained236_failures.map(x=>[x.scope,x.whole_wrapper_seconds]),[["original236","30.758123839"],["236repair01","40.322686299"],["236repair02","36.502199736"]])&&AC.retained236_failures.every(x=>x.already_in_current_Root_lower&&x.not_added_again&&!x.admitted),{failures:AC.retained236_failures});
record("history52_no_rewrite",index.members.filter(x=>x.role!=="CURRENT_NEW_WHOLE_READ"&&x.path.startsWith("history/pending237/")).length===52,{historical_members:52});
record("no_executable_ACTIVATION_created",!Object.keys(F).some(p=>p==="ACTIVATION.json")&&req.no_actual_ACTIVATION_json_created===true&&Object.values(IB.execution).every(v=>v===0),IB.execution);
return {schema:"p196-cap-independent-current237-controls-data-review-v1",status:failures.length?"FINDINGS_RETAINED":"PASS_CURRENT_DISABLED_CONTROLS",total:observations.length,passed:observations.length-failures.length,failed:failures.length,observations,failures,scope:{native:0,controller:0,helper:0,provider_compile:0,provider_replay:0,provider_decode:0,raw_receipt_parse:0,old_author_suite:0,old_source_suite:0,old_control_suite:0,environment_probe:0,ref_mutation:0}};
