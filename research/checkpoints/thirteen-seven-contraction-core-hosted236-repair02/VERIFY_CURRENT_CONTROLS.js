
function verifyRecovered236(F,B,oldIndex,H,D){
 const rows=[],ok=(id,pass,detail)=>rows.push({id,pass:!!pass,detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const oldRows=new Map(oldIndex.members.map(r=>[r.path,r]));
 const fp=path=>{const t=F[path]??B[path];if(typeof t==="string")return H.fingerprint(t);return oldRows.get(path);};
 const pins=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 const read=p=>JSON.parse(F[p]??B[p]),R=F["HOSTED_RUNNER.py"],W=F["HOSTED_WORKFLOW.yml.txt"],I=read("INPUT_BINDINGS.json"),T=read("ACTIVATION.TEMPLATE.json");
 const targets=JSON.parse(R.split("\n").find(x=>x.startsWith("TARGETS = ")).slice(10)),oldTargets=JSON.parse(B["HOSTED_RUNNER.py"].split("\n").find(x=>x.startsWith("TARGETS = ")).slice(10));
 const E=read("EXACT_CONTROLLER_DELTA.json");
 for(const kind of ["runner","workflow"]){
  const path=kind==="runner"?"HOSTED_RUNNER.py":"HOSTED_WORKFLOW.yml.txt";let forward=B[path];
  for(const[gnum,g]of E[kind].groups.entries()){ok(kind+"_span_"+gnum,forward.split(g.before).length-1===g.occurrences,g.label);forward=forward.split(g.before).join(g.after);}
  ok(kind+"_whole_forward",forward===F[path],E[kind].after);
  let inverse=F[path];for(const g of [...E[kind].groups].reverse())inverse=inverse.split(g.after).join(g.before);
  ok(kind+"_whole_inverse",inverse===B[path],E[kind].before);
  ok(kind+"_after_pin",pins(fp(path),E[kind].after),E[kind].after);
 }
 for(const d of D.documents){
  ok("metadata_forward_"+d.path,d.exact_forward,d.after);
  ok("metadata_inverse_"+d.path,d.exact_inverse,d.before);
  ok("metadata_current_pin_"+d.path,pins(fp(d.path),d.after),d.after);
 }
 ok("six_four_executable_groups",E.runner.groups.length===6&&E.workflow.groups.length===4,[E.runner.groups.length,E.workflow.groups.length]);
 ok("sole_target",targets.length===1&&targets[0].module==="OneEightLow111ThirteenSevenContraction",targets.map(x=>x.module));
 const spec=targets[0],sourcePath="source/"+spec.module+".lean.txt",auditPath="source/"+spec.module+"Audit.lean.txt";
 ok("same_current_target_copies",eq(I.ordered_targets,targets)&&eq(T.target_order,[spec.module])&&T.maximum_new_targets===1,spec.source_git_sha1);
 ok("current_source_pin",pins(fp(sourcePath),{bytes:spec.source_pin[0],sha256:spec.source_pin[1],git_blob_sha1:spec.source_git_sha1}),fp(sourcePath));
 ok("full_audit_pin",pins(fp(auditPath),{bytes:spec.audit_pin[0],sha256:spec.audit_pin[1],git_blob_sha1:spec.audit_git_sha1}),fp(auditPath));
 ok("exact_unmodified_audit",spec.audit_git_sha1==="813c6a50a9159fb84e5631ce18433019fdfb3aa6",spec.audit_git_sha1);
 const changeable=new Set(["source_origin_handoff","source_review_blob","source_peer_descriptor","source_peer_readback","source_peer_carrier","source_peer_member_index","source_review_scope","source_pin","source_git_sha1","source_review_publication_status","source_review_publication","source_review_path","source_repair_member_index","source_repair_readback"]);
 for(const k of Object.keys(oldTargets[0]))if(!changeable.has(k))ok("unchanged_target_"+k,eq(spec[k],oldTargets[0][k]),k);
 ok("no_python_null_tokens",!/\b(?:null|true|false)\b/.test(R.split("\n").find(x=>x.startsWith("TARGETS = ")).replace(/"(?:\\.|[^"\\])*"/g,'""')),"TARGETS literal syntax");
 const Q=read("QUERY_INVENTORY.json");
 for(const role of ["source","audit"]){
  const path=role==="source"?sourcePath:auditPath,commands=F[path].split("\n").map(s=>s.trim()).filter(s=>/^#(?:check|print axioms)\b/.test(s));
  ok(role+"_query_commands",eq(commands,spec[role+"_commands"])&&eq(commands,Q[role+"_commands"]),commands);
  ok(role+"_four_ordered_outputs",eq(spec[role+"_queries"].map(x=>x[0]),["check","axioms","check","axioms"]),4);
 }
 ok("two_full17_literals",spec.literal_declarations===2&&eq(Q.public_arities,[17,17])&&eq(Q.full_literal_arities,[17,17]),Q.full_literal_arities);
 const nat=text=>text.slice(text.indexOf('        common = [str(lean)'),text.indexOf('\n    def finalize(self):'));
 ok("exact_three_gate_native_body",nat(R)===nat(B["HOSTED_RUNNER.py"]),"Strict compile/default same-object replay/full literal audit unchanged");
 const stage=text=>text.slice(text.indexOf("    def stage("),text.indexOf("    def restore_providers("));
 ok("exact_stage_parser_resource_body",stage(R)===stage(B["HOSTED_RUNNER.py"]),"Whole measured stage body unchanged");
 ok("same_single_finalization",R.includes('return len(admitted) == 1')&&R.includes('"PASS_THIRTEEN_SEVEN_CONTRACTION_REPAIR02_CORE" if len(admitted) == 1'),1);
 const expectedLimits={memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1};
 ok("exact_resources",eq(T.limits,expectedLimits)&&eq(I.resources,expectedLimits),expectedLimits);
 ok("outer_time_limits",T.runner_budget_seconds===750&&I.final_reserve_seconds===30&&I.job_minutes===14&&I.step_minutes===13&&W.includes("timeout-minutes: 14")&&W.includes("timeout-minutes: 13"),"750/30/14/13");
 const selectedLine=text=>text.split("\n").find(x=>x.startsWith("SELECTED_PROVIDERS = "));
 ok("selected_list_byte_exact",selectedLine(R)===selectedLine(B["HOSTED_RUNNER.py"]),"Same ordered36");
 const selected=JSON.parse(selectedLine(R).slice("SELECTED_PROVIDERS = ".length)),M=read("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),ID=read("ACCEPTED_OBJECT_IDENTITIES_52.json"),G=read("SOURCE_IMPORT_CLOSURE.json"),oldG=JSON.parse(B["SOURCE_IMPORT_CLOSURE.json"]);
 ok("historical52",ID.objects.length===52&&new Set(ID.objects.map(x=>x.module)).size===52,52);
 ok("selected36",selected.length===36&&new Set(selected).size===36,36);
 ok("carriers36",M.objects.length===36&&new Set(M.objects.map(x=>x.module)).size===36,36);
 ok("parts72",M.objects.reduce((n,x)=>n+x.parts.length,0)===72,72);
 const idMap=Object.fromEntries(ID.objects.map(x=>[x.module,x]));
 ok("raw_bytes81937768",selected.reduce((n,m)=>n+idMap[m].bytes,0)===81937768,81937768);
 ok("provider_import_rows_exact",eq(G.accepted_imports,oldG.accepted_imports),null);
 ok("source_sole228_import",eq(G.direct_imports,["OneEightLow111SmallSurvivorSuccessor"])&&eq(F[sourcePath].split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim()),G.direct_imports),G.direct_imports);
 const visited=new Set();function walk(m){if(m==="Std"||m==="Init"||visited.has(m))return;if(!Object.hasOwn(G.accepted_imports,m))throw Error("Missing provider "+m);visited.add(m);G.accepted_imports[m].forEach(walk);}G.direct_imports.forEach(walk);
 ok("minimal_selected_closure",eq([...visited].sort(),[...selected].sort()),visited.size);
 for(const[name,s]of [["historical52","len(recorded) == 52"],["selected36","len(SELECTED_PROVIDERS) == 36"],["carrier36","len(carriers) == 36"],["restore36","len(self.provider_paths) == 36"],["final36",'len(self.report["restored_accepted_objects"]) == 36'],["grant36",'"accepted_modules": 36']])ok("live_guard_"+name,R.includes(s),s);
 ok("all_input_counts",eq(I.count_joins,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}),I.count_joins);
 ok("no_provider_native",T.provider_restoration.provider_compile_count===0&&T.provider_restoration.provider_replay_count===0&&T.provider_restoration.accepted_modules===36,T.provider_restoration);
 for(const[k,v]of Object.entries({enabled:false,activation_id:null,approved_preparation_commit:null,current_control_review_pin:null,approved_task_id:null,task:null}))ok("disabled_"+k,eq(T[k],v),k);
 for(const k of ["task","grant","activation_id","current_control_review","operative_ledger"])ok("input_no_authority_"+k,I.authority[k]===null,k);
 for(const k of ["prior_consumed_seconds","all_column50_seconds","all_column50_known_lower_bound_seconds"])ok("fresh_ledger_"+k,T.prior_accounting[k]===null,k);
 ok("actor797",R.includes('task["owner"] == "bowen" and task["agentNumber"] == 797'),797);
 ok("nonempty_fence_expiry",R.includes('bool(task["taskId"].strip())')&&R.includes('bool(activation["approved_task_id"].strip())')&&R.includes('task["fence"] >= 1')&&R.includes('int(time.time() * 1000) < task["expiresAt"]'),null);
 ok("workflow_runner_pair",W.split(fp("HOSTED_RUNNER.py").sha256).length-1===2&&T.approved_runner_sha256===fp("HOSTED_RUNNER.py").sha256&&T.approved_workflow_sha256===fp("HOSTED_WORKFLOW.yml.txt").sha256,null);
 ok("fresh_scope",W.includes("core-hosted236-repair02/ACTIVATION.json")&&R.includes('PACKET = "research/checkpoints/thirteen-seven-contraction-core-hosted236-repair02"'),null);
 const A=read("CURRENT_SOURCE_AUTHORITY.json"),Fai=read("ORIGINAL236R1_FAILURE_CLOSURE.REQUIRED.json"),Act=read("CURRENT_PREPARATION_ACCOUNTING.json"),Req=read("CURRENT_CONTROL_REVIEW.REQUIRED.json");
 ok("current100_11_source_authority",A.comparisons===100&&A.assessments===11&&A.genuine_peer.git_blob_sha1==="6691d6a6b3654e5edc610417b2bfb985231bfbde",A.publication);
 ok("source_publication",A.publication==="b4be4d26d0d8f01a02cb61827ade3e3061198446"&&spec.source_review_publication===A.publication,A.publication);
 ok("Uniform_current_reviewer",Req.designated_reviewer==="/root/uniform_gluing"&&Req.current_independent_control_peer===null,Req.designated_reviewer);
 ok("failure_full_log",pins(Fai.complete_raw_log,fp("failure/original236r1/COMPILE.log"))&&Fai.complete_raw_log.bytes===30243,30243);
 ok("opaque_receipt",pins(Fai.complete_public_receipt,fp("failure/original236r1/LEAN_VERIFICATION.redacted.json"))&&Fai.raw_receipt_reserialized===false,Fai.complete_public_receipt);
 ok("failure_unadmitted",Fai.compile_returncode===1&&Fai.replay==="UNRUN"&&Fai.full_literal_audit==="UNRUN"&&Fai.admitted===false,null);
 ok("two_failure_costs_distinct",Act.original236.whole_wrapper_seconds==="30.758123839"&&Act.original236r1.whole_wrapper_seconds==="40.322686299"&&Act.original236r1.added_again===false,null);
 ok("permanent_unknown",Act.exact_total_seconds===null&&Act.old70705==="INTERRUPTED_UNKNOWN"&&Act.unknown_remainder==="UNQUANTIFIED"&&Act.current_operative_ledger===null,null);
 ok("preparation_observation_only",Act.known_lower_bound_seconds==="8998.3083945649926",Act.known_lower_bound_seconds);
 ok("historical_events_retained",eq(T.prior_accounting.historical_evidence.slice(0,-1),JSON.parse(B["ACTIVATION.TEMPLATE.json"]).prior_accounting.historical_evidence),"All previous events exact");
 for(const[key,path]of Object.entries(I.pin_paths))if(path)ok("input_pin_"+key,pins(I.pins[key],fp(path)),{path,pin:I.pins[key]});
 ok("full_source_and_controls_distinct",A.current_control_author==="/root/audit_existing"&&A.repair02_source_author==="/root",null);
 const recovery=read("history/RECOVERY_INTERRUPTION.json");
 ok("lost260_report_not_invented",recovery.original_draft_report_rows_lost===true&&recovery.retained_transcript_observation.full_original_report_bytes_available===false&&recovery.retained_transcript_observation.reconstructed_report_claim===false,null);
 ok("no_operative_activation_file",!Object.hasOwn(F,"ACTIVATION.json"),null);
 ok("zero_current_native_execution",Object.values(I.execution).every(v=>v===0),I.execution);
 return{schema:"p196-236repair02-recovered-author-current-checks-v1",status:rows.every(x=>x.pass)?"PASS_CURRENT_AUTHOR_CHECKS":"CURRENT_FINDING",checks:rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,old1537_suite_rerun:0,source100_suite_rerun:0,lost260_rows_reconstructed:false,native_execution:0};
}
