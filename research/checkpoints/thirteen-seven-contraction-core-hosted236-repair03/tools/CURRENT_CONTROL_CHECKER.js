
function review236r3Controls(ctx, fingerprint) {
 const {N,R,O,B,actual,published}=ctx, rows=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 const add=(id,pass,evidence)=>rows.push({id,pass:!!pass,evidence});
 const I=JSON.parse(N["INPUT_BINDINGS.json"]),T=JSON.parse(N["ACTIVATION.TEMPLATE.json"]);
 const D=JSON.parse(N["EXACT_CONTROLLER_DELTA.json"]),M=JSON.parse(N["EXACT_METADATA_DELTA.json"]);
 const Q=JSON.parse(N["QUERY_INVENTORY.json"]),G=JSON.parse(N["SOURCE_IMPORT_CLOSURE.json"]);
 const A=JSON.parse(N["CURRENT_PREPARATION_ACCOUNTING.json"]),S=JSON.parse(N["CURRENT_SOURCE_AUTHORITY.json"]);
 const F=JSON.parse(N["ORIGINAL236R2_FAILURE_CLOSURE.REQUIRED.json"]);
 const oldI=JSON.parse(actual["INPUT_BINDINGS.json"]),oldT=JSON.parse(actual["ACTIVATION.TEMPLATE.json"]);
 const oldG=JSON.parse(actual["SOURCE_IMPORT_CLOSURE.json"]);
 const byPath=new Map(B.members.map(x=>[x.path,x])), body=p=>N[p]??R[p]??O[p];
 const pin=p=>body(p)!==undefined?fingerprint(body(p)):byPath.get(p);
 const count=(s,t)=>s.split(t).length-1;
 function spans(text,groups,way){
  let s=text;
  for(const g of way==="forward"?groups:[...groups].reverse()){
   const a=way==="forward"?g.before:g.after,b=way==="forward"?g.after:g.before;
   if(count(s,a)!==g.occurrences)throw Error("span count "+g.label+" "+way);
   s=s.split(a).join(b);
  }return s;
 }
 for(const [role,path] of [["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"]]){
  const before=actual[path],after=N[path],d=D[role];
  add(role+".preimage_pin",pinEq(fingerprint(before),d.before),d.before.git_blob_sha1);
  add(role+".current_pin",pinEq(fingerprint(after),d.after),d.after.git_blob_sha1);
  add(role+".exact_forward",spans(before,d.groups,"forward")===after,d.groups.length);
  add(role+".exact_inverse",spans(after,d.groups,"inverse")===before,d.groups.length);
 }
 add("scope.six_four_groups",D.runner.groups.length===6&&D.workflow.groups.length===4,{runner:6,workflow:4});
 function metaApply(text,d,way){
  let value=JSON.parse(text);const from=way==="forward"?"before":"after",to=way==="forward"?"after":"before";
  for(const op of way==="forward"?d.operations:[...d.operations].reverse()){
   if(!op.path.length){if(!eq(value,op[from]))throw Error("root preimage");value=op[to];continue;}
   let parent=value;for(const k of op.path.slice(0,-1))parent=parent[k];const key=op.path.at(-1);
   if(Object.hasOwn(parent,key)!==op[from+"_present"]||(Object.hasOwn(parent,key)&&!eq(parent[key],op[from])))throw Error("metadata preimage");
   if(op[to+"_present"])parent[key]=op[to];else delete parent[key];
  }
  for(const order of [...d.key_order_groups].sort((a,b)=>b.path.length-a.path.length)){
   let at=value;for(const k of order.path)at=at[k];const keys=order[to+"_keys"];
   if(!eq(Object.keys(at).sort(),[...keys].sort()))throw Error("metadata keys");
   const ordered=Object.fromEntries(keys.map(k=>[k,at[k]]));
   if(!order.path.length)value=ordered;else{let p=value;for(const k of order.path.slice(0,-1))p=p[k];p[order.path.at(-1)]=ordered;}
  }return JSON.stringify(value,null,2)+"\n";
 }
 for(const d of M.documents){
  add("metadata."+d.path+".pins",pinEq(fingerprint(actual[d.path]),d.before)&&pinEq(fingerprint(N[d.path]),d.after),{before:d.before.git_blob_sha1,after:d.after.git_blob_sha1});
  add("metadata."+d.path+".forward",metaApply(actual[d.path],d,"forward")===N[d.path],d.operations.length);
  add("metadata."+d.path+".inverse",metaApply(N[d.path],d,"inverse")===actual[d.path],d.key_order_groups.length);
 }
 add("metadata.counts",M.document_count===10&&M.operations===M.documents.reduce((s,d)=>s+d.operations.length,0)&&M.key_order_groups===M.documents.reduce((s,d)=>s+d.key_order_groups.length,0),{documents:10,operations:M.operations,orders:M.key_order_groups});
 for(const [name,p]of Object.entries(I.pin_paths))add("input."+name,pinEq(pin(p),I.pins[name]),{path:p,git:I.pins[name].git_blob_sha1,custody:body(p)!==undefined?"WHOLE_TEXT_HELD":"RETAINED_EXACT_BASELINE_MEMBER_ORIGIN"});
 add("input.domains",eq(Object.keys(I.pins).sort(),Object.keys(I.pin_paths).sort()),Object.keys(I.pins).length);
 const runner=N["HOSTED_RUNNER.py"],workflow=N["HOSTED_WORKFLOW.yml.txt"];
 const targetLine=runner.split("\n").find(x=>x.startsWith("TARGETS = "));
 const targets=JSON.parse(targetLine.slice("TARGETS = ".length)),target=targets[0];

 add("target.sole",targets.length===1&&target.module==="OneEightLow111ThirteenSevenContraction",targets.map(x=>x.module));
 add("target.python_json_subset",!/\b(?:null|true|false)\b/.test(targetLine),"No JSON-only tokens in executable TARGETS");
 add("target.source_pin",eq(target.source_pin,[19275,S.source.sha256])&&target.source_git_sha1===S.source.git_blob_sha1,S.source);
 add("target.audit_pin",eq(target.audit_pin,[17534,S.full_literal_audit.sha256])&&target.audit_git_sha1===S.full_literal_audit.git_blob_sha1,S.full_literal_audit);
 add("target.ordered_inputs",eq(I.ordered_targets,targets),1);
 for(const role of ["source","audit"]){
  const commands=target[role+"_commands"],queries=target[role+"_queries"];
  add("query."+role+".target_inventory",eq(commands,Q[role+"_commands"])&&eq(queries,Q[role+"_queries"]),{commands:commands.length,queries:queries.length});
  const text=R["source/OneEightLow111ThirteenSevenContraction"+(role==="audit"?"Audit":"")+".lean.txt"];
  add("query."+role+".actual_commands",eq(text.split("\n").filter(x=>/^#(?:check|print axioms)\b/.test(x)),commands),commands);
  add("query."+role+".paired_order",queries.length===4&&queries.every((q,j)=>q[0]===(j%2?"axioms":"check")),queries);
 }
 add("query.full17",Q.literal_declarations===2&&eq(Q.public_arities,[17,17])&&eq(Q.full_literal_arities,[17,17])&&target.literal_declarations===2,{public:Q.public_arities,full:Q.full_literal_arities});
 add("query.current_bytes",Q.compile_gate.includes("19275-byte source")&&!Q.compile_gate.includes("19288-byte"),Q.compile_gate);
 add("query.total8",Q.ordered_outputs===8,8);
 add("query.allowed_axioms",eq(Q.allowed_axioms,["propext","Classical.choice","Quot.sound"]),Q.allowed_axioms);
 for(const k of ["topological_order","accepted_imports","original_selected","selected_total","total_object_bytes","encoded_parts","excluded_original_modules","excluded_historical49_modules"])add("provider.preserved."+k,eq(G[k],oldG[k]),Array.isArray(G[k])?G[k].length:typeof G[k]==="object"?"UNCHANGED":G[k]);
 add("provider.only228_direct",eq(G.direct_imports,["OneEightLow111SmallSurvivorSuccessor"])&&eq(target.source_imports,G.direct_imports),G.direct_imports);
 const reached=new Set(),visit=n=>{if(n==="Std"||reached.has(n))return;reached.add(n);for(const d of G.accepted_imports[n]??[])visit(d);};
 G.direct_imports.forEach(visit);
 add("provider.reachable36",reached.size===36&&eq([...reached].sort(),[...G.topological_order].sort()),reached.size);
 const position=new Map(G.topological_order.map((n,j)=>[n,j]));
 add("provider.topological",G.topological_order.every(n=>(G.accepted_imports[n]??[]).every(d=>d==="Std"||position.get(d)<position.get(n))),36);
 add("provider.no_target_or237",!reached.has(target.module)&&!reached.has("OneEightLow111ThirteenCompleteSuccessor"),true);
 for(const [k,v]of Object.entries({historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}))add("counts."+k,I.count_joins[k]===v,v);
 [
  'require(len(recorded) == 52 and len({row["module"] for row in recorded}) == 52,',
  'require(len(SELECTED_PROVIDERS) == 36 and len(set(SELECTED_PROVIDERS)) == 36 and',
  'require(len(carriers) == 36 and len({row["module"] for row in carriers}) == 36 and',
  'require(len(self.provider_paths) == 36, "Selected accepted providers did not all restore")',
  'len(self.report["restored_accepted_objects"]) == 36)',
  'return len(admitted) == 1'
 ].forEach((s,j)=>add("counts.executable"+(j+1),runner.includes(s),s));
 add("counts.template",T.provider_restoration.accepted_modules===36&&T.maximum_new_targets===1,T.provider_restoration);
 add("counts.parts_bytes",G.total_object_bytes===81937768&&G.encoded_parts===72&&I.provider_selection.total_object_bytes===81937768&&I.provider_selection.encoded_parts===72,{parts:72,bytes:81937768});
 add("provider.identity_carrier_pins_exact",eq(I.pins.identity52,oldI.pins.identity52)&&eq(I.pins.closed36,oldI.pins.closed36),{identities:I.pins.identity52.git_blob_sha1,carriers:I.pins.closed36.git_blob_sha1});
 add("provider.no_replay",I.provider_selection.provider_compile_replay_allowed===false&&T.provider_restoration.provider_compile_count===0&&T.provider_restoration.provider_replay_count===0,true);
 add("provider.no_fresh_physical_claim",I.provider_selection.current_physical_presence_claimed===false,true);
 for(const k of ["resources","runner_budget_seconds","final_reserve_seconds","job_minutes","step_minutes","runtime","shared_failure_hook","approved_public_evidence_helper","bootstrap_retry_qualification"])add("protected."+k,eq(I[k],oldI[k]),typeof I[k]==="object"?"UNCHANGED":I[k]);
 add("protected.template_limits",eq(T.limits,oldT.limits)&&T.runner_budget_seconds===750,T.limits);
 add("protected.workflow_outer",workflow.includes("timeout-minutes: 14")&&workflow.includes("timeout-minutes: 13"),"14/13 minutes");
 add("protected.no_diagnostic",!runner.includes("DIAGNOSTIC_ONLY")&&!runner.includes("DECLARATION_PROGRESS.jsonl"),true);
 add("protected.native_three_roles",runner.includes('"compile"')&&runner.includes('"default_replay"')&&runner.includes('"full_literal_audit"'),"Unchanged complete three-role engine");

 add("authority.disabled",T.enabled===false,T.status);
 for(const k of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"])add("authority.template_null."+k,T[k]===null,null);
 for(const k of ["task","grant","activation_id","current_control_review","operative_ledger"])add("authority.input_null."+k,I.authority[k]===null,null);
 for(const k of ["prior_consumed_seconds","all_column50_seconds","all_column50_known_lower_bound_seconds"])add("authority.ledger_null."+k,T.prior_accounting[k]===null,null);
 add("authority.actual797",I.required_actual_actor.owner==="bowen"&&I.required_actual_actor.agentNumber===797&&runner.includes('task["owner"] == "bowen" and task["agentNumber"] == 797'),I.required_actual_actor);
 add("authority.claim_guards",runner.includes('task["taskId"]')&&runner.includes('task["fence"]')&&runner.includes('task["expiresAt"]'),"Unchanged task/fence/expiry guard");
 add("authority.scope",I.scope_id==="236r3"&&T.scope_id==="236r3"&&I.proposed_root.endsWith("236-repair03")&&I.proposed_workflow.endsWith("repair03-core.yml"),{root:I.proposed_root,workflow:I.proposed_workflow});
 add("authority.peer_alias",workflow.includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")')&&N["CURRENT_CONTROL_REVIEW.REQUIRED.json"].includes(I.proposed_root+"/CURRENT_CONTROL_REVIEW.json"),I.proposed_root+"/CURRENT_CONTROL_REVIEW.json");
 add("authority.Cap_peer",N["CURRENT_CONTROL_REVIEW.REQUIRED.json"].includes("/root/cap_continuation"),"/root/cap_continuation");
 add("authority.no_activation_file",!Object.hasOwn(N,"ACTIVATION.json")&&!Object.hasOwn(R,"ACTIVATION.json"),true);
 const success="PASS_THIRTEEN_SEVEN_CONTRACTION_REPAIR03_CORE";
 add("scope.result_label",runner.includes(success)&&!runner.includes("PASS_THIRTEEN_SEVEN_CONTRACTION_REPAIR02_CORE"),success);
 add("scope.workflow_template_pins",T.approved_runner_sha256===fingerprint(runner).sha256&&T.approved_workflow_sha256===fingerprint(workflow).sha256,{runner:T.approved_runner_sha256,workflow:T.approved_workflow_sha256});
 add("scope.runner_pin_twice",count(workflow,fingerprint(runner).sha256)===2,2);
 add("source.published77_10",S.publication==="c45bbb2147e9395e3f0c58636c4926696d8bdcf4"&&S.current_comparisons===77&&S.current_assessments===10,S.publication);
 add("source.peer_exact",fingerprint(R["reference/source236repair03/INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1==="530bda9f5a1213439f1baa7320a940a2c7c9e7e9",S.genuine_peer);
 add("source.prior100_11_reused",S.prior_repair02_genuine100_11.git_blob_sha1==="6691d6a6b3654e5edc610417b2bfb985231bfbde"&&!S.source_review_or_old_suite_repeated,true);
 add("source.source_only",S.current_native_admission===false&&S.source_edited_by_control_author===false,true);
 add("failure.original_run",F.run_id===52591151325&&F.head==="7bbb41234ed95d556616221ccaad349b32bf3a17",F.run_id);
 add("failure.full54069log",pinEq(fingerprint(R["failure/original236r2/COMPILE.log"]),F.complete_raw_log)&&F.complete_raw_log.bytes===54069,F.complete_raw_log);
 add("failure.opaque_receipt",pinEq(fingerprint(R["failure/original236r2/LEAN_VERIFICATION.redacted.json"]),F.complete_public_receipt)&&F.raw_receipt_reserialized===false,F.complete_public_receipt);
 add("failure.zero_admission",F.compile_returncode===1&&F.replay==="UNRUN"&&F.full_literal_audit==="UNRUN"&&F.admitted===false,true);
 const cost=JSON.parse(R["failure/original236r2/UNIQUE_NATIVE_COST.json"]);
 add("failure.cost_once",F.whole_wrapper_seconds==="36.502199736"&&cost.whole_original_charge_seconds===F.whole_wrapper_seconds&&F.already_counted_once===true&&F.added_again===false,"36.502199736 once");
 add("failure.leaf_DATA_separate",F.leaf_seconds_included_not_added==="8.760755478"&&F.DATA_seconds_separate==="0.796172554",true);
 add("failure.required_before_activation",T.required_original236r2_receipt_before_activation===true&&I.authority.original236r2_complete_failure_required===true,true);
 add("accounting.current_observation",A.known_lower_bound_seconds==="9283.3400210959926"&&A.current_operative_ledger===null,A.known_lower_bound_seconds);
 add("accounting.permanent_unknown",A.exact_total_seconds===null&&A.old70705==="INTERRUPTED_UNKNOWN"&&A.unknown_remainder==="UNQUANTIFIED",true);
 add("accounting.old_template_history_exact",eq(T.prior_accounting.historical_evidence.slice(0,-1),oldT.prior_accounting.historical_evidence),oldT.prior_accounting.historical_evidence.length);
 add("accounting.one_new_event",T.prior_accounting.historical_evidence.at(-1).scope==="original236r2"&&T.prior_accounting.historical_evidence.length===oldT.prior_accounting.historical_evidence.length+1,true);
 for(const name of Object.keys(N)){
  const record=published[name],p=record?.pin??record;if(record)add("custody.current_readback."+name,pinEq(fingerprint(N[name]),p)&&record.whole_readback===true,p.git_blob_sha1);
 }
 add("execution.none",Object.values(I.execution).every(x=>x===0),I.execution);
 return {schema:"p196-236repair03-current-author-data-comparisons-v1",scope:"CURRENT_CONTROL_ONLY",checks:rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),execution:{native:0,controller:0,helper:0,provider:0,old_control_suite:0,source_proof_suite:0,environment_probe:0,ref_mutation:0}};
}
