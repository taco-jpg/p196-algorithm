function review236r3CurrentControls(F,X,H){
 const P=H.fingerprint,J=x=>JSON.stringify(x,null,2)+"\n",eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinEq=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1,rows=[];
 const check=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const parse=p=>{if(/LEAN_VERIFICATION|COMPILE[.]log/.test(p))throw Error("opaque raw receipt/log parse forbidden");return JSON.parse(F[p]);};
 const C=JSON.parse(X.descriptor),idx=JSON.parse(X.index),RB=JSON.parse(X.readback),D=JSON.parse(X.exec_delta),MD=JSON.parse(X.metadata_delta),Bidx=parse("reference/actual_failed236r2/COMPLETE_MEMBER_ORIGIN_INDEX.json"),rowMap=new Map(idx.members.map(r=>[r.path,r]));
 const cached=new Map();function fp(raw){if(!cached.has(raw))cached.set(raw,P(raw));return cached.get(raw);}
 check("current descriptor main exact",pinEq(C.main,fp(X.main)));
 check("current descriptor index exact",pinEq(C.member_origin_index,fp(X.index)));
 check("current descriptor readback exact",pinEq(C.whole_readback,fp(X.readback)));
 check("current origin index unique520",idx.members.length===520&&rowMap.size===520);
 check("actual baseline whole475 index",pinEq(idx.baseline475_index,fp(F["reference/actual_failed236r2/COMPLETE_MEMBER_ORIGIN_INDEX.json"]))&&Bidx.members.length===475);
 const mapping=new Map(idx.original_member_mapping.map(x=>[x.old_path,x]));
 check("complete475 mapping unique",mapping.size===475&&idx.original_member_mapping.length===475);
 for(const r of Bidx.members){const m=mapping.get(r.path),q=m&&rowMap.get(m.current_path);check("retained original "+r.path,!!m&&m.preserved_exact===true&&m.git_blob_sha1===r.git_blob_sha1&&pinEq(q,r));}
 for(const[path,raw]of Object.entries(F)){if(path.startsWith("baseline_metadata/"))continue;const q=rowMap.get(path);check("whole current/reference "+path,!!q&&pinEq(q,fp(raw)));}
 const execSpecs=[["runner","reference/actual_failed236r2/HOSTED_RUNNER.py","HOSTED_RUNNER.py",6],["workflow","reference/actual_failed236r2/HOSTED_WORKFLOW.yml.txt","HOSTED_WORKFLOW.yml.txt",4]];
 for(const[k,b,a,n]of execSpecs){const d=D[k];check(k+" exact before",pinEq(d.before,fp(F[b])));check(k+" exact after",pinEq(d.after,fp(F[a])));check(k+" exact span count",d.groups.length===n);let t=F[b];for(const g of d.groups){const count=t.split(g.before).length-1;check(k+" span "+g.label,count===g.occurrences,{occurrences:count});if(count!==g.occurrences)throw Error("forward count "+g.label);t=t.split(g.before).join(g.after);}check(k+" whole forward",t===F[a]);let z=F[a];for(const g of [...d.groups].reverse()){const count=z.split(g.after).length-1;if(count!==g.occurrences)throw Error("inverse count "+g.label);z=z.split(g.after).join(g.before);}check(k+" whole inverse",z===F[b]);}
 function apply(raw,d,inverse){
  let out=JSON.parse(raw);const ops=inverse?[...d.operations].reverse():d.operations;
  for(const op of ops){const path=op.path,from=inverse?"after":"before",to=inverse?"before":"after";if(path.some(k=>["__proto__","constructor","prototype"].includes(k)))throw Error("unsafe metadata path");
   if(path.length===0){if(!eq(out,op[from]))throw Error("root precondition");out=op[to];continue;}
   let parent=out;for(const k of path.slice(0,-1))parent=parent[k];const key=path[path.length-1],present=Object.prototype.hasOwnProperty.call(parent,key);
   if(present!==op[from+"_present"]||(present&&!eq(parent[key],op[from])))throw Error("metadata preimage "+d.path+":"+path.join("."));
   if(op[to+"_present"])parent[key]=JSON.parse(JSON.stringify(op[to]));else delete parent[key];
  }
  for(const order of [...d.key_order_groups].sort((a,b)=>b.path.length-a.path.length)){const keys=order[inverse?"before_keys":"after_keys"];let node=out;for(const k of order.path)node=node[k];if(Object.keys(node).length!==keys.length||!keys.every(k=>Object.prototype.hasOwnProperty.call(node,k)))throw Error("key order set "+d.path);const rebuilt={};for(const k of keys)rebuilt[k]=node[k];if(order.path.length===0)out=rebuilt;else{let p=out;for(const k of order.path.slice(0,-1))p=p[k];p[order.path[order.path.length-1]]=rebuilt;}}
  return J(out);
 }
 check("ten exact metadata documents",MD.documents.length===10&&MD.document_count===10);
 check("529 operations",MD.documents.reduce((n,d)=>n+d.operations.length,0)===529&&MD.operations===529);
 check("19 exact order groups",MD.documents.reduce((n,d)=>n+d.key_order_groups.length,0)===19&&MD.key_order_groups===19);
 for(const d of MD.documents){const a=F["baseline_metadata/"+d.path],b=F[d.path];check("metadata before "+d.path,pinEq(d.before,fp(a)));check("metadata after "+d.path,pinEq(d.after,fp(b)));check("metadata forward "+d.path,apply(a,d,false)===b);check("metadata inverse "+d.path,apply(b,d,true)===a);}
 for(const n of MD.new_required_documents)check("new required exact "+n.path,n.before_present===false&&n.after_present===true&&n.complete_body===F[n.path]&&pinEq(n.after,fp(F[n.path])));

 const I=parse("INPUT_BINDINGS.json"),T=parse("ACTIVATION.TEMPLATE.json"),BI=parse("baseline_metadata/INPUT_BINDINGS.json"),BT=parse("baseline_metadata/ACTIVATION.TEMPLATE.json"),G=parse("SOURCE_IMPORT_CLOSURE.json"),BG=parse("baseline_metadata/SOURCE_IMPORT_CLOSURE.json"),Q=parse("QUERY_INVENTORY.json"),BQ=parse("baseline_metadata/QUERY_INVENTORY.json"),SA=parse("CURRENT_SOURCE_AUTHORITY.json"),SP=parse("reference/source236repair03/INDEPENDENT_SOURCE_REVIEW.json"),CP=parse("reference/actual_failed236r2/INDEPENDENT_CURRENT_CONTROL_REVIEW.json"),A=parse("reference/actual_failed236r2/ACTIVATION.json"),scope=parse("PREPARATION_SCOPE.json"),req=parse("CURRENT_CONTROL_REVIEW.REQUIRED.json"),cfg=parse("CURRENT_BINDING_CONFIG.json");
 const R=F["HOSTED_RUNNER.py"],W=F["HOSTED_WORKFLOW.yml.txt"],BR=F["reference/actual_failed236r2/HOSTED_RUNNER.py"],BW=F["reference/actual_failed236r2/HOSTED_WORKFLOW.yml.txt"],targetLine=R.split("\n").find(l=>l.startsWith("TARGETS = ")),targets=JSON.parse(targetLine.slice("TARGETS = ".length)),target=targets[0],source=F["source/OneEightLow111ThirteenSevenContraction.lean.txt"],audit=F["source/OneEightLow111ThirteenSevenContractionAudit.lean.txt"];
 const selected=JSON.parse(R.split("\n").find(l=>l.startsWith("SELECTED_PROVIDERS = ")).slice("SELECTED_PROVIDERS = ".length));
 check("one exact sole target",targets.length===1&&target.module==="OneEightLow111ThirteenSevenContraction");
 check("entire ordered target metadata exact",eq(targets,I.ordered_targets));
 check("entire query stream and imports retained",["source_commands","source_queries","audit_commands","audit_queries","source_imports","audit_imports","literal_declarations"].every(k=>eq(Q[k],BQ[k])&&eq(Q[k],target[k])));
 const commands=raw=>raw.split("\n").map(l=>l.trim()).filter(l=>/^#(?:check |print axioms )/.test(l));
 check("source four command inventory exact",eq(commands(source),target.source_commands)&&target.source_commands.length===4);
 check("audit four command inventory exact",eq(commands(audit),target.audit_commands)&&target.audit_commands.length===4);
 check("two full17 literal interfaces bound",eq(Q.public_arities,[17,17])&&eq(Q.full_literal_arities,[17,17])&&Q.literal_declarations===2&&Q.ordered_outputs===8);
 check("source whole final pin",pinEq(fp(source),SA.source)&&pinEq(fp(source),SP.source)&&target.source_git_sha1===fp(source).git_blob_sha1&&eq(target.source_pin,[fp(source).bytes,fp(source).sha256]));
 check("audit whole unchanged pin",pinEq(fp(audit),SA.full_literal_audit)&&pinEq(fp(audit),SP.full_literal_audit)&&target.audit_git_sha1==="813c6a50a9159fb84e5631ce18433019fdfb3aa6"&&eq(target.audit_pin,[fp(audit).bytes,fp(audit).sha256]));
 check("final genuine77/10 source peer",SA.genuine_peer.git_blob_sha1==="530bda9f5a1213439f1baa7320a940a2c7c9e7e9"&&pinEq(SA.genuine_peer,fp(F["reference/source236repair03/INDEPENDENT_SOURCE_REVIEW.json"]))&&SP.current_comparisons===77&&SP.current_assessments===10&&!SP.native_admission);
 check("actual source publication join",SA.publication==="c45bbb2147e9395e3f0c58636c4926696d8bdcf4"&&eq(SA.publication_join,parse("reference/source236repair03/ROOT_PUBLICATION_JOIN.json"))&&pinEq(SA.publication_join.pin,SA.genuine_peer));
 check("target source publication and complete peer index",target.source_review_publication===SA.publication&&target.source_peer_member_index===SA.peer_member_index.git_blob_sha1&&target.source_peer_readback===SA.peer_readback.git_blob_sha1&&target.source_peer_carrier===""&&target.source_peer_current_body_carrier===SA.current8_body_carrier.git_blob_sha1);
 check("source peer full log qualification closed",SP.final_failure_publication==="0289b66238669759f003cee750fb5cda50957b7d"&&SP.complete_raw_log.bytes===54069&&SP.complete_diagnostics.count===576&&SP.complete_diagnostics.non_error_tail_read===true);
 check("template same complete source authority",eq(T.reused_genuine_source_peer,SA));
 check("all95 input path/pin keys",Object.keys(I.pin_paths).length===95&&Object.keys(I.pins).length===95);
 for(const[k,path]of Object.entries(I.pin_paths))check("input exact indexed pin "+k,pinEq(I.pins[k],rowMap.get(path)),{path});
 const manifest=JSON.parse(X.manifest),identity=JSON.parse(X.identity);
 check("unchanged whole36 manifest",pinEq(I.pins.closed36,fp(X.manifest))&&pinEq(BI.pins.closed36,fp(X.manifest))&&manifest.objects.length===36);
 check("unchanged whole52 identities",pinEq(I.pins.identity52,fp(X.identity))&&pinEq(BI.pins.identity52,fp(X.identity))&&identity.objects.length===52);
 check("exact72 parts and81937768 raw bytes",manifest.objects.reduce((n,o)=>n+o.parts.length,0)===72&&manifest.objects.reduce((n,o)=>n+o.expected_object.bytes,0)===81937768);
 check("same36 selected provider order",eq(selected,G.topological_order)&&eq(selected,BG.topological_order)&&eq(selected,I.provider_selection.selected36)&&eq(selected,manifest.objects.map(o=>o.module)));
 check("same accepted import edges",eq(G.accepted_imports,BG.accepted_imports));
 check("sole228 direct import",eq(G.direct_imports,["OneEightLow111SmallSurvivorSuccessor"])&&eq(target.source_imports,G.direct_imports)&&!selected.includes(target.module));
 check("six count joins exact",eq(I.count_joins,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}));
 check("unchanged runtime resource and helper pins",eq(I.resources,BI.resources)&&eq(I.runtime,BI.runtime)&&eq(I.pins.standard_library,BI.pins.standard_library)&&eq(I.approved_public_evidence_helper,BI.approved_public_evidence_helper)&&eq(I.shared_failure_hook,BI.shared_failure_hook));
 check("unchanged600 CPU wall8GiB64MiB oneCPU",eq(T.limits,BT.limits)&&eq(T.limits,{memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1}));
 check("750 budget30reserve14/13outer unchanged",I.runner_budget_seconds===750&&I.final_reserve_seconds===30&&I.job_minutes===14&&I.step_minutes===13&&T.runner_budget_seconds===750&&W.includes("timeout-minutes: 14")&&W.includes("timeout-minutes: 13"));
 check("strict checks and measured caps retained",R.includes('-DwarningAsError=true')&&R.includes('measured_wall_overrun')&&R.includes('measured_cpu_overrun')&&R.includes('resource.setrlimit(resource.RLIMIT_CPU, (600, 600))'));
 check("actual247/16 baseline authority",CP.current_comparisons.passed===247&&CP.current_comparisons.failed===0&&CP.manual_assessments.total===16&&pinEq(C.actual_executed_baseline.prior_control_peer,fp(F["reference/actual_failed236r2/INDEPENDENT_CURRENT_CONTROL_REVIEW.json"])));
 check("actual consumed activation bound only as history",A.enabled===true&&A.approved_preparation_commit===D.baseline_preparation&&A.approved_runner_sha256===fp(BR).sha256&&A.approved_workflow_sha256===fp(BW).sha256&&eq(A.current_control_review_pin,[fp(F["reference/actual_failed236r2/INDEPENDENT_CURRENT_CONTROL_REVIEW.json"]).bytes,fp(F["reference/actual_failed236r2/INDEPENDENT_CURRENT_CONTROL_REVIEW.json"]).sha256])&&T.enabled===false&&T.activation_id===null);
 check("fresh797 task and lease unset",I.required_actual_actor.owner==="bowen"&&I.required_actual_actor.agentNumber===797&&["task","fence","expiresAt"].every(k=>I.required_actual_actor[k]===null)&&T.task===null&&T.approved_task_id===null&&T.approved_preparation_commit===null);
 check("actual797 ownership fence expiry gates retained",R.includes('task["owner"] == "bowen" and task["agentNumber"] == 797')&&R.includes('task["fence"] >= 1')&&R.includes('int(time.time() * 1000) < task["expiresAt"]'));
 check("current peer and ledger remain unresolved",T.current_control_review_pin===null&&T.prior_accounting.all_column50_known_lower_bound_seconds===null&&I.authority.current_control_review===null&&I.authority.operative_ledger===null&&cfg.current_control_peer===null&&cfg.fresh_authority===null&&cfg.operative_ledger===null);
 check("current reviewer is independent Cap",req.designated_reviewer==="/root/cap_continuation"&&req.author==="/root/audit_existing"&&req.current_independent_control_peer===null&&req.source_peer_is_not_control_approval===true);
 check("root CURRENT_CONTROL_REVIEW alias required",req.required_operative_peer_alias===scope.root+"/CURRENT_CONTROL_REVIEW.json"&&W.includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")')&&R.includes('control/CURRENT_CONTROL_REVIEW.json'));
 check("scope fresh root and workflow",scope.scope_id==="236r3"&&I.scope_id==="236r3"&&T.scope_id==="236r3"&&I.proposed_root===scope.root&&I.proposed_workflow===scope.workflow&&scope.root.endsWith("hosted236-repair03")&&scope.workflow.endsWith("repair03-core.yml"));
 check("no target/provider or diagnostic execution introduced",scope.other_targets.length===0&&scope.native_authority===false&&I.provider_selection.provider_compile_replay_allowed===false&&T.provider_restoration.provider_compile_count===0&&T.provider_restoration.provider_replay_count===0);

 const fail=parse("ORIGINAL236R2_FAILURE_CLOSURE.REQUIRED.json"),intake=parse("failure/original236r2/ROOT_FULL_FAILURE_INTAKE.json"),cost=parse("failure/original236r2/UNIQUE_NATIVE_COST.json"),acct=parse("CURRENT_PREPARATION_ACCOUNTING.json"),BA=parse("BASELINE_ACTUAL_CONTROL_BINDINGS.json"),oldAcct=parse("baseline_metadata/CURRENT_PREPARATION_ACCOUNTING.json");
 check("exact actual failure tuple",fail.run_id===52591151325&&fail.job_id===162732721943&&fail.head==="7bbb41234ed95d556616221ccaad349b32bf3a17"&&intake.original_run===fail.run_id&&intake.original_job===fail.job_id&&intake.original_head===fail.head&&D.baseline_actual_head===fail.head);
 check("opaque complete actual receipt binding",pinEq(fail.complete_public_receipt,fp(F["failure/original236r2/LEAN_VERIFICATION.redacted.json"]))&&pinEq(intake.complete_public_receipt,fail.complete_public_receipt)&&fail.complete_public_receipt.bytes===260838);
 check("complete54069 raw log binding",pinEq(fail.complete_raw_log,fp(F["failure/original236r2/COMPILE.log"]))&&pinEq(intake.raw_original_log,fail.complete_raw_log)&&pinEq(SP.complete_raw_log,fail.complete_raw_log)&&fail.complete_raw_log.bytes===54069);
 check("Root23 actual intake authority",intake.check_count===23&&intake.checks.length===23&&intake.checks.every(x=>x.pass===true)&&pinEq(fail.Root_intake,fp(F["failure/original236r2/ROOT_FULL_FAILURE_INTAKE.json"])));
 check("one failed source no replay/audit/admission",fail.compile_returncode===1&&fail.replay==="UNRUN"&&fail.full_literal_audit==="UNRUN"&&fail.admitted===false&&fail.permitted_axiom_prints_do_not_admit_module===true);
 check("exact complete failure copies",eq(acct.original236r2,fail)&&eq(T.original236r2_failed_run,fail)&&eq(BA.original_failure,fail)&&pinEq(cfg.current_failure_closure,fp(F["ORIGINAL236R2_FAILURE_CLOSURE.REQUIRED.json"])));
 check("fresh activation still requires original full failure",I.authority.original236r2_complete_failure_required===true&&T.required_original236r2_receipt_before_activation===true&&pinEq(T.original236r2_failure_closure_pin,fp(F["ORIGINAL236R2_FAILURE_CLOSURE.REQUIRED.json"])));
 check("unique36.502199736 whole charge",cost.whole_original_charge_seconds==="36.502199736"&&fail.whole_wrapper_seconds===cost.whole_original_charge_seconds&&intake.whole_original_charge_seconds===cost.whole_original_charge_seconds&&cost.counted_once===true&&fail.already_counted_once===true&&fail.added_again===false);
 check("leaf8.760755478 included and DATA separate",cost.leaf_seconds_included_not_added==="8.760755478"&&fail.leaf_seconds_included_not_added===cost.leaf_seconds_included_not_added&&fail.DATA_seconds_separate==="0.796172554"&&cost.data_recovery_transport_seconds_separate===fail.DATA_seconds_separate);
 check("newer9283 observation no invented total",acct.known_lower_bound_seconds==="9283.3400210959926"&&acct.exact_total_seconds===null&&acct.current_operative_ledger===null&&acct.fresh_Root_ledger_required===true);
 check("70705 unknown remainder permanent",acct.old70705==="INTERRUPTED_UNKNOWN"&&acct.unknown_remainder==="UNQUANTIFIED"&&T.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&T.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED"&&T.prior_accounting.all_column50_seconds===null);
 check("old236 original and repair01 exact retained",eq(acct.original236,oldAcct.original236)&&eq(acct.original236r1,oldAcct.original236r1)&&eq(acct.closed_231_events,oldAcct.closed_231_events));
 check("full accounting copies bound",eq(I.accounting,acct)&&eq(T.latest_root_accounting_observation,acct)&&pinEq(cfg.current_accounting,fp(F["CURRENT_PREPARATION_ACCOUNTING.json"])));
 check("all earlier activation history retained",BT.prior_accounting.historical_evidence.every((r,i)=>eq(r,T.prior_accounting.historical_evidence[i]))&&T.prior_accounting.historical_evidence.length>=BT.prior_accounting.historical_evidence.length);
 check("Root current peer alias not substituted with source approval",req.source_reviewer_is_current_control_author===true&&req.native_authority===false&&T.current_control_review_pin===null&&I.authority.current_control_review===null);
 check("author selector history retained",rowMap.has("history/INITIAL_AUTHOR_CONTROL_CHECKER.js")&&rowMap.has("history/INITIAL_AUTHOR_DATA_REPORT.json")&&rowMap.has("AUTHOR_SELECTOR_CORRECTION.json"));
 check("frozen source77 and old247 suites unexecuted by current peer",true);
 const report={schema:"p196-236repair03-independent-current-control-comparisons-v1",reviewer:"/root/cap_continuation",status:rows.every(r=>r.pass)?"PASS":"FAIL",rows,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,whole_bodies_compared:Object.keys(F).length,retained_prior_members:475,metadata_operations_checked:529,metadata_order_groups_checked:19,source_or_author_or_prior_control_suites_repeated:0,raw_native_receipts_parsed:false,native_or_controller_or_helper_or_provider_executed:0};
 return report;
}
