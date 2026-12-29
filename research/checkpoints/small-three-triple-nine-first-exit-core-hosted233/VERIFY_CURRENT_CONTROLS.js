function checkSole233CurrentPreparation(F,B,E,H){
const rows=[];function ck(id,ok,detail){rows.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
const J=p=>JSON.parse(F[p]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),fp=b=>H.fingerprint(b),match=(p,b)=>typeof b==="string"&&fp(b).bytes===p.bytes&&fp(b).sha256===p.sha256&&fp(b).git_blob_sha1===p.git_blob_sha1;
const R=F["HOSTED_RUNNER.py"],W=F["HOSTED_WORKFLOW.yml.txt"],I=J("INPUT_BINDINGS.json"),T=J("ACTIVATION.TEMPLATE.json"),Q=J("QUERY_INVENTORY.json"),G=J("SOURCE_IMPORT_CLOSURE.json"),M=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),ID=J("ACCEPTED_OBJECT_IDENTITIES_52.json"),D=J("EXACT_CONTROLLER_DELTA.json"),MD=J("EXACT_METADATA_DELTA.json"),BM=JSON.parse(B["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),BG=JSON.parse(B["SOURCE_IMPORT_CLOSURE.json"]);
const map=J("BASELINE231_BODY_MAP.json").map;
ck("complete63baseline_preimages",Object.keys(map).length===63&&Object.entries(B).every(([p,b])=>F[map[p]]===b));
function transform(s,ops,reverse){let t=s;for(const x of reverse?[...ops].reverse():ops){const a=reverse?x.after:x.before,b=reverse?x.before:x.after;ck("occurrence:"+x.id+":"+reverse,t.split(a).length-1===x.count);t=t.split(a).join(b);}return t;}
ck("direct_runner_forward",transform(B["HOSTED_RUNNER.py"],D.runner_operations,false)===R);
ck("direct_runner_inverse",transform(R,D.runner_operations,true)===B["HOSTED_RUNNER.py"]);
ck("direct_workflow_forward",transform(B["HOSTED_WORKFLOW.yml.txt"],D.workflow_operations,false)===W);
ck("direct_workflow_inverse",transform(W,D.workflow_operations,true)===B["HOSTED_WORKFLOW.yml.txt"]);
ck("actual228_runner_composite_forward",transform(B["reference/baseline228r1/HOSTED_RUNNER.py"],D.composite_actual228_runner_operations,false)===R);
ck("actual228_runner_composite_inverse",transform(R,D.composite_actual228_runner_operations,true)===B["reference/baseline228r1/HOSTED_RUNNER.py"]);
ck("actual228_workflow_composite_forward",transform(B["reference/baseline228r1/HOSTED_WORKFLOW.yml.txt"],D.composite_actual228_workflow_operations,false)===W);
ck("actual228_workflow_composite_inverse",transform(W,D.composite_actual228_workflow_operations,true)===B["reference/baseline228r1/HOSTED_WORKFLOW.yml.txt"]);
ck("group_counts6_5_16_7",eq(D.group_counts,{direct_runner:6,direct_workflow:5,actual228_runner:16,actual228_workflow:7}));
for(const doc of MD.documents){const a=JSON.parse(F[doc.before_path]),b=JSON.parse(F[doc.after_path]);ck("metadata_pins:"+doc.after_path,match(doc.before,F[doc.before_path])&&match(doc.after,F[doc.after_path]));
function apply(obj,reverse){const x={...obj};for(const o of doc.operations){const present=reverse?o.before_present:o.after_present;if(present)x[o.key]=reverse?o.before:o.after;else delete x[o.key];}const order=reverse?doc.before_key_order:doc.after_key_order,kind=reverse?doc.before_container:doc.after_container;return JSON.stringify(kind==="array"?order.map(k=>x[k]):Object.fromEntries(order.map(k=>[k,x[k]])),null,2)+"\n";}
ck("metadata_forward:"+doc.after_path,apply(a,false)===F[doc.after_path]);ck("metadata_inverse:"+doc.after_path,apply(b,true)===F[doc.before_path]);}
ck("metadata9_73",MD.document_count===9&&MD.documents.length===9&&MD.operation_count===73);
for(const [key,path]of Object.entries(I.pin_paths))ck("input_current_pin:"+key,match(I.pins[key],F[path]));
const target=JSON.parse(R.match(/^TARGETS = (.*)$/m)[1]),selected=JSON.parse(R.match(/^SELECTED_PROVIDERS = (.*)$/m)[1]);
ck("sole_current_target",target.length===1&&eq(target,[E.target])&&eq(I.ordered_targets,target)&&eq(T.target_order,target.map(x=>x.module))&&eq(M.target_order,T.target_order));
ck("python_target_no_json_keywords",!Object.values(target[0]).some(v=>v===null||typeof v==="boolean"));
ck("historical52_identity_exact",ID.objects.length===52&&F["ACCEPTED_OBJECT_IDENTITIES_52.json"]===B["ACCEPTED_OBJECT_IDENTITIES_52.json"]);
ck("selected36_rows_exact",selected.length===36&&new Set(selected).size===36&&eq(M.objects,BM.objects)&&eq(M.objects.map(x=>x.module),selected));
ck("provider72parts81937768",M.objects.reduce((n,x)=>n+x.parts.length,0)===72&&M.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===81937768&&G.total_object_bytes===81937768&&G.encoded_parts===72);
ck("provider_graph_exact",eq(G.accepted_imports,BG.accepted_imports)&&eq(G.topological_order,BG.topological_order)&&eq(M.accepted_imports,BM.accepted_imports));
const names={historical:'len(recorded) == 52 and len({row["module"] for row in recorded}) == 52',selected:'len(SELECTED_PROVIDERS) == 36 and len(set(SELECTED_PROVIDERS)) == 36',carriers:'len(carriers) == 36 and len({row["module"] for row in carriers}) == 36',restored:'len(self.provider_paths) == 36, "Selected accepted providers did not all restore"',finalized:'len(self.report["restored_accepted_objects"]) == 36',authority:'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 36'};
for(const[k,v]of Object.entries(names))ck("count_join:"+k,R.split(v).length-1===1&&I.count_joins[k]===(k==="historical"?52:36));
ck("template_authority36",T.provider_restoration.accepted_modules===36&&T.provider_restoration.provider_compile_count===0&&T.provider_restoration.provider_replay_count===0);
ck("actual228_exact_opaque",F["accepted228/ROOT_COMPONENT_ADMISSION.json"]===B["accepted228/ROOT_COMPONENT_ADMISSION.json"]&&F["accepted228/LEAN_VERIFICATION.redacted.json"]===B["accepted228/LEAN_VERIFICATION.redacted.json"]&&F["accepted228/OBJECT_TRANSPORT.json"]===B["accepted228/OBJECT_TRANSPORT.json"]);
ck("source233_whole",F["source/"+E.target.module+".lean.txt"]===E.source&&match(E.peerDescriptorObject.source,E.source)&&fp(E.source).git_blob_sha1==="0994566716530685da18544a5446570ba1fc4d30");
ck("audit233_whole",F["source/"+E.target.module+"Audit.lean.txt"]===E.audit&&match(E.peerDescriptorObject.audit,E.audit)&&fp(E.audit).git_blob_sha1==="a26828e8ae2eed004c2ffd0274a83239d8b84eca");
for(const[side,body,namespace]of[["source",E.source,"P196.Research."+E.target.module],["audit",E.audit,"P196.Research."+E.target.module+"Audit"]]){
const commands=body.split("\n").filter(x=>x.startsWith("#")),imports=body.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));ck(side+":6queries",commands.length===6&&eq(commands,E.target[side+"_commands"])&&eq(Q[side+"_commands"],commands));
ck(side+":qualified_queries",eq(E.target[side+"_queries"],commands.map(c=>c.startsWith("#check ")?["check",namespace+"."+c.slice(7)]:["axioms",namespace+"."+c.slice(14)])));
ck(side+":imports",eq(imports,E.target[side+"_imports"]));ck(side+":namespace",body.includes("namespace "+namespace+"\n")&&body.endsWith("end "+namespace+"\n"));}
ck("three_full17_literals",E.audit.split("\n").filter(l=>l.startsWith("theorem literal_")).length===3&&Q.literal_declarations===3&&eq(Q.public_arities,[17,17,17])&&eq(Q.full_literal_arities,[17,17,17]));
const PM=JSON.parse(E.peerMain),PD=E.peerDescriptorObject;
ck("genuine165_20_source_authority",PM.current_data_comparisons===165&&PM.manual_assessments===20&&PM.author==="audit_existing"&&PM.reviewer==="cap_continuation"&&PD.current_comparisons===165&&PD.manual_assessments===20&&PM.candidate_source_edits===0);
ck("peer3bodies_exact",F["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]===E.peerMain&&F["reference/source_peer/PEER_COMPLETE.json"]===E.peerDescriptor&&F["reference/source_peer/PEER_READBACK.json"]===E.peerReadback);
ck("source_pending_notes_historical",F["reference/source_author/SOURCE_HANDOFF.json"]===E.sourceHandoff&&J("CURRENT_SOURCE_AUTHORITY.json").historical_pending_parent_wording_preserved===true);
function span(s,a,b){const i=s.indexOf(a),k=s.indexOf(b,i+a.length);if(i<0||k<0)throw Error("Missing protected span");return s.slice(i,k);}
for(const x of D.protected_native_engine_and_helpers)ck("unchanged_protected:"+x.name,span(R,x.start_anchor,x.end_anchor)===span(B["HOSTED_RUNNER.py"],x.start_anchor,x.end_anchor)&&match(x.pin,span(R,x.start_anchor,x.end_anchor)));
const z=D.protected_bootstrap_fetch;ck("unchanged_bootstrap",span(W,z.start_anchor,z.end_anchor)===span(B["HOSTED_WORKFLOW.yml.txt"],z.start_anchor,z.end_anchor)&&match(z.pin,span(W,z.start_anchor,z.end_anchor)));
ck("correct_transport_b4",D.actual_executed_baseline.reviewed_transport_publication==="b4c01d10969fdb29dc44b62874eb674b1fdd73a7"&&T.executed_control_baseline228.preparation_publication==="b4c01d10969fdb29dc44b62874eb674b1fdd73a7"&&I.reused_control_baseline.reported_preparation_commit==="b4c01d10969fdb29dc44b62874eb674b1fdd73a7");
ck("root797_guard",R.includes('task["owner"] == "bowen" and task["agentNumber"] == 797')&&T.required_actual_actor.agentNumber===797);
ck("allfresh_authority_unset",T.enabled===false&&T.task===null&&T.activation_id===null&&T.approved_preparation_commit===null&&T.current_control_review_pin===null&&T.approved_task_id===null&&Object.values(I.authority).every(x=>x===null));
ck("resource_profile_exact",eq(I.resources,JSON.parse(B["INPUT_BINDINGS.json"]).resources)&&eq(T.limits,JSON.parse(B["ACTIVATION.TEMPLATE.json"]).limits)&&I.runner_budget_seconds===750&&I.final_reserve_seconds===30);
ck("all_history33_exact",eq(T.prior_accounting,JSON.parse(B["ACTIVATION.TEMPLATE.json"]).prior_accounting)&&T.prior_accounting.all_column50_seconds===null&&T.prior_accounting.all_column50_known_lower_bound_seconds===null);
ck("observed5779_only",I.accounting.known_lower_bound_seconds==="5779.5967993129926"&&I.accounting.exact_total_seconds===null&&I.accounting.old70705==="INTERRUPTED_UNKNOWN"&&I.accounting.unknown_remainder==="UNQUANTIFIED"&&I.accounting.fresh_activation_ledger===null);
ck("unresolved229_notzero",I.accounting.pending_at_preparation.actual_wrapper_seconds===null&&I.accounting.pending_at_preparation.unknown_cost_not_zero===true);
ck("source_peer_publication_not_invented",J("CURRENT_SOURCE_AUTHORITY.json").peer_publication_commit===null&&T.reused_genuine_source_peer.publication===null);
ck("scope233_paths",I.proposed_root==="research/checkpoints/small-three-triple-nine-first-exit-core-hosted233"&&I.proposed_workflow===".github/workflows/p196-small-three-triple-nine-first-exit-core.yml"&&W.includes(I.proposed_root+"/ACTIVATION.json")&&W.includes('workflow=fetch("'+I.proposed_workflow+'",100000)'));
ck("exact_template_code_pins",T.approved_runner_sha256===fp(R).sha256&&T.approved_workflow_sha256===fp(W).sha256&&eq(T.closed_manifest_pin,[fp(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,fp(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
const OJ=J("FINAL_AUTHOR_OBSERVATION_JOIN.json");
ck("final_observation_actual_failure_retained",OJ.checks.some(x=>x.id==="final_observation_actual_failure_retained"&&x.pass===true));
ck("other8_metadata_documents_unchanged",OJ.checks.some(x=>x.id==="other8_metadata_documents_unchanged"&&x.pass===true));
return {schema:"p196-sole233-author-current-data-checks-v1",status:rows.every(x=>x.pass)?"PASS_DISABLED_AUTHOR_OBSERVATIONS":"FAILED_AUTHOR_OBSERVATIONS",checks:rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),old_source_control_suites_rerun:0,native_execution:0,provider_execution:0,raw_receipts_parsed_or_reserialized:false};
}