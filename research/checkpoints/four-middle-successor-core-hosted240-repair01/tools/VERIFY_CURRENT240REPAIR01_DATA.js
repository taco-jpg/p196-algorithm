function verifyCurrent240Repair01(ctx,H){
 const {files:f,history,baseline:b,baselineInput:bi,baselineGraph:bg,baselineQuery:bq,index,sourceAuthority,baselinePeer,transportPeer,delta,metadataDelta,spec,root,workflowPath}=ctx;
 const rows=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(id,pass,evidence)=>{rows.push({id,pass:!!pass,evidence});if(!pass)throw Error(id);};
 const pin=H.fingerprint,I=JSON.parse(f["INPUT_BINDINGS.json"]),T=JSON.parse(f["ACTIVATION.TEMPLATE.json"]),Q=JSON.parse(f["QUERY_INVENTORY.json"]),G=JSON.parse(f["SOURCE_IMPORT_CLOSURE.json"]),M=JSON.parse(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),ID=JSON.parse(f["ACCEPTED_OBJECT_IDENTITIES_52.json"]);
 function py(x){if(x===null)return"None";if(typeof x==="boolean")return x?"True":"False";if(Array.isArray(x))return"["+x.map(py).join(",")+"]";if(typeof x==="object")return"{"+Object.entries(x).map(([k,v])=>JSON.stringify(k)+":"+py(v)).join(",")+"}";return JSON.stringify(x);}
 function apply(text,groups,reverse){for(const p of reverse?[...groups].reverse():groups){const a=reverse?p.after:p.before,z=reverse?p.before:p.after;check((reverse?"inverse_":"forward_")+p.id,text.split(a).length-1===p.count,"Exact full-span occurrence count");text=text.split(a).join(z);}return text;}
 check("runner_whole_forward",apply(b.runner,delta.runner_groups,false)===f["HOSTED_RUNNER.py"],"Actual native240 baseline plus seven listed spans");
 check("runner_whole_inverse",apply(f["HOSTED_RUNNER.py"],delta.runner_groups,true)===b.runner,"Recover all actual original native240 bytes");
 check("workflow_whole_forward",apply(b.workflow,delta.workflow_groups,false)===f["HOSTED_WORKFLOW.yml.txt"],"Eight scope/hash spans only");
 check("workflow_whole_inverse",apply(f["HOSTED_WORKFLOW.yml.txt"],delta.workflow_groups,true)===b.workflow,"Recover actual original workflow bytes");
 check("current_runner_pin",same(pin(f["HOSTED_RUNNER.py"]),delta.current.runner),"Exact current delta binding");
 check("current_workflow_pin",same(pin(f["HOSTED_WORKFLOW.yml.txt"]),delta.current.workflow),"Exact current delta binding");
 check("whole_ordered_target_row",same(I.ordered_targets,[spec]),"Complete row equality, including current source authority");
 check("whole_target_specification",same(JSON.parse(f["TARGET_SPECIFICATION.json"]),spec),"Separate whole specification");
 check("whole_runner_target_literal",f["HOSTED_RUNNER.py"].split("\n").find(x=>x.startsWith("TARGETS = "))==="TARGETS = "+py([spec]),"Static Python literal; no Python/controller execution");
 const S=pin(f["source/OneEightLow111FourMiddleSuccessor.lean.txt"]),A=pin(f["source/OneEightLow111FourMiddleSuccessorAudit.lean.txt"]);
 check("current_source_pin",S.git_blob_sha1==="cf4a3a98d520cb357f31ffef2784287d8bb98839"&&same([S.bytes,S.sha256],spec.source_pin),"Current whole repaired source");
 check("full_audit_pin",A.git_blob_sha1==="fc750bfe4e75a970124aa9688e42231a51908825"&&same([A.bytes,A.sha256],spec.audit_pin),"Unchanged whole audit");
 check("Root_source_peer_pin",pin(f["source_peer/CURRENT_SOURCE_REVIEW.json"]).git_blob_sha1==="bb8a6b30048c5a333e92b2edf8656323091d0a00","Genuine59/16 retained, not rerun");
 check("source_authority_current",same(sourceAuthority.source,S)&&same(sourceAuthority.full_audit,A),"Whole current source/audit authority join");
 check("source_publication",spec.source_review_publication==="18ce358c567c7937fc6cfa7ca3941f265968e7ad","Actual Root source-peer publication");
 check("source_description_current",spec.source_review_publication_status==="GENUINE_ROOT59_16_CURRENT_PLUS_CAP69_9_AND_AUDIT205_18_PRIOR_SOURCE_ONLY","No stale current69-only label");
 check("prior205_retained",spec.prior_source_review_blob==="223b4ca84ff0630f10cc5031952c532fe0f76d2e","Prior proof authority unchanged");
 check("prior69_retained",spec.prior_refinement_source_review_blob==="6eb4e6c46dbf84e751d435c76a669febc3b8774e","Prior refinement authority retained");
 for(const k of ["source_imports","source_commands","source_queries","audit_pin","audit_git_sha1","audit_imports","audit_commands","audit_queries","literal_declarations"])check("original_target_"+k,same(spec[k],bi.ordered_targets[0][k]),"Exact original native target interface/query field");
 const sourceCmd=f["source/OneEightLow111FourMiddleSuccessor.lean.txt"].split("\n").filter(x=>/^#(?:check|print axioms)\b/.test(x));
 const auditCmd=f["source/OneEightLow111FourMiddleSuccessorAudit.lean.txt"].split("\n").filter(x=>/^#(?:check|print axioms)\b/.test(x));
 check("source_four_actual_commands",same(sourceCmd,spec.source_commands)&&sourceCmd.length===4,"Actual complete source command inventory only; no proof suite");
 check("audit_four_actual_commands",same(auditCmd,spec.audit_commands)&&auditCmd.length===4,"Actual full literal audit command inventory");
 check("full18_17_metadata",same(Q.public_arities,[18,17])&&same(Q.full_literal_arities,[18,17])&&Q.literal_declarations===2,"Whole source review supplies statement correctness");
 for(const k of ["source_commands","source_queries","audit_commands","audit_queries","source_imports","audit_imports","public_arities","full_literal_arities","literal_declarations","allowed_axioms"])check("query_inventory_"+k,same(Q[k],bq[k]),"Exact original query/interface metadata");
 check("query_current_source",same(Q.source,S)&&same(Q.audit,A),"Current query file binds the repaired source and unchanged audit");
 check("only_one_target",I.ordered_targets.length===1&&T.maximum_new_targets===1&&same(T.target_order,[spec.module]),"No diagnostic or extra target");
 check("native_engine_not_diagnostic",!f["HOSTED_RUNNER.py"].includes("P196_FOUR_MIDDLE_240_DECLARATION_PROGRESS")&&!f["HOSTED_RUNNER.py"].includes("diagnostic_compile"),"Original3-gate engine retained by complete inverse");
 check("same_resources_input",same(I.resources,bi.resources)&&same(T.limits,bi.resources),"600CPU/600wall/8GiB and other original limits");
 check("wrapper_budget",I.runner_budget_seconds===750&&I.final_reserve_seconds===30&&T.runner_budget_seconds===750,"No extra native allowance");
 check("workflow_limits",I.job_minutes===14&&I.step_minutes===13&&f["HOSTED_WORKFLOW.yml.txt"].includes("timeout-minutes: 14")&&f["HOSTED_WORKFLOW.yml.txt"].includes("timeout-minutes: 13"),"Original outer limits");
 check("shared_helper_pin",same(I.pins.public_evidence_helper,bi.pins.public_evidence_helper),"Exact approved13b175 source; not invoked");
 check("failure_hook_pin",same(I.pins.failure_excerpt,bi.pins.failure_excerpt),"Exact existing failure hook");
 check("identity_whole",f["ACCEPTED_OBJECT_IDENTITIES_52.json"]===b.identity,"Whole52 history records exact");
 check("manifest_whole",f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]===b.manifest,"Whole36 original carrier rows exact");
 check("identity_count",ID.objects.length===52,"Historical identities only");
 check("carrier_count",M.objects.length===36,"Selected accepted providers only");
 check("part_count",M.objects.reduce((n,o)=>n+o.parts.length,0)===72,"Exact retained encoded part inventory");
 check("provider_raw_bytes",M.objects.reduce((n,o)=>n+o.expected_object.bytes,0)===81937768,"Exact retained decoded object sizes; no decoding performed");
 check("provider_selection_unchanged",same(I.provider_selection,bi.provider_selection),"No provider added or rerun");
 for(const[k,v]of Object.entries({historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}))check("count_"+k,I.count_joins[k]===v,"All live count joins exact");
 check("accepted_import_graph",same(G.accepted_imports,bg.accepted_imports)&&same(G.direct_imports,["OneEightLow111SmallSurvivorSuccessor"]),"Source-only source-pin update; all retained provider edges exact");
 check("graph_source_current",same(G.source,S),"Same target source binding");
 check("fresh_template_disabled",T.enabled===false&&T.activation_id===null&&T.approved_preparation_commit===null&&T.current_control_review_pin===null&&T.approved_task_id===null&&T.task===null&&T.operative_ledger===null,"No approval/activation/task/ledger fabricated");
 check("fresh_input_disabled",I.authority.enabled===false&&I.authority.task===null&&I.authority.grant===null&&I.authority.current_control_review===null&&I.authority.operative_ledger===null,"Current independent approval required");
 check("actual_actor",T.required_actual_actor.owner==="bowen"&&T.required_actual_actor.agentNumber===797&&T.required_actual_actor.task===null&&T.required_actual_actor.fence===null,"Fresh exact actual Root task remains unset");
 check("peer_alias",I.authority.current_control_review_alias===root+"/CURRENT_CONTROL_REVIEW.json"&&T.required_current_control_review.path===root+"/CURRENT_CONTROL_REVIEW.json","Exact bootstrap alias required");
 check("current_hashes",T.approved_runner_sha256===pin(f["HOSTED_RUNNER.py"]).sha256&&T.approved_workflow_sha256===pin(f["HOSTED_WORKFLOW.yml.txt"]).sha256,"Current executable pin cascade");
 check("workflow_runner_hashes",f["HOSTED_WORKFLOW.yml.txt"].split(T.approved_runner_sha256).length-1===2,"Both bootstrap runner hash assertions");
 check("workflow_path",I.proposed_workflow===workflowPath&&f["HOSTED_WORKFLOW.yml.txt"].includes('fetch("'+workflowPath+'"'),"Operative workflow source binding");
 const F=JSON.parse(f["CURRENT_FAILURE_CUSTODY.json"]),C=JSON.parse(f["CURRENT_PREPARATION_ACCOUNTING.json"]);
 check("original_failure_closed",F.original_native240.whole_wrapper_seconds==="629.656233649"&&F.original_native240.already_counted_once&&!F.original_native240.added_again,"Original whole charge retained once");
 check("diagnostic_actual_tuple",F.actual_diagnostic240.run_id===52618464383&&F.actual_diagnostic240.head==="e9d558c9ba48f9d9205361f96c452b5e532ed654"&&F.actual_diagnostic240.artifact_id===18183879998,"Root exact observed diagnostic");
 check("diagnostic_marker_boundary",F.actual_diagnostic240.observed_markers===34&&F.actual_diagnostic240.expected_markers===41&&F.actual_diagnostic240.last_complete_marker.sequence===33,"Measured boundary only");
 check("diagnostic_unknown_cost",F.actual_diagnostic240.whole_wrapper_seconds===null&&F.actual_diagnostic240.complete_native_receipt===null&&F.actual_diagnostic240.cost_unknown_not_zero&&!F.actual_diagnostic240.leaf_charge_added,"No invented whole-cost value");
 check("diagnostic_no_admission",!F.actual_diagnostic240.component_admitted&&!F.actual_diagnostic240.individual_declaration_acceptance_inferred&&!F.actual_diagnostic240.diagnostic_objects_allowed_as_providers,"No declaration/object admission from markers");
 check("live_accounting_observation",C.known_lower_bound_seconds==="10114.4518298969926"&&C.exact_total_seconds===null&&C.old70705==="INTERRUPTED_UNKNOWN"&&C.unknown_remainder==="UNQUANTIFIED","Root observation; not operative grant");
 check("fresh_cost_gate_retained",I.authority.full_diagnostic_receipt_and_whole_cost_blocker===true&&T.required_actual_diagnostic_before_activation.whole_wrapper_seconds===null,"Complete failure closure required before activation");
 const all={...history,...f},idxPin=r=>r.pin||{bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode};
 for(const[key,p]of Object.entries(I.pins)){
  const path=I.pin_paths[key];let actual,origin;
  if(Object.prototype.hasOwnProperty.call(all,path)){actual=pin(all[path]);origin="whole_current_or_preserved_text";}
  else {const r=index.find(r=>r.path===path&&idxPin(r).git_blob_sha1===p.git_blob_sha1)||index.find(r=>idxPin(r).git_blob_sha1===p.git_blob_sha1);actual=r?idxPin(r):null;origin="retained_original_native240_origin";}
  check("input_pin_"+key,actual&&actual.bytes===p.bytes&&actual.sha256===p.sha256&&actual.git_blob_sha1===p.git_blob_sha1,{path,origin,pin:p});
 }
 for(const d of metadataDelta.documents)check("metadata_inverse_"+d.path,d.whole_forward===true&&d.whole_inverse===true&&same(pin(f[d.path]),d.after),"Current exact metadata forward/inverse already constructed; old suites not invoked");
 check("metadata_counts",metadataDelta.document_count===7&&metadataDelta.operation_count===metadataDelta.documents.reduce((n,x)=>n+x.operation_count,0),"Exact current metadata inventory");
 check("actual_baseline_peer",baselinePeer.approved_runner.git_blob_sha1==="79cd276282549115f363d1ab6e943eb2f70b85d5"&&baselinePeer.approved_workflow.git_blob_sha1==="fe11981d042f69d52dda29c53507e3228e3fe696","Actual original240 engine authority");
 check("reviewed_transport_pin",pin(ctx.transportPeerText).git_blob_sha1==="c63e93c17042e5190df08888fa60e3b37658ff37","Approved exact transport177/14 reused");
 return {schema:"p196-native240repair01-current-author-data-report-v1",status:"PASS_CURRENT_DISABLED_ADAPTER",count:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,old_source_control_or_author_suites_rerun:0,native_or_controller_or_helper_or_provider_execution:0};
}
