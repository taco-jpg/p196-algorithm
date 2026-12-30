return function verify245RepairBinding(H,Old,F,sourcePeerRaw,uniformRetentionRaw){
 const rows=[],ck=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=x=>H.fingerprint(x),j=p=>JSON.parse(F[p]),o=p=>JSON.parse(Old[p]),J=x=>JSON.stringify(x,null,2)+"\n";
 const D=j("EXACT_CONTROLLER_DELTA.json"),M=j("EXACT_METADATA_DELTA.json"),T=j("TARGET_SPECIFICATION.json"),I=j("INPUT_BINDINGS.json"),A=j("ACTIVATION.TEMPLATE.json"),R=j("ROOT_ACTIVATION_REQUIREMENTS.json"),S=j("CURRENT_SOURCE_AUTHORITY.json"),Q=j("QUERY_INVENTORY.json"),B=j("FROZEN245_PREACTIVATION_BINDINGS.json"),P=j("PUBLICATION_PLAN.json"),oldT=o("TARGET_SPECIFICATION.json");
 function textApply(raw,groups,back){for(const g of back?[...groups].reverse():groups){const before=back?g.after:g.before,after=back?g.before:g.after;ck((back?"inverse ":"forward ")+g.label,raw.split(before).length-1===g.occurrences);raw=raw.split(before).join(after);}return raw;}
 ck("one TARGETS and two workflow hashes",D.runner_groups.length===1&&D.workflow_groups.length===2);
 ck("runner whole forward",textApply(Old["HOSTED_RUNNER.py"],D.runner_groups,false)===F["HOSTED_RUNNER.py"]);ck("runner whole inverse",textApply(F["HOSTED_RUNNER.py"],D.runner_groups,true)===Old["HOSTED_RUNNER.py"]);
 ck("workflow whole forward",textApply(Old["HOSTED_WORKFLOW.yml.txt"],D.workflow_groups,false)===F["HOSTED_WORKFLOW.yml.txt"]);ck("workflow whole inverse",textApply(F["HOSTED_WORKFLOW.yml.txt"],D.workflow_groups,true)===Old["HOSTED_WORKFLOW.yml.txt"]);
 const py=x=>x===null?"None":x===true?"True":x===false?"False":Array.isArray(x)?"["+x.map(py).join(",")+"]":typeof x==="object"?"{"+Object.keys(x).map(k=>JSON.stringify(k)+":"+py(x[k])).join(",")+"}":JSON.stringify(x);
 ck("sole target literal equality",F["HOSTED_RUNNER.py"].includes("TARGETS = "+py([T])+"\n")&&eq(I.ordered_targets,[T]));
 const allowed=["source_pin","source_git_sha1","source_review_blob","source_review_publication","source_review_path","source_review_origin","source_review_scope","source_origin_publication","source_origin_root","source_status"];
 for(const k of Object.keys(oldT))if(!allowed.includes(k))ck("unchanged target field "+k,eq(T[k],oldT[k]));
 ck("target key inventory preserved",eq(Object.keys(T),Object.keys(oldT)));
 ck("current corrected source binding",T.source_git_sha1==="e592ff8e8c1bb77b556475259fd916a3a1a8105d"&&pin(F["source/"+T.module+".lean.txt"]).git_blob_sha1===T.source_git_sha1&&eq(T.source_pin,[18567,"452737e5344c2256a4ba885e00fa3962ad2258a1566d2e05e1aa1ecdcd45e50b"]));
 ck("whole literal audit unchanged",F["source/"+T.module+"Audit.lean.txt"]===Old["source/"+T.module+"Audit.lean.txt"]&&T.audit_git_sha1==="ccd5fc02686c89c3fb932f26fc770223aec13439");
 ck("actual genuine99 and9 source peer",F["source_peer/CURRENT_SOURCE_REVIEW.json"]===sourcePeerRaw&&pin(sourcePeerRaw).git_blob_sha1==="8ee3bc5f0b0194175927dedfaa77585b3c3cfcbb"&&S.comparisons===99&&S.assessments===9);
 ck("actual0527 publication binding",T.source_review_publication==="0527f805c990a4628861c3204bb58362700e56c5"&&T.source_review_path==="research/checkpoints/four-small-base-future-filter-source245-prefreeze-repair01/review/INDEPENDENT_SOURCE_REVIEW.json"&&S.peer_publication.commit===T.source_review_publication&&A.current_source_review_publication===T.source_review_publication);
 for(const path of ["ACCEPTED_OBJECT_IDENTITIES_54.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","SOURCE_IMPORT_CLOSURE.json","ACTUAL_SUPPLIER_JOINS.json","STANDARD_LIBRARY_PINS.json","BASELINE_ACTUAL_BINDINGS.json"])ck("unchanged complete engine or provider authority "+path,F[path]===Old[path]);
 ck("same51 54 137 106497584 closure joins",eq(I.count_joins,o("INPUT_BINDINGS.json").count_joins)&&eq(I.count_joins,{historical:54,selected:51,carriers:51,restored:51,finalized:51,authority:51})&&R.parts===137&&R.decoded_bytes===106497584);
 ck("four plus four queries and full17 contracts unchanged",eq(T.source_queries,oldT.source_queries)&&eq(T.audit_queries,oldT.audit_queries)&&T.source_queries.length===4&&T.audit_queries.length===4&&eq(Q.public_arities,[17,17])&&eq(Q.full_literal_arities,[17,17])&&Q.full_literal_audit_gate===o("QUERY_INVENTORY.json").full_literal_audit_gate);
 for(const k of ["proposed_root","proposed_workflow","native_result_schema","native_result_relative_path","artifact_name_pattern","resources","runner_budget_seconds","final_reserve_seconds","job_minutes","step_minutes","runtime","shared_failure_hook","approved_public_evidence_helper","bootstrap_retry_qualification","runner_http429_transport","reused_control_baseline"])ck("unchanged engine metadata "+k,eq(I[k],o("INPUT_BINDINGS.json")[k]));
 for(const [label,path]of Object.entries(I.pin_paths))ck("current input pin "+label,typeof F[path]==="string"&&eq(I.pins[label],pin(F[path])));
 ck("all22 pin path keys join",Object.keys(I.pin_paths).length===22&&eq(Object.keys(I.pin_paths),Object.keys(I.pins)));
 ck("current approved executable hashes",A.approved_runner_sha256===pin(F["HOSTED_RUNNER.py"]).sha256&&A.approved_workflow_sha256===pin(F["HOSTED_WORKFLOW.yml.txt"]).sha256);
 ck("245r1 metadata scope only",I.scope_id==="245r1"&&A.scope_id==="245r1"&&R.scope==="245r1"&&P.scope==="245r1");
 ck("fresh authority disabled",A.enabled===false&&A.activation_id===null&&A.task===null&&A.approved_task_id===null&&A.approved_preparation_commit===null&&A.current_control_review_pin===null&&I.authority.enabled===false&&I.authority.current_control_peer===null&&I.authority.operative_ledger===null&&R.claim===null&&R.operative_ledger===null);
 ck("Root797 fresh claim required",eq(A.required_actual_actor,{owner:"bowen",agentNumber:797,task:null,fence:null,expiresAt:null})&&R.fresh_actual_Root_claim_required===true);
 ck("old245 never entered and no failure gate",B.status==="NEVER_ENTERED_NO_NATIVE_FAILURE"&&B.old245_native_entered===false&&B.no_original245_failure_gate===true&&A.old245_never_entered_native===true&&A.original245_failure_receipt_or_cost_prerequisite===false&&R.original245_failure_receipt_or_cost_prerequisite===false&&P.no_original245_failure_receipt_or_cost_gate===true);
 ck("actual242 remains executed baseline",j("BASELINE_ACTUAL_BINDINGS.json").actual_head==="a3f8f5f48b821b93f422e0b7fb6698e18e2248e7"&&j("BASELINE_ACTUAL_BINDINGS.json").runner.git_blob_sha1==="cd5dc8ce3aff089082f9a3e672a65baa7c1183ce");
 const retained=JSON.parse(uniformRetentionRaw);
 ck("retained513 is not approval or rerun",retained.current_total===513&&retained.completed_metadata_comparisons===338&&retained.completed_engine_closure_comparisons===175&&retained.approval===false&&B.retained_uniform_current_observations.completed===513&&B.retained_uniform_current_observations.rerun_by_author===false&&eq(B.retained_uniform_current_observations.summary,pin(uniformRetentionRaw)));
 ck("prior172 and22 genuine source authority preserved",S.prior172_22_authority.comparisons===172&&S.prior172_22_authority.assessments===22&&S.prior172_22_authority.retained_without_rerun===true&&eq(S.prior172_22_authority.peer,o("CURRENT_SOURCE_AUTHORITY.json").genuine_peer));
 const ac=j("CURRENT_PREPARATION_ACCOUNTING.json");ck("latest frozen Root observation not operative total",ac.known_lower_bound_seconds==="10698.6132200989926"&&ac.exact_total_seconds===null&&ac.fresh_operative_ledger===null&&ac.old70705_status==="INTERRUPTED_UNKNOWN"&&ac.unknown_historical_remainder==="UNQUANTIFIED"&&eq(ac.previous_frozen245_accounting,pin(Old["CURRENT_PREPARATION_ACCOUNTING.json"])));
 ck("no operative activation body",!("ACTIVATION.json"in F)&&P.preparation_creates_no_ACTIVATION_json===true);
 const clone=x=>JSON.parse(JSON.stringify(x));
 function apply(v,ops,orders,rev){
  let x=clone(v);for(const op of rev?[...ops].reverse():ops){const type=rev?(op.op==="add"?"remove":op.op==="remove"?"add":"replace"):op.op,v=rev?op.before:op.after,p=op.path;
   if(!p.length){x=clone(v);continue;}let q=x;for(const k of p.slice(0,-1))q=q[k];const k=p.at(-1);
   if(type==="remove"){if(Array.isArray(q))q.splice(k,1);else delete q[k];}else if(type==="add"&&Array.isArray(q))q.splice(k,0,clone(v));else q[k]=clone(v);
  }
  for(const g of orders){let q=x;for(const k of g.path)q=q[k];const keys=rev?g.before:g.after,z=Object.fromEntries(keys.map(k=>[k,q[k]]));if(!g.path.length)x=z;else{let p=x;for(const k of g.path.slice(0,-1))p=p[k];p[g.path.at(-1)]=z;}}return x;
 }
 ck("eleven metadata documents209 operations15 orders",M.documents.length===11&&M.operation_count===209&&M.order_group_count===15);
 for(const d of M.documents){
  const a=d.introduced_document?null:JSON.parse(Old[d.path]),b=JSON.parse(F[d.path]);
  ck("metadata before and after "+d.path,(d.introduced_document?d.before===null:eq(d.before,pin(Old[d.path])))&&eq(d.after,pin(F[d.path])));
  ck("metadata full forward "+d.path,J(apply(a,d.operations,d.object_order_groups,false))===F[d.path]);
  const z=apply(b,d.operations,d.object_order_groups,true);ck("metadata full inverse "+d.path,d.introduced_document?z===null:J(z)===Old[d.path]);
 }
 return{schema:"p196-native245r1-focused-author-comparisons-v1",total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,retained_uniform513_rerun:false,old_source_or_control_suites:0,source_peer99_rerun:false,native:0,provider:0,ref:0};
};
