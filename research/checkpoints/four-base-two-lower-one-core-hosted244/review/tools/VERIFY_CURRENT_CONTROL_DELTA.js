return function review244RepairControls(H,F,orig,origACT,indexRaw,descriptorRaw){
const rows=[],ck=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=x=>H.fingerprint(x),j=p=>JSON.parse(F[p]),b=p=>JSON.parse(orig[p]),J=x=>JSON.stringify(x,null,2)+"\n";
const r=F["HOSTED_RUNNER.py"],w=F["HOSTED_WORKFLOW.yml.txt"],D=j("EXACT_CONTROLLER_DELTA.json"),M=j("EXACT_METADATA_DELTA.json"),T=j("TARGET_SPECIFICATION.json"),I=j("INPUT_BINDINGS.json"),A=j("ACTIVATION.TEMPLATE.json"),Q=j("QUERY_INVENTORY.json"),FR=j("ORIGINAL244_FAILURE_REQUIREMENT.json"),P=j("PUBLICATION_PLAN.json"),AC=j("CURRENT_PREPARATION_ACCOUNTING.json"),BASE=j("BASELINE_ACTUAL_BINDINGS.json"),IX=JSON.parse(indexRaw),DESC=JSON.parse(descriptorRaw);
function applyText(s,groups,rev){for(const g of rev?[...groups].reverse():groups){const a=rev?g.after:g.before,z=rev?g.before:g.after;ck((rev?"inverse ":"forward ")+g.label,s.split(a).length-1===g.occurrences);s=s.split(a).join(z);}return s;}
ck("one runner group",D.runner_groups.length===1&&D.runner_group_count===1);ck("two workflow groups",D.workflow_groups.length===2&&D.workflow_group_count===2);
ck("runner whole forward",applyText(orig["HOSTED_RUNNER.py"],D.runner_groups,false)===r);ck("runner whole inverse",applyText(r,D.runner_groups,true)===orig["HOSTED_RUNNER.py"]);
ck("workflow whole forward",applyText(orig["HOSTED_WORKFLOW.yml.txt"],D.workflow_groups,false)===w);ck("workflow whole inverse",applyText(w,D.workflow_groups,true)===orig["HOSTED_WORKFLOW.yml.txt"]);
ck("actual original244 runner baseline",pin(orig["HOSTED_RUNNER.py"]).git_blob_sha1==="7ce3bf6e53820013b87a5895072767e5ace9db6c");
ck("actual original244 workflow baseline",pin(orig["HOSTED_WORKFLOW.yml.txt"]).git_blob_sha1==="1d6062b3a9b5e85500645f28d75c890e741ce8a4");
ck("exact actual run job head",D.executed_baseline.head==="7a3550d4ca549c018d5f162eeaddb5f0c898c7e9"&&D.executed_baseline.run===52645162643&&D.executed_baseline.job===162916464604);
const py=x=>x===null?"None":x===true?"True":x===false?"False":Array.isArray(x)?"["+x.map(py).join(",")+"]":typeof x==="object"?"{"+Object.keys(x).map(k=>JSON.stringify(k)+":"+py(x[k])).join(",")+"}":JSON.stringify(x);
ck("sole exact Python target",r.includes("TARGETS = "+py([T])+"\n"));ck("current input sole target",eq(I.ordered_targets,[T]));
const allowed=["source_pin","source_git_sha1","source_review_blob","source_review_publication","source_review_path","source_review_origin","source_review_scope","source_origin_publication","source_origin_root","source_status"];
const oldT=b("TARGET_SPECIFICATION.json");
for(const k of Object.keys(oldT))if(!allowed.includes(k))ck("unchanged target field "+k,eq(T[k],oldT[k]));
ck("target fields unchanged inventory",eq(Object.keys(T),Object.keys(oldT)));
const src=F["source/"+T.module+".lean.txt"],audit=F["source/"+T.module+"Audit.lean.txt"],peer=j("source_peer/CURRENT_SOURCE_REVIEW.json");
ck("current repaired source hash",pin(src).git_blob_sha1==="5d3334f308c7cfe1424e5a88f063597bac574d79"&&eq(T.source_pin,[pin(src).bytes,pin(src).sha256]));
ck("full audit unchanged",audit===orig["source/"+T.module+"Audit.lean.txt"]&&pin(audit).git_blob_sha1==="471c469404e9d3a19ef0bff90d531942cfd51cb3");
ck("genuine source peer105 and10 reused",peer.independent_comparisons.passed===105&&peer.independent_assessments.total===10&&peer.source.git_blob_sha1===T.source_git_sha1);
ck("actual published source authority",T.source_review_blob==="81d262cf2e03046bfd7d339bf82ee3d2f7b46b37"&&T.source_review_publication==="d19db86abcc710f82ef14ccb182b235ccf848f4c"&&T.source_review_path==="research/checkpoints/four-base-two-lower-one-source244-repair01/review/INDEPENDENT_SOURCE_REVIEW.json");
for(const p of ["ACCEPTED_OBJECT_IDENTITIES_54.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","ACTUAL242_SUPPLIER_JOIN.json","STANDARD_LIBRARY_PINS.json"])ck("unchanged original closure body "+p,F[p]===orig[p]);
for(const k of ["accepted_imports","topological_order","selected_total","historical_identity_count","encoded_parts","total_object_bytes","actual_added_supplier"])ck("unchanged graph "+k,eq(j("SOURCE_IMPORT_CLOSURE.json")[k],b("SOURCE_IMPORT_CLOSURE.json")[k]));
ck("unchanged six count joins",eq(I.count_joins,b("INPUT_BINDINGS.json").count_joins)&&eq(I.count_joins,{historical:54,selected:38,carriers:38,restored:38,finalized:38,authority:38}));
ck("unchanged target query arrays",eq(T.source_queries,oldT.source_queries)&&eq(T.audit_queries,oldT.audit_queries)&&T.source_queries.length===4&&T.audit_queries.length===4);
ck("query inventory current source/full audit",Q.source_pin.git_blob_sha1===T.source_git_sha1&&Q.audit_pin.git_blob_sha1===T.audit_git_sha1);

const clone=x=>x===undefined?undefined:JSON.parse(JSON.stringify(x));
const normalized=x=>Array.isArray(x)?x.map(normalized):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,normalized(x[k])])):x;
const veq=(x,y)=>JSON.stringify(normalized(x))===JSON.stringify(normalized(y));
const tokens=p=>p===""?[]:p.slice(1).split("/").map(s=>s.replace(/~1/g,"/").replace(/~0/g,"~"));
function at(x,p){for(const k of tokens(p)){if(x===null||x===undefined)throw Error("missing pointer "+p);x=x[k];}return x;}
function patch(x,o,reverse){
 const kind=reverse?(o.op==="add"?"remove":o.op==="remove"?"add":"replace"):o.op;
 const expected=reverse?o.after:o.before,value=clone(reverse?o.before:o.after),ks=tokens(o.pointer);
 if(!ks.length){if(kind!=="add"&&!veq(x,expected))throw Error("root preimage");return kind==="remove"?undefined:value;}
 let parent=x;for(const k of ks.slice(0,-1))parent=parent[k];
 const q=ks[ks.length-1],array=Array.isArray(parent),k=array?Number(q):q;
 if(kind!=="add"&&!veq(parent[k],expected))throw Error("operation preimage "+o.pointer);
 if(kind==="add"){if(array)parent.splice(k,0,value);else{if(Object.prototype.hasOwnProperty.call(parent,k))throw Error("add overwrites "+o.pointer);parent[k]=value;}}
 else if(kind==="remove"){if(array)parent.splice(k,1);else delete parent[k];}
 else if(kind==="replace")parent[k]=value;else throw Error("unknown operation "+kind);
 return x;
}
function reorder(x,g,reverse){
 const keys=reverse?g.before:g.after,obj=at(x,g.pointer);
 if(obj===null||typeof obj!=="object"||Array.isArray(obj))throw Error("order non-object "+g.pointer);
 if(!veq(Object.keys(obj).sort(),[...keys].sort()))throw Error("order keys "+g.pointer);
 const next=Object.fromEntries(keys.map(k=>[k,obj[k]])),ks=tokens(g.pointer);
 if(!ks.length)return next;
 let parent=x;for(const k of ks.slice(0,-1))parent=parent[k];
 parent[ks[ks.length-1]]=next;return x;
}
ck("13 metadata documents and352 operations and30 orders",M.documents.length===13&&M.document_count===13&&M.operation_count===352&&M.order_group_count===30&&M.documents.reduce((n,d)=>n+d.operations.length,0)===352&&M.documents.reduce((n,d)=>n+d.order_groups.length,0)===30);
for(const d of M.documents){
 const oldRaw=d.introduced_document?null:orig[d.path],newRaw=F[d.path],old=d.introduced_document?null:JSON.parse(oldRaw),next=JSON.parse(newRaw);
 ck("metadata preimage "+d.path,d.introduced_document?d.before===null:eq(pin(oldRaw),d.before));
 ck("metadata current whole pin "+d.path,eq(pin(newRaw),d.after));
 let a=clone(old),z=clone(next),forwardError=null,inverseError=null;
 try{for(const o of d.operations)a=patch(a,o,false);for(const g of d.order_groups)a=reorder(a,g,false);}catch(e){forwardError=String(e);}
 try{for(const o of [...d.operations].reverse())z=patch(z,o,true);for(const g of [...d.order_groups].reverse())z=reorder(z,g,true);}catch(e){inverseError=String(e);}
 ck("independent metadata whole forward "+d.path,forwardError===null&&J(a)===newRaw);
 ck("independent metadata whole inverse "+d.path,inverseError===null&&(d.introduced_document?z===null:J(z)===oldRaw));
 if(forwardError||inverseError)rows.push({name:"reviewer applicator detail "+d.path,pass:false,forwardError,inverseError});
}
for(const [label,path]of Object.entries(I.pin_paths))ck("current input join "+label,typeof F[path]==="string"&&eq(pin(F[path]),I.pins[label]));
ck("exact22 input pin paths",Object.keys(I.pin_paths).length===22&&eq(Object.keys(I.pin_paths),Object.keys(I.pins)));
ck("approved executable hashes join current bodies",A.approved_runner_sha256===pin(r).sha256&&A.approved_workflow_sha256===pin(w).sha256);
const REQ=j("ROOT_ACTIVATION_REQUIREMENTS.json");
ck("same operative packet and workflow",I.proposed_root===b("INPUT_BINDINGS.json").proposed_root&&I.proposed_workflow===b("INPUT_BINDINGS.json").proposed_workflow&&P.operative_packet===I.proposed_root&&P.operative_workflow===I.proposed_workflow);
for(const k of ["native_result_schema","native_result_relative_path","artifact_name_pattern","resources","runner_budget_seconds","final_reserve_seconds","job_minutes","step_minutes","runtime","shared_failure_hook","approved_public_evidence_helper","bootstrap_retry_qualification","runner_http429_transport"])ck("unchanged gate metadata "+k,eq(I[k],b("INPUT_BINDINGS.json")[k]));
ck("one-target finalization preserved",A.maximum_new_targets===1&&eq(A.target_order,[T.module])&&A.runner_budget_seconds===750&&A.provider_restoration.accepted_modules===38&&A.provider_restoration.provider_compile_count===0&&A.provider_restoration.provider_replay_count===0);
ck("original schema scope mappings deliberate",A.scope_id==="244r1"&&A.metadata_scope==="244repair01"&&I.scope_id==="244r1"&&I.metadata_scope==="244repair01"&&P.scope_key==="244r1"&&FR.scope_key==="244r1");
ck("fresh authority disabled",A.enabled===false&&A.activation_id===null&&A.approved_preparation_commit===null&&A.approved_task_id===null&&A.task===null&&A.current_control_review_pin===null&&A.required_current_control_review===null);
ck("fresh797 task fence expiry unset",A.required_actual_actor.owner==="bowen"&&A.required_actual_actor.agentNumber===797&&A.required_actual_actor.task===null&&A.required_actual_actor.fence===null&&A.required_actual_actor.expiresAt===null);
ck("fresh operative ledger unset",A.prior_accounting.prior_consumed_seconds===null&&A.prior_accounting.all_column50_seconds===null&&A.prior_accounting.all_column50_known_lower_bound_seconds===null&&AC.fresh_operative_ledger===null&&REQ.operative_ledger===null&&REQ.claim===null);
ck("current control peer required at exact root alias",REQ.current_control_review_required===true&&REQ.current_control_review_pin===null&&REQ.current_control_review_alias===I.proposed_root+"/CURRENT_CONTROL_REVIEW.json"&&P.current_current_control_peer===null&&P.current_control_review_alias===REQ.current_control_review_alias);

ck("exact original ACT raw preserved",typeof origACT==="string"&&pin(origACT).git_blob_sha1==="94e1894df40f0cfc3a4d2756ba81474d3aea3575"&&pin(origACT).bytes===100015&&F["reference/original244/CONSUMED_ACTIVATION.json"]===origACT);
ck("no operative ACT in candidate or index",!Object.prototype.hasOwnProperty.call(F,"ACTIVATION.json")&&!IX.members.some(m=>m.path==="ACTIVATION.json"||m.path===I.proposed_root+"/ACTIVATION.json"));
ck("preparation cannot write or delete original ACT",P.no_preparation_write_or_delete_of_ACTIVATION_json===true&&P.no_operative_ACTIVATION_body_in_this_packet===true&&REQ.preparation_must_not_write_or_delete_operative_ACTIVATION_json===true&&P.original_activation_is_historical_consumed_authority_not_new_grant===true&&P.preserve_original_ACTIVATION_json_byte_for_byte.git_blob_sha1===pin(origACT).git_blob_sha1);
ck("failure prerequisite remains mandatory and unresolved",FR.required_before_fresh_activation===true&&REQ.original244_complete_failure_and_unique_cost_closure_required===true&&A.original244_complete_failure_and_cost_closure===null&&FR.raw_original_log===null&&FR.complete_original_receipt===null&&FR.whole_wrapper_seconds===null&&FR.unique_cost_closure===null);
ck("failure tuple exact observed original244",FR.run_id===52645162643&&FR.job_id===162916464604&&FR.head==="7a3550d4ca549c018d5f162eeaddb5f0c898c7e9"&&FR.artifact_id===18196262743&&FR.Root_reported_compile_returncode===1&&FR.Root_reported_raw_log_bytes===3344);
ck("failed leaf never additional whole cost",FR.Root_reported_compile_leaf_seconds==="4.718312296"&&FR.leaf_added_separately===false&&FR.no_original_target_admission===true&&FR.raw_log_reconstructed===false&&AC.original244_failed_cost.whole_wrapper_seconds===null&&AC.original244_failed_cost.leaf_is_included_not_additive===true);
ck("frozen accounting is observation not grant",AC.known_lower_bound_seconds==="10649.7066883799926"&&AC.exact_total_seconds===null&&AC.old70705_status==="INTERRUPTED_UNKNOWN"&&AC.unknown_historical_remainder==="UNQUANTIFIED"&&AC.no_new_execution_or_cost_addition===true);
ck("prior genuine current452 authority retained",pin(F["reference/original244/CURRENT_CONTROL_REVIEW.json"]).git_blob_sha1==="ae37c690e062895cc5172a06a3d793221368004a"&&BASE.genuine_control_peer.comparisons===452&&BASE.genuine_control_peer.assessments===16&&BASE.genuine_control_peer.retained_without_rerun===true);
ck("fresh failure closure pin joins",eq(A.original244_failure_prerequisite,pin(F["ORIGINAL244_FAILURE_REQUIREMENT.json"]))&&eq(REQ.original244_failure_requirement,pin(F["ORIGINAL244_FAILURE_REQUIREMENT.json"])));
ck("unchanged accepted242 opaque receipt",pin(F["reference/actual242repair01/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1==="16ba4b19d3b2dc8b880886ef154d614efd51083a");
for(const p of ["history/source_publication_pending/HOSTED_RUNNER.py","history/source_publication_pending/HOSTED_WORKFLOW.yml.txt","history/source_publication_pending/TARGET_SPECIFICATION.json","history/source_publication_pending/EXACT_CONTROLLER_DELTA.json"])ck("prefreeze provenance retained "+p,typeof F[p]==="string"&&IX.members.some(m=>m.path===p));
ck("exact61 bounded members",IX.member_count===61&&IX.members.length===61&&new Set(IX.members.map(m=>m.path)).size===61);
for(const m of IX.members)ck("whole member "+m.path,typeof F[m.path]==="string"&&["bytes","sha256","git_blob_sha1","mode"].every(k=>pin(F[m.path])[k]===m[k]));
ck("descriptor executable joins",eq(DESC.runner,pin(r))&&eq(DESC.workflow,pin(w))&&eq(DESC.inputs,pin(F["INPUT_BINDINGS.json"]))&&eq(DESC.template,pin(F["ACTIVATION.TEMPLATE.json"])));
return {schema:"p196-independent-current244repair01-control-comparisons-v1",scope:"244repair01",reviewer:"/root/cap_continuation",current_comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,old_suites_rerun:0,author_checks_executed:0,source_proof_suite_executed:0,native:0,provider:0,helper:0,ref:0,qualification:"Pure DATA comparison of the current control delta and custody. Complete original244 failure and whole-cost closure remains a required Root preactivation input."};
};
