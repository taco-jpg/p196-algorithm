"use strict";
function ordered(x){return Array.isArray(x)?x.map(ordered):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,ordered(x[k])])):x;}
function eq(a,b){return JSON.stringify(ordered(a))===JSON.stringify(ordered(b));}
function py(x){return (JSON.stringify(ordered(x),null,2)+"\n").replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
function pair(x){return {bytes:x.bytes,sha256:x.sha256};}
function callables(s){const rows=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[(:]/gm)];return Object.fromEntries(rows.map((m,i)=>[m[1],s.slice(m.index,i+1<rows.length?rows[i+1].index:s.length)]));}
function verifyRootReceiver(T,E,H){
 const checks=[];const ck=(name,v)=>checks.push({name,pass:!!v});
 for(const x of E)ck("complete reference "+x.key,typeof T[x.key]==="string"&&eq(H(T[x.key]),pairGit(x)));
 const J=k=>JSON.parse(T[k]),P=J("RECEIVE_PLAN.json"),C=J("cases/run-52347558013/CASE.json"),A=J("INPUT_AUTHORITY.json"),B=J("STAGE_RECORD_BINDINGS.json"),D=J("CONTROL_DELTA.json"),M=J("ARTIFACT_METADATA.json"),R=J("acceptedResult"),U=J("union126"),S=J("cases/run-52347558013/ORIGINAL_SCOPE.json"),Q=J("REVIEW_CONTRACT.json");
 const core="fb7ed819f4c66800efc6fb71cb7183845aab7c42";
 const prefix="research/checkpoints/serotine95-receive-three-fourth-four-original";
 const meta=J("coreMeta"),inv=J("coreInventory"),path=J("corePath"),manifest=J("CORE_MANIFEST.json");
 ck("actual core tree and sole inactive parent",meta.sha===core&&meta.tree.sha==="275b1561c4c70f3c84e82e8c63617d921b8a85fa"&&eq(meta.parents.map(p=>p.sha),["09a8f4b06f5acabf217867aac567fbe316810775"]));
 ck("actual complete20-file source subtree",path.leaf.sha==="a32a42ac0d4618dd42ab5d70a05a5eae19a83c34"&&inv.sha===path.leaf.sha&&inv.truncated===false&&inv.tree.filter(x=>x.type==="blob").length===20);
 for(const f of inv.tree.filter(x=>x.type==="blob"))ck("actual leaf "+f.path,H(T[f.path]).git_blob===f.sha&&H(T[f.path]).bytes===f.size&&f.mode==="100644");
 ck("complete self-excluding manifest19",Object.keys(manifest.files).length===19&&manifest.parent===meta.parents[0].sha);
 for(const [k,pin]of Object.entries(manifest.files))ck("manifest "+k,eq(H(T[k]),pin));
 for(const [k,pin]of Object.entries(P.input_pins))ck("armed-input binding "+k,eq(H(T[k]),pin));
 ck("exact prepared one-shot plan",P.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&P.original_download_limit===1&&P.per_original_download_limit===1&&P.automatic_retry===false&&P.forbidden_ref_mutation===true&&P.native_processes===0&&P.accepted_proof_replays===0);
 ck("exact inactive six-field binding",["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
 ck("two distinct current non-author controls required",Q.two_distinct_non_author_reviewers_required===true&&Q.author==="Native117 /root/native117_retry"&&Q.report_schema==="p196-one-bundle-three-fourth-four-receiver-control-review-v1");
 ck("all forbidden owned workflows absent",P.forbidden_active_workflows.every(n=>!J("workflowInventory").tree.some(e=>".github/workflows/"+e.path===n))&&!J("workflowInventory").tree.some(e=>".github/workflows/"+e.path===P.workflow_path));
 ck("current3/7/24 and one group",P.group_count===1&&P.selected_module_count===3&&P.full_endpoint_count===7&&P.selected_member_count===24&&P.cases.length===1&&C.providers.length===3);
 ck("closed log and parser; unopened archive",C.original_terminal_latch==="CLOSED_SPENT1"&&C.saved_parser_latch==="CLOSED_SPENT1"&&C.archive_latch.owner==="Root95"&&C.archive_latch.state==="UNREQUESTED0"&&C.archive_latch.requests===0&&C.archive_latch.maximum_requests===1);
 ck("external acquisition/parser counters distinct from pure parser",A.original_parser_entry_accounting.original_acquisitions===1&&A.original_parser_entry_accounting.wrapper_entries===1&&A.original_parser_entry_accounting.generic_validator_entries===1&&R.original_endpoint_requests===0&&R.artifact_requests===0&&R.native_processes===0);
 ck("saved full native acceptance354/0",R.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&R.checks_passed===354&&R.checks_failed===0&&R.full_cohort_native_acceptance===true&&R.accepted_module_count===3&&R.accepted_endpoint_count===7&&R.native_stage_count===9);
 ck("accepted authority arrays wholly retained",eq(A.accepted_authority,R.accepted_authority)&&eq(C.original_accepted_records,R.accepted)&&eq(C.original_partition,R.partition)&&C.full_cohort_acceptance_present===true);
 ck("saved result and frozen scope complete pins",eq(H(T.acceptedResult),pairGit(A.original_result))&&T["cases/run-52347558013/ORIGINAL_SCOPE.json"]===T.frozenScope&&eq(S,C.original_scope)&&eq(H(T.frozenScope),C.original_scope_pin));
 ck("exact producer and module order",C.original_source_packet_commit===R.source_core&&eq(P.module_order,C.providers.map(p=>p.module))&&eq(P.module_order,R.verified_accepted_modules));
 ck("artifact whole authority copied literally",eq(H(T["ARTIFACT_METADATA.json"]),pairGit(A.artifact_metadata_authority))&&M.archive_requests===0&&M.original_parser_closed===true);
 const o=C.original,am=M.selected_artifact,ib=M.inner_bundle;
 ck("exact original run job attempt head",o.run_id===52347558013&&o.job_id===161906491973&&o.run_attempt===1&&o.head==="6a78fb9b9bcf7fa10e4a94a70e54d38f10e962bb"&&M.run_id===o.run_id&&M.job_id===o.job_id&&M.activation_commit===o.head);
 ck("exact outer ZIP artifact pin",o.artifact_id===18072411689&&am.id===o.artifact_id&&am.name===o.artifact_name&&am.size_in_bytes===o.zip_bytes&&o.zip_bytes===10638001&&am.digest==="sha256:"+o.zip_sha256&&!am.expired&&am.workflow_run.id===o.run_id&&am.workflow_run.head_sha===o.head);
 ck("exact inner standalone tar pin",o.tar_bytes===10673251&&o.tar_bytes===ib.bytes&&o.tar_member===ib.member&&o.tar_sha256===ib.sha256&&ib.mode==="standalone");
 ck("old126 actual context exact",U.provider_count===126&&U.providers.length===126&&R.retained_provider_count===126&&C.original_old_module_count===126&&eq(C.expected_old_objects,R.complete_expected_old_objects)&&C.dependency_context_sha256===R.accepted[0].dependency_context_sha256);
 ck("prospective129 does not promote global pool",A.prospective_import_provider_count===129&&A.old_module_count===126&&A.selected_provider_append_performed===false&&S.task33_selected_or_imported===false&&S.task42_selected_or_imported===false);
 const old=Object.fromEntries(U.providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}]));
 const objects=Object.fromEntries(C.providers.map(p=>[p.module,p.object])),sourceMap=Object.fromEntries(S.targets.map(t=>[t.module,t.source_sha256]));
 const allPaths=[...Object.values(C.shared_member_paths)];let knownBytes=0,receiptCount=0;
 for(let i=0;i<C.providers.length;i++){
  const p=C.providers[i],a=R.accepted_authority[i],f=p.full_type,short=p.module.split(".").pop()+".lean.txt",src=T["cases/"+C.case_id+"/sources/"+short],aud=T["cases/"+C.case_id+"/audits/"+short];
  ck("provider exact order and acceptance "+i,p.module===a.module&&p.original_target_index===i+1&&p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&eq(p.accepted_record,a.accepted_record)&&eq(p.object,a.object));
  ck("source and audit complete accepted bytes "+i,eq(H(src),p.source)&&eq(H(aud),p.audit)&&eq(p.source,pairGit(a.source_origin))&&eq(p.audit,pairGit(a.audit_origin)));
  ck("all full raw expanded maps preserved "+i,eq(f,a.full_type_inventory)&&eq(f.raw_public_types,f.raw_expanded_types)&&eq(f.full_public_types,f.full_expanded_types)&&eq(p.endpoints,a.accepted_record.endpoints));
  ck("accepted literal Lean import closure "+i,eq(src.split("\n").filter(x=>x.trim().startsWith("import ")).map(x=>x.trim().slice(7)),p.imports)&&eq(p.imports,a.imports)&&eq(Object.keys(p.direct_dependency_pins).sort(),p.imports.slice().sort()));
  for(const dep of p.imports)ck("direct source object "+i+" "+dep,eq(p.direct_dependency_pins[dep],old[dep]));
  const expectedPaths={source:"actual-target-files/"+p.module.replace(/\./g,"/")+".lean",object:"actual-target-files/"+p.module.replace(/\./g,"/")+".olean",audit:"original-target-inputs/"+p.module+"/audit.lean.txt",accepted_record:"accepted-modules/"+p.module+".json"};
  for(const kind of ["compile","replay","audit"])expectedPaths[kind+"_receipt"]="stages/"+String(i+1).padStart(2,"0")+"-"+kind+".json";
  ck("all seven exact original members "+i,eq(p.member_paths,expectedPaths));allPaths.push(...Object.values(p.member_paths));
  ck("exact original stage records retained "+i,eq(p.saved_stage_records,a.original_stage_records.map(({name,...v})=>v)));
  const before=Object.fromEntries(C.providers.map((q,j)=>[q.module,j<i?q.object:null])),after={...before,[p.module]:p.object};
  knownBytes+=p.source.bytes+p.audit.bytes+p.object.bytes+H(py(p.accepted_record)).bytes;
  for(const stage of p.saved_stage_records){
   const name=String(i+1).padStart(2,"0")+"-"+stage.kind,rec=p.accepted_record.stage_receipts.find(x=>x.name===name),pin=H(py(stage)),bp=B.serialized_record_pins.find(x=>x.name===name);
   ck("same saved nine receipt bytes "+name,!!rec&&rec.status==="PASS"&&rec.sha256===pin.sha256&&eq(pin,pairGit(bp)));
   ck("whole original source maps "+name,eq(stage.source_hashes_before,sourceMap)&&eq(stage.source_hashes_after,sourceMap));
   ck("whole original before and after object maps "+name,eq(stage.object_hashes_before,stage.kind==="compile"?before:after)&&eq(stage.object_hashes_after,after));
   ck("exact direct earlier objects "+name,eq(stage.direct_dependency_bindings,Object.fromEntries(p.imports.map(dep=>[dep,old[dep].object]))));
   ck("original successful bounded stage "+name,stage.status==="PASS"&&stage.returncode===0&&stage.failure===null&&!stage.warning_seen&&!stage.timed_out&&!stage.interrupted&&stage.dependency_context_sha256===C.dependency_context_sha256);
   receiptCount++;knownBytes+=pin.bytes;
  }
  old[p.module]={source:pair(p.source),object:pair(p.object)};
 }
 ck("distinct24 selected members and9 receipts",new Set(allPaths).size===24&&allPaths.length===24&&receiptCount===9);
 ck("known selected member byte bound derived",knownBytes===A.caps.known_selected_nonshared_bytes&&knownBytes===5899934&&C.limits.max_selected_total_bytes===knownBytes+3*1048576&&C.limits.max_selected_total_bytes===9045662);
 ck("exact measured object and transport caps",C.limits.max_object_bytes===Math.max(...C.providers.map(x=>x.object.bytes))&&C.limits.max_object_bytes===2942704&&C.limits.max_zip_bytes===o.zip_bytes&&C.limits.max_tar_gzip_bytes===o.tar_bytes&&C.limits.max_zip_uncompressed_bytes===o.tar_bytes);
 ck("bounded regular metadata extraction caps",C.limits.max_metadata_bytes===1048576&&C.limits.max_zip_members===32&&C.limits.max_tar_members===4096&&C.limits.max_total_uncompressed_bytes===134217728);
 const controls=[J("baselineControl0"),J("baselineControl1")];
 ck("two sealed literal baseline controls reused without rerun",new Set(controls.map(x=>x.reviewer)).size===2&&controls.every(x=>x.status==="PASS"&&x.checks_failed===0&&x.checks_passed>0&&x.source_commit===D.baseline.source_commit&&x.receiver_sha256===H(T.baselineReceiver).sha256&&x.validator_sha256===H(T["validate_originals.py"]).sha256&&x.workflow_sha256===H(T.baselineWorkflow).sha256));
 for(const [name,source,frames,current]of [["receiver",T.baselineReceiver,D.receiver_frames,T["receive_originals.py"]],["workflow",T.baselineWorkflow,D.workflow_frames,T["workflow_candidate.yml.txt"]]]){
  let v=source;for(const [i,f]of frames.entries()){ck(name+" exact forward frame "+i,v.split(f.before).length-1===f.count);v=v.split(f.before).join(f.after);}ck(name+" complete derivative literal",v===current);
  for(const [i,f]of [...frames].reverse().entries()){ck(name+" exact reverse frame "+i,v.split(f.after).length-1===f.count);v=v.split(f.after).join(f.before);}ck(name+" full inverse byte equality",v===source);
 }
 const cb=callables(T.baselineReceiver),cn=callables(T["receive_originals.py"]);
 ck("all26 callable identities retained",eq(Object.keys(cb),Object.keys(cn))&&Object.keys(cn).length===26);
 for(const name of D.literal_callable_names)ck("literal callable "+name,cb[name]===cn[name]);
 ck("only four declared callable bodies change",eq(Object.keys(cb).filter(k=>cb[k]!==cn[k]),D.changed_callable_names)&&D.literal_callable_names.length===22);
 ck("both per-module receipt multipliers stay3",T["receive_originals.py"].split("3 * len(verified)").length-1===2&&D.per_module_formula_occurrences===2);
 ck("literal validator and stage baseline hashes",eq(H(T["validate_originals.py"]),D.baseline.validator_pin)&&eq(H(T["validate_originals.py"]),D.current.validator_pin)&&eq(H(T["NativeGate.stage.py.txt"]),D.current.stage_pin));
 ck("single persisted original request before transfer",T["receive_originals.py"].includes('group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})')&&T["receive_originals.py"].includes('with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip", original_redirect=True) as stream:'));
 ck("activation gated by exactly six mutable fields",T["receive_originals.py"].includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")')&&T["receive_originals.py"].includes('require(len(reviewers) == 2, "Distinct Root and independent controls")'));
 ck("strict validator remains complete raw authority",T["validate_originals.py"].includes('require(stage == saved[0], "Complete saved stage metadata equality")')&&T["validate_originals.py"].includes('require(record == provider["accepted_record"] == accepted[module], "Literal saved accepted record")'));

 const AB=J("binding/ACTUAL_SOURCE_BINDING.json"),AQ=J("binding/REVIEW_CONTRACT.json"),AM=J("bindingMeta");
 ck("actual additive binding sole core parent",AM.sha==="236f2a697f2b90e2dede969b1458d3305d751b51"&&eq(AM.parents.map(x=>x.sha),[core]));
 ck("actual binding exact core tree parent subtree",AB.source_commit===core&&AB.source_tree===meta.tree.sha&&AB.source_parent===meta.parents[0].sha&&AB.source_subtree===path.leaf.sha&&AB.source_prefix===prefix);
 ck("all twenty actual source bindings present",Object.keys(AB.source_files).length===20);
 for(const [k,pin]of Object.entries(AB.source_files))ck("bound actual source leaf "+k,pin.commit===core&&pin.path===prefix+"/"+k&&eq(H(T[k]),pairGit(pin))&&pin.actual_leaf.sha===pin.git_blob&&pin.actual_leaf.size===pin.bytes);
 ck("bound complete input pins remain literal",eq(AB.input_pins,P.input_pins));
 ck("bound current scope exact",eq(AB.current_scope,{groups:1,modules:3,endpoints:7,members:24,original_receipts:9,historical_providers:126,historical_source_object_files:252,prospective_selected_providers:129}));
 ck("binding grants no self approval or activation",AB.source_author==="Native117 /root/native117_retry"&&AB.independent_self_approval===false&&AB.activation_allowed_by_this_packet===false&&Object.values(AB.operations).every(x=>x===0));
 ck("actual review contract exact source binding",AQ.reviewed_source_commit===core&&AQ.reviewed_source_tree===meta.tree.sha&&eq(AQ.actual_binding_pin,H(T["binding/ACTUAL_SOURCE_BINDING.json"]))&&AQ.two_distinct_non_author_reviewers_required===true);

 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-root95-three-fourth-four-receiver-source-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,reference_count:E.length,reference_bytes:E.reduce((s,e)=>s+e.bytes,0),original_requests:0,parser_invocations:0,archive_requests:0,native_processes:0,accepted_proof_replays:0,old_checkers_reexecuted:0};
}
function pairGit(x){return {bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob};}
module.exports={verifyRootReceiver};
