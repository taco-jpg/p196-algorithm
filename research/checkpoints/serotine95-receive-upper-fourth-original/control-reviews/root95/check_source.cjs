function check(T,E,V,H){
const out=[];const q=(name,ok,detail)=>out.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
const J=id=>JSON.parse(T[id]),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),pair=x=>({bytes:x.bytes,sha256:x.sha256});
const B=J("binding"),K=J("contract"),D=J("CONTROL_DELTA.json"),P=J("RECEIVE_PLAN.json"),C=J("cases/run-52362779322/CASE.json"),I=J("INPUT_AUTHORITY.json"),R=J("native_result"),A=J("native_acceptance"),U=J("provider_union"),S=J("STAGE_RECORD_BINDINGS.json"),F=J("FULL_TYPE_INVENTORY.json"),AR=J("author_receipt"),BR=J("baseline_root_review");
for(const r of E)q("whole immutable text "+r.id,eq(H(T[r.id]),pin(r)));
q("source exact immutable identity",B.source_commit==="57f01e924b387b5a8b1930719652beffbb5bddb7"&&V.source_meta.sha===B.source_commit&&V.source_meta.tree.sha===B.source_tree&&eq(V.source_meta.parents.map(x=>x.sha),[B.parent_commit])&&B.parent_commit==="512aa21b2f62085068657adef7f19899aea5b851");
q("source actual subtree",V.source_path.leaf.sha===B.source_subtree&&B.actual_source_tree.sha===B.source_subtree);
q("source additive twenty-file delta",V.source_delta.length===20&&V.source_delta.every(x=>!x.before&&x.path.startsWith(B.prefix+"/")&&x.after.mode==="100644"&&x.after.type==="blob")&&eq(V.source_delta.map(x=>x.path).sort(),B.files.map(x=>x.path).sort()));
for(const f of B.files)q("actual core leaf "+f.name,V.source_delta.some(x=>x.path===f.path&&x.after.sha===f.git_blob&&x.after.size===f.bytes)&&eq(H(T[f.name]),pin(f)));
q("binding actual sole parent",V.binding_meta.sha==="609b75c702577a8a72d9dfcb386b55a04fe3adf5"&&eq(V.binding_meta.parents.map(x=>x.sha),[B.source_commit]));
q("binding exactly two additive files",V.binding_delta.length===2&&V.binding_delta.every(x=>!x.before&&x.path.startsWith(B.prefix+"/binding/")));
q("contract current source and author",K.reviewed_source_commit===B.source_commit&&K.actual_source_tree===B.source_tree&&K.actual_source_subtree===B.source_subtree&&K.author==="Native117 /root/native117_retry"&&K.two_distinct_non_author_reviewers_required===true);
q("author final receipt identity",AR.source_commit===B.source_commit&&AR.binding_commit===V.binding_meta.sha&&AR.author_commit==="3c1ac91b4a398cfea65094666d4682765c25cb03"&&V.author_final_meta.sha==="696330082b21b6310499394368447e1be51da0ad");
q("author receipt reported current returned reproduction",AR.current_author_checks===501&&AR.current_returned_mjs_checks===501&&AR.checks_failed===0&&AR.native_processes===0&&AR.archive_requests===0&&AR.original_requests===0&&AR.original_parser_invocations===0);
q("prior control reused as mechanism history",BR.source_commit===D.baseline.source_commit&&BR.status==="PASS"&&BR.checks_failed===0&&BR.checks_passed===268&&BR.reviewer==="Root95 /root");
const apply=(s,frames,label)=>{for(const [i,f] of frames.entries()){const n=s.split(f.before).length-1;q(label+" frame "+(i+1)+" exact occurrences",n===f.count);s=s.split(f.before).join(f.after);}return s;};
q("receiver exact eight-frame derivative",D.receiver.frames.length===8&&D.receiver.frames.reduce((n,f)=>n+f.count,0)===17&&apply(T.baseline_receiver,D.receiver.frames,"receiver")===T["receive_originals.py"]);
q("workflow exact two-frame derivative",D.workflow.frames.length===2&&apply(T.baseline_workflow,D.workflow.frames,"workflow")===T["workflow_candidate.yml.txt"]);
q("receiver before/after full pins",eq(H(T.baseline_receiver),D.receiver.before)&&eq(H(T["receive_originals.py"]),D.receiver.after));
q("workflow before/after full pins",eq(H(T.baseline_workflow),D.workflow.before)&&eq(H(T["workflow_candidate.yml.txt"]),D.workflow.after));
q("literal 14690-byte validator",T["validate_originals.py"]===T.baseline_validator&&H(T.baseline_validator).bytes===14690&&eq(H(T.baseline_validator),D.literal.validator));
q("literal 5290-byte stage",T["NativeGate.stage.py.txt"]===T.baseline_stage&&H(T.baseline_stage).bytes===5290&&eq(H(T.baseline_stage),D.literal.native_stage)&&T.controller.includes(T.baseline_stage));
q("literal producer record serializer",T.controller.includes(D.literal.record_function.text)&&eq(H(D.literal.record_function.text),D.literal.record_function.pin)&&eq(D.literal.record_function,S.original_record_function));
function blocks(text){const ms=[...text.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)\b/gm)];return Object.fromEntries(ms.map((m,i)=>{let end=ms[i+1]?.index;if(end===undefined){end=text.indexOf('if __name__ == "__main__":',m.index);if(end>=0)end-=1;else end=text.length;}return[m[1],text.slice(m.index,end)];}));}
const oldBlocks=blocks(T.baseline_receiver),newBlocks=blocks(T["receive_originals.py"]);
q("all 26 callable names retained",Object.keys(newBlocks).length===26&&eq(Object.keys(newBlocks),Object.keys(oldBlocks))&&D.receiver.callable_ledger.length===26);
for(const x of D.receiver.callable_ledger){q("callable full pins "+x.name,eq(H(oldBlocks[x.name]),x.before)&&eq(H(newBlocks[x.name]),x.after));q("callable literal claim "+x.name,(oldBlocks[x.name]===newBlocks[x.name])===x.literal);}
q("22 callable bodies literal",D.receiver.callable_ledger.filter(x=>x.literal).length===22);
for(const [name,reference] of Object.entries(P.input_pins))q("plan complete input pin "+name,eq(H(T[name]),reference));
q("plan inactive six activation-only bindings",P.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
q("plan source parent and owner",P.prepared_input_parent===B.parent_commit&&P.last_known_inactive_parent===B.parent_commit&&P.owner==="Root95"&&P.source_author===K.author&&P.branch==="research/serotine95-affine-nine-consumers-r1-native-20261224");
q("exact 1/3/9/24 plan counts",P.group_count===1&&P.selected_module_count===3&&P.full_endpoint_count===9&&P.selected_member_count===24&&P.cases.length===1&&eq(P.module_order,C.providers.map(x=>x.module)));
q("case frozen whole bytes and scope",eq(H(T["cases/run-52362779322/CASE.json"]),P.cases[0].pin)&&eq(C.original_scope,J("cases/run-52362779322/ORIGINAL_SCOPE.json"))&&eq(C.original_scope_pin,H(T["cases/run-52362779322/ORIGINAL_SCOPE.json"])));
q("exact selected artifact metadata",eq(I.selected_artifact,V.artifact)&&J("ARTIFACT_METADATA.json").artifacts.some(x=>x.id===18077828936&&eq(x,V.artifact)));
q("actual native identity",eq(R.identity,{run_id:52362779322,job_id:161958734246,run_attempt:1,head:"f55a35168bfbb279f7096a4eaeec606f91d8d1d2"})&&eq(I.native_identity,R.identity)&&B.authority.artifact_id===18077828936);
q("case original run identity",C.original.run_id===R.identity.run_id&&C.original.job_id===R.identity.job_id&&C.original.run_attempt===R.identity.run_attempt&&C.original.head===R.identity.head&&C.original.artifact_id===V.artifact.id&&C.original.artifact_name===V.artifact.name);
q("saved native acceptance complete 354/0 3/9/9",R.transcript_valid===true&&R.full_cohort_native_acceptance===true&&R.checks_passed===354&&R.checks_failed===0&&R.native_stage_count===9&&R.accepted_module_count===3&&R.accepted_endpoint_count===9&&R.accepted_authority.length===3);
q("native result and acceptance whole origins",eq(H(T.native_result),pin(I.result_origin))&&eq(H(T.native_acceptance),pin(I.acceptance_origin))&&eq(A.accepted_authority,R.accepted_authority));
q("saved external intake closed once",A.original_requests===1&&A.wrapper_invocations===1&&A.generic_invocations===1&&A.original_closed===true&&A.parser_closed===true&&A.archive_requests===0&&A.receiving_complete===false);
q("pure native result process counters remain zero",["original_endpoint_requests","artifact_requests","opaque_body_reads","native_processes","accepted_proof_replays","ref_mutations"].every(k=>R[k]===0));
q("receiver one unspent archive distinct from closed parser",C.archive_latch.owner==="Root95"&&C.archive_latch.state==="UNREQUESTED0"&&C.archive_latch.requests===0&&C.archive_latch.maximum_requests===1&&C.original_terminal_latch===C.saved_parser_latch&&C.saved_parser_latch==="CLOSED_SPENT1"&&C.original_parser_entry_accounting.original_acquisitions===1&&C.original_parser_entry_accounting.wrapper_entries===1&&C.original_parser_entry_accounting.generic_validator_entries===1);
q("full accepted partition copied",eq(C.original_partition,R.partition)&&eq(C.original_accepted_records,R.accepted)&&C.full_cohort_acceptance_present===true&&["failed","incomplete_unaccepted","unattempted"].every(k=>C.original_partition[k].length===0));
q("all nine complete full/raw API maps copied",eq(F,R.full_type_inventory)&&F.new_module_count===3&&F.new_endpoint_count===9&&F.modules.length===3);
q("all nine original record bindings copied",eq(S.bindings,R.stage_record_bindings)&&S.bindings.length===9&&S.serialized_record_pins.length===9&&S.accepted_receipts.length===9);
q("whole 129 historical object set preserved",Object.keys(C.expected_old_objects).length===129&&eq(C.expected_old_objects,R.complete_expected_old_objects)&&eq(C.expected_old_objects,I.expected_old_objects)&&C.original_old_module_count===129&&U.provider_count===129&&U.ready_provider_count===129&&U.providers.length===129&&U.source_object_files===258&&U.accepted_module_rebuilds===0&&U.accepted_module_replays===0);
const available={};for(const u of U.providers){available[u.module]={source:pair(u.source),object:pair(u.object)};q("retained object "+u.module,eq(pair(u.object),C.expected_old_objects[u.module]));}
let known=0;const wanted=[...Object.values(C.shared_member_paths)],maps=Object.fromEntries(C.providers.map(p=>[p.module,p.source.sha256])),before=Object.fromEntries(C.providers.map(p=>[p.module,null]));
const serial=v=>JSON.stringify(sort(v),null,2)+"\n";
for(const [i,p] of C.providers.entries()){
 const a=R.accepted_authority[i],m=p.module,short=m.split(".").pop()+".lean.txt",st=T["cases/run-52362779322/sources/"+short],au=T["cases/run-52362779322/audits/"+short];
 q("provider current identity "+m,a.module===m&&p.original_target_index===i+1&&eq(p.accepted_record,a.accepted_record)&&eq(p.object,a.object)&&p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");
 q("provider exact source/audit "+m,eq(H(st),p.source)&&eq(H(au),p.audit)&&eq(p.source_authority,a.source_origin)&&eq(p.audit_authority,a.audit_origin));
 q("provider complete API "+m,eq(p.full_type,a.full_type_inventory)&&eq(p.endpoints,a.accepted_record.endpoints)&&eq(p.full_type.endpoints,p.endpoints)&&["full_public_types","raw_public_types","raw_expanded_types","argument_order"].every(k=>eq(Object.keys(p.full_type[k]).sort(),[...p.endpoints].sort())));
 const imports=st.split("\n").filter(x=>x.trim().startsWith("import ")).map(x=>x.trim().slice(7));
 q("provider exact direct imports "+m,eq(imports,p.imports)&&eq(imports,a.imports)&&eq(Object.keys(p.direct_dependency_pins).sort(),[...imports].sort()));
 for(const imp of imports)q("same accepted dependency "+m+" <- "+imp,eq(p.direct_dependency_pins[imp],available[imp]));
 q("provider stages all present "+m,p.saved_stage_records.length===3&&p.accepted_record.stage_receipts.length===3);
 const after={...before,[m]:p.object};
 for(const [j,kind]of["compile","replay","audit"].entries()){
  const stg=p.saved_stage_records[j],orig=a.original_stage_records[j],withoutName=Object.fromEntries(Object.entries(orig).filter(([k])=>k!=="name")),receipt=p.accepted_record.stage_receipts[j],name=String(i+1).padStart(2,"0")+"-"+kind,sp=H(serial(stg));
  q("stage complete ordinary record "+name,eq(stg,withoutName)&&orig.name===name&&stg.kind===kind&&stg.module===m);
  q("stage exact producer serialization "+name,sp.sha256===receipt.sha256&&eq(sp,pin(S.serialized_record_pins.find(x=>x.name===name))));
  q("stage success contract "+name,stg.status==="PASS"&&stg.returncode===0&&stg.failure===null&&!stg.warning_seen&&!stg.timed_out&&!stg.interrupted&&receipt.status==="PASS");
  q("stage whole source and same-object maps "+name,eq(stg.source_hashes_before,maps)&&eq(stg.source_hashes_after,maps)&&eq(stg.object_hashes_before,kind==="compile"?before:after)&&eq(stg.object_hashes_after,after));
  q("stage complete direct object map "+name,eq(stg.direct_dependency_bindings,Object.fromEntries(imports.map(x=>[x,available[x].object])))&&stg.dependency_context_sha256===C.dependency_context_sha256);
  known+=sp.bytes;
 }
 const ar=H(serial(p.accepted_record));q("accepted record exact serialization "+m,eq(ar,pin(S.serialized_accepted_record_pins.find(x=>x.module===m))));known+=ar.bytes+p.source.bytes+p.audit.bytes+p.object.bytes;
 for(const e of p.endpoints)q("allowed axioms "+e,Array.isArray(p.accepted_record.observed_axioms[e])&&p.accepted_record.observed_axioms[e].every(x=>["propext","Classical.choice","Quot.sound"].includes(x))&&new Set(p.accepted_record.observed_axioms[e]).size===p.accepted_record.observed_axioms[e].length);
 q("standalone no canonical promotion "+m,p.accepted_record.trace===null&&p.accepted_record.canonical_replay_key===null&&p.accepted_record.canonical_verifier_invoked===false&&p.accepted_record.ledger_written===false&&p.accepted_record.old_module_builds===0&&p.accepted_record.old_module_replays===0);
 const expected={source:"actual-target-files/"+m.replaceAll(".","/")+".lean",object:"actual-target-files/"+m.replaceAll(".","/")+".olean",audit:"original-target-inputs/"+m+"/audit.lean.txt",accepted_record:"accepted-modules/"+m+".json",compile_receipt:"stages/"+String(i+1).padStart(2,"0")+"-compile.json",replay_receipt:"stages/"+String(i+1).padStart(2,"0")+"-replay.json",audit_receipt:"stages/"+String(i+1).padStart(2,"0")+"-audit.json"};
 q("seven exact member paths "+m,eq(p.member_paths,expected));wanted.push(...Object.values(p.member_paths));available[m]={source:pair(p.source),object:p.object};Object.assign(before,after);
}
q("exact twenty-four distinct member paths",wanted.length===24&&new Set(wanted).size===24&&C.selected_member_count===24);
q("derived selected byte caps",known===5168353&&known+3*1048576===8314081&&C.limits.max_selected_total_bytes===8314081&&C.limits.max_object_bytes===Math.max(...C.providers.map(p=>p.object.bytes))&&C.limits.max_object_bytes===2969992);
q("exact ZIP and tar pins",C.original.zip_bytes===10523277&&C.original.zip_bytes===V.artifact.size_in_bytes&&"sha256:"+C.original.zip_sha256===V.artifact.digest&&C.original.tar_bytes===10555974&&C.original.tar_member===R.original_inner_bundle.member&&C.original.tar_sha256===R.original_inner_bundle.sha256&&C.original.tar_bytes===R.original_inner_bundle.bytes);
q("exact extraction size controls",C.limits.max_zip_bytes===C.original.zip_bytes&&C.limits.max_tar_gzip_bytes===C.original.tar_bytes&&C.limits.max_zip_uncompressed_bytes===C.original.tar_bytes&&C.limits.max_total_uncompressed_bytes===134217728&&C.limits.max_metadata_bytes===1048576&&C.limits.max_tar_members===4096&&C.limits.max_zip_members===32);
const src=T["receive_originals.py"],wf=T["workflow_candidate.yml.txt"],val=T["validate_originals.py"];
q("sole exact archive allowlist",src.includes("ORIGINAL_IDS = ((52362779322, 18077828936),)")&&!src.includes("actions/jobs/")&&!src.includes("/logs"));
q("persisted latch before sole archive transfer",src.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})')<src.indexOf('with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip"')&&src.split('with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip"').length===2&&P.automatic_retry===false);
q("review gate exact six-field allowance",src.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
q("two distinct non-author controls",src.includes('require(len(reviewers) == 2')&&src.includes('report["reviewer"] != "Native117 /root/native117_retry"')&&K.report_schema==="p196-one-bundle-upper-fourth-receiver-control-review-v1");
q("nine receipts formulas unchanged",src.split("3 * len(verified)").length===3&&src.includes('"original_stage_receipts": 9'));
q("bounded retained failure bytes and no ref mutation",src.includes('group[key] = pins(path.read_bytes())')&&src.includes('("git/blobs", "git/trees", "git/commits")')&&P.forbidden_ref_mutation===true&&eq(P.allowed_api_mutations,["git/blobs","git/trees","git/commits"]));
q("v2 descriptor and exact current batch schema",P.descriptor_schema==="p196-verified-original-modules-receiving-v2"&&P.batch_schema==="p196-verified-one-original-upper-fourth-bundle-batch-v1"&&src.includes('"canonical_keys": {module: None for module in verified}'));
q("literal validator preserves regular member, official stage and axiom requirements",val.includes('stage["object_hashes_before"] == (before if kind == "compile" else after)')&&val.includes('set(values) <= ALLOWED')&&val.includes('context["old_builds"] == context["old_replays"] == context["new_tool_builds"] == 0'));
q("workflow exact owner branch and current prefix",wf.includes("branches: ["+P.branch+"]")&&wf.includes(B.prefix+"/receive_originals.py receive")&&!wf.includes(D.baseline.prefix)&&eq(H(wf),P.workflow_pin)&&eq(H(wf),K.workflow_pin));
q("current forbidden workflows absent",P.forbidden_active_workflows.every(p=>!V.workflow_tree.tree.some(x=>".github/workflows/"+x.path===p))&&!V.workflow_tree.tree.some(x=>".github/workflows/"+x.path===P.workflow_path));
q("source package data-only and unchanged intake",P.native_processes===0&&P.accepted_proof_replays===0&&I.current_and_baseline_native_intake_literal===true&&eq(H(T.native_intake),pin(I.current_native_intake_origin))&&eq(pin(I.current_native_intake_origin),pin(I.baseline_native_intake_origin)));
q("current stage and code contract pins",eq(H(src),K.receiver_pin)&&eq(H(val),K.validator_pin)&&eq(H(T["RECEIVE_PLAN.json"]),K.prepared_plan_pin));
return out;
}
module.exports={check};