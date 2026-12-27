function checkReceiverFiles(I,H){
 const out=[],c=(name,pass)=>out.push({name,pass:!!pass}),eq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 for(const [p,f]of Object.entries(I.files)){c("whole_file_pin:"+p,eq(H(f.content),f.pin));const o=f.origin;c("actual_tree_bound_path:"+p,o.commit===I.source_commit&&o.entry.sha===f.pin.git_blob&&o.entry.size===f.pin.bytes&&o.parents[0].tree===I.metadata.core.tree.sha&&o.parents.slice(0,-1).every((n,i)=>n.entry.sha===o.parents[i+1].tree));}
 c("actual_source_sole_parent",I.metadata.core.sha===I.source_commit&&I.metadata.core.parents.length===1&&I.metadata.core.parents[0].sha===I.metadata.parent.sha);
 c("exact59_source_additions",I.metadata.core_delta.length===59&&I.metadata.core_delta.every(x=>x.status==="added"&&x.path.startsWith(I.prefix+"/")));
 c("full59_inventory",Object.keys(I.files).length===59&&I.metadata.core_delta.every(x=>I.files[x.path.slice(I.prefix.length+1)]?.pin.git_blob===x.after.sha));
 const p=JSON.parse(I.files["RECEIVE_PLAN.json"].content),q=JSON.parse(I.files["REVIEW_CONTRACT.json"].content),w=I.files["workflow_candidate.yml.txt"];
 c("unarmed_plan",p.status==="PREPARED_NOT_AUTHORIZED_TO_RUN"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>p[k]===null));
 c("exact4_7_61_scope",p.group_count===4&&p.selected_module_count===7&&p.selected_member_count===61&&p.cases.length===4);
 c("current_code_contract_pins",eq(q.receiver_pin,H(I.files["receive_originals.py"].content))&&eq(q.validator_pin,H(I.files["validate_originals.py"].content))&&eq(q.workflow_pin,H(w.content))&&eq(q.prepared_plan_pin,H(I.files["RECEIVE_PLAN.json"].content)));
 c("plan_workflow_identity",eq(p.workflow_pin,H(w.content)));
 c("distinct_nonauthor_contract",q.two_distinct_non_author_reviewers_required===true&&q.author==="Incoming / incoming_repair_gate"&&q.report_schema==="p196-four-bundle-seven-receiver-control-review-v1");
 c("frozen_one_shot_policy",p.original_download_limit===4&&p.per_original_download_limit===1&&p.automatic_retry===false&&p.forbidden_ref_mutation===true&&p.native_processes===0&&p.accepted_proof_replays===0);
 c("exact_owned_branch",p.repository==="taco-jpg/p196-algorithm"&&p.branch==="research/serotine95-affine-nine-consumers-r1-native-20261224");
 c("eight_workflow_exclusions",p.forbidden_active_workflows.length===8&&JSON.stringify(p.forbidden_active_workflows)===JSON.stringify(q.forbidden_active_workflows));
 c("reviewer_path_correction_preserved",I.reviewer_intake_correction.candidate_files_changed===false);
 c("no_review_execution_or_originals",["python_executions","receiver_executions","original_payload_requests","original_terminal_reads","accepted_proof_replays","workflow_ref_actions"].every(k=>I.qualification[k]===0));
 return out;
}
