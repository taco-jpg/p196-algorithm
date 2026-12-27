function checkBinding(files,inputs,H,R){
 const checks=[];const c=(id,pass)=>checks.push({id,pass:!!pass});
 const eq=(a,b)=>R.stable(a)===R.stable(b);
 const core=JSON.parse(files["author/CORE_READBACK_RECEIPT.json"]),m=JSON.parse(files["author/INPUT_MANIFEST.json"]);
 const contract=JSON.parse(files["REVIEW_CONTRACT.json"]),ready=JSON.parse(files["READINESS.json"]),plan=JSON.parse(files["RECEIVE_PLAN.json"]);
 const delta=JSON.parse(files["author/BINDING_DELTA.json"]),receiver=JSON.parse(files["author/RECEIVER_DELTA.json"]),workflow=JSON.parse(files["author/WORKFLOW_DELTA.json"]);
 c("actual_source",core.source_commit==="92b631b115190544f79873c93784caa0ca68be52"&&core.metadata.sha===core.source_commit);
 c("actual_tree",core.metadata.tree.sha==="091dd7e1008cde156300935d2c3fa92d71ab11f8");
 c("actual_sole_parent",eq(core.metadata.parents.map(p=>p.sha),["0133894298e6165f844e899ff5c3d610ff136cc1"]));
 c("59_exact_additions",core.actual_delta.length===59&&core.actual_delta.every(d=>d.status==="added"&&d.before===null));
 c("59_whole_readbacks",core.complete_text_readbacks.length===59&&core.complete_text_readbacks.every(x=>eq(x.pin,H(inputs[x.path]))&&x.origin.commit===core.source_commit&&x.binding.entry.sha===x.pin.git_blob&&x.binding.entry.size===x.pin.bytes));
 c("exact_input_set",m.input_count===59&&eq(m.files.map(x=>x.path).sort(),Object.keys(inputs).sort()));
 c("all_input_hashes",m.files.every(x=>eq(x.pin,H(inputs[x.path]))));
 c("input_actual_origins",m.files.every(x=>x.origin.commit===core.source_commit&&x.origin.path.endsWith("/"+x.path)));
 c("original_contract_copy",files["author/core/REVIEW_CONTRACT.json"]===inputs["REVIEW_CONTRACT.json"]);
 c("original_readiness_copy",files["author/core/READINESS.json"]===inputs["READINESS.json"]);
 c("contract_bound_current_core",contract.reviewed_source_commit===core.source_commit);
 c("readiness_bound_current_core",ready.source_core===core.source_commit);
 c("no_current_review_inferred",ready.current_root_review===null&&ready.current_independent_review===null&&ready.activation_base===null);
 c("plan_unarmed",plan.status==="PREPARED_NOT_AUTHORIZED_TO_RUN"&&plan.activation_base===null&&plan.reviewed_source_commit===null&&plan.root_review===null&&plan.independent_review===null&&plan.prepared_plan_sha256===null);
 c("two_document_frames_only",eq(delta.frames.map(x=>x.path),["REVIEW_CONTRACT.json","READINESS.json"]));
 for(const x of delta.frames)c("binding_frame:"+x.path,x.before===inputs[x.path]&&x.after===files[x.path]&&eq(H(x.before),x.before_pin)&&eq(H(x.after),x.after_pin));
 for(const p of ["receive_originals.py","validate_originals.py","RECEIVE_PLAN.json","workflow_candidate.yml.txt"])c("unchanged:"+p,files[p]===inputs[p]);
 for(const [field,p]of [["receiver_pin","receive_originals.py"],["validator_pin","validate_originals.py"],["workflow_pin","workflow_candidate.yml.txt"],["prepared_plan_pin","RECEIVE_PLAN.json"]])c("contract_pin:"+field,eq(contract[field],H(files[p])));
 let forward=inputs["baseline/receive_three.py"],inverse=files["receive_originals.py"],unique=true;
 for(const x of receiver.frames){unique=unique&&forward.split(x.before).length===2;forward=forward.replace(x.before,x.after);}
 for(const x of [...receiver.frames].reverse()){unique=unique&&inverse.split(x.after).length===2;inverse=inverse.replace(x.after,x.before);}
 c("receiver_frame_uniqueness",unique);
 c("receiver_complete_forward",forward===files["receive_originals.py"]);
 c("receiver_complete_inverse",inverse===inputs["baseline/receive_three.py"]);
 c("workflow_exact_before_after",workflow.before===inputs["baseline/workflow_candidate.yml.txt"]&&workflow.after===files["workflow_candidate.yml.txt"]);
 c("workflow_hashes",eq(workflow.before_pin,H(workflow.before))&&eq(workflow.after_pin,H(workflow.after)));
 c("author_no_execution",ready.original_downloads===0&&ready.original_payload_reads===0&&ready.python_execution===false&&ready.native_execution===false&&ready.ref_changes===0);
 c("no_future_carrier_claim",ready.opaque_git_carriers_received===false&&delta.current_reviews===null&&delta.activation===null);
 return {schema:"p196-receiver-current-binding-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
