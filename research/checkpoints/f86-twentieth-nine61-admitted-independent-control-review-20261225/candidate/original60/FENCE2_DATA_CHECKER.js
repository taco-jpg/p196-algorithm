function verifyTwentiethCarryFence2(input,H){
 const {files,rows}=input,{fingerprint:fp,canon}=H,checks=[],check=(id,pass)=>checks.push({id,pass:!!pass}),same=(a,b)=>canon(a)===canon(b),J=x=>JSON.stringify(x,null,2)+"\n",parse=p=>JSON.parse(files[p]);
 const P=parse("gate_pins.json"),oldP=parse("history/carry_fence1/gate_pins.json"),req=parse("CONTROL_REVIEW_REQUIREMENTS.json"),claim=parse("ACTUAL_NATIVE_CLAIM.json"),recovery=parse("FROZEN_FENCE2_LEASE_RECOVERY.json"),A=parse("FENCE2_AUTHORITY_AMENDMENT.json"),D=parse("FENCE2_CONTROLLER_DELTA.json"),cfg=parse("FENCE2_CONFIG_DELTA.json"),priorReview=parse("history/carry_fence1/GENUINE_CONTROL_REVIEW.json");
 const oldCode=files["history/carry_fence1/run_gate.py"],code=files["run_gate.py"],op=D.operations[0];
 check("single_strict_code_delta",D.operations.length===1&&op.before==="NATIVE_FENCE = 1\n"&&op.after==="NATIVE_FENCE = 2\n"&&oldCode.split(op.before).length===2&&code.split(op.after).length===2);
 check("whole_controller_forward",oldCode.replace(op.before,op.after)===code);check("whole_controller_inverse",code.replace(op.after,op.before)===oldCode);
 check("controller.before_pin",same(fp(oldCode),Object.fromEntries(Object.entries(D.baseline).filter(([k])=>["bytes","sha256","git_blob_sha1","mode"].includes(k)))));
 check("controller.after_pin",same(fp(code),Object.fromEntries(Object.entries(D.current).filter(([k])=>["bytes","sha256","git_blob_sha1","mode"].includes(k)))));
 const full=parse("CONTROLLER_DELTA.json"),oldFull=parse("history/carry_fence1/CONTROLLER_DELTA.json");check("full_delta_previous_seven_exact",full.operations.length===8&&same(full.operations.slice(0,7),oldFull.operations)&&same(full.baseline,oldFull.baseline));
 check("recovery.whole",fp(files["FROZEN_FENCE2_LEASE_RECOVERY.json"]).sha256==="ef7c4fe1c5e3972956e4e25913a49d9587233b1b462e51dea862e219f55ced43");
 check("recovery.exact_claim",same(claim.task,recovery.native_claim)&&same(claim.task,A.actual_recovery.claim));
 check("recovery.role",claim.task.taskId===P.native_task&&claim.task.agentNumber===64&&claim.task.owner==="bowen"&&claim.task.fence===2&&claim.task.status==="active"&&claim.task.resultEventId===null&&claim.task.expiresAt-claim.task.updatedAt===900000);
 check("strict_fence2_all_operative",P.native_task_fence===2&&req.current_claim.fence===2&&same(req.current_claim,claim.task)&&same(parse("CURRENT_GATE_STATUS.json").claim,claim.task)&&same(parse("ORIGINAL_INPUT_API_CONTRACT.json").current_retry.task,claim.task));
 check("strict_guards_unchanged",code.includes('type(claim.get("fence")) is int and claim["fence"] == NATIVE_FENCE')&&code.includes('type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == NATIVE_FENCE'));
 check("historical_fence1_retained",oldP.native_task_fence===1&&parse("history/carry_fence1/ACTUAL_NATIVE_CLAIM.json").task.fence===1&&priorReview.current_claim.fence===1);
 check("historical_review_identity",fp(files["history/carry_fence1/GENUINE_CONTROL_REVIEW.json"]).sha256==="b62dcbd09e5f3f5e52eca439632cda993362106be32ccf6ef23b42abda4e074e"&&priorReview.candidate_commit==="3f715c1dc4ce4347cd5e105fd10e567e8ffda078");
 check("historical_review_readback_identity",fp(files["history/carry_fence1/GENUINE_CONTROL_READBACK.json"]).sha256==="3c3cef3be70aaf681747f3feea9394e8bea50b41ad26d170d230669796ec6512");

 for(const k of cfg.pin_projection.unchanged_fields)check("pins.unchanged:"+k,same(P[k],oldP[k]));
 check("current_inactive",P.enabled===false&&P.activation_blockers.length===3&&A.enabled===false&&A.current_control_approval===null&&A.current_original_context_approval===null);
 check("maps.counts",rows.length===4128&&Object.keys(P.files).length===4127&&req.current_file_count===4128&&req.pin_count===4127&&req.immutable_approval_count===4126&&Object.keys(P.code_sha256).length===11);
 check("code_hash_current",P.code_sha256["run_gate.py"]===fp(code).sha256&&req.approved_code_sha256["run_gate.py"]===fp(code).sha256);
 check("other_ten_code_hashes",same(Object.fromEntries(Object.entries(P.code_sha256).filter(([k])=>k!=="run_gate.py")),Object.fromEntries(Object.entries(oldP.code_sha256).filter(([k])=>k!=="run_gate.py"))));
 const modified=new Set(A.modified_baseline_paths);check("all_unchanged_baseline_pin_hashes",Object.entries(oldP.files).every(([p,sha])=>modified.has(p)||P.files[p]===sha));
 check("all_new_paths_declared",Object.keys(P.files).filter(p=>!Object.hasOwn(oldP.files,p)).sort().join("\n")===A.added_paths.slice().sort().join("\n"));
 for(const op of cfg.operations){check("config.archived_whole:"+op.file,same(fp(files[op.before_file]),op.before));if(op.after)check("config.current_whole:"+op.file,same(fp(files[op.file]),op.after));}
 let restored=JSON.parse(files["gate_pins.json"]);for(const p of cfg.pin_projection.added_files)delete restored.files[p];for(const p of cfg.pin_projection.modified_baseline_files)restored.files[p]=oldP.files[p];for(const k of ["status","native_task_fence","activation_blockers"])restored[k]=oldP[k];restored.code_sha256["run_gate.py"]=oldP.code_sha256["run_gate.py"];
 check("complete_gate_pin_inverse",J(restored)===files["history/carry_fence1/gate_pins.json"]);
 const rowBy=Object.fromEntries(rows.map(r=>[r.path,r]));check("complete_actual_path_set",rows.length===new Set(rows.map(r=>r.path)).size&&rows.every(r=>r.mode==="100644")&&Object.keys(P.files).every(p=>!!rowBy[p])&&!!rowBy["gate_pins.json"]);
 check("whole_used_current_map_bindings",Object.entries(files).filter(([p])=>p!=="gate_pins.json"&&Object.hasOwn(P.files,p)).every(([p,t])=>fp(t).sha256===P.files[p]));
 const nb=parse("NATIVE_UNIT_BOUNDARY.json"),unit=code.slice(code.indexOf(nb.start_marker),code.indexOf(nb.following_marker));check("native3921_unchanged",unit.length>0&&fp(unit).bytes===3921&&fp(unit).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 check("workflow_exact",fp(files["WORKFLOW.yml"]).sha256==="e8a0e26f7a1650a2610767bc28b679774586b953a05760fdb85aac6d0c1c175d");
 check("resources_exact",same(P.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864})&&same(req.limits,P.limits));
 check("source_audit_verifier_codec_pin_unchanged",P.targets[0].source_sha256==="ff303be5544132dcfad4c4790f727fcf390584402a8f8d2ac2c93ee8c1cb7e8f"&&P.targets[0].audit_sha256==="d1c5a147b608a85e424a5db154395d82575ce002f9496a282ad2c07627179f6e"&&same(P.targets,oldP.targets)&&same(parse("ORIGINAL_INPUT_API_CONTRACT.json").verifier,parse("history/carry_fence1/ORIGINAL_INPUT_API_CONTRACT.json").verifier)&&same(parse("ORIGINAL_INPUT_API_CONTRACT.json").codec,parse("history/carry_fence1/ORIGINAL_INPUT_API_CONTRACT.json").codec));
 check("current_data_selection",req.author_data_recipe==="FENCE2_DATA_INPUT_RECIPE.json"&&req.author_data_entrypoint==="verifyTwentiethCarryFence2({files,rows},H)"&&A.historical_CARRY_DATA_files_are_not_current_fence2_reports===true);
 check("no_actual_new_execution",A.actual_new_head===null&&A.actual_new_run===null&&A.actual_new_object===null&&Object.values(A.execution).every(x=>x===0));
 const failed=checks.filter(x=>!x.pass);return{schema:1,status:failed.length?"FAIL_CURRENT_FENCE2_AUTHORITY_DATA":"PASS_CURRENT_FENCE2_AUTHORITY_DATA_INACTIVE",check_count:checks.length,failed_count:failed.length,failed,checks,current_fence:2,scope:{accepted_inputs:60,new_modules:1,new_endpoints:1,native_stages:3},current_counts:{files:4128,pins:4127,immutable:4126,code:11},native_acceptance:false,current_independent_control_approval:false,execution:{controller:0,Lean:0,native:0,verifier:0,codec:0,original_provider:0,ref:0}};
}
