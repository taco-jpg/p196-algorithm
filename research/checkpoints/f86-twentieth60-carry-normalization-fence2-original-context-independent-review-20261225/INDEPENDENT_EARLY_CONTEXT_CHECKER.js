function exactJsonDelta(beforeText,afterText,operations,H){
 const before=JSON.parse(beforeText),after=JSON.parse(afterText);
 const copy=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>H.canon(a)===H.canon(b);
 const get=(o,p)=>p.reduce((v,k)=>v[k],o);
 const set=(o,p,v)=>{let q=o;for(const k of p.slice(0,-1))q=q[k];q[p.at(-1)]=copy(v);};
 const forward=copy(before),reverse=copy(after),checks=[];
 for(let i=0;i<operations.length;i++){const x=operations[i];checks.push({id:"forward."+i,pass:same(get(forward,x.path),x.before)});set(forward,x.path,x.after);}
 for(let i=operations.length-1;i>=0;i--){const x=operations[i];checks.push({id:"inverse."+i,pass:same(get(reverse,x.path),x.after)});set(reverse,x.path,x.before);}
 checks.push({id:"whole_forward",pass:JSON.stringify(forward,null,2)+"\n"===afterText},{id:"whole_inverse",pass:JSON.stringify(reverse,null,2)+"\n"===beforeText});
 return checks;
}

function checkCarryFence2EarlyContext(files,H) {
 const J=p=>JSON.parse(files[p]),eq=(a,b)=>H.canon(a)===H.canon(b),C=[],c=(id,p)=>C.push({id,pass:p===true});
 const E=J("current/CURRENT_ORIGINAL_CONTEXT.json"),T=J("current/ROOT_INPUT_TEMPLATE.json"),old=J("prior/CURRENT_ORIGINAL_CONTEXT.json"),oldT=J("prior/ROOT_INPUT_TEMPLATE.json"),D=J("current/EARLY_FENCE2_CONTEXT_DELTA.json");
 const claim=J("current/ACTUAL_NATIVE_CLAIM.json"),recovery=J("authority/ACTUAL_FENCE2_LEASE_RECOVERY.json"),P=J("gate/gate_pins.json"),raw=J("current/RAW_COMMIT"),tree=J("current/RAW_PACKET"),gate=J("gate/RAW_COMMIT"),gt=J("gate/RAW_PACKET");
 const fp=(s,p)=>{const q=H.fingerprint(s);return["bytes","sha256","git_blob_sha1","mode"].every(k=>q[k]===p[k]);};
 c("early.raw",raw.sha==="335299ec8533569ef5fa7e256b740574f64d0050"&&raw.tree.sha==="13135e74089f389b5b1c886f541283cb613c6b21"&&raw.parents.length===1&&raw.parents[0].sha==="db8f43476a5c442ed4f64a6059612773d3f4586b");
 c("gate.raw",gate.sha==="0ac4b8889e94f25d60f96bdb06614e717ec0a3a8"&&gate.tree.sha===E.candidate.whole_tree&&gt.sha===E.candidate.packet_tree);
 c("early.packet",tree.sha==="e1ea7953abe23dbcc33299008cae0b461c17e336"&&tree.truncated===false&&tree.tree.filter(x=>x.type==="blob").length===9);
 for(const row of tree.tree.filter(x=>x.type==="blob")){const p=H.fingerprint(files["current/"+row.path]);c("early.whole."+row.path,p.bytes===row.size&&p.git_blob_sha1===row.sha&&p.mode===row.mode);}
 c("inverse.groups",D.groups.length===2&&D.groups[0].operations.length===19&&D.groups[1].operations.length===16);
 for(const g of D.groups){const before=g.file==="CURRENT_ORIGINAL_CONTEXT.json"?files["prior/CURRENT_ORIGINAL_CONTEXT.json"]:files["prior/ROOT_INPUT_TEMPLATE.json"],after=files["current/"+g.file];c("inverse.before_pin."+g.file,fp(before,g.before));c("inverse.after_pin."+g.file,fp(after,g.after));c("inverse.defined_paths."+g.file,g.operations.every(x=>x.before_exists===true&&x.after_exists===true));for(const r of exactJsonDelta(before,after,g.operations,H))C.push({id:"inverse."+g.file+"."+r.id,pass:r.pass});}
 c("candidate.exact",E.candidate.commit===gate.sha&&E.candidate.packet_tree===gt.sha&&E.candidate.root===old.candidate.root&&E.candidate_root===old.candidate_root);
 c("claim.actual_recovery",fp(files["authority/ACTUAL_FENCE2_LEASE_RECOVERY.json"],claim.source)&&eq(claim.task,recovery.native_claim));
 c("claim.current_task_fence2",claim.task.taskId===old.authority.native_task_snapshot.task.taskId&&claim.task.fence===2&&claim.task.agentNumber===64&&claim.task.owner==="bowen"&&claim.task.status==="active"&&claim.task.resultEventId===null);
 c("claim.context_pins",eq(E.authority.native_task_snapshot,claim)&&P.native_task===claim.task.taskId&&P.native_task_fence===2&&P.enabled===false);
 c("claim.historical_f1",old.authority.native_task_snapshot.task.fence===1&&E.provenance.historical_fence1_context.review.commit==="73966591540613a2ba29af707d0ced79616d0a02"&&E.provenance.historical_fence1_context.readback.commit==="1403fac4ae00b890b8faef541cf335867ad98b1e"&&E.provenance.historical_fence1_context.fence1_activated===false);
 c("claim.current_recovery_provenance",E.provenance.current_fence_recovery.commit==="0723c07d9de5148267687575bc32adbdc40f8fcd"&&eq(E.provenance.current_fence_recovery.task,claim.task));
 const keys=["schema","scope","limits","toolchain","stem","prefix","bootstrap","target","endpoint","closure","expected_graph","expected_snapshot","accepted_imports_sha256","accepted_import_count","expected_restore_source_mode","expected_restore_object_mode","runtime","runtime_manifest_identity","runtime_records_sha256","runtime_symlink_mode_absence_paths","runtime_root","compiler","checker","flags","allowed_axioms","stage_order","paths","compact_decoder","actual","export_omission_expectation","current_original_api","branch","workflow"];
 for(const k of keys)c("unchanged."+k,eq(E[k],old[k]));
 for(const k of ["current_source_review","root_source_authentication","supplier_native_admission","activation"])c("unchanged.authority."+k,eq(E.authority[k],old.authority[k]));
 for(const k of Object.keys(old.provenance))c("unchanged.history."+k,eq(E.provenance[k],old.provenance[k]));
 const changed=Object.keys(E.reference_bindings).filter(k=>!eq(E.reference_bindings[k],old.reference_bindings[k]));
 c("reference.exact_three_changes",eq(changed,["gate_pins.json","CONTROL_REVIEW_REQUIREMENTS.json","run_gate.py"])&&eq(D.changed_reference_paths,changed));
 c("reference.template_matches",eq(T.known_reference_bindings,E.reference_bindings));
 for(const [path,p]of Object.entries(E.reference_bindings)){const row=gt.tree.find(x=>x.type==="blob"&&x.sha===p.git_blob_sha1&&x.size===p.bytes&&x.mode===p.mode);c("reference.current_gate."+path,!!row);if(changed.includes(path))c("reference.changed_whole."+path,fp(files["gate/"+path],p));else c("reference.unchanged_pin."+path,eq(p,old.reference_bindings[path]));}
 const ctl=files["gate/run_gate.py"],oldctl=files["prior/run_gate.py"];
 c("controller.sole_fence_literal",oldctl.split("NATIVE_FENCE = 1\n").length===2&&oldctl.replace("NATIVE_FENCE = 1\n","NATIVE_FENCE = 2\n")===ctl);
 c("controls.explicit_pending",E.authority.current_control_review===null&&T.control_review_commit===null&&T.actual.control_review_binding===null&&T.required_current_resolution.final_control===null);
 c("actual.still_null",Object.values(E.actual).every(x=>x===null)&&Object.values(T.actual).every(x=>x===null));
 c("counters.still_zero",Object.values(E.provenance.current_Twentieth_invocations).every(x=>x===0));
 c("supplier_consumer_unchanged",E.limits.cpu_seconds===1200&&E.limits.wall_seconds===1200&&E.authority.supplier_native_admission.supplier_limits.cpu_seconds===300);
 const failed=C.filter(x=>!x.pass);
 return {schema:1,status:failed.length?"FAIL_BOUNDED_FENCE2_EARLY_CONTEXT":"PASS_BOUNDED_FENCE2_EARLY_CONTEXT_CONTROLS_PENDING",candidate:E.candidate,context:{commit:raw.sha,tree:raw.tree.sha,packet_tree:tree.sha},check_count:C.length,failed_count:failed.length,failed,checks:C,execution:{bounded_DATA:1,historical_suites:0,controller:0,original_verifier:0,compact_decoder:0,provider_originals:0,native:0},approval:false,qualification:"Early exact authority/context transfer only. Current genuine controls and final frozen context remain necessary; no standalone final approval."};
}
