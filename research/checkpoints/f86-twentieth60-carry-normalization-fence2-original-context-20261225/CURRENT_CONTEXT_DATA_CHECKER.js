function contextDiff(a,b,path=[]){if(JSON.stringify(a)===JSON.stringify(b))return[];if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)&&JSON.stringify(Object.keys(a))===JSON.stringify(Object.keys(b))){const out=[];for(const k of new Set([...Object.keys(a),...Object.keys(b)])){const ae=Object.prototype.hasOwnProperty.call(a,k),be=Object.prototype.hasOwnProperty.call(b,k);if(ae&&be)out.push(...contextDiff(a[k],b[k],path.concat(k)));else out.push({path:path.concat(k),before_exists:ae,after_exists:be,...(ae?{before:a[k]}:{}),...(be?{after:b[k]}:{})});}return out;}return[{path,before_exists:true,after_exists:true,before:a,after:b}];}
function applyContextOps(value,ops,inverse=false){const out=JSON.parse(JSON.stringify(value));for(const op of inverse?[...ops].reverse():ops){let t=out;for(const k of op.path.slice(0,-1))t=t[k];const k=op.path[op.path.length-1],exists=inverse?op.before_exists:op.after_exists,v=inverse?op.before:op.after;if(exists)t[k]=JSON.parse(JSON.stringify(v));else delete t[k];}return out;}

function verifyTwentiethCarryFence2Context(files,H){
 const checks=[];const ck=(id,pass,detail=null)=>checks.push({id,pass:pass===true,detail});
 const J=x=>JSON.stringify(x,null,2)+"\n",eq=(a,b)=>H.canon(a)===H.canon(b),pj=p=>JSON.parse(files[p]);
 const c=pj("CURRENT_ORIGINAL_CONTEXT.json"),t=pj("ROOT_INPUT_TEMPLATE.json");
 const old=pj("history/fence1_context/CURRENT_ORIGINAL_CONTEXT.json"),ot=pj("history/fence1_context/ROOT_INPUT_TEMPLATE.json");
 const delta=pj("CONTEXT_TRANSFER_DELTA.json"),claim=pj("ACTUAL_NATIVE_CLAIM.json"),recovery=pj("FROZEN_FENCE2_LEASE_RECOVERY.json");
 const pins=pj("reference/gate_pins.json"),req=pj("reference/CONTROL_REVIEW_REQUIREMENTS.json"),producer=pj("CURRENT_PRODUCER_BINDINGS.json"),api=pj("ORIGINAL_API_CONTRACT.json");
 const review=pj("CURRENT_CONTROL_REVIEW.json"),identity=pj("CONTROL_REVIEW_IDENTITY.json"),graft=pj("GRAFT_PROVENANCE.json");
 ck("fence2.actual-claim",eq(claim.task,recovery.native_claim));
 ck("fence2.task",claim.task.taskId==="p196-r64-fourteen-three-nine-seven-twentieth-carry-normalization-native-60-1-1");
 ck("fence2.owner",claim.task.agentNumber===64&&claim.task.owner==="bowen");
 ck("fence2.strict-current-fence",claim.task.fence===2&&pins.native_task_fence===2);
 ck("fence2.context-claim",eq(c.authority.native_task_snapshot,claim));
 ck("fence2.api-claim",eq(api.current_retry.task,claim.task));
 ck("fence2.issuance-exact",files["NATIVE_CLAIM_ISSUANCE.json"]===files["FROZEN_FENCE2_LEASE_RECOVERY.json"]);
 ck("candidate.exact",eq(c.candidate,delta.current_gate)&&eq(c.candidate,t.required_current_resolution.candidate)&&eq(c.candidate,producer.candidate));
 ck("candidate.root",c.candidate_root===c.candidate.root);
 ck("references.exactly-twelve",Object.keys(c.reference_bindings).length===12);
 for(const [p,v]of Object.entries(c.reference_bindings)){
  ck("reference.current."+p,eq(H.fingerprint(files["reference/"+p]),v));
  ck("reference.template."+p,eq(t.known_reference_bindings[p],v));
  if(!["gate_pins.json","CONTROL_REVIEW_REQUIREMENTS.json","run_gate.py"].includes(p))ck("reference.unchanged."+p,eq(v,old.reference_bindings[p]));
 }
 const oldCode=files["history/fence1_context/reference/run_gate.py"],code=files["reference/run_gate.py"];
 ck("controller.only-fence-line",oldCode.split("NATIVE_FENCE = 1\n").length===2&&code===oldCode.replace("NATIVE_FENCE = 1\n","NATIVE_FENCE = 2\n"));
 ck("controller.whole-inverse",code.replace("NATIVE_FENCE = 2\n","NATIVE_FENCE = 1\n")===oldCode);
 ck("controller.producer",eq(H.fingerprint(code),Object.fromEntries(["bytes","sha256","git_blob_sha1","mode"].map(k=>[k,producer.current_native_producer[k]]))));
 for(const key of ["scope","branch","workflow","limits","toolchain","stem","prefix","bootstrap","target","endpoint","closure","expected_graph","expected_snapshot","accepted_imports_sha256","accepted_import_count","expected_restore_source_mode","expected_restore_object_mode","runtime","runtime_manifest_identity","runtime_records_sha256","runtime_symlink_mode_absence_paths","runtime_root","compiler","checker","flags","allowed_axioms","stage_order","paths","compact_decoder","actual","export_omission_expectation","preparation_candidate","current_original_api"]){
  ck("context.unchanged."+key,eq(c[key],old[key]));
 }
 for(const key of ["current_source_review","root_source_authentication","supplier_native_admission","activation"])ck("authority.unchanged."+key,eq(c.authority[key],old.authority[key]));
 for(const key of ["prior_Case_invocation_history","current_Twentieth_invocations","actual_original_fields_remain_null","prior_Twentieth_first_attempt","prior_genuine_code_context_review","prior_Twentieth_owner_string_attempt"])ck("provenance.unchanged."+key,eq(c.provenance[key],old.provenance[key]));
 ck("history.fence1-context-preserved",c.provenance.historical_fence1_context.commit===delta.baseline.commit&&c.provenance.historical_fence1_context.fence1_activated===false);
 const hr=pj("history/fence1_context/GENUINE_ORIGINAL_CONTEXT_REVIEW.json"),hb=H.fingerprint(files["history/fence1_context/GENUINE_ORIGINAL_CONTEXT_REVIEW.json"]);
 ck("history.genuine-context-fingerprint",hb.sha256==="0ac04c7e5c136b0549040411758e105ffee1e043cd5068849b7ffbf82ec6c174"&&hb.bytes===49238);
 ck("history.genuine-readback-fingerprint",H.fingerprint(files["history/fence1_context/GENUINE_ORIGINAL_CONTEXT_READBACK.json"]).sha256==="f78129a42ab3e59d9dbc2993c4fad6f678da4d13e739fdd34588fd5f6bde399c");
 for(const g of delta.groups){
  const before=files[g.baseline_file],after=files[g.file];
  ck("inverse.before."+g.file,eq(H.fingerprint(before),g.before));
  ck("inverse.after."+g.file,eq(H.fingerprint(after),g.after));
  ck("inverse.forward."+g.file,J(applyContextOps(JSON.parse(before),g.operations))===after);
  ck("inverse.reverse."+g.file,J(applyContextOps(JSON.parse(after),g.operations,true))===before);
 }
 ck("control.current-status",review.status===req.required_status);
 ck("control.current-candidate",review.candidate_commit===c.candidate.commit&&review.candidate.commit===c.candidate.commit&&review.candidate.root===c.candidate.root&&review.candidate.packet_tree===c.candidate.packet_tree);
 const rc=review.current_claim.task??review.current_claim;
 ck("control.current-claim",eq(rc,claim.task));
 ck("control.current-code-map",eq(review.approved_code_sha256,pins.code_sha256));
 ck("control.immutable-count",review.immutable_approval_count===4126);
 ck("control.current-file-count",review.current_file_count===4128&&review.pin_count===4127&&review.code_hash_count===11);
 ck("control.whole-fingerprint",eq(H.fingerprint(files["CURRENT_CONTROL_REVIEW.json"]),Object.fromEntries(["bytes","sha256","git_blob_sha1","mode"].map(k=>[k,identity[k]]))));
 ck("control.context",eq(c.authority.current_control_review,delta.current_control));
 ck("control.template",t.control_review_commit===identity.commit&&t.actual.control_review_binding.review_commit===identity.commit&&t.required_current_resolution.final_control.commit===identity.commit);
 ck("control.producer",eq(producer.current_control_review,c.authority.current_control_review));
 ck("control.api",eq(api.current_genuine_control_review,c.authority.current_control_review));
 ck("control.no-native-inference",review.enabled===false&&review.native_acceptance===false&&review.new_object===null);
 ck("context.current-review-pending",producer.current_original_context_review===null);
 ck("context.activation-null",c.authority.activation===null&&Object.values(c.actual).every(v=>v===null));
 ck("originals.zero",Object.values(c.provenance.current_Twentieth_invocations).every(v=>v===0));
 ck("resource.consumer1200",c.limits.cpu_seconds===1200&&c.limits.wall_seconds===1200&&c.limits.memory_bytes===8589934592&&c.limits.cpus===1&&c.limits.stack_bytes===67108864);
 ck("resource.supplier300",api.supplier_limits.cpu_seconds===300&&api.supplier_limits.wall_seconds===300&&api.consumer_limits.cpu_seconds===1200&&api.consumer_limits.wall_seconds===1200);
 ck("scope60-1-1-3",c.scope.accepted_inputs===60&&c.scope.new_modules===1&&c.scope.new_endpoints===1&&c.scope.native_stages===3);
 ck("verifier.exact",H.fingerprint(files["VERIFY_TWENTIETH60_ORIGINAL.js"]).bytes===21751&&H.fingerprint(files["VERIFY_TWENTIETH60_ORIGINAL.js"]).sha256==="0ad11b6bf4459c50c8478d4b62f863a8936da8e606799fc788ffbfbefdb2295e");
 ck("codec.exact",H.fingerprint(files["COMPACT_PROJECTION_CODEC.js"]).bytes===14038&&H.fingerprint(files["COMPACT_PROJECTION_CODEC.js"]).sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf");
 ck("workflow.exact",H.fingerprint(files["reference/WORKFLOW.yml"]).sha256==="e8a0e26f7a1650a2610767bc28b679774586b953a05760fdb85aac6d0c1c175d");
 ck("gate.pending-context",pins.enabled===false&&pins.status==="DISABLED_PENDING_CURRENT_CARRY_FENCE2_CONTROL_AND_CONTEXT_REVIEW");
 ck("gate.readback",pj("CURRENT_GATE_SOURCE_READBACK.json").candidate.commit===c.candidate.commit&&pj("CURRENT_GATE_SOURCE_READBACK.json").packet_tree.all_modes_sizes_blobs_match===true);
 ck("producer.native-schema",producer.current_native_producer.schema==="p196-r64-fourteen-three-nine-seven-twentieth-native-v1-receipt");
 ck("producer.export-schema",producer.current_export_producer.schema==="p196-r64-fourteen-three-nine-seven-twentieth-evidence-export-v1");
 ck("execution.zero",Object.values(producer.execution).every(v=>v===0)&&Object.values(producer.new_actual_fields).every(v=>v===null));
 const failed=checks.filter(x=>!x.pass);
 return {schema:1,status:failed.length?"FAIL_CURRENT_FENCE2_CONTEXT_DATA":"PASS_CURRENT_FENCE2_CONTEXT_DATA",check_count:checks.length,failed_count:failed.length,failed,checks,current_fence:2,current_gate:c.candidate,current_control:identity.commit,source_code_changed:false,verifier_executed:false,codec_executed:false,controller_executed:false,native_executed:false,original_acquisitions:0,historical_suites_reexecuted:0};
}
