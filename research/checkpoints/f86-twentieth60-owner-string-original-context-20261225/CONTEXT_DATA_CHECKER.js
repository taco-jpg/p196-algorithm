function verifyOwnerRetryContext(files,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),J=n=>JSON.parse(files[n]),eq=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint;
 const pin=(s,p)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>p[k]===undefined||fp(s)[k]===p[k]);
 const c=J("CURRENT_ORIGINAL_CONTEXT.json"),old=J("prior/CURRENT_ORIGINAL_CONTEXT.json"),t=J("ROOT_INPUT_TEMPLATE.json"),ot=J("prior/ROOT_INPUT_TEMPLATE.json"),p=J("reference/gate_pins.json"),a=J("ORIGINAL_API_CONTRACT.json"),d=J("CONTEXT_DELTA.json");
 ck("candidate is exact current disabled retry",c.candidate.commit==="6df583ad3548a45796991732f3b35757f27d2851"&&c.candidate.packet_tree==="fb58d3f973fccb95ef6502c3085cdaede5f1f0d0");
 ck("current route and root",c.branch===p.proposed_branch&&c.workflow===p.proposed_workflow&&c.candidate_root===c.candidate.root&&c.candidate_root.endsWith("f86-twentieth60-owner-string-native-20261225"));
 ck("scope60 one one three",eq(c.scope,{accepted_inputs:60,new_modules:1,new_endpoints:1,native_stages:3}));
 for(const key of ["scope","limits","toolchain","stem","prefix","bootstrap","target","endpoint","closure","expected_graph","expected_snapshot","accepted_imports_sha256","accepted_import_count","expected_restore_source_mode","expected_restore_object_mode","runtime","runtime_manifest_identity","runtime_records_sha256","runtime_symlink_mode_absence_paths","runtime_root","compiler","checker","flags","allowed_axioms","stage_order","paths","compact_decoder","actual","export_omission_expectation","current_original_api"])ck("unchanged semantic interface "+key,eq(c[key],old[key]));
 ck("full17 14 five",c.endpoint.explicit_arguments===17&&c.endpoint.proof_premises===14&&c.endpoint.conclusion_implications===5);
 ck("current source and supplier authorities unchanged",eq(c.authority.current_source_review,old.authority.current_source_review)&&eq(c.authority.supplier_native_admission,old.authority.supplier_native_admission)&&c.authority.root_source_authentication===old.authority.root_source_authentication);
 ck("supplier300 consumer1200 separate",c.authority.supplier_native_admission.supplier_limits.cpu_seconds===300&&c.authority.supplier_native_admission.supplier_limits.wall_seconds===300&&c.limits.cpu_seconds===1200&&c.limits.wall_seconds===1200&&eq(c.limits,a.consumer_limits)&&eq(a.supplier_limits,c.authority.supplier_native_admission.supplier_limits));
 ck("current controls pending not historical5598",c.authority.current_control_review===null&&t.actual.control_review_binding===null&&t.control_review_commit===null&&t.required_saved_originals.current_control_review===null&&t.required_current_resolution.final_control===null);
 ck("current activation and originals pending",c.authority.activation===null&&Object.values(c.actual).every(x=>x===null)&&Object.values(t.actual).every(x=>x===null));
 const claim=J("ACTUAL_NATIVE_CLAIM.json");ck("whole current claim identity",eq(c.authority.native_task_snapshot,claim));
 ck("fresh actual task fence1",claim.task.taskId==="p196-r64-fourteen-three-nine-seven-twentieth-owner-string-native-60-1-1"&&claim.task.fence===1&&claim.task.owner==="bowen"&&claim.task.agentNumber===64&&claim.task.updatedAt===1798390544654&&claim.task.expiresAt===1798391444654);
 ck("gate task joined",p.native_task===claim.task.taskId&&p.native_task_fence===1&&p.enabled===false);
 for(const[n,pinData]of Object.entries(c.reference_bindings)){ck("whole current reference "+n,pin(files["reference/"+n],pinData));ck("frozen gate file-map join "+n,n==="gate_pins.json"||p.files[n]===pinData.sha256);}
 ck("all12 reference records",Object.keys(c.reference_bindings).length===12&&eq(c.reference_bindings,t.known_reference_bindings));
 for(const spec of d.operations){
  const before=J(spec.before_file),after=J(spec.file);let f=JSON.parse(JSON.stringify(before)),b=JSON.parse(JSON.stringify(after));
  for(const g of spec.groups){ck(spec.file+" exact before "+g.path[0],eq(f[g.path[0]],g.before));f[g.path[0]]=g.after;}
  for(const g of [...spec.groups].reverse()){ck(spec.file+" exact after "+g.path[0],eq(b[g.path[0]],g.after));b[g.path[0]]=g.before;}
  ck(spec.file+" forward whole bytes",JSON.stringify(f,null,2)+"\n"===files[spec.file]);
  ck(spec.file+" inverse whole bytes",JSON.stringify(b,null,2)+"\n"===files[spec.before_file]);
  ck(spec.file+" complete pins",pin(files[spec.file],spec.after)&&pin(files[spec.before_file],spec.before));
 }
 ck("unchanged corrected verifier21751",pin(files["VERIFY_TWENTIETH60_ORIGINAL.js"],a.verifier)&&fp(files["VERIFY_TWENTIETH60_ORIGINAL.js"]).bytes===21751&&fp(files["VERIFY_TWENTIETH60_ORIGINAL.js"]).sha256==="0ad11b6bf4459c50c8478d4b62f863a8936da8e606799fc788ffbfbefdb2295e");
 ck("unchanged codec14038",pin(files["COMPACT_PROJECTION_CODEC.js"],a.codec)&&fp(files["COMPACT_PROJECTION_CODEC.js"]).bytes===14038);
 ck("all3 codec exports required",eq(a.codec.required_exports,["decodeCompactProjection","compactBase64Decode","compactUTF8"]));
 ck("hash helpers exact",pin(files["HASH_HELPERS.js"],a.hash_helpers));
 const code=files["reference/run_gate.py"],work=files["reference/WORKFLOW.yml"],v=files["VERIFY_TWENTIETH60_ORIGINAL.js"];
 ck("native receipt schema remains Twentieth",code.includes("SCHEMA = 'p196-r64-fourteen-three-nine-seven-twentieth-native-v1'")&&v.includes('"p196-r64-fourteen-three-nine-seven-twentieth-native-v1-receipt"'));
 ck("export schema remains Twentieth",work.includes("p196-r64-fourteen-three-nine-seven-twentieth-evidence-export-v1")&&v.includes("p196-r64-fourteen-three-nine-seven-twentieth-evidence-export-v1"));
 ck("original verifier producer schema patch remains exactly2",J("VERIFIER_SCHEMA_DELTA.json").groups?.length===2||J("VERIFIER_SCHEMA_DELTA.json").operations?.length===2);
 const prior=c.provenance.prior_Twentieth_first_attempt,bound=J("PRIOR_FAILURE_BOUNDARY.json");
 ck("old failure body exact",eq(prior.actual_boundary,bound));
 ck("old run and head exact",bound.head==="22ff53f6992dae33eda88b7e3ac0d47267895346"&&bound.run_id===52139994827&&bound.job_id===161226459283);
 ck("old original slots separately closed",prior.LOG===1&&prior.ART===0&&prior.decoder_invocations===1&&prior.success_verifier_invocations===0&&prior.original_slots_closed===true&&prior.old_route_never_reused===true);
 ck("fresh invocation counters all0",Object.values(c.provenance.current_Twentieth_invocations).every(x=>x===0)&&Object.values(a.current_Twentieth_invocations).every(x=>x===0));
 ck("Case original provenance unchanged",eq(c.provenance.prior_Case_invocation_history,old.provenance.prior_Case_invocation_history));
 ck("existing genuine21751 code review preserved",c.provenance.prior_genuine_code_context_review.commit==="4fe4dd238cbec22a5e9e0d561f9394338c5fb8e7"&&c.provenance.prior_genuine_code_context_review.retry_context_review_not_inferred===true);
 ck("old review not current approval",J("prior/CURRENT_CONTROL_REVIEW.json").candidate.commit===old.candidate.commit&&c.authority.current_control_review===null);
 ck("no new accepted object",a.actual_new_head===null&&a.actual_new_run===null&&a.actual_new_object===null&&c.actual.new_object===null);
 const failed=C.filter(x=>!x.pass);return{schema:1,status:failed.length?"FAIL_RETRY_ORIGINAL_CONTEXT_DATA":"PASS_RETRY_ORIGINAL_CONTEXT_DATA_PENDING_CURRENT_CONTROLS",check_count:C.length,failed_count:failed.length,failed,checks:C,verifier_invocations:0,decoder_invocations:0,native_processes:0,original_provider_requests:0,historical_suites_rerun:false};
}
