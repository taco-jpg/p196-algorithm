function validateStrengthenedCopyOriginal(decoded, expected, core, actualReview, hash, byteLength) {
 const checks=[];
 const need=(ok,name)=>{if(!ok)throw Error(name);checks.push(name)};
 const canonical=v=>JSON.stringify(v===null||typeof v!=="object"?v:Array.isArray(v)?v.map(x=>JSON.parse(canonical(x))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(canonical(v[k]))])));
 const same=(a,b,name)=>need(canonical(a)===canonical(b),name);
 const f=decoded.files,read=role=>JSON.parse(f[role].utf8);
 need(decoded.status==="PASS_EXACT_RAW_DIAGNOSTIC_BYTES_ONLY"&&decoded.records.length===15&&Object.keys(f).length===13,"Exact original protocol custody");
 for(const role of ["hosted_failure","assembly_failure"])need(decoded.records.find(r=>r.role===role)?.status==="ABSENT_FROM_THIS_EXECUTION","Original absent failure role "+role);
 for(const [role,file] of Object.entries(f)){need(hash(file.utf8)===file.sha256&&byteLength(file.utf8)===file.bytes,"Original body "+role);}
 const hosted=read("hosted_result"),inv=read("hosted_invocation"),context=read("hosted_context");
 const complete=read("assembly_completed"),copy=read("copy_readback"),id=read("gate_identity"),enabled=read("enabled_source_inventory"),ops=read("operations_context");
 const provider={attempt:1,parent:"86b4a9004025776d1f7feb68a4b7967b335667ac",run:51796773147,source:"20708055d6a52d1fe541250c5ac05962a2607e59"};
 same(hosted.provider,provider,"Original hosted provider");same(context.provider,provider,"Original preflight provider");
 need(inv.status==="PROCESS_TERMINAL"&&inv.returncode===0&&inv.timed_out===false&&inv.assembler_spawn_attempts===1&&inv.assembler_process_started===1,"One actual successful assembler process");
 need(inv.memory_limit_bytes===6442450944&&inv.timeout_seconds===420,"Original process caps");
 need(inv.log.sha256===f.assembly_log.sha256&&inv.log.bytes===f.assembly_log.bytes,"Original process log linkage");
 const packageRoot="/home/runner/work/p196-algorithm/p196-algorithm/reproduction/actual196_direct36_strengthened_profile_41ada/runtime_assembly_bound_joint_51787225792/package";
 const carrierRoot=packageRoot.slice(0,-7)+"carrier_root";
 need(inv.command.length===10&&inv.command[1]==="-I"&&inv.command[2]==="-B"&&inv.command[3]===packageRoot+"/assemble_runtime_gate.py"&&inv.command[4]==="--package"&&inv.command[5]===packageRoot&&inv.command[6]==="--carrier-root"&&inv.command[7]===carrierRoot&&inv.command[8]==="--execution-review-sha256"&&inv.command[9]===actualReview.sha256,"Exact reviewed original command");
 const planHash=hash(expected.planText),runnerHash=hash(expected.runnerText);
 for(const [name,obj]of [["hosted",hosted],["context",context],["complete",complete],["copy",copy],["started",read("assembly_started")],["copy_started",read("copy_started")]]){
  need(obj.plan_sha256===planHash,name+" exact plan");
  if("runner_sha256"in obj)need(obj.runner_sha256===runnerHash,name+" exact runner");
  for(const k of ["adapter_calls","compiler_calls","compile_calls","checker_calls","control_calls","proof_replays","solver_calls","native_queries","network_calls","git_writes"]){if(k in obj)need(obj[k]===0,name+" zero "+k);}
 }
 need(hosted.status==="PASS_ORIGINAL_METADATA_COPY_PRESERVED_ROOT_REVIEW_PENDING"&&hosted.metadata_copy_calls_observed===1&&hosted.assembly_execution_review_sha256===actualReview.sha256,"Original hosted copy result");
 need(complete.status==="ACTUAL_METADATA_COPY_COMPLETE_FINAL_NATIVE_PACKET_REVIEW_PENDING"&&complete.metadata_guard_copy_invocations===1&&complete.source_files===374&&complete.source_groups===50&&complete.native_query===null&&complete.native_operations_templates_activated===false,"Actual complete metadata-only scope");
 need(copy.status==="PASS_ACTUAL_PROFILE_STRENGTHENED_COPY_READBACK"&&copy.metadata_guard_copy_invocations===1&&copy.all_bound_bytes_equal===true&&copy.full_original_histories_preserved===true&&copy.actual_native_emission_asserted===false&&copy.native_activation===false,"Original actual copy readback");
 same(copy.identity,id,"Exact copied identity");
 need(id.status==="PASS_BOUND_PROFILE_STRENGTHENED_FOUR_FAMILIES"&&id.modules===5&&id.endpoints===29&&id.logical_module_union===83&&id.source_payload_count===105&&id.copied_file_count===111,"Five actual proofs and copied scope");
 need(id.same_original_DFA_Rc_Z_Y_raw_and_cutoff===true&&id.necessary_projections_only===true&&id.actual_native_emission_asserted===false&&id.predicted_accounting.status==="PREDICTED_UNTIL_ORIGINAL_NATIVE_EMISSION","Same-witness semantics and predicted-only accounting");
 same(id.inherited_separate_proof_groups,["incoming_profile_gate","anchored_successor_gate","reachable_cutoff_gate","inactive_tail_gate","inactive_profile_gate","reverse_profile_gate"],"All six inherited groups retained");
 const generated=expected.generated;
 need(f.runtime_pin.sha256===generated.pin.sha256&&f.runtime_pin.bytes===generated.pin.bytes,"Actual runtime pin matches precommitted bytes");
 const wantSources=new Map(core.files.map(r=>[r.path,{path:r.path,bytes:r.bytes,sha256:r.sha256}]));
 for(const k of ["guard","binding","driver"])wantSources.set(generated[k].path,generated[k]);
 for(const r of expected.manifest.payloads){need(!wantSources.has(r.path),"New evidence path "+r.path);wantSources.set(r.path,r);}
 wantSources.set(generated.runtime_manifest.path,generated.runtime_manifest);
 const sourceRows=[...wantSources.values()].sort((a,b)=>a.path.localeCompare(b.path));
 const sorted=x=>[...x].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 same(sorted(enabled.files),sorted(sourceRows),"Exact actual full enabled inventory");
 same(sorted(copy.source_files),sorted(sourceRows),"Actual source copy matches enabled inventory");
 need(sourceRows.length===374&&enabled.unchanged_canonical_files===265&&enabled.new_runtime_evidence_files===106&&enabled.source_groups===50,"Exact 268 plus evidence minus three replacements");
 const copied=[...expected.manifest.payloads,generated.guard,
  {...generated.binding,path:"dfa196_search/profile_strengthened_proof/bound_constructor_binding.json"},
  {...generated.driver,path:"dfa196_search/profile_strengthened_proof/bound_constructor_driver.py.txt"},
  generated.runtime_manifest,{path:"profile_strengthened_gate_identity.json",bytes:f.gate_identity.bytes,sha256:f.gate_identity.sha256},
  {...generated.pin,path:"profile_strengthened_gate_pin.json"}];
 same(sorted(copy.copied_files),sorted(copied),"Exact 111 copied payload descriptors");
 const expectedInputs={};
 for(const r of expected.carrierInventory)expectedInputs[carrierRoot+"/"+r.path]={bytes:r.bytes,sha256:r.sha256};
 for(const r of Object.values(expected.plan.references))expectedInputs[packageRoot+"/"+r.path]={bytes:r.bytes,sha256:r.sha256};
 expectedInputs[packageRoot+"/assembly_plan.json"]={bytes:byteLength(expected.planText),sha256:planHash};
 expectedInputs[packageRoot+"/assemble_runtime_gate.py"]={bytes:byteLength(expected.runnerText),sha256:runnerHash};
 expectedInputs[packageRoot+"/independent_execution_review.json"]={bytes:actualReview.bytes,sha256:actualReview.sha256};
 need(Object.keys(expectedInputs).length===315,"303 carriers plus 12 exact assembly inputs");
 same(copy.original_inputs_unchanged,expectedInputs,"All exact original assembly inputs unchanged");
 for(const [key,role]of [["original_completion","assembly_completed"],["original_copy_readback","copy_readback"],["original_operations_context","operations_context"]])same(hosted[key],{bytes:f[role].bytes,sha256:f[role].sha256},"Hosted original body linkage "+role);
 need(ops.schema==="p196-strengthened-native-operations-context-v1"&&ops.status==="BOUND_ACTUAL_FIVE_PROOFS_CONTROLS_AND_COPY"&&ops.source_files===374&&ops.source_groups===50&&ops.native_dispatch_requires_original_preparation===true,"Actual continuation context remains preparation-gated");
 for(const [key,role,path]of [["copy_readback","copy_readback","strengthened_binding/readback.json"],["gate_identity","gate_identity","strengthened_binding/identity.json"]])same(ops[key],{bytes:f[role].bytes,path,sha256:f[role].sha256},"Context original body "+role);
 same(ops.runtime_manifest,generated.runtime_manifest,"Context precommitted manifest");
 same(ops.evidence_files,[...expected.manifest.payloads,generated.runtime_manifest],"Context exact original evidence");
 for(const k of ["guard","binding","driver"])same(ops.enabled_sources[generated[k].path],generated[k],"Context enabled "+k);
 same(ops.primary_sha256,id.primary_sha256,"Context genuine primary identities");
 need(id.integration_review.sha256===expected.plan.integration_review.sha256,"Original accepted integration");
 const deriv=read("source_derivation");
 need(deriv.all_inverses_exact===true&&deriv.binding_only_new_pin===true&&deriv.driver.length===3&&deriv.guard.length===7,"Only accepted three/seven source transformations");
 return {schema:"p196-strengthened-original-metadata-copy-custody-validation-v1",status:"PASS_ORIGINAL_METADATA_COPY_CUSTODY_ROOT_ACCEPTANCE_PENDING",checks:checks.length,check_labels:checks,original_run:51796773147,original_job:160130491100,original_attempt:1,source_commit:provider.source,source_files:374,source_groups:50,copied_files:111,original_inputs:315,metadata_copy_invocations_observed:1,decoder_invocations:1,artifact_downloads:0,archive_scans:0,proof_calls:0,control_calls:0,native_queries:0,Root_final_acceptance:null,P196:"UNRESOLVED"};
}
