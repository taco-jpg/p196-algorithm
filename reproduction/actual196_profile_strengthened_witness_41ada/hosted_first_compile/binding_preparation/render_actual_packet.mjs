export function renderActualPacket(I,H,bytes) {
  const clone=x=>JSON.parse(JSON.stringify(x)), dump=x=>JSON.stringify(x,null,2)+"\n";
  let checks=0;const need=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const original=I.original, data=I.stage1, files=clone(data.files), tokens={}, edits=[];
  const parse=p=>JSON.parse(files[p]), record=(path)=>({path,sha256:H(files[path]),bytes:bytes(files[path])});
  function render(template,output,values) {
    const before=original[template];let text=before;
    for(const [token,value]of Object.entries(values)) {
      const count=text.split(token).length-1;need(count===1,"Exact token occurrence: "+template+":"+token);
      need(typeof value==="string"&&(/^[0-9a-f]{64}$/.test(value)||/^[1-9][0-9]*$/.test(value)),"Typed actual token");
      text=text.replace(token,value);tokens[token]=value;edits.push({template,output,token,actual_value:value,occurrences:1});
    }
    need(!text.includes("__JOINT_"),"Every executable token bound");
    let inverse=text;for(const e of edits.filter(x=>x.output===output).reverse()){
      need(inverse.split(e.actual_value).length-1===1,"Unambiguous exact inverse: "+output);
      inverse=inverse.replace(e.actual_value,e.token);
    }
    need(inverse===before,"Executable inverse exactly restores reviewed template");
    files[output]=text;
  }
  const inputsSHA=H(files["compile_source/harness/execution_inputs.json"]);
  render("templates/compile_new_module.py.template","compile_source/harness/compile_new_module.py",{"__JOINT_EXECUTION_INPUTS_SHA256__":inputsSHA});
  const contract=parse("compile_source/first_compile_contract.unbound.json");
  Object.assign(contract,{status:"BOUND_ACTUAL_JOINT_FIRST_COMPILE",harness_sha256:H(files["compile_source/harness/compile_new_module.py"]),execution_inputs_sha256:inputsSHA,inventory_sha256:H(files["compile_source/harness/import_inventory.json"]),endpoint_plan_sha256:H(files["compile_source/harness/endpoint_plan.json"]),protected_paths:data.requirements.required_paths,actual_dependency_binding_sha256:H(files["dependency_binding.json"])});
  files["compile_source/first_compile_contract.json"]=dump(contract);
  render("templates/restore_inputs.py.template","restore_inputs.py",{"__JOINT_REQUIREMENTS_SHA256__":H(files["requirements.json"]),"__JOINT_PROTECTED_PATH_COUNT__":String(data.requirements.required_paths),"__JOINT_DISTINCT_PAYLOAD_COUNT__":String(data.requirements.distinct_payloads)});
  render("templates/install_new_source.py.template","install_new_source.py",{"__JOINT_COMPILE_CONTRACT_SHA256__":H(files["compile_source/first_compile_contract.json"])});
  const plan=parse("plan.unbound.json");
  const compilePaths=JSON.parse(original["binding_contract.json"]).future_compile_source_exact_paths;
  Object.assign(plan,{schema:"p196-profile-strengthened-witness-hosted-first-compile-plan-v1",status:"BOUND_ACTUAL_JOINT_FIRST_COMPILE_PENDING_ACTIVATION",harness_sha256:contract.harness_sha256,execution_inputs_sha256:inputsSHA,inventory_sha256:contract.inventory_sha256,endpoint_plan_sha256:contract.endpoint_plan_sha256,compile_contract_sha256:H(files["compile_source/first_compile_contract.json"]),compile_source_files:compilePaths.map(path=>({path,sha256:H(files["compile_source/"+path]),bytes:bytes(files["compile_source/"+path])})),requirements_sha256:H(files["requirements.json"]),restorer_sha256:H(files["restore_inputs.py"]),installer_sha256:H(files["install_new_source.py"]),acceptance_contracts_sha256:H(files["acceptance_contracts.json"]),dependency_binding_sha256:H(files["dependency_binding.json"]),currently_accepted_dependencies:82,pending_dependencies:0,protected_paths:data.requirements.required_paths,distinct_payloads:data.requirements.distinct_payloads,unresolved:["The concrete actual-binding packet requires Root's independent review and one explicit activation child before any restoration or compiler call.","The new Joint source is uncompiled. Any genuine successful object still requires its separate first same-object official replay and one fresh imported endpoint audit."]});
  files["plan.json"]=dump(plan);
  render("templates/run_first_compile.py.template","run_first_compile.py",{"__JOINT_HOSTED_PLAN_SHA256__":H(files["plan.json"]),"__JOINT_PROTECTED_PATH_COUNT__":String(data.requirements.required_paths)});
  need(files["require_actual_dependencies.py"]===original["require_actual_dependencies.py"],"Actual-dependency guard unchanged");
  need(files["workflow.yml.draft"]===original["workflow.yml.draft"],"Workflow unchanged");
  need(files["helpers/download_bootstrap_artifacts.py"]===original["helpers/download_bootstrap_artifacts.py"]&&files["helpers/restore_runtime_portable.py"]===original["helpers/restore_runtime_portable.py"],"Transfer helpers unchanged");
  need(files["compile_source/ProfileStrengthenedWitness.lean.txt"]===original["compile_source/ProfileStrengthenedWitness.lean.txt"],"Joint theorem source unchanged");
  const changed=Object.keys(original).filter(path=>files[path]!==original[path]);
  need(JSON.stringify(changed)===JSON.stringify(["acceptance_contracts.json"]),"Only prior actual-contract metadata changed");
  need(files["history/actual_binding_0001/acceptance_contracts.unbound.json"]===original["acceptance_contracts.json"],"Original contract preserved exactly");
  files["binding_preparation/prepare_actual_binding.mjs"]=I.stage1Program;
  files["binding_preparation/render_actual_packet.mjs"]=I.stage2Program;
  files["binding_preparation/locator_preparation_attempt_0001.json"]=dump(I.locatorAttempt);
  files["binding_preparation/root_unbound_source_review.json"]=I.unboundRootReview;
  files["binding_preparation/z_actual_acceptance_review.json"]=I.zReview;
  files["binding_preparation/route_actual_acceptance_review.json"]=I.routeReview;
  const bindingReadback={schema:"p196-joint-actual-binding-metadata-readback-v1",status:"PASS_SOURCE_METADATA_BINDING_PENDING_INDEPENDENT_EXECUTION_REVIEW",original_inert_commit:"c6a58921182f9f71b1c369bcadd65ed8dc453bc5",independently_reviewed_inert_child:"8c9095d7b02e19745359c5e24e89eb4cc42f46d1",source_sha256:plan.source_sha256,module:plan.module,endpoint:plan.endpoints[0],accepted_dependency_modules:82,target_closure:83,protected_paths:plan.protected_paths,distinct_payloads:plan.distinct_payloads,original_819_paths_preserved:true,all_16_original_cutoff_unknown_entries_preserved:true,original_cutoff_unknown_classification_preserved:true,original_82_module_graph_preserved:true,all_80_originally_accepted_pairs_unchanged:true,all_24_actual_evidence_copies_bound:true,shared_path_conflicts:0,shared_module_conflicts:0,unresolved_locator_count:0,metadata_checks:data.checks+checks,raw_primary_bindings:Object.fromEntries(["z","route","cutoff"].map(g=>[g,data.binding.groups[g].primary])),program_sha256:H(I.stage1Program),render_program_sha256:H(I.stage2Program),actual_dependency_binding_sha256:plan.dependency_binding_sha256,requirements_sha256:plan.requirements_sha256,inventory_sha256:plan.inventory_sha256,endpoint_plan_sha256:plan.endpoint_plan_sha256,execution_inputs_sha256:plan.execution_inputs_sha256,harness_sha256:plan.harness_sha256,plan_sha256:H(files["plan.json"]),coordinator_sha256:H(files["run_first_compile.py"]),workflow_sha256:plan.workflow_sha256,compiler_calls:0,checker_calls:0,guard_calls:0,restorations:0,artifact_downloads:0,artifact_scans:0,controls:0,native_queries:0,refs_changed:0,new_target_object:null,full_kernel_acceptance:false};
  files["binding_preparation/actual_binding_readback.json"]=dump(bindingReadback);
  files["binding_preparation/rendering_derivation.json"]=dump({schema:"p196-joint-exact-typed-token-rendering-v1",status:"EXACT_FORWARD_AND_INVERSE_METADATA_PASS",original_inert_commit:bindingReadback.original_inert_commit,reviewed_parent:bindingReadback.independently_reviewed_inert_child,tokens,edits,all_executable_inverses_exact:true,guard_source_unchanged:true,workflow_and_transfer_helpers_unchanged:true,original_source_files:85,original_contract_snapshot:"history/actual_binding_0001/acceptance_contracts.unbound.json",updated_prior_path:"acceptance_contracts.json",updated_prior_contract_original_sha256:H(original["acceptance_contracts.json"]),updated_prior_contract_bound_sha256:H(files["acceptance_contracts.json"]),compile_source_files:plan.compile_source_files,compiler_calls:0,checker_calls:0,guard_calls:0});
  files["README.bound.md"]="# Joint actual dependency binding\n\nThis immutable source packet binds the original accepted Z 1/8, Route 1/4 and Cutoff 1/8 evidence. The Joint module remains uncompiled. Root must independently review this concrete packet and attach one activation child before runtime restoration or compilation.\n\nThe imported graph is exactly 82 accepted modules; adding the new target gives 83 modules. All 80 previously accepted pairs remain byte-identical. The genuine Z object is preserved and the Route placeholder is filled with its original 52,368-byte accepted object. The complete restoration union contains "+plan.protected_paths+" protected paths and "+plan.distinct_payloads+" distinct payloads, including all original 819 paths, all 16 Cutoff interruption records and 24 exact raw evidence copies. Original Cutoff history retains UNKNOWN_NO_TERMINAL_RECEIPT_OBSERVED.\n\nThe source guard, transfer helpers, workflow and mathematical source are unchanged. Four executable files are rendered only from the previously reviewed typed tokens; every inverse is recorded. All original inert files remain exact except acceptance_contracts.json, whose exact prior bytes are retained under history/actual_binding_0001. New proof evidence is copied byte-for-byte; no proof, control, artifact scan, restoration or guard was executed to prepare this packet.\n\nThe sole future compile command remains the reviewed 60-second first attempt with 8 GiB, one Lean thread, stack 262144 and warningAsError. A genuine successful compile would remain COMPILED_ONLY_OFFICIAL_PENDING until the separate first same-object replay and one imported endpoint audit.\n";
  const manifest={schema:"p196-hosted-joint-source-manifest-v1",status:"SOURCE_BOUND_PENDING_ROOT_EXECUTION_REVIEW_AND_ACTIVATION",module:plan.module,module_count:1,endpoint_count:1,accepted_dependencies:82,target_closure:83,files:Object.keys(files).sort().map(record),compiler_calls:0,checker_calls:0,guard_calls:0,controls:0,native_queries:0,new_target_compiled:false};
  files["source_manifest.json"]=dump(manifest);
  return {files,plan,contract,tokens,edits,readback:bindingReadback,manifest,checks};
}
