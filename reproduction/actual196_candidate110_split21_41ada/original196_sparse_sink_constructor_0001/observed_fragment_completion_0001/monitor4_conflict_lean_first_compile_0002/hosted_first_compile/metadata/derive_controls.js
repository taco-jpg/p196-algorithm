function buildMonitor4SecondCompileControls(config, donorRaws, authorityRaws, donorManifest, describe) {
  const clone=x=>JSON.parse(JSON.stringify(x)), pretty=x=>JSON.stringify(x,null,2)+"\n";
  const oldPlan=config.old_plan, current={}, edits={}, pinsByOldSha={}, filePins={};
  const originalSourcePath="prepared_source/Original196MonitorProductCompletionConflict0001.lean";
  const sourcePath="prepared_source/"+config.name+".lean";
  const manifestPins=Object.fromEntries(donorManifest.files.map(x=>[x.path,{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}]));
  function addPin(before,after){pinsByOldSha[before.sha256]=after;}
  addPin(oldPlan.source,config.source);
  addPin(oldPlan.Root_source_API,config.Root_source_API);
  addPin(oldPlan.independent_source_API,config.independent_source_API);
  const stringPairs=config.string_replacements;
  function replaceStrings(value){
    let result=value;
    for(const [before,after]of stringPairs)result=result.split(before).join(after);
    for(const[beforeSha,after]of Object.entries(pinsByOldSha)){
      result=result.split(beforeSha).join(after.sha256);
      const beforePin=Object.values(manifestPins).find(p=>p.sha256===beforeSha)||[oldPlan.source,oldPlan.Root_source_API,oldPlan.independent_source_API].find(p=>p.sha256===beforeSha);
      if(beforePin?.git_blob)result=result.split(beforePin.git_blob).join(after.git_blob);
    }
    return result;
  }
  function transform(value,key){
    if(typeof value==="string")return replaceStrings(value);
    if(typeof value==="number")return value===oldPlan.source.bytes&&["source_bytes","source_byte_cap"].includes(key)?config.source.bytes:value;
    if(Array.isArray(value))return value.map(x=>transform(x,""));
    if(!value||typeof value!=="object")return value;
    if(value.commit===oldPlan.Root_source_API.commit&&value.git_blob===oldPlan.Root_source_API.git_blob&&value.selectors)return clone(config.Root_source_API);
    if(value.commit===oldPlan.independent_source_API.commit&&value.git_blob===oldPlan.independent_source_API.git_blob&&value.selectors)return clone(config.independent_source_API);
    const out={};
    for(const[k,v]of Object.entries(value))out[replaceStrings(k)]=transform(v,k);
    if(typeof value.sha256==="string"&&pinsByOldSha[value.sha256]){
      const pin=pinsByOldSha[value.sha256];
      for(const k of ["bytes","sha256","git_blob"])if(Object.prototype.hasOwnProperty.call(value,k))out[k]=pin[k];
    }
    return out;
  }
  function save(path,raw){
    current[path]=raw;filePins[path]=describe(raw);
    if(manifestPins[path])addPin(manifestPins[path],filePins[path]);
    return raw;
  }
  function json(path,custom){
    let value=transform(JSON.parse(donorRaws[path]),"");
    if(custom)value=custom(value);
    return save(path,pretty(value));
  }
  function program(path){
    let raw=donorRaws[path]; const operations=[];
    const pairs=path==="transport/observe_saved_original.js"?[]:[...stringPairs];
    for(const[beforeSha,after]of Object.entries(pinsByOldSha)){
      if(beforeSha!==after.sha256)pairs.push([beforeSha,after.sha256]);
      const beforePin=Object.values(manifestPins).find(p=>p.sha256===beforeSha)||[oldPlan.source,oldPlan.Root_source_API,oldPlan.independent_source_API].find(p=>p.sha256===beforeSha);
      if(beforePin?.git_blob&&beforePin.git_blob!==after.git_blob)pairs.push([beforePin.git_blob,after.git_blob]);
    }
    pairs.push([String(oldPlan.source.bytes),String(config.source.bytes)]);
    if(path==="restore_inputs.py"){
      const indexBefore=manifestPins["checkout_payload_index.json"].bytes,indexAfter=filePins["checkout_payload_index.json"].bytes;
      pairs.push(["CHECKOUT_INDEX_BYTES = "+indexBefore,"CHECKOUT_INDEX_BYTES = "+indexAfter]);
    }
    for(const[from,to]of pairs){
      if(from===to||!raw.includes(from))continue;
      const positions=[];let at=0;while((at=raw.indexOf(from,at))>=0){positions.push(at);at+=from.length;}
      const before=describe(raw);raw=raw.split(from).join(to);
      operations.push({operation:"replace_all_exact_literal",from,to,occurrences:positions.length,before_utf16_positions:positions,before,after:describe(raw)});
    }
    edits[path]={path,donor_commit:config.donor.commit,before_path:"history/monitor4_firstcompile0001/"+path,before:manifestPins[path],current:describe(raw),operations,changed:operations.length>0};
    return save(path,raw);
  }
  save(sourcePath,authorityRaws[sourcePath]);
  save("reference/Root_target_source_API.json",authorityRaws["reference/Root_target_source_API.json"]);
  save("reference/independent_target_source_API.json",authorityRaws["reference/independent_target_source_API.json"]);
  for(const path of ["AxiomAudit.lean.template","helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py","transport/observe_saved_original.js"])program(path);
  save("minimal_import_map.json",donorRaws["minimal_import_map.json"]);
  json("target_binding.json");
  program("require_dependency_FULL.py");
  for(const p of ["requirements.json","import_inventory.json","compile_inputs/imports.json","compile_inputs/execution_inputs.json","endpoint_plan.json","checkout_payload_index.json"])json(p);
  program("compile_new_module.py");
  program("official/replay_owned_module.py");
  json("source_materialization_contract.json");
  program("install_new_source.py");
  program("restore_inputs.py");
  program("official/run_same_object.py");
  program("transport/emit_owned_directory.py");
  program("transport/decode_owned_directory.js");
  json("plan.json",v=>{
    v.status="FROZEN_MONITOR4_CLOSED_CENTER_MEMBERSHIP_REPAIR2_SOURCE_API_AND_SINK24_REVIEW_REQUIRED";
    v.current_target_prior_actual_calls=0;
    v.first_genuine_monitor4_compile_scope=false;
    v.first_compile_of_current_source=true;
    v.earlier_module_scope_closed=clone(config.old_failure);
    v.accepted_immediate_donor={operations_commit:config.donor.commit,independent_operations_decoder_commit:config.donor.accepted_peer,accepted_current_comparisons:config.donor.checks,serialization_bindings:config.donor.serialization_bindings,unchanged_algorithms_adopted_without_replay:true,donor_actual_scope_not_reentered:true};
    return v;
  });
  program("run_first_compile.py");
  json("transport/transport_plan.json");
  json("original_intake_contract.json",v=>{
    v.observer_source.adopted_unreplayed=true;
    v.observer_source.source_only_current_derivative=false;
    return v;
  });
  json("owned_decoder/actual_binding.template.json");
  for(const p of ["templates/dispatch.json","templates/Root_compile_reservation.json","templates/Root_transport_reservation.json","materialization_contract.json"])json(p);
  program("workflow.yml.draft");
  json("source_only_boundary.json",v=>{
    v.mathematical_claim="Conditional obstruction for the same nine fixed lifted transition cells on DFA11496, with arbitrary other transitions, final labels and support lists. Only the closed Some0 center-membership proof was changed in the separately accepted source; no original196 result is asserted.";
    v.proof_source_changed=false;
    v.current_source_repair={commit:config.source_commit,...config.source,closed_center_membership_goal:"(some 0 : Option Nat) ∈ centerSymbols",source_delta_bytes:45,source_operations:1,source_edits_in_this_operations_package:0,Root_source_API_commit:config.Root_source_API.commit};
    v.old_scopes="All earlier actual scopes, including monitor4 first_compile0001, are closed and never reentered.";
    v.prior_module_failure=clone(config.old_failure);
    delete v.current_target_has_prior_actual;
    v.current_source_prior_actual_calls=0;
    v.module_prior_compile_scopes=1;
    v.same_module_new_source_scope=true;
    v.target_differs_from_donor=false;
    v.current_source_selection={commit:config.source_commit,...config.source,exact_accepted_source_unchanged:true,runtime_source_edits:0,distinct_source_first_compile:true};
    return v;
  });
  return{current,program_records:config.program_paths.map(p=>edits[p]),pins:filePins,old_pin_to_current:pinsByOldSha};
}
