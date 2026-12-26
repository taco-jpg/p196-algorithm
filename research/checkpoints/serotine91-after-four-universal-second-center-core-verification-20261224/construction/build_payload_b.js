
const cfg=load("UniversalCoreConfig"),base=load("UniversalBaseCenterPairPacketParsed");
const files={...load("UniversalPayloadInitial")},hist="history/accepted-centers-r1/";
function put(p,s){if(p in base.files&&s!==base.files[p])files[hist+p]=base.files[p];files[p]=s;}
const roles={source_author:"direct196_frontier",independent_source_reviewer:"support_witness_lean",controller_author:"verification_route",independent_controller_reviewer:"root",activation_owner:"root"};
const recipes={
 prepare:load("UniversalPrepare").recipe,driver:load("UniversalDriver").recipe,
 publisher:load("UniversalPublisher").recipe,workflow_template:load("UniversalWorkflowTemplate").recipe,
 center_batch_adapter:load("UniversalCenterAdapter").recipe,phase5_adapter:load("UniversalPhaseAdapter").recipe
};
const currentByBase={"prepare_packet.py":files["prepare_packet.py"],"q1127161716_exit_centers_gate.py":files[cfg.driver],"publish_evidence.py":files["publish_evidence.py"]};
const unchangedFunctions=[];
for(const[name,current]of Object.entries(currentByBase)){
 const oldFunctions=functionSpans(base.files[name]),newFunctions=functionSpans(current);
 for(const[func,raw]of Object.entries(oldFunctions))if(newFunctions[func]===raw)
  unchangedFunctions.push({baseline_file:name,current_file:name==="q1127161716_exit_centers_gate.py"?cfg.driver:name,function:func,...textPin(raw),separator_normalization:"strip trailing blank separator lines; preserve one LF"});
}
const bd=base.files["q1127161716_exit_centers_gate.py"],start=bd.indexOf("            before = h.NATIVE_PROCESSES"),end=bd.indexOf("            result = ",start),native=bd.slice(start,end);
const helperFunctions=functionSpans(base.files["successor_gate.py"]);
put("controller_delta.json",jsonText({
 schema:"p196-r91-"+cfg.slug+"-controller-delta-v1",
 baseline_candidate:"a239c8e8531b4728d044c3d84f15da5d5041034e",
 baseline_carrier:"121dcda229eed6a4fe49c05f76ee75a1893007d9",
 baseline_packet:textPin(load("UniversalBaseCenterPairPacketBody")),
 baseline_payload_subtree:"8a58c0f38c807372c3bb724a9c6421c7adc8f4f2",
 required_primary_parent:cfg.required_primary_parent,additional_parents:cfg.additional_parents,
 source_owner:cfg.source_owner,source_directory:cfg.source_directory,
 roles,recipes,recipe_counts:Object.fromEntries(Object.entries(recipes).map(([k,v])=>[k,v.length])),
 unchanged_functions:unchangedFunctions,
 unchanged_input_sections:Object.keys(JSON.parse(base.files["input.json"])).filter(k=>k in load("UniversalSpec")&&canon(JSON.parse(base.files["input.json"])[k])===canon(load("UniversalSpec")[k])),
 whole_unchanged_runtime_files:["successor_gate.py","lean_source.py","consumer_runtime_hydrate.py","accepted-foundation-identity.json","adapters/descriptor.py.txt","adapters/restore_nine_tail_acceptance.py.txt","adapters/restore_mirrored_acceptance.py.txt"].map(p=>({path:p,...textPin(files[p])})),
 driver_native_call_block:{...textPin(native),start_marker:"            before = h.NATIVE_PROCESSES",end_marker_exclusive:"            result = "},
 run_stage:textPin(helperFunctions.run_stage),
 whole_successor_helper:textPin(files["successor_gate.py"]),
 source_guard:textPin(files["lean_source.py"]),
 scope:load("UniversalScope"),
 original_context_restoration:{
 mode:"ORIGINAL_BATCH_CONTEXT_WITH_ACCEPTED_PREFIX",
 exact_original_center_module_order:load("UniversalSpec").center_batch_acceptances[0].original_module_order,
 original_center_context_count:3,prior_target_indices:[[],[0]],phase5_original_context_count:1,
 same_carrier_run_root_result_required:true,center_root_result_copied:true,
 original_center_native_stage_count:6,new_target_native_stage_count:3,
 semantic_dependency_modules:load("UniversalSpec").semantic_dependency_modules,
 restoration_only_modules:load("UniversalSpec").restoration_only_modules
 },
 generated_controls_not_executed:true,new_native_executions_by_author:0,
 old_native_executions_by_author:0,ref_mutations_by_author:0
}));
put("inventory.json",jsonText({
 schema:"p196-r91-"+cfg.slug+"-inventory-v1",roles,
 modules:load("UniversalSpec").modules.map(r=>({module:r.module,source:r.source,audit:r.audit,endpoints:r.endpoints,full_types:r.type_examples.length})),
 copied_dependencies:load("UniversalSpec").expected_all_dependencies,
 scope:load("UniversalScope"),new_mathematical_credit_if_genuine_acceptance:1,
 current_native_state:"NOT_EXECUTED",independent_controller_review:"NOT_YET_PERFORMED",
 original_accepted_old_dependencies_preserved:true
}));
put("static_checks.json","AUTHOR_STATIC_REPORT_NOT_FINALIZED\n");
put("payload_manifest.json","AUTHOR_MANIFEST_NOT_FINALIZED\n");
put("BASELINE_BYTE_MAP.json","AUTHOR_BASELINE_MAP_NOT_FINALIZED\n");
for(const[k,name]of [
 ["UniversalCoreBuildLib","build_lib.js"],["UniversalAdaptersBuilderA","build_adapters_a.js"],
 ["UniversalAdaptersBuilderB","build_adapters_b.js"],["UniversalControlsBuilderA","build_prepare.js"],
 ["UniversalControlsBuilderB","build_driver.js"],["UniversalControlsBuilderC","build_publisher_workflow.js"],
 ["UniversalSpecBuilder","build_spec.js"],["UniversalPayloadBuilderA","build_payload_a.js"]])
 put("construction/"+name,load(k));
const byteMap={};
for(const[p,s]of Object.entries(base.files)){
 const current=files[p]===s?p:hist+p;
 check(files[current]===s,"baseline body custody "+p);
 byteMap[p]={current_path:current,...textPin(s),unchanged_original_path:current===p};
}
files["BASELINE_BYTE_MAP.json"]=jsonText({
 schema:"p196-r91-"+cfg.slug+"-baseline-byte-map-v1",
 candidate:"a239c8e8531b4728d044c3d84f15da5d5041034e",
 packet:textPin(load("UniversalBaseCenterPairPacketBody")),original_file_count:168,
 files:byteMap
});
store("UniversalPayloadPrecheck",files);store("UniversalRoles",roles);
return {files:Object.keys(files).length,unchanged_functions:unchangedFunctions.length,
 native:textPin(native),baseline_map:Object.keys(byteMap).length,
 baseline_archived:Object.values(byteMap).filter(x=>!x.unchanged_original_path).length,
 delta:textPin(files["controller_delta.json"])};
