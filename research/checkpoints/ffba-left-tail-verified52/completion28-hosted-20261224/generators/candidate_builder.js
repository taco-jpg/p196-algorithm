function candidate28(m,b,manifestRaw,registryRaw,sourceReviewRaw,bindingRaw,intakePublication) {
 const H=eval("("+load("sha256StringSource")+")"),bytes=s=>encodeURIComponent(s).replace(/%[A-F\d]{2}/g,"x").length;
 const prefix="research/checkpoints/ffba-left-tail-verified52/completion28-hosted-20261224",old=load("completion27Candidate"),p=load("accepted417ControllerPins"),intakeReviewRaw=load("accepted417IndependentReviewRaw");
 const runner=eval("("+load("completion28RunnerGenerator")+")")(old.runner,m,b,p,intakeReviewRaw,sourceReviewRaw,bindingRaw);
 const intakeRows=intakePublication.actual_tree_file_readbacks,count=b.frozen_file_count+intakeRows.length+9;
 const validator=eval("("+load("completion28ValidatorGenerator")+")")(old.validator,count,intakeRows.length,m,p);
 const files={
 [prefix+"/completion28_runner.py"]:runner,
 [prefix+"/intake_independent_review.json"]:intakeReviewRaw,
 [prefix+"/source_interface_review.json"]:sourceReviewRaw,
 [prefix+"/source_tree_binding.json"]:bindingRaw,
 [prefix+"/validate_static.py"]:validator,
 [prefix+"/baseline_completion13_runner.py"]:load("completion13Controller"),
 [prefix+"/original417_metadata_report.json"]:load("accepted417MetadataActualReportRaw"),
 [prefix+"/intake_source_review.json"]:load("accepted417RootSourceReviewRaw")
 };
 const fn=(s,n)=>{const a=s.indexOf("def "+n+"("),z=s.indexOf("\ndef ",a+5);if(a<0)throw Error(n);return s.slice(a,z<0?s.length:z);};
 for(const n of ["gate_targets","read_plan","main"])if(fn(runner,n)!==fn(load("completion13Controller"),n))throw Error("Changed "+n);
 const rows=[
 ...b.actual_tree_file_readbacks.map(r=>({path:r.path,sha256:r.source_sha256,bytes:r.utf8_bytes})),
 ...intakeRows.map(r=>({path:r.path,sha256:r.sha256||r.source_sha256,bytes:r.utf8_bytes??r.bytes})),
 ...Object.entries(files).map(([path,raw])=>({path,sha256:H(raw),bytes:bytes(raw)})),
 {path:"research/checkpoints/ffba-left-tail-verified52/accepted222-artifact-inventory-preparation-20261224/inventory.py",sha256:H(load("completion16Downloader")),bytes:bytes(load("completion16Downloader"))}
 ].sort((x,y)=>x.path.localeCompare(y.path));
 if(rows.length!==count||new Set(rows.map(r=>r.path)).size!==count||rows.some(r=>!r.sha256||r.bytes===undefined))throw Error("Input scope");
 if(H(manifestRaw)!==b.manifest_sha256||H(registryRaw)!==b.registry_sha256||H(sourceReviewRaw)!==b.aggregate_review_sha256)throw Error("Source pins");
 const cm={schema:"p196-exact417-completion28-controls/v1",status:"STATIC_INPUTS_ONLY_PROOF_GATE_PENDING",prior_terminal_run:51725989712,prior_gate_receipt_sha256:"cb5c1437f3f946fe187eb7176b45469452cfc617bd0a7d3937b3f11477a1f020",scope:m.new_module_count+" reviewed sources and"+m.endpoint_audit_count+" imported endpoints; exact417 original accepted source/object/import tuples reused with no accepted proof execution",accepted_pairs:417,new_modules:m.new_module_count,new_endpoint_audits:m.endpoint_audit_count,accepted_source_compilations:0,accepted_object_replays:0,new_queries:0,source_commit:b.source_commit,source_tree:b.actual_tree,source_tree_binding_sha256:H(bindingRaw),blocking_hosted_static_validation:true,hosted_static_validator_sha256:H(validator),native_validator_execution:"PENDING_SEPARATE_DATA_ONLY_VALIDATION_RECORD",files:rows,p196_decided:false};
 const cmRaw=JSON.stringify(cm,null,2)+"\n";files[prefix+"/control_manifest.json"]=cmRaw;
 const workflow=eval("("+load("completion28WorkflowGenerator")+")")(old.files[".github/workflows/ffba-completion27.yml"],H(cmRaw),m);
 files[".github/workflows/ffba-completion28.yml"]=workflow;
 const review={schema:"p196-completion28-client-source-data-review/v1",status:"PASS_JS_SOURCE_DATA_ONLY_NATIVE_AND_PEER_VALIDATION_PENDING",execution_environment:"FUNCTIONS_JAVASCRIPT_SOURCE_AND_DATA_REVIEW",native_python_validation_executed:false,hosted_python_validation_executed:false,accepted_pairs:417,new_modules:m.new_module_count,new_endpoint_audits:m.endpoint_audit_count,required_inputs:count,bound_source_tree_files:b.frozen_file_count,bound_intake_files:intakeRows.length,accepted_direct_dependencies:b.accepted_direct_dependencies,full_target_rows_pinned:true,aggregate_projection_explicit:true,unchanged_functions:["gate_targets","read_plan","main"],gate_targets_text_sha256:H(fn(runner,"gate_targets")),read_plan_text_sha256:H(fn(runner,"read_plan")),main_text_sha256:H(fn(runner,"main")),baseline_controller_sha256:H(load("completion13Controller")),controller_sha256:H(runner),control_manifest_sha256:H(cmRaw),workflow_sha256:H(workflow),hosted_static_validator_sha256:H(validator),blocking_hosted_validation_precedes_artifact_download_and_intake:true,static_failure_preservation_in_always_step:true,proof_calls:0,prepare_calls:0,read_intake_calls:0,queries:0,ref_updates:0,p196_decided:false};
 files[prefix+"/static_validation.json"]=JSON.stringify(review,null,2)+"\n";
 return {files,runner,validator,manifest:cm,review};
}
