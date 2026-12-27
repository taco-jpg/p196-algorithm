function finalizeTwelveFourteenFiles(input,H) {
 const files=input.files,old=input.baseline_rows,overwritten=new Set(input.overwrite_paths),pinsConfig=JSON.parse(JSON.stringify(input.pins_config));
 const json=x=>JSON.stringify(x,null,2)+"\n",pin=s=>H.pins(s);
 const currentKeys=()=>Object.keys(files).filter(k=>!["baseline/","authority/","accepted_pair/"].some(p=>k.startsWith(p))).sort();
 if(files["gate_pins.json"]===undefined)files["gate_pins.json"]=json(pinsConfig);
 const keys=currentKeys();
 files["AUTHOR48_DATA_BODY_INPUTS.json"]=json({schema:1,paths:keys,ordering:"Explicit path order; every iteration over current file paths is sorted. Unchanged baseline rows retain the exact BASELINE_CURRENT_GIT_ROWS ordering."});
 files["AUTHOR_CHECK_INPUTS.json"]=json({schema:1,checker:"AUTHOR_DATA_CHECKER.js",entrypoint:"verifyTwelveFourteenGate({files})",
  complete_body_paths_file:"AUTHOR48_DATA_BODY_INPUTS.json",body_input_recipe:"Construct files with Object.fromEntries(paths.map(path => [path, exact current packet UTF-8 body])). Paths are sorted and are actual current packet paths; no unavailable author-cache aliases.",
  baseline:"BASELINE_CURRENT_GIT_ROWS.json and BASELINE_CURRENT_GIT_TREE.json bind all1774 unchanged or preserved accepted46 inputs.",
  source_authority:"Two exact genuine current source reviews and125 copied candidate bodies.",
  current_scope:pinsConfig.new_scope,
  execution:"Pure JavaScript DATA checks only. No Python AST, controller, helper, Lean, checker, model, original endpoint or ref execution.",
  native_acceptance:null,independent_control_approval:null});
 const allNames=new Set([...old.filter(r=>!overwritten.has(r.path)).map(r=>r.path),...keys]);
 const count=allNames.size,code=Object.fromEntries(["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"].map(p=>[p,pin(files[p]).sha256]));
 files["CONTROL_REVIEW_REQUIREMENTS.json"]=json({schema:1,required_status:"PASS_EIGHT17_TWELVE_FOURTEEN48_SOURCE_CONTROL_REVIEW_INACTIVE",
  scope:pinsConfig.new_scope,limits:pinsConfig.limits,required_review_fields:{schema:1,status:"PASS_EIGHT17_TWELVE_FOURTEEN48_SOURCE_CONTROL_REVIEW_INACTIVE",
   approved_scope:pinsConfig.new_scope,approved_limits:pinsConfig.limits,approved_code_sha256:code,
   approved_immutable_input_sha256:"Exact current gate_pins.files mapping excluding ONLY INDEPENDENT_CONTROL_REVIEW.json",
   approved_workflow_sha256:pin(files["WORKFLOW.yml"]).sha256,approved_input_handoff_sha256:pin(files["ACCEPTED48_HANDOFF.json"]).sha256},
  control_review_descriptor_exact_fields:["file","sha256"],expected_current_files:count,expected_gate_pins_rows:count-1,expected_immutable_approval_rows:count-2,
  controller_inverse_groups:15,workflow_inverse_groups:11,configuration_non_file_inverse_groups:15,
  source_manifest_schemas:{Twelve:"path-record-list",Fourteen:"path-record-list"},original1774_preserved:true,original46_records_unchanged:true,
  original17_binders14_premises5_implications:true,native3921_exact:true,three_helpers_runtime_resources_exact:true,
  current_source_native_acceptance:null,current_review_pending:true,actual_fence:1,root_finalizer_activator_collector_only:true,
  review_no_controller_helper_Lean_checker_model_original_or_ref_action:true});
 const rows=()=>{const m=new Map(old.filter(r=>!overwritten.has(r.path)).map(({path,mode,bytes,sha256,git_blob_sha1})=>[path,{path,mode,bytes,sha256,git_blob_sha1}]));for(const path of currentKeys())m.set(path,{path,mode:"100644",...pin(files[path])});return [...m.values()].sort((a,b)=>a.path.localeCompare(b.path));};
 const excluded=["gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json","SOURCE_MANIFEST.json","BODY_BINDINGS.json"],bound=rows().filter(r=>!excluded.includes(r.path));
 files["SOURCE_MANIFEST.json"]=json({schema:1,status:"EXACT_CURRENT48_BODY_BINDINGS_INACTIVE",file_count:count,bound_row_count:bound.length,files:bound,exclusions:excluded,
  exclusion_reason:"Avoid self-reference; actual current Git tree and complete publication readbacks bind the excluded bodies.",scope:pinsConfig.new_scope,native_execution:0});
 files["BODY_BINDINGS.json"]=json({schema:1,status:"EXACT_CURRENT48_BODY_BINDINGS_INACTIVE",file_count:count,bound_row_count:bound.length,files:bound,exclusions:excluded,
  coverage:"Complete current changed/additive bodies plus explicitly authenticated original1774 baseline reuse. Every overwritten baseline body is preserved. All125 source-package bodies are complete."});
 pinsConfig.files=Object.fromEntries(rows().filter(r=>r.path!=="gate_pins.json").map(r=>[r.path,r.sha256]));
 pinsConfig.control_review={file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:pinsConfig.files["INDEPENDENT_CONTROL_REVIEW.json"]};
 files["gate_pins.json"]=json(pinsConfig);
 return {files,rows:rows(),paths:currentKeys()};
}
