function assembleAuthorFiles(C,A,G){
 const files=[],roles=new Set(),paths=new Set();
 function add(role,path,a){if(paths.has(path))throw Error("duplicate path "+path);if(!a?.full_readback||JSON.stringify(G.textPin(a.text))!==JSON.stringify(a.pin))throw Error("full pin "+role);files.push({role,path,pin:a.pin,text:a.text});roles.add(role);paths.add(path);}
 const ext=r=>/driver|assembler|validator|restore_helper/.test(r)&&!r.includes("builder")?".py":r.includes("workflow")?".yml":".json";
 for(const b of A.bundle)add(b.role,C.CP+"/"+b.path,A.artifacts[b.role]);
 for(const [r,f]of [["driver","hosted_primitive_two_prepare.py"],["outer","plan.json"],["static","STATIC_FILES.json"],["assembler","reassemble_left624.py"],["restore_helper","restore_left624.py"],["actual_input_plan","fixed_input/LEFT624_SOURCE_PINS.json"],["input_validator","fixed_input/intake_after_scalar_moving622_v1.py"],["historical_validator","fixed_input/intake_after_scalar_moving622_c458_history.py"]])add(r,C.CI+"/"+f,A.artifacts[r]);
 for(const [name,a]of Object.entries(A.maintenance))add("maintenance_"+name,C.CI+"/static/maintenance/"+name,a);
 add("workflow",C.workflow,A.artifacts.workflow);
 for(const r of Object.keys(A.catalog.items))if(!roles.has(r))add(r,C.CP+"/context/"+r+ext(r),A.artifacts[r]);
 for(const r of ["repair_driver","repair_outer","repair_static","repair_workflow"])if(!roles.has(r))add(r,C.CP+"/context/"+r+ext(r),A.artifacts[r]);
 const current={config:"CONFIG.json",authority:"CONTROL_AUTHORITY.json",guard:"CURRENT_SCHEMA_GUARD.py",api:"CONTROL_API.json",inverse:"EXACT_INVERSES.json",checks:"AUTHOR_STATIC_CHECKS.json",preseal_correction:"history/PRESEAL_SCHEMA_ALIGNMENT.json",input_catalog:"AUTHOR_INPUT_CATALOG.json",reproduction_inputs:"REPRODUCTION_INPUTS.json",parent_record:"context/FIXED_PARENT_COMMIT.json",maintenance_bindings_record:"context/BASELINE_MAINTENANCE_BINDINGS.json",inherited_runtime_bindings_record:"context/INHERITED_RUNTIME_BINDINGS.json",metadata_builder:"tools/build_metadata.js",data_builder:"tools/build_data.js",driver_builder:"tools/build_driver.js",workflow_builder:"tools/build_workflow.js",inverse_builder:"tools/build_inverses.js",verifier:"tools/verify_controls.js",current_whole_verifier:"tools/verify_whole.js",publisher:"tools/publish_additive.js",path_resolver:"tools/resolve_complete_paths.js",constant_parser:"tools/parse_constants.js",metadata_utilities:"tools/metadata_utilities.js",hash_utilities:"tools/hash_utilities.js",git_integrity:"tools/git_integrity.js"};
 for(const [r,f]of Object.entries(current))if(!roles.has(r))add(r,C.CP+"/"+f,A.artifacts[r]);
 for(const s of A.catalog.suppliers){if(files.some(f=>f.pin.git_blob===s.git_blob))continue;add("supplier_"+s.git_blob,C.CP+"/context/suppliers/"+s.role+".lean",A.suppliers[s.git_blob]);}
 for(const [path,a]of Object.entries(A.inherited)){if(files.some(f=>f.pin.git_blob===a.pin.git_blob))continue;add("inherited_"+path.split("/").pop(),C.CP+"/context/inherited/"+path.split("/").pop(),a);}
 for(const [r,a]of Object.entries(A.preseal))add("preseal_"+r,C.CP+"/history/preseal/"+r+(r==="builder"?".js":ext(r)),a);
 return files;
}
