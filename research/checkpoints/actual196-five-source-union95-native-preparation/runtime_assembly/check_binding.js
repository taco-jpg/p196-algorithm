function checkFive95Binding(B,H){
 const checks=[],ok=(name,passed)=>{checks.push({name,passed:!!passed});};
 const core=B.actual_core_metadata.sha,expected=["CONTROL_REVIEW_CONTRACT.json","READINESS.json"];
 ok("actual_core_metadata",/^[0-9a-f]{40}$/.test(core)&&B.actual_core_metadata.parents.length===1&&/^[0-9a-f]{40}$/.test(B.actual_core_metadata.tree.sha));
 ok("exact_two_documentary_frames",JSON.stringify(B.frames.map(x=>x.path))===JSON.stringify(expected));
 for(const f of B.frames){
   ok("complete_before_pin:"+f.path,JSON.stringify(H(f.before))===JSON.stringify(f.before_pin));
   ok("complete_after_pin:"+f.path,JSON.stringify(H(f.after))===JSON.stringify(f.after_pin));
   const before=JSON.parse(f.before),after=JSON.parse(f.after),restore=JSON.parse(f.after),key=f.path==="READINESS.json"?"reviewed_source_commit":"reviewed_commit";
   ok("actual_core_binding:"+f.path,before[key]===null&&after[key]===core&&before.source_identity_binding_pending===true&&after.source_identity_binding_pending===false);
   restore[key]=null;restore.source_identity_binding_pending=true;
   ok("exact_four_values_only:"+f.path,JSON.stringify(restore)===JSON.stringify(before));
 }
 const contract=JSON.parse(B.frames[0].after);
 ok("29_current_roles",Object.keys(contract.roles).length===29);
 ok("fixed5_5_95_15",contract.new_module_count===5&&contract.new_endpoint_count===5&&contract.old_module_count===95&&contract.new_native_stages===15);
 ok("two_distinct_controls_required",contract.controls_required===2&&contract.distinct_reviewer_strings_required===true&&contract.current_approval===false);
 ok("scope_freeze_fields_null",["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>B.source_scope[k]===null));
 ok("ready_scope_true",B.source_scope.status==="PREPARED_INACTIVE"&&B.source_scope.extra1_restoration_binding_pending===false&&B.source_scope.portable_provider_ready_count===95);
 for(const [role,pin]of Object.entries(contract.roles)){
   const path=pin.path.slice(B.prefix.length+1),listed=B.core_manifest.files[path],leaf=B.full_core_tree.tree.find(x=>x.path===path);
   ok("actual_core_role:"+role,pin.path.startsWith(B.prefix+"/")&&listed&&leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&
     pin.bytes===listed.bytes&&pin.sha256===listed.sha256&&pin.git_blob===listed.git_blob&&leaf.sha===pin.git_blob&&leaf.size===pin.bytes);
 }
 ok("runtime_unchanged_by_binding",B.authored_runtime_files_unchanged===true&&B.current_controls_approved===false);
 const failed=checks.filter(x=>!x.passed);
 return {schema:"p196-five95-binding-checks-v1",status:failed.length?"FAILED":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failures:failed,
 qualification:"Documentary actual-core binding only; no current control approval or native process."};
}