function checkActualBinding(input) {
 const checks=[]; function check(name,ok){checks.push({name,passed:!!ok});}
 const prefix="research/checkpoints/serotine134-nine-source-union91-native-gate/";
 const delta=input.delta;
 for(const p of input.manifest.files){const e=delta.find(e=>e.path===prefix+p.path);check("actual_core_manifest_leaf:"+p.path,!!e&&e.after.sha===p.git_blob&&e.after.size===p.bytes&&e.after.mode===p.mode&&e.after.type===p.type);}
 check("exact67_core_changes",delta.length===67&&delta.every(x=>x.after&&x.path.startsWith(prefix))&&delta.filter(x=>!x.before).length===55);
 check("exact_inactive_scope",input.current_scope===input.original_scope);
 for(const x of input.roles)check("actual_current_role:"+x.role,x.actual_path.leaf.sha===x.expected.git_blob&&x.actual_path.leaf.size===x.expected.bytes);
 check("actual_core_identity_and_single_parent",input.core.sha==="ca6730ce5106da7b5cf28682618ba716590b0a78"&&input.core.tree.sha==="172acd4a329c2f195d7f79e5912c03406528023e"&&input.core.parents.length===1&&input.core.parents[0].sha==="f0a5fd86f06aff758793cd5719859bb605ce89ba");
 check("bound_child_identity_and_single_parent",input.bound_core.sha==="f99522b34e0ce637f77878ac694b60ca3327f33c"&&input.bound_core.tree.sha==="3ea6f424bed9295144aa7be3e91200d75b607a88"&&input.bound_core.parents.length===1&&input.bound_core.parents[0].sha===input.core.sha);
 const contract=JSON.parse(input.original_contract);contract.reviewed_commit=input.core.sha;contract.source_identity_binding_pending=false;
 check("bound_contract_exact_two_field_change",input.bound_contract===JSON.stringify(contract,null,2)+"\n");
 const allowed=new Set(["CONTROL_REVIEW_CONTRACT.json","READINESS.json","transport_revision/BINDING_CHECKS.json","transport_revision/BINDING_DELTA.json","transport_revision/BINDING_INPUTS.json","transport_revision/CORE_BINDING.json","transport_revision/CORE_READBACK_RECEIPT.json","transport_revision/CURRENT_TRANSPORT_FILE_PINS.json","transport_revision/bind_core.js","transport_revision/reproduce_binding.mjs"]);
 check("bound_documentary_delta_exact",input.bound_delta.length===10&&input.bound_delta.filter(x=>!x.before).length===7&&input.bound_delta.every(x=>x.after&&allowed.has(x.path.slice(prefix.length))&&x.path.startsWith(prefix)));
 return {schema:"p196-root-origin-cache-actual-binding-checks-v1",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks,source_core:input.core.sha,source_tree:input.core.tree.sha};
}
