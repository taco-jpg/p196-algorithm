function assembleInput(F,M){
 const J=k=>JSON.parse(F[k]),contract=J("contract"),pinRecord=J("file_pins");
 return {baseline:{controller:F["baseline_controller"],reader:F["baseline_reader"],workflow:F["baseline_workflow"],source_review_contract:F["baseline_source_review"]},
 current:{controller:F["controller"],reader:F["reader"],workflow:F["workflow"],source_review_contract:F["source_review"]},
 delta:J("delta"),function_bindings:J("functions"),scope:J("scope"),contract,union:J("union"),base_union:J("base_union"),binding:J("binding"),data_metadata:J("data_metadata"),cache:J("cache"),cache_text:F["cache"],prefix:M.prefix,
 roles:Object.fromEntries(Object.entries(contract.roles).map(([role,row])=>[role,row.path.slice(M.prefix.length+1)])),file_pins:pinRecord.pins,current_leaf_bindings:pinRecord.actual_leaves,existing_files:J("file_paths").current_files};
}
