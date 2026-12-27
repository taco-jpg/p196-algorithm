return function programs(U,load,store){
 const {C,raw,old,get,put,desc,pin,history,program,inherited}=U,src=pin(raw("source")),api=pin(raw("api")),ra=pin(raw("rootAPI")),n=load("R6:checkoutComputed");
 const renamePairs=[["lookup_key_meaning_repair5","lookup_key_meaning_repair6"],["lookup-key-meaning-repair5","lookup-key-meaning-repair6"],["LookupKeyMeaningRepair5","LookupKeyMeaningRepair6"]];
 const applicable=(p,pairs)=>pairs.filter(([a])=>old(p).includes(a));
 for(const p of ["print_retained_diagnostics.py","decoder/decode_owned_compile_stdout.js","workflow.yml.draft"]){history(p);program(p,applicable(p,renamePairs));}
 let p="compile_source/harness/compile_new_module.py";history(p);program(p,applicable(p,renamePairs).concat([[pin(old("compile_source/harness/execution_inputs.json")).sha256,desc("compile_source/harness/execution_inputs.json").sha256]]));
 p="restore_inputs.py";history(p);program(p,applicable(p,renamePairs).concat([
 [pin(old("requirements.json")).sha256,desc("requirements.json").sha256],
 [pin(old("checkout_payload_index.json")).sha256,desc("checkout_payload_index.json").sha256],
 ["CHECKOUT_INDEX_BYTES = 247056","CHECKOUT_INDEX_BYTES = "+desc("checkout_payload_index.json").bytes],
 ["f97a35e51b7c8de4f4e5ae7044ed343d942b48de",n.tree],["1372",String(n.count)],["105039625",String(n.total)],["int('2461')","int('2471')"],["int('1485')","int('1495')"]]));
 const x=JSON.parse(old("stdout_export_contract.json"));history("stdout_export_contract.json");
 function rename(s){for(const[a,b]of renamePairs)s=s.split(a).join(b);return s;}
 const ex=JSON.parse(rename(JSON.stringify(x)));
 Object.assign(ex,{source_sha256:src.sha256,source_bytes:src.bytes,producer_sha256:desc("print_retained_diagnostics.py").sha256,
 producer_git_blob:desc("print_retained_diagnostics.py").git_blob,producer_bytes:desc("print_retained_diagnostics.py").bytes,
 producer:desc("print_retained_diagnostics.py"),matching_decoder_source_sha256:desc("decoder/decode_owned_compile_stdout.js").sha256,
 matching_decoder_source_git_blob:desc("decoder/decode_owned_compile_stdout.js").git_blob,matching_decoder_source_bytes:desc("decoder/decode_owned_compile_stdout.js").bytes});
 put("stdout_export_contract.json",ex);
 const ct=JSON.parse(old("checkout_transport_contract.json"));history("checkout_transport_contract.json");
 Object.assign(ct,{status:"SOURCE_ONLY_REPAIR6_EXACT_CHECKOUT_CURRENT_SOURCE_REVIEWED",source_sha256:src.sha256,source_bytes:src.bytes,current_requirements:pin(get("requirements.json")),
 current_records:{original_protected_paths:2461,original_payload_locators:1485,protected_paths:2471,distinct_payload_locators:1495,added_metadata_aliases:10,all_original_rows_and_payloads_unchanged:true},
 immediate_accepted_operations_parent:C.donor,immediate_accepted_operations_peer:"c52af6d3c26075ffa77691918717971f1ce408cf",
 inherited_metadata_scope:inherited("checkout_transport_contract.json")});
 ct.checkout={...ct.checkout,git_tree:n.tree,index:desc("checkout_payload_index.json"),unique_payloads:n.count,total_bytes:n.total,maximum_payload_bytes:n.max};
 delete ct.immediate_accepted_root_adoption;ct.immediate_parent_source_review=desc("accepted_donor/repair5_operations_review.json");
 put("checkout_transport_contract.json",ct);
 const cc=JSON.parse(old("compile_source/first_compile_contract.json"));history("compile_source/first_compile_contract.json");
 Object.assign(cc,{source_boundary_commit:C.source,source_review_commit:C.api,source_review_sha256:api.sha256,source_sha256:src.sha256,source_bytes:src.bytes,
 harness_sha256:desc("compile_source/harness/compile_new_module.py").sha256,execution_inputs_sha256:desc("compile_source/harness/execution_inputs.json").sha256,
 inventory_sha256:desc("compile_source/harness/import_inventory.json").sha256,endpoint_plan_sha256:desc("compile_source/harness/endpoint_plan.json").sha256,
 protected_paths:2471,original_protected_paths_preserved:2461,resource_repair_evidence_copies:10,repair_index:6,lookup_key_meaning_repair_index:6,
 command:cc.command.map(v=>typeof v==="string"?rename(v):v),
 declaration_progress_contract_sha256:desc("selector_repair6_evidence/declaration_progress_contract.json").sha256,
 material_source_repair_contract_sha256:desc("material_source_repair_contract.json").sha256,
 root_source_adoption_sha256:ra.sha256,current_previous_failure:load("R6:currentFailure"),inherited_metadata_scope:inherited("compile_source/first_compile_contract.json")});
 put("compile_source/first_compile_contract.json",cc);
 p="install_new_source.py";history(p);program(p,applicable(p,renamePairs).concat([
 [pin(old("compile_source/first_compile_contract.json")).sha256,desc("compile_source/first_compile_contract.json").sha256],
 ["394edfc9973684d8f4f7120af590a9fcb8cc383d",C.source],
 [JSON.parse(old("compile_source/first_compile_contract.json")).source_review_sha256,api.sha256],
 [pin(raw("previous_source")).sha256,src.sha256],
 ["contract['protected_paths']==2461","contract['protected_paths']==2471"]]));
 put("history/parent_source_inventory.json",get("parent_source_inventory.json"));
 return {producer:desc("print_retained_diagnostics.py"),decoder:desc("decoder/decode_owned_compile_stdout.js"),harness:desc("compile_source/harness/compile_new_module.py"),installer:desc("install_new_source.py"),restorer:desc("restore_inputs.py")};
};