function deriveCanonicalRepairPrograms(S0,D,H){
  const S=JSON.parse(JSON.stringify(S0)),C=S.config,rootStatus="PASS_SAVED_TABLE_CANONICAL_PATH_THREE_SITE_ELABORATION_REPAIR1_SOURCE_API";
  function put(p,raw){delete S.aliases[p];S.raws[p]={raw,pin:H.pinText(raw),origin:"EXACT_CURRENT_PROGRAM_DERIVATIVE"};}
  function patch(p,before,after,expected=null,reason="Current exact binding"){
    if(before===after)return;
    const raw=S.raws[p].raw,positions=[];for(let i=0;(i=raw.indexOf(before,i))>=0;i+=before.length)positions.push(i);
    if(!positions.length||(expected!==null&&positions.length!==expected))throw Error(p+": unexpected substitution count "+positions.length+" for "+before.slice(0,120));
    let out="",cursor=0;for(const i of positions){out+=raw.slice(cursor,i)+after;cursor=i+before.length;}out+=raw.slice(cursor);
    S.derivations[p].operations.push({before,after,count:positions.length,positions,reason});
    put(p,out);
  }
  const paths=["compile_source/harness/compile_new_module.py","install_new_source.py","restore_inputs.py","require_actual_dependencies.py","run_first_compile.py","official/run_same_object.py","print_retained_diagnostics.py","owned_decoder/decode_owned_original.js","workflow.yml.draft"];
  for(const p of paths){S.derivations[p]={donor_commit:C.donor_commit,donor:D[p].pin,operations:[],kind:"EXACT_LITERAL_SOURCE_DERIVATIVE"};put(p,D[p].raw);
    for(const[a,b]of S.renames)if(S.raws[p].raw.includes(a))patch(p,a,b,null,"Fresh repair1 execution namespace or owned fixed path");
  }
  function sha(p,dependency){patch(p,D[dependency].pin.sha256,S.raws[dependency].pin.sha256,null,"Current exact "+dependency+" SHA256");}
  sha("compile_source/harness/compile_new_module.py","compile_source/harness/execution_inputs.json");
  const installer="install_new_source.py";
  patch(installer,D["plan.json"].value.compile_preparation_commit,C.source_commit,1,"Current material source child");
  patch(installer,"PASS_SAVED_TABLE_CANONICAL_PATH_0001_ELABORATION_REPAIR1_SOURCE_API",rootStatus,1,"Actual current Root source/API status");
  patch(installer,D["plan.json"].value.source_sha256,C.source.sha256,1,"Exact repaired source");
  const restorer="restore_inputs.py";
  sha(restorer,"requirements.json");sha(restorer,"checkout_payload_index.json");
  patch(restorer,"CHECKOUT_INDEX_BYTES = "+D["checkout_payload_index.json"].pin.bytes,"CHECKOUT_INDEX_BYTES = "+S.raws["checkout_payload_index.json"].pin.bytes,1);
  patch(restorer,D["checkout_payload_index.json"].value.git_tree,S.checkout_tree,null,"Exact current checkout Git tree");
  patch(restorer,"index['total_payload_bytes'] == "+D["checkout_payload_index.json"].value.total_payload_bytes,"index['total_payload_bytes'] == "+S.counts.checkout_bytes,1,"Actual current payload-byte sum");
  const guard="require_actual_dependencies.py";
  patch(guard,"\"\"\"Read only: bind the accepted Core closure before SavedTableResiduePotential restoration.\"\"\"","\"\"\"Read only: bind accepted Core and Residue imports before canonical repair1 restoration.\"\"\"",1,"Accurate source-only scope");
  patch(guard,"binding['source_bytes'] == plan['source_bytes'] == 13142","binding['source_bytes'] == plan['source_bytes'] == 13283",1);
  patch(guard,"source_inventory['source_bytes'] == 13142","source_inventory['source_bytes'] == 13283",1);
  patch(guard,"PASS_SAVED_TABLE_CANONICAL_PATH_0001_ELABORATION_REPAIR1_SOURCE_API",rootStatus,1,"Actual current Root source/API status");
  patch(guard,
"    need(root_review['ordered_endpoints'] == plan['endpoints'] and\n         root_review['source_status'] == 'UNCOMPILED' and root_review['actual_endpoint_axioms'] is None and\n         root_review['actual_object'] is None and root_review['compiled'] is False and\n         root_review['full_kernel_acceptance'] is False and root_review['resource_proposal'] ==\n         {'compile_seconds':120,'kernel_seconds':120,'audit_seconds':60,\n          'address_space_bytes':8589934592,'threads':1,'stack_kib':262144,'warnings_fatal':True},\n         'Uncompiled target scope and exact accepted proposed process bounds')",
"    need(root_review['schema'] == 'p196.root.canonical_bridge.repair1.source_API_adoption.v1' and\n         root_review['ordered_endpoints'] == plan['endpoints'] and\n         root_review['source_status'] == 'UNCOMPILED' and root_review['actual_object'] is None and\n         root_review['full_kernel_acceptance'] is False and root_review['execution_authorized'] is False and\n         root_review['actual'] == {'source_commit':None,'run_id':None,'job_id':None,\n          'compile_receipt':None,'object':None,'kernel_receipt':None,'axiom_receipt':None} and\n         root_review['actual_declaration_count'] == 21 and root_review['all_21_declaration_headers_unchanged'] is True and\n         root_review['material_source_edit_count'] == 3 and root_review['all_definitions_unchanged'] is True and\n         root_review['original_failure_verification_commit'] == 'c9e8bc9f9fde236e1f7935c9c4e2c8f8a7ed904e' and\n         root_review['original_failure_status'] == 'VERIFIED_ORIGINAL_COMPILER_ERROR_THREE_SOURCE_SITES_NO_OBJECT' and\n         root_review['original_source_unchanged_retry_authorized'] is False and\n         root_review['resource_proposal'] == {'compile_seconds':120,'same_object_kernel_seconds':120,\n          'fresh_four_endpoint_audit_seconds':60,'memory_bytes':8589934592,'lean_threads':1,\n          'stack_kib':262144,'warning_as_error':True},\n         'Actual repair1 Root schema, three material edits, 21 unchanged headers and fixed limits')",1,"Bind genuine current repair source/API schema without inventing historical selectors");
  patch(guard,
"         root_review['residue_source_sha256'] == residue_full['source']['sha256'] and\n         root_review['accepted_imports'] == 13 and root_review['pending_imports'] == 1 and\n         root_review['required_imports'] == 14 and root_review['prospective_target_closure'] == 15 and\n         binding['historical_source_API_pending_slot_resolved_by_Residue_FULL'] is True,\n         'Genuine later FULL resolves the one historical pending import without rewriting that review')",
"         root_review['accepted_dependency_modules'] == 14 and root_review['complete_target_closure'] == 15 and\n         root_review['sole_import_unchanged'] is True and\n         root_review['import_inventory_sha256'] == '3135cc1b60ab3fc4d4c6cf6da59a757f711d674dbafafd7de8646fe726aacb98' and\n         binding['current_Root_API_all_14_imports_FULL'] is True,\n         'Current Root API preserves the exact fourteen accepted pairs including genuine Residue FULL')",1,"Current all-FULL inventory supersedes the historical pending slot; no accepted pair changes");
  const coordinator="run_first_compile.py";
  patch(coordinator,"len(parent_inventory['files']) == 29","len(parent_inventory['files']) == 20",1,"Exact current source directory has twenty files");
  patch(coordinator,"Twenty-nine exact published current","Twenty exact published current",1);
  patch(coordinator,"plan['source_sha256'], 13142","plan['source_sha256'], 13283",3,"Current source snapshot/installed source sizes");
  patch(coordinator,"plan['source_bytes'] == 13142","plan['source_bytes'] == 13283",1);
  patch(coordinator,"official['source_bytes'] == 13142","official['source_bytes'] == 13283",1);
  patch(coordinator,D["plan.json"].value.source_api_review_sha256,C.Root_source_API_record.sha256,1);
  patch(coordinator,D["plan.json"].value.source_sha256,C.source.sha256,1);
  patch("official/run_same_object.py","SOURCE_BYTES = 13142","SOURCE_BYTES = 13283",1);
  patch("official/run_same_object.py",D["plan.json"].value.source_sha256,C.source.sha256,1);
  patch("workflow.yml.draft",D["plan.json"].value.parent_source_prefix,C.source_prefix,2,"Sparse checkout and upload cover the exact current repaired source directory");
  S.program_derivation_pending=["install_new_source.py: current contract SHA","run_first_compile.py: final plan SHA"];
  return S;
}
