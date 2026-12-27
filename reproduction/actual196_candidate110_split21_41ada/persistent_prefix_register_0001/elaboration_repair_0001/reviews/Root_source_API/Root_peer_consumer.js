function consumePrefixRepair(request,peer,readback,describe,source){
 const rows=[],canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(name,got,want)=>rows.push({name,got,want,pass:JSON.stringify(canon(got))===JSON.stringify(canon(want))});
 for(const k of ["canonical_module","source","original_source","original_source_commit","exact_delta","material_source_edit_count","all_declaration_headers_unchanged","all_definitions_unchanged","ordered_endpoints","accepted_dependencies","complete_target_closure","source_status","new_global_declarations","new_assumptions","resource_proposal","actual","full_kernel_acceptance","P196"])eq(k,peer[k],request[k]);
 eq("status",peer.status,request.required_status);eq("current_source",describe(source),request.source);
 eq("peer/current_commit",peer.reviewed_commit,"9fb79650837a978effc294a56321beadc2f21dc4");
 eq("peer/current_tree",peer.reviewed_tree,"8f7c7e03bf97026594092582bca123c5e03defd4");
 eq("current_headers",peer.declaration_header_count,23);eq("current_definitions",peer.definition_count_including_structure,10);
 eq("current_endpoints",peer.endpoint_count,5);eq("inverse",peer.inverse_exact,true);eq("forward",peer.forward_exact,true);
 eq("unresolved",peer.new_comparisons.unresolved_failures,0);eq("new_obligations",peer.new_comparisons.total_current_successful_obligations,92);
 eq("failed_original_rejected",peer.adopted_failure_evidence.error_generated_sorryAx_rejected,true);
 eq("readback/commit",readback.subject_commit,"3a219c57a1b28d7edab9878ba95eaf4e1601aed3");eq("readback/tree",readback.subject_tree,"2a5b3d42fb0b116c74a3085770b6fc283f4194c1");eq("readback/all_exact",readback.all_exact,true);
 for(const k of ["subject_calls","compiler_calls","kernel_calls","physical_checker_calls","constructor_calls","original_calls","archive_calls","decoder_calls","old_source_validators_replayed","ref_mutations"])eq(k,peer[k],0);
 return {schema:"p196.root.prefix_repair.peer_consumer.v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,prior_source_or_proof_checks_replayed:0};
}