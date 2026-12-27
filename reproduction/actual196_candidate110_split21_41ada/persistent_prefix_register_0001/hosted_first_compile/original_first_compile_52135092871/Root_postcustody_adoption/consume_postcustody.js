function consumePersistentPostcustody(request,review,readback,actual,rawPin,decoderPin) {
 const rows=[];const eq=(name,got,want)=>{const pass=JSON.stringify(got)===JSON.stringify(want);rows.push({name,got,want,pass});if(!pass)throw Error(name);};
 eq("field_count",Object.keys(request.required_fields).length,27);
 for(const[k,v]of Object.entries(request.required_fields))eq("review/"+k,review[k],v);
 eq("actual_request",request.actual,actual);eq("actual_review",review.actual,actual);eq("raw",request.raw,rawPin);
 for(const k of ["bytes","sha256","git_blob"])eq("decoder/"+k,decoderPin[k],request.decoder[k]);
 eq("decoder_full",review.current_decoder,request.decoder);eq("producer",review.current_producer,request.producer);
 eq("review_subject",review.reviewed_commit,"892095993f5798e52760b1a54180aab97d94b149");
 eq("review_tree",review.reviewed_root_tree,"7e163bca08d06169a4b3557e224d465130d396ff");
 eq("peer_checks_failed",review.new_binding_comparisons.failed,0);eq("peer_checks_passed",review.new_binding_comparisons.passed,56);
 eq("observer_calls",review.observer.invocations,1);eq("observer_closed",review.observer.closed,true);eq("observer_bytes",review.observer.selected_header_bytes,888);
 eq("second_role",review.selected_second_role,request.scope.second_role);eq("second_path",review.selected_second_path,request.scope.second_path);
 eq("peer_readback_commit",readback.commit,"33df54fc82283f7186d999669d7886b0602d01fe");eq("peer_readback_tree",readback.root_tree,"3f715c536e85ea7f90cf4e8ad52fe4b2291c7ba3");
 eq("peer_readback_parent",readback.sole_parent,review.reviewed_commit);eq("peer_readback_paths",readback.paths_exact,22);eq("peer_readback_new_raws",readback.new_raws_exact,14);
 eq("peer_corrections_replayed",review.current_schema_correction.retained_successful_checks_replayed,0);eq("peer_corrections_resolved",review.current_schema_correction.corrected_records,2);
 eq("Root_original_closed",review.Root_ledger.original_scope_closed,true);eq("peer_proof_acceptance",review.proof_acceptance,false);
 return {schema:"p196.root.persistent_prefix.postcustody_consumer.v1",status:"PASS_CURRENT_SAVED_ORIGINAL_BINDING",passed:rows.length,failed:0,rows,source_operations_replayed:0,decoder_invocations:0,proof_acceptance:false};
}