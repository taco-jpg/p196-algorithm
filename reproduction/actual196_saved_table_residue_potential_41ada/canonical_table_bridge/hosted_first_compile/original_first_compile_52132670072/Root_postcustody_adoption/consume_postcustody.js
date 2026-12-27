function consumeCanonicalPostcustody(request,review,readback,actual,rawPin,decoderPin) {
 const rows=[];const eq=(name,got,want)=>{const pass=JSON.stringify(got)===JSON.stringify(want);rows.push({name,got,want,pass});if(!pass)throw Error(name);};
 eq("field_count",Object.keys(request.required_fields).length,27);
 for(const[k,v]of Object.entries(request.required_fields))eq("review/"+k,review[k],v);
 eq("actual_request",request.actual,actual);eq("actual_review",review.actual,actual);eq("raw",request.raw,rawPin);
 for(const k of ["bytes","sha256","git_blob"])eq("decoder/"+k,decoderPin[k],request.decoder[k]);
 eq("decoder_full",review.current_decoder,request.decoder);eq("producer",review.current_producer,request.producer);
 eq("review_subject",review.reviewed_commit,"9729d21a03dda0e7b374c8610fb3e7078fcc20a4");
 eq("review_tree",review.reviewed_root_tree,"31e314e7fbe13d74cac3c6f6e37dd522cfd05f83");
 eq("peer_checks_failed",review.new_binding_comparisons.failed,0);eq("peer_checks_passed",review.new_binding_comparisons.passed,56);
 eq("observer_calls",review.observer.invocations,1);eq("observer_closed",review.observer.closed,true);eq("observer_bytes",review.observer.selected_header_bytes,888);
 eq("second_role",review.selected_second_role,request.scope.second_role);eq("second_path",review.selected_second_path,request.scope.second_path);
 eq("peer_readback_commit",readback.commit,"57f800bd9f7607a33709cbb67f74287ad0dbac1e");eq("peer_readback_tree",readback.root_tree,"efdff6d3ae89c45663b313fb27868efc1cd3b288");
 eq("peer_readback_parent",readback.sole_parent,review.reviewed_commit);eq("peer_readback_paths",readback.path_count,14);eq("peer_readback_new_raws",readback.new_raw_readbacks.length,8);
 eq("peer_readback_exact",readback.all_paths_exact,true);eq("peer_readback_failures",readback.failures,[]);
 eq("Root_original_closed",review.Root_ledger.original_scope_closed,true);eq("peer_proof_acceptance",review.proof_acceptance,false);
 return {schema:"p196.root.canonical_bridge.postcustody_consumer.v1",status:"PASS_CURRENT_SAVED_ORIGINAL_BINDING",passed:rows.length,failed:0,rows,source_operations_replayed:0,decoder_invocations:0,proof_acceptance:false};
}