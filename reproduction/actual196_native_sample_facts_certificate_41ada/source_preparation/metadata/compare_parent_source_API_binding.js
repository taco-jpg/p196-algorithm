function compareSampleParentAPIBinding(input,pinText){
 const rows=[],check=(id,a,b)=>rows.push({id,pass:JSON.stringify(a)===JSON.stringify(b),actual:a,expected:b});
 const peer=JSON.parse(input.peer_raw),root=JSON.parse(input.root_raw),source=pinText(input.sample_source_raw);
 check('peer/raw_identity',pinText(input.peer_raw),{bytes:4423,sha256:'3851b0c49d597ea4022a1be90b5f04bf9faa057cbf121dff4c7750048d96666c',git_blob:'d94055bbbc7ca7590fbd61bf1f95fe5c78822324'});
 check('Root/raw_identity',pinText(input.root_raw),{bytes:1437,sha256:'d9ee859401be58ac4081b8a1917582c174cbb73efca5e93efa270bfc5acc0c83',git_blob:'0dafa0b53c5a8ec3372a9667d8b56cbdfd62b8ab'});
 check('peer/status',peer.status,'PASS_NATIVE_SAMPLE_UNIT_CONTINUATION_SOURCE_API');
 check('Root/status',root.status,'PASS_ROOT_NATIVE_SAMPLE_UNIT_CONTINUATION_SOURCE_API');
 check('peer/source',{bytes:peer.source_bytes,sha256:peer.source_sha256,git_blob:peer.source_git_blob},source);
 check('Root/source',root.source,source);
 check('peer/source_commit',peer.reviewed_commit,'3ca2d2cdc471e069bdf6bbb81b9b468cc0498c10');
 check('Root/source_commit',root.source_commit,peer.reviewed_commit);
 check('Root/independent_commit',root.independent_review_commit,'ff3ac5797d1eb318e592cf1ffc0b187359e1b164');
 check('Root/independent_pin',root.independent_review,pinText(input.peer_raw));
 check('peer/inherited_scope',[peer.accepted_imports,peer.complete_target_closure],[38,39]);
 check('Root/inherited_scope',[root.accepted_imports,root.total_closure],[38,39]);
 check('Root/ordered_endpoints',root.endpoints,peer.ordered_endpoints);
 check('scope/FULL_still_pending',[peer.full_kernel_acceptance,root.full_kernel_acceptance,root.object],[false,false,null]);
 check('scope/source_only',[peer.reviewed_source_status,root.source_status,peer.source_compiler_calls,root.source_compiler_calls],['UNCOMPILED_SOURCE_ONLY','UNCOMPILED_SOURCE_ONLY',0,0]);
 const failed=rows.filter(x=>!x.pass);
 return {schema:'p196-sample-facts-parent-source-api-binding-comparisons-v1',passes:rows.length-failed.length,failures:failed.length,rows,old_167_source_checks_replayed:0,old_109_preparation_checks_replayed:0,subject_calls:0,compiler_calls:0,decoder_calls:0,original_calls:0};
}

