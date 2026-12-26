function checkElevenSourceReportContract(r,a) {
 const out=[],c=(name,pass)=>out.push({name,pass:!!pass}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 c("schema",r.schema==="p196-independent-source-api-review-v1");c("status",r.status==="SOURCE_API_PASS_NATIVE_PENDING");
 c("actual pair",r.reviewed_commit==="eb13d187e1003631e739c678b3b85e938d3ba06e");
 c("module and endpoints",r.module===a.module&&eq(r.endpoints,a.endpoints));c("no blockers",eq(r.blockers,[])&&r.checks_failed===0);
 c("native pending",r.native_acceptance===false&&r.lean_parse_verified===false);c("full1",r.explicit_imported_types===1);
 for(const role of ["source","audit"]){c(role+" origin",r[role].commit===a[role].commit&&r[role].path===a[role].path);c(role+" bytes and digest",r[role].bytes===a[role].bytes&&r[role].sha256===a[role].sha256);c(role+" required Git identity",r[role].git_blob_sha1===a[role].git_blob&&r[role].git_blob===a[role].git_blob);}
 c("full public type",eq(r.full_public_types,a.full_public_types));c("full expanded audit type",eq(r.full_expanded_types,a.full_expanded_types));
 c("raw public type",eq(r.raw_public_types,a.raw_public_types));c("raw expanded audit type",eq(r.raw_expanded_types,a.raw_expanded_types));
 c("literal full audit",r.full_expanded_audit_matches_public_type_byte_for_byte&&r.raw_public_and_audit_byte_identical);
 c("all explicit caller arguments",eq(r.argument_order,a.argument_order)&&eq(r.explicit_argument_counts,a.explicit_argument_counts));
 return out;
}
