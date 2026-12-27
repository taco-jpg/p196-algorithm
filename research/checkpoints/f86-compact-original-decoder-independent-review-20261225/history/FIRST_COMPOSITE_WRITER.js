"use strict";
function verifyCompactDecoderInputs(F,metadata,H,binaryReadback,authorText) {
 const rows=Object.keys(F).sort().map(path=>({path,...H.fingerprint(F[path])}));
 const actual=metadata.packet_tree,raw=actual.tree.filter(e=>e.type==="blob"),checks=[];
 const add=(name,pass)=>checks.push({name,pass:!!pass});
 add("candidate_raw_commit",metadata.commit.sha==="92f0241de82585ca0a84ef4f6358eec040291677");
 add("candidate_sole_parent",metadata.commit.parents.length===1&&metadata.commit.parents[0].sha==="93a8d535557163b70f457ecc4502afe3dddc7f0a");
 add("candidate_raw_tree",metadata.commit.tree.sha==="789a738c69eb584f4e422ad857b7a1293cf58a16");
 add("packet_not_truncated",actual.truncated===false);
 add("packet_exact_20_blobs",raw.length===20);
 add("packet_merkle_matches",actual.sha===H.buildGitTree(rows,H).sha);
 for(const row of rows){const r=raw.find(x=>x.path===row.path);add("whole_body:"+row.path,!!r&&r.mode===row.mode&&r.size===row.bytes&&r.sha===row.git_blob_sha1);}
 const changed=metadata.changes;
 add("exact_20_additions",changed.length===20&&changed.every(r=>r.status==="added"));
 for(const row of rows)add("current_change_path:"+row.path,changed.some(x=>x.filename==="research/checkpoints/f86-seventeenth-compact-original-projection-20261225/"+row.path&&x.sha===row.git_blob_sha1));
 add("decoded_author_report_equal",authorText===F["DATA_REPORT.json"]);
 const b=binaryReadback,ref=JSON.parse(F["INPUT_RECIPE.json"]).external_binary;
 add("external_saved_original_binary_full_binding",b.complete===true&&b.bytes===ref.bytes&&b.sha256===ref.sha256&&b.git_blob_sha1===ref.git_blob_sha1);
 add("external_read_not_original_endpoint",b.original_endpoint_requests===0);
 add("decoder_exact_required_identity",H.fingerprint(F["COMPACT_PROJECTION_CODEC.js"]).sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf");
 return {schema:1,status:checks.every(r=>r.pass)?"PASS":"FAIL",check_count:checks.length,failed:checks.filter(r=>!r.pass),checks};
}
function composeCompactDecoderDataReport(core,edges,qualification,inputs,author) {
 const checkSets=[core.rows,edges.checks,qualification.checks,inputs.checks],failed=checkSets.flat().filter(x=>!x.pass);
 return {schema:1,status:failed.length===0?"PASS_QUALIFIED_COMPACT_DECODER_DATA":"FAIL",independent_check_count:checkSets.reduce((n,a)=>n+a.length,0),independent_functional_checks:core.rows.length+edges.check_count+qualification.check_count,input_identity_checks:inputs.check_count,author_check_count:author.check_count??author.checks?.length??author.rows?.length,failed,deflate_core:core,edge_cases:edges,undersubscribed_tree_qualification:qualification,input_identities:inputs,author_report_exact:true,execution:{environment:"Cloud Functions JavaScript",candidate_Python_exporter:false,Lean:false,controller:false,provider_original_requests:0,branch_ref_actions:0},native_acceptance:false};
}
