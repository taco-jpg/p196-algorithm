function checkReport(r){
const C=[],A=(id,p)=>C.push({id,passed:!!p}),ep="P196.Actual196NongrowthAdjacency.OneSevenSixCarryPortIncomingProfile.actual196_one_seven_six_carry_port_incoming_profile",pair="1b5edc0520ff46bbb78056f43a3601fc9b119048";
A("schema",r.schema==="p196-independent-source-api-review-v1");A("status",r.status==="SOURCE_API_PASS_NATIVE_PENDING");A("pair",r.reviewed_commit===pair);
for(const k of["source","audit"]){A(k+":origin",r[k].commit===pair&&r[k+"_origin"].commit===pair);A(k+":aliases",r[k].git_blob===r[k].git_blob_sha1&&r[k].git_blob.length===40);A(k+":hash",/^[0-9a-f]{64}$/.test(r[k].sha256));}
A("source bytes",r.source.bytes===12943);A("audit bytes",r.audit.bytes===1823);A("one endpoint",JSON.stringify(r.endpoints)===JSON.stringify([ep]));
A("full maps",r.full_public_types[ep]===r.full_expanded_types[ep]);A("raw maps",r.raw_public_types[ep]===r.raw_expanded_types[ep]&&r.raw_public_types[ep].trim()===r.full_public_types[ep]);
A("full literal audit",r.raw_public_and_audit_byte_identical===true&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
A("caller count",r.explicit_argument_counts[ep]===11);A("caller order",JSON.stringify(r.argument_order[ep])===JSON.stringify(["k","W","d","hk","hcanon","hW","h0","h1","h2","hlow","hhigh"]));
A("full text read",r.source_read_completely&&r.audit_read_completely);A("current passed",r.checks_passed===153&&r.checks_failed===0&&r.blockers.length===0);
A("prior reuse explicit",r.baseline_review_reuse.actual_source_checks===136&&r.baseline_review_reuse.reexecuted_old_checks===0);
A("repair only",r.exact_repair.byte_delta===1&&r.exact_repair.full_forward_inverse===true);
A("native pending",r.native_acceptance===false&&r.observed_native_axioms.length===0);
A("failure bound",r.previous_native_failure.saved_acceptance.commit==="b725802bfcf245d75bee40c0d95508bb5c612a54"&&r.previous_native_failure.failed_object===null);
A("authorship disclosure",r.repair_author.includes("Incoming")&&r.independence_disclosure.includes("independently"));
A("findings",r.mathematical_findings_count===10&&r.mathematical_findings.length===10);
A("no forbidden operation",r.scalar_census_invocations===0&&r.original_endpoint_actions===0&&r.binary_reads===0&&r.archive_validator_actions===0&&r.accepted_proof_reexecutions===0&&r.native_actions===0&&r.ref_mutations===0);
return{passed:C.filter(x=>x.passed).length,failed:C.filter(x=>!x.passed).length,checks:C};
}