function checkReport(R,T,E,H){
const checks=[],q=(name,ok)=>checks.push({name,pass:!!ok}),A=JSON.parse(T.api),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),m=A.module,ep=A.endpoints[0];
q("strict current STANDARD schema",R.schema==="p196-independent-source-api-review-v1"&&T.strict_contract.includes('STANDARD = "'+R.schema+'"'));
q("strict SOURCE_API_PASS_NATIVE_PENDING status",R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.native_acceptance===false&&R.checks_failed===0);
q("exact reviewed current snapshot",R.reviewed_commit==="52a09bd1c6bc23566b93159792a5f65e72098457"&&R.module===m&&eq(R.endpoints,A.endpoints));
for(const role of["source","audit"]){q("all actual origin aliases "+role,[R[role+"_origin"],R[role+"_origin_commit"],R[role].commit].every(x=>x===A[role+"_origin"]));q("complete actual file "+role,R[role].path===A[role+"_path"]&&R[role].bytes===H(T[role]).bytes&&R[role].sha256===H(T[role]).sha256&&R[role].git_blob===H(T[role]).git_blob);}
for(const k of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])q("strict complete map "+k,eq(R[k],A[k])&&eq(Object.keys(R[k]),[ep]));
q("all full aliases numeric one",["full_endpoint_count","full_type_count","explicit_imported_types"].every(k=>typeof R[k]==="number"&&R[k]===1));
q("strict full audit/source byte equality",R.full_expanded_audit_matches_public_type_byte_for_byte===true&&R.raw_public_types[ep]===R.raw_expanded_types[ep]&&R.full_public_types[ep]===R.raw_public_types[ep].trim()&&R.full_expanded_types[ep]===R.raw_expanded_types[ep].trim());
q("strict exact eight callers",R.explicit_argument_counts[ep]===8&&eq(R.argument_order[ep],["k","W","d","hcanon","hW","h0","h1","h2"]));
q("source review blockers absent",eq(R.blockers,[])&&eq(R.candidate_source_corrections,[])&&eq(R.reviewer_only_corrections,[]));
q("distinct current author reviewer",R.reviewer_agent==="/root"&&R.source_author_agent==="/root/verification_access"&&R.reviewer_agent!==R.source_author_agent&&R.independent_review===true);
q("prior target consultation disclosed",R.reviewer_participation.includes("suggested assessing")&&R.reviewer_participation.includes("did not author"));
q("source count and references exact",R.checks_passed===129&&R.whole_input_reference_count===17&&R.whole_input_reference_bytes===220623&&E.length===17);
q("all compiler/kernel claims pending",R.lean_compiler_invoked===false&&R.lean_parse_verified===false&&R.kernel_verified===false&&R.observed_axioms===null&&R.p196_resolved===false);
q("current supplier genuine distinct from native",R.dependency_boundary.current_supplier.source_origin==="fc0768763f6e6286855c2af11ca79b1e28ce167b"&&R.dependency_boundary.current_genuine.commit==="e627a79eef16787d183b66ab2f08ca78662e1d1a"&&R.dependency_boundary.native_pending===true);
q("new bounded diagnostics qualified",R.check_counting.diagnostic_models===3&&R.check_counting.diagnostic_assignments===228&&R.check_counting.diagnostic_satisfying_cases===43);
for(const[k,v]of Object.entries(R.operations))q("review operation boundary "+k,v===0);
q("global status UNDECIDED",R.original196_status==="UNDECIDED");
return checks;
}
module.exports={checkReport};