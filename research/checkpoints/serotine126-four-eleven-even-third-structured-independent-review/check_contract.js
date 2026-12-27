function checkFourEvenReportContract(R,C,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const A=JSON.parse(C.files["API_BINDINGS.json"]),ep=A.endpoints[0],source=C.files["sources/FourElevenEvenThirdIncomingProfile.lean.txt"],audit=C.files["sources/ImportedAudit.lean.txt"];
 add("native report schema",R.schema==="p196-independent-source-api-review-v1");
 add("current pending status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("actual reviewed source commit",R.reviewed_commit===C.core&&R.source_origin_commit===C.core);
 add("exact module",R.module===A.module);
 add("exact endpoint array",eq(R.endpoints,A.endpoints));
 add("no blockers",eq(R.blockers,[])&&R.checks_failed===0);
 add("all independent check results counted",R.checks_passed===R.checks.length&&R.checks.every(x=>x.pass===true));
 add("native acceptance explicitly false",R.native_acceptance===false);
 add("parsing/elaboration explicitly unclaimed",R.lean_parse_verified===false&&R.parsing_or_elaboration_claim===false);
 add("whole audit equality flag",R.full_expanded_audit_matches_public_type_byte_for_byte===true&&R.raw_public_and_audit_byte_identical===true);
 for(const[role,text,path]of[["source",source,"sources/FourElevenEvenThirdIncomingProfile.lean.txt"],["audit",audit,"sources/ImportedAudit.lean.txt"]]){
  const p=H(text),e=R[role];add(role+" actual origin",e.commit===C.core);add(role+" exact path",e.path===C.prefix+"/"+path);add(role+" bytes",e.bytes===p.bytes);add(role+" SHA256",e.sha256===p.sha256);add(role+" required Git alias",e.git_blob_sha1===p.git_blob&&e.git_blob===p.git_blob);
 }
 const m=/^theorem actual196_four_eleven_even_third_incoming_profile\b/m.exec(source),sr=source.slice(m.index+m[0].length,source.indexOf(":=",m.index)),a=/^example\b/m.exec(audit),ar=audit.slice(a.index+a[0].length,audit.indexOf(":=",a.index));
 add("exact public type map",eq(R.full_public_types,{[ep]:sr.trim()}));
 add("exact audit type map",eq(R.full_expanded_types,{[ep]:ar.trim()}));
 add("exact raw public map",eq(R.raw_public_types,{[ep]:sr}));
 add("exact raw audit map",eq(R.raw_expanded_types,{[ep]:ar}));
 add("raw/full type lengths",sr===ar&&H(sr).bytes===2911&&H(sr.trim()).bytes===2905&&R.raw_type_bytes===2911&&R.trimmed_type_bytes===2905);
 add("exact thirteen caller order",eq(R.argument_order[ep],["k","W","b","c","d","hk","hcanon","hW","hbb","hcb","h0","h1","h2"]));
 add("full and argument counts",R.full_type_count===1&&R.explicit_imported_types===1&&R.explicit_argument_counts[ep]===13);
 add("Foundation-only dependency",eq(R.direct_imports,["P196.Foundations.LychrelDigitSums"]));
 add("unchanged strict options",eq(R.strict_options,{autoImplicit:false,"Elab.async":false,maxRecDepth:100000,maxHeartbeats:4000000}));
 add("all sixteen explicit findings",R.findings.length===16&&R.findings.every(x=>x.status==="PASS"));
 add("independent author-check accounting",R.author_checks.checks_passed===153&&R.author_checks.checks_failed===0&&R.author_checks.independent_counted===false);
 add("actual author final",R.author_documentary_final===C.final&&C.final_metadata.parents.length===1&&C.final_metadata.parents[0].sha===C.core);
 add("no new execution or custody claim",Object.values(R.operations).every(x=>x===0)&&R.observed_native_axioms===null);
 add("failure localization remains unknown",R.failed_native_history.diagnosis.measured_location===null&&R.failed_native_history.returncode===-6&&R.failed_native_history.accepted_module_count===12);
 add("historical tactic contribution disclosed",R.independence.prior_contribution.includes("simp_all")&&R.independence.current_author==="Incoming / incoming_repair_gate");
 add("candidate unchanged by reviewer",eq(R.source_corrections_requested,[])&&R.reviewer_qualification.candidate_corrections_requested.length===0);
 return{schema:"p196-source-review-native-contract-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass)};
}
