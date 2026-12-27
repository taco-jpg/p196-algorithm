function checkReviewContract(R,Q,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:pass===true}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),I=JSON.parse(Q.files["AUTHOR_INPUTS.json"]),ep=Q.identity.endpoint;
 add("standard source-review schema",R.schema==="p196-independent-source-api-review-v1");
 add("source pass native pending",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("actual reviewed pair",R.reviewed_commit===Q.identity.pair);
 add("exact module",R.module===Q.identity.module);
 add("ordered full endpoint",same(R.endpoints,[ep]));
 add("no blockers",same(R.blockers,[])&&R.checks_failed===0);
 add("no native acceptance",R.native_acceptance===false&&R.lean_parse_verified===false);
 add("complete equality flag",R.full_expanded_audit_matches_public_type_byte_for_byte===true);
 add("complete raw equality flag",R.raw_public_and_audit_byte_identical===true);
 for(const role of ["source","audit"]){const p=R[role],r=I.records[role],h=H(r.content);
 add(role+" paired origin",p.commit===Q.identity.pair&&p.path===r.path);
 add(role+" bytes and SHA",p.bytes===h.bytes&&p.sha256===h.sha256);
 add(role+" native Git alias",p.git_blob_sha1===h.git_blob&&p.git_blob===h.git_blob);}
 const s=Q.files["candidate/Source.lean.txt"],a=Q.files["candidate/ImportedAudit.lean.txt"],m=[...s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],e=[...a.matchAll(/^example\b/gm)],raw=s.slice(m[0].index+m[0][0].length,s.indexOf(":=",m[0].index)),araw=a.slice(e[0].index+7,a.indexOf(":=",e[0].index));
 add("full1 source and imported types",m.length===1&&e.length===1&&R.explicit_imported_types===1);
 add("native full public map",same(R.full_public_types,{[ep]:raw.trim()}));
 add("native full expanded map",same(R.full_expanded_types,{[ep]:araw.trim()}));
 add("raw public map exact",same(R.raw_public_types,{[ep]:raw}));
 add("raw expanded map exact",same(R.raw_expanded_types,{[ep]:araw}));
 add("raw and trim equal",raw===araw&&H(raw).bytes===916&&H(raw.trim()).bytes===910);
 add("nine explicit arguments",R.explicit_argument_counts[ep]===9&&R.public_argument_counts[ep]===9);
 add("exact argument vector",same(R.argument_order[ep],["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
 add("both import aliases exact",same(R.imports,["P196.Foundations.LychrelDigitSums"])&&same(R.direct_imports,R.imports));
 add("read-complete flags",R.source_read_completely===true&&R.audit_read_completely===true);
 add("genuine current source authorship separated",R.reviewer!==R.source_author&&R.independence.current_source_author===false);
 add("all actual independent checks pass",R.checks.length===R.checks_passed&&R.checks.every(x=>x.pass===true));
 add("all16 findings retained",R.findings.length===16&&R.findings.every(x=>x.status==="PASS"));
 add("six accepted donors and one pending",R.donor_declarations.filter(x=>x.native_accepted).length===6&&R.donor_declarations.filter(x=>!x.native_accepted).length===1&&R.pending_second_cell_binding.native_acceptance===false);
 add("both residual arms preserved",R.mathematical_outcome.both_arms_retained===true&&R.mathematical_outcome.exclusion_claim===false);
 add("all twelve SAME witness properties",R.mathematical_outcome.witness_properties.length===12);
 add("all author comparisons source-only",R.author_checks_attributed.passed===192&&R.author_checks_attributed.returned_text_reproduction_exact===true&&R.author_checks_attributed.counted_as_independent_checks===false);
 return{schema:"p196-source-review-contract-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
