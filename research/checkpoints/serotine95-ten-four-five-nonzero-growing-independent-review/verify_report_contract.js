function verifyNonzeroReport(r,i,result,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ep=result.endpoints[0];
 add("standard native-compatible source schema",r.schema==="p196-independent-source-api-review-v1");
 add("exact source-only status",r.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("current paired reviewed commit",r.reviewed_commit===i.config.pair);
 for(const role of ["source","audit"]){const p=H(i[role].content),b=r[role];add(role+" exact paired origin",b.commit===i.config.pair&&b.path===i[role].path);add(role+" complete hash aliases",b.bytes===p.bytes&&b.sha256===p.sha256&&b.git_blob===p.git_blob&&b.git_blob_sha1===p.git_blob);add(role+" explicit origin aliases",same(r[role+"_origin"],b)&&r[role+"_snapshot"]===i.config.pair);}
 add("exact module and full1 endpoint",r.module===i.config.module&&same(r.endpoints,result.endpoints));
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])add("complete "+k,same(r[k],result[k])&&Object.keys(r[k]).length===1);
 add("both complete equality flags",r.full_expanded_audit_matches_public_type_byte_for_byte===true&&r.raw_public_and_audit_byte_identical===true);
 add("thirteen full callers and aliases",r.explicit_argument_counts[ep]===13&&r.public_argument_counts[ep]===13&&same(r.argument_order[ep],result.argument_order[ep]));
 add("raw and trimmed type sizes",r.raw_type_pins[ep].bytes===1911&&r.trimmed_type_pins[ep].bytes===1905);
 add("source audit completely read",r.source_read_completely===true&&r.audit_read_completely===true);
 add("actual current ninety independent checks",r.checks_passed===90&&r.checks_failed===0&&result.checks_passed===90&&result.checks_failed===0);
 add("no requested source correction or blocker",r.blockers.length===0&&r.source_corrections_requested.length===0);
 add("eleven separate mathematical findings",r.mathematical_findings_count===11&&r.mathematical_findings.length===11);
 add("no native or parser acceptance inferred",r.native_acceptance===false&&r.lean_parser_execution===false&&r.observed_native_axioms===null);
 add("actual source imports preserved",same(r.direct_imports,i.source.content.match(/^import .+$/gm).map(x=>x.slice(7)))&&same(r.imports,r.direct_imports));
 add("exact source and audit axiom commands",same(r.resolved_source_axiom_commands,[ep])&&same(r.audit_axiom_commands,[ep])&&same(r.source_axiom_commands,["actual196_ten_four_five_nonzero_growing_incoming_profile"]));
 add("current corrected provider origin",r.provider_bindings.tenfour.source.commit==="ba06d35439e541c9f93c1344960830221da1a52b"&&r.provider_bindings.tenfour.genuine_source_review.commit==="e188bd323d39250d8416d5866d39039ff9ea6f1d");
 add("current NineZero source and genuine peer",r.provider_bindings.ninezero.source.commit==="9cbff7cc9f4e69fb3ae82ee4751a92a47576a385"&&r.provider_bindings.ninezero.genuine_source_review.commit==="6c07acabf9ac641262ba7346f503f77390f0957a");
 add("source authorship and publication assistance disclosed",r.source_author==="Root95 /root"&&r.reviewer==="Incoming /root/incoming_repair_gate"&&r.independence_disclosure.includes("404"));
 add("closed dependency order stated",same(r.required_native_dependency_order,[...r.direct_imports,r.module]));
 add("no scalar native original binary ref or source edits",Object.values(r.operations).every(x=>x===0)&&r.reviewer_source_edits===0);
 return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
