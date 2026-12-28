
function checkReport(I,R,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true}),E=(name,a,b)=>C(name,JSON.stringify(a)===JSON.stringify(b)),F=k=>I.references[k].body,S=JSON.parse(F("STATIC_INPUTS.json")),K=JSON.parse(F("PARSER_CONTRACT.json"));
 E("exact review schema",R.schema,"p196-task42-union126-original-parser-independent-review-v1");
 E("source only pending status",R.status,"SOURCE_CONTROL_PASS_ACTUAL_ORIGINAL_PENDING");
 E("current reviewed source",R.reviewed_commit,I.reviewed_commit);
 E("source origin string",R.source_origin,I.reviewed_commit);
 E("source origin commit string",R.source_origin_commit,I.reviewed_commit);
 E("actual source tree",R.reviewed_tree,JSON.parse(F("core-meta")).tree.sha);
 E("actual author final",R.author_final,I.author_final);
 C("distinct current reviewer",R.reviewer_agent==="/root/verification_access"&&R.source_author_agent==="/root");
 E("whole parser pin",H(F("native_transcript_parser.cjs")),{bytes:R.source.bytes,sha256:R.source.sha256,git_blob:R.source.git_blob});
 E("whole static pin",H(F("STATIC_INPUTS.json")),{bytes:R.static_inputs.bytes,sha256:R.static_inputs.sha256,git_blob:R.static_inputs.git_blob});
 E("whole contract pin",H(F("PARSER_CONTRACT.json")),{bytes:R.contract.bytes,sha256:R.contract.sha256,git_blob:R.contract.git_blob});
 E("actual native source",R.current_native_source,S.source_core);
 E("actual native tree",R.current_native_source_tree,K.current_native_source_tree);
 E("fixed exact counts",R.fixed_counts,S.fixed_counts);
 E("complete full type inventory",R.full_type_inventory,S.fullTypes);
 E("all eight endpoints",R.endpoints,S.scope_template.targets[0].endpoints);
 E("numeric imported eight",R.explicit_imported_types,8);
 E("current source original authority",R.source_and_audit_authorities.source.commit,S.scope_template.targets[0].source_origin_commit);
 E("current audit original authority",R.source_and_audit_authorities.audit.commit,S.scope_template.targets[0].audit_origin_commit);
 E("current432 independent checks",R.checks_passed,432);
 E("zero check failures",R.checks_failed,0);
 E("author104 separately attributed",R.author_checks_separately_attributed,104);
 E("no author suite replay",R.author_suite_replayed,false);
 E("no prior synthetic replay",R.prior_synthetic_suite_replayed,false);
 E("complete30 inputs",R.complete_reference_count,I.ordinary_reference_count);
 E("complete input bytes",R.complete_reference_bytes,I.ordinary_reference_bytes);
 for(const[k,ref]of Object.entries(I.references)){const{body,...pin}=ref;E("complete report input "+k,R.complete_reference_manifest[k],pin);}
 E("sixteen substantive findings",R.findings.length,16);
 E("no current blocker",R.blockers,[]);E("no candidate correction",R.candidate_corrections,[]);
 E("observer correction disclosed",R.reviewer_corrections[0].kind,"REVIEWER_ONLY_PREFIX_BOUNDARY");
 E("source unchanged by observer",R.reviewer_corrections[0].candidate_changed,false);
 E("no runtime activation approval",R.runtime_activation_approval,false);
 E("no native acceptance",R.native_acceptance,false);
 E("no actual original parser invocation",R.actual_original_invocation,false);
 E("no synthetic parser invocation",R.synthetic_parser_invocation,false);
 C("all operational counters zero",Object.values(R.operations).every(v=>v===0));
 E("Root external latch owner",R.one_shot_owner,"Root");
 E("all material qualifications retained",R.qualifications,K.qualifications);
 const failed=checks.filter(x=>!x.pass);return{schema:"p196-task42-parser-independent-report-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failures:failed.map(x=>x.name)};
}
