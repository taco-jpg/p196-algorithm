"use strict";
function checkSource(input,H){
 const checks=[],check=(name,pass,detail)=>checks.push({name,pass:pass===true,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const expected={old:{bytes:33721,sha256:"6a0a0296bf78875ad2741805c3093585854e03d419c86d12a0f66b1ad8df2b8b",git_blob:"0321414c859a51a61cc7a817b191bf90dec41226"},current:{bytes:33715,sha256:"8586c56ae7107fd666250224c8ad50d428129db5c41f310ff7f5327033fcba34",git_blob:"e39696693af475187e1d51bab4c6afda3bf5089c"},audit:{bytes:5227,sha256:"a6ebf78e5e7c5ef675c04540e33a98221c929c6b99b834492ff77eb5ad93ca36",git_blob:"32647bd979f9999a7347c18f4be8833ad9559524"},review:{bytes:28080,sha256:"aa6a0a81f307914955217d29f86a009b7e767604a2cdbe90970af97b20b1026f",git_blob:"5a1b58423187876afb6d880dc6112db209f402e2"},log:{bytes:143132,sha256:"ad1ded96aa5e8064ac3618ef15ce8ce140891dbf37cead76dcffc4b5c6fb549b",git_blob:"0b3c6331fbab8a1e1def1f33670d092c8f561f24"},result:{bytes:503550,sha256:"f6d936ff8ed3ad7403e5a793a3646a64c65dbc97208ec3a21f2f8324f0c4ceff",git_blob:"1817a601ed4335fb337f58edf2e82c997cb65a2e"}};
 check("current_schema",input.schema==="p196-six-site-simp-current-check-input-v1");
 for(const [key,text]of Object.entries({old:input.originalSource,current:input.source,audit:input.audit,review:input.previousReviewText,log:input.originalLog,result:input.parserResultText}))check("complete_"+key+"_pin",eq(H(text),expected[key]));
 const rv=JSON.parse(input.previousReviewText),result=JSON.parse(input.parserResultText),old=input.originalSource.split("\n"),now=input.source.split("\n"),locations=[517,518,545,546,576,577];
 check("six_measured_patch_locations",eq(input.patches.map(x=>x.line),locations));
 const forward=old.slice(),inverse=now.slice();
 for(const patch of input.patches){check("literal_site_"+patch.line,old[patch.line-1]===patch.before&&now[patch.line-1]===patch.after&&patch.after===patch.before.replace("simpa only","simp only"));forward[patch.line-1]=patch.after;inverse[patch.line-1]=patch.before;}
 check("entire_forward_source",forward.join("\n")===input.source);
 check("entire_inverse_source",inverse.join("\n")===input.originalSource);
 check("exact_six_byte_delta",H(input.source).bytes===H(input.originalSource).bytes-6);
 const decls=text=>{const rows=[...text.matchAll(/^(?:private )?(?:theorem|lemma|def|abbrev|structure|inductive) ([^\s(:]+)/gm)];return rows.map((m,i)=>({name:m[1],text:text.slice(m.index,i+1<rows.length?rows[i+1].index:text.length)}));};
 const od=decls(input.originalSource),nd=decls(input.source),changed=od.filter((x,i)=>x.text!==nd[i]?.text).map(x=>x.name);
 check("39_declaration_names_literal",od.length===39&&eq(od.map(x=>x.name),nd.map(x=>x.name)));
 check("only_three_private_profiles_changed",eq(changed,["incoming_ten_four_sixteen_nine_profile","incoming_five_two_eight_four_profile","incoming_two_eleven_three_twelve_profile"]));
 check("36_other_declarations_literal",od.filter((x,i)=>x.text===nd[i]?.text).length===36);
 check("all_headers_literal",od.every((x,i)=>x.text.split(":=")[0]===nd[i].text.split(":=")[0]));
 check("both_public_proofs_literal",od.filter(x=>x.name.startsWith("actual196_")).length===2&&od.filter(x=>x.name.startsWith("actual196_")).every(x=>nd.find(y=>y.name===x.name)?.text===x.text));
 for(const key of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types","argument_order","explicit_argument_counts","lean_imports"])check("literal_"+key,eq(input.api[key],rv[key]));
 check("two_complete_public_types_present",Object.values(input.api.raw_public_types).every(t=>input.source.includes(t)));
 check("two_complete_expanded_audits_present",Object.values(input.api.raw_expanded_types).every(t=>input.audit.includes(t)));
 check("nine_callers_each",Object.values(input.api.explicit_argument_counts).length===2&&Object.values(input.api.explicit_argument_counts).every(n=>n===9));
 check("actual_current_source_origin",input.api.source_origin==="51b318898955a6b7dc3fa2120e7524733304c152"&&input.api.source_origin_commit===input.api.source_origin&&input.api.source.commit===input.api.source_origin&&eq({bytes:input.api.source.bytes,sha256:input.api.source.sha256,git_blob:input.api.source.git_blob},expected.current));
 check("original_audit_origin_retained",input.api.audit_origin===rv.audit_origin&&input.api.audit_origin_commit===rv.audit_origin_commit&&eq(input.api.audit,rv.audit));
 check("actual_source_commit_tree",input.coreMetadata.sha===input.api.source_origin&&input.coreMetadata.tree.sha==="51331425feee77a066c6029b95b2081e580c960d"&&input.coreMetadata.parents.length===1&&input.coreMetadata.parents[0].sha==="9de89761479d68446ab8d09dadaed91fe22029ad");
 check("original_parser_result_reused",result.transcript_valid===true&&result.checks_passed===601&&result.checks_failed===0&&result.identity.head==="f9246e60846872df3198093ab526af687c0419f3");
 check("original_partial_outcome",result.accepted_module_count===5&&result.accepted_endpoint_count===13&&result.failed_stages.length===1&&result.failed_stages[0]==="06-compile"&&result.partition.failed[0]===input.api.module&&result.partition.unattempted.length===1);
 const diagnostics=input.originalLog.split("\n").filter(l=>l.includes("TenFourSixteenNineReturnFrontier.lean:")&&l.includes("error:"));
 check("six_original_lint_diagnostics",diagnostics.length===6&&locations.every(n=>diagnostics.some(l=>l.includes(".lean:"+n+":4: error: try 'simp' instead of 'simpa'"))));
 check("no_placeholders_or_declared_axioms",!/(^|\n)\s*(?:axiom\b|constant\b)/.test(input.source)&&!/\b(?:sorry|admit)\b/.test(input.source));
 check("no_native_upgrade",input.api.native_acceptance===false&&input.api.lean_compiler_invoked===false&&input.api.p196_resolved===false);
 return{schema:"p196-six-site-simp-current-check-result-v1",status:checks.every(c=>c.pass)?"AUTHOR_SOURCE_PASS_NATIVE_PENDING":"AUTHOR_CHECK_FAILED",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,native_processes:0,original_requests:0,parser_invocations:0,old_proof_or_scalar_replays:0,p196_resolved:false};
}
module.exports={checkSource};
