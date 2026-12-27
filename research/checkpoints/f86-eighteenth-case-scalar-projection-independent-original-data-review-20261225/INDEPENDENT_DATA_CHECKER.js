"use strict";
function verifyScalarOriginalPreparation(input,H){
 const {files,git,authority}=input,records=[];
 const check=(id,pass)=>records.push({id,pass:pass===true}),eq=(a,b)=>H.canon(a)===H.canon(b),B=p=>{if(typeof files[p]!=="string")throw Error("Missing whole input "+p);return files[p];},J=p=>JSON.parse(B(p));
 const fp=s=>H.fingerprint(s),root="research/checkpoints/f86-eighteenth-case-scalar-projection-original-data-20261225";
 const scope=J("ORIGINAL_DATA_SCOPE.json"),delta=J("VERIFIER_DELTA.json"),contract=J("CURRENT_ORIGINAL_INPUT_CONTRACT.json"),old=B("baseline/VERIFY_CASE59_ORIGINAL.js"),current=B("VERIFY_CASE59_ORIGINAL.js");
 const paths=["COMPACT_PROJECTION_CODEC.js","CURRENT_ORIGINAL_INPUT_CONTRACT.json","ORIGINAL_DATA_SCOPE.json","VERIFIER_DELTA.json","VERIFY_CASE59_ORIGINAL.js","baseline/VERIFY_CASE59_ORIGINAL.js"];
 const rows=paths.map(path=>({path,...fp(B(path))})),actual=git.packet.tree.filter(r=>r.type==="blob");
 check("actual_current_commit",git.raw.sha==="8142ca71e8e0054ea8a7850d143ba021973bcaa9"&&git.normal.sha===git.raw.sha);
 check("actual_whole_tree",git.raw.tree.sha==="acba0e527071b4b764c7e328e8643dffc12a3373"&&git.normal.commit.tree.sha===git.raw.tree.sha);
 check("actual_ordered_parents",eq(git.raw.parents.map(p=>p.sha),["4d2ce64485c0de9f8e24e25f09242a9c42c73651","3791e673413df260eea21cddb13f3e075bf15610"]));
 check("complete_six_leaf_packet",git.packet.truncated===false&&actual.length===6&&new Set(actual.map(r=>r.path)).size===6);
 check("computed_packet_tree",H.buildGitTree(rows,H).sha===git.packet.sha&&git.packet.sha==="15bc365819992da9f7488e700066e056fdc9ca07");
 for(const r of rows){const a=actual.find(t=>t.path===r.path);check("actual_blob:"+r.path,!!a&&a.mode===r.mode&&a.sha===r.git_blob_sha1&&a.size===r.bytes);}
 check("exact_six_additions",git.normal.files.length===6&&git.normal.files.every(r=>r.status==="added"&&rows.some(t=>r.filename===root+"/"+t.path&&r.sha===t.git_blob_sha1)));
 const operations=[{before:"p196-r64-eighteenth-case-context-pruning-native-v1-receipt",after:"p196-r64-eighteenth-case-scalar-projection-native-v1-receipt"},{before:"current_source_review/INDEPENDENT_SOURCE_REVIEW.json",after:"scalar_source_review/INDEPENDENT_SOURCE_REVIEW.json"}];
 check("exact_two_literal_groups",eq(delta.operations,operations));
 let forward=old;for(let i=0;i<operations.length;i++){const o=operations[i];check("forward_unique:"+i,forward.split(o.before).length===2);forward=forward.replace(o.before,o.after);}
 check("whole_forward_exact",forward===current);
 let inverse=current;for(let i=operations.length-1;i>=0;i--){const o=operations[i];check("inverse_unique:"+i,inverse.split(o.after).length===2);inverse=inverse.replace(o.after,o.before);}
 check("whole_inverse_exact",inverse===old);
 check("baseline_verifier_identity",eq(fp(old),delta.baseline.identity)&&fp(old).bytes===21603&&fp(old).sha256==="a984646a0f337143ec72f59990aebffa4fc72f4281b4e0e3c533178134a22b78");
 check("current_verifier_identity",eq(fp(current),delta.current)&&fp(current).bytes===21604&&fp(current).sha256==="e8c94f4cff72adcb21120e9fbe2e6d6a6676872711d5eb8f5b3823b9f8c96878");
 check("scope_verifier_pins",eq(scope.verifier_baseline,delta.baseline)&&eq(scope.verifier_current,delta.current));
 check("exact_decoder_identity",fp(B("COMPACT_PROJECTION_CODEC.js")).sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf"&&fp(B("COMPACT_PROJECTION_CODEC.js")).bytes===14038&&fp(B("COMPACT_PROJECTION_CODEC.js")).git_blob_sha1==="38f6ef58238582c9335ef5c566da903827d98b06");
 check("delta_code_only",delta.algorithm_changed===false&&delta.execution===false&&delta.forward_exact===true&&delta.inverse_exact===true);
 check("prior_genuine_candidate",authority.prior.candidate.commit===delta.baseline.commit&&delta.baseline.commit==="135f946d651ef30c18a7da8970208baac4c21fa4");
 check("prior_review_code_only",authority.prior.status==="PASS_BOUNDED_CASE59_TWO_LITERAL_ORIGINAL_DATA_PREPARATION_REVIEW"&&authority.prior.actual_original_verifier_execution===0&&authority.prior.actual_decoder_execution===0);
 check("prior_review_readback_locators",delta.baseline.genuine_review==="893e05563282384eb877507928fecf8b4875f8d8"&&delta.baseline.readback==="3791e673413df260eea21cddb13f3e075bf15610");
 check("blocked_preparation_scope",scope.status==="BLOCKED_ORIGINAL_DATA_PREPARATION_PENDING_CURRENT_AUTHORITIES_AND_ACTUAL_OUTPUT"&&scope.accepted_inputs===59&&scope.exact_literal_changes===2);
 check("preparation_not_execution",scope.original_verifier_invoked===false&&scope.decoder_invoked===false&&scope.native_executions===0&&scope.original_endpoint_requests===0&&scope.ref_mutations===0);
 check("all_future_preparation_inputs_null",Object.keys(scope.required_future_inputs).length===7&&Object.values(scope.required_future_inputs).every(v=>v===null));
 check("unchanged_algorithm_and_decoder",scope.algorithm_unchanged===true&&scope.decoder_unchanged===true);
 check("root_only_intake",scope.new_originals_owner==="Root64"&&scope.old_originals_remain_closed===true);
 check("exact_current_source_candidate",scope.source===contract.source.commit&&scope.source==="a223cfcb0f566c413e8e4d089dd08f42aa564d7f");
 check("exact_native_scope",eq(contract.scope,{accepted_inputs:59,new_modules:1,new_endpoints:1,native_stages:3}));
 check("current_contract_inactive",contract.enabled===false&&contract.current_source_review===null&&contract.current_root_source_authentication===null&&contract.current_independent_controls===null);
 check("exact_current_source_review",authority.source.schema===1&&authority.source.status==="PASS_UNCOMPILED"&&authority.source.candidate.commit===scope.source);
 check("full_source_type_aliases",authority.source.complete_source_type===authority.source.full_type&&authority.source.complete_literal_audit_type===authority.source.full_literal_type);
 check("original17_14_five",authority.source.original_binders===17&&authority.source.original_premises===14&&authority.source.conclusion_implications===5);
 check("full_public_telescope_string",typeof authority.source.public_telescope==="string"&&authority.source.public_telescope.startsWith("\n"));
 check("root_source_authentication",authority.root.status==="PASS_ROOT_COMPLETE_SOURCE_AUTHENTICATION"&&eq(authority.root.candidate,authority.source.candidate));
 check("root_exact_full_types",authority.root.full_source_type===authority.source.complete_source_type&&authority.root.full_literal_type===authority.source.complete_literal_audit_type&&authority.root.public_telescope===authority.source.public_telescope);
 check("source_proof_changed_statement_preserved",authority.source.public_proof_changed===true&&authority.source.public_statement_unchanged===true&&authority.source.entire_public_suffix_unchanged===false);
 check("source_authentication_not_native",authority.root.native_acceptance===null&&authority.root.control_approval===null&&authority.root.compiled===false);
 check("current_literal_selects_real_source_schema",current.includes('sourceReview=JSON.parse(input.reference["scalar_source_review/INDEPENDENT_SOURCE_REVIEW.json"])')&&current.includes('run.schema==="p196-r64-eighteenth-case-scalar-projection-native-v1-receipt"'));
 const failed=records.filter(r=>!r.pass).length;
 return {schema:1,status:failed?"FAIL_SCALAR_CASE59_TWO_LITERAL_VERIFIER_DATA":"PASS_SCALAR_CASE59_TWO_LITERAL_VERIFIER_DATA",check_count:records.length,failed,records,phase:"CODE_ONLY_INACTIVE_ORIGINAL_DATA_PREPARATION",candidate:git.raw.sha,original_verifier_executions:0,decoder_executions:0,historical_suites_reexecuted:false,native_executions:0,original_endpoint_requests:0,actual_output:null,control_approval:null,native_acceptance:null};
}
