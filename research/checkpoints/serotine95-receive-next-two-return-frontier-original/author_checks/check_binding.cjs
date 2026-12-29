"use strict";
function run(input,H){
 const rows=[],ck=(id,pass)=>rows.push({id,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const b=JSON.parse(input.binding_files["binding/ACTUAL_SOURCE_BINDING.json"]),c=JSON.parse(input.binding_files["binding/REVIEW_CONTRACT.json"]),g=JSON.parse(input.binding_files["binding/ACTUAL_GIT_TREE.json"]),source=input.actual_source;
 ck("actual-core-identity",b.source_commit===source.commit&&b.source_tree===source.tree&&b.source_subtree===source.subtree&&b.reviewed_source_commit===source.commit);
 ck("actual-core-ancestry",g.commit.sha===source.commit&&g.commit.tree.sha===source.tree&&g.commit.parents.length===1&&g.commit.parents[0].sha===input.config.acceptance_commit);
 ck("actual-prefix",b.source_prefix===input.config.preparation_prefix);
 ck("actual-scope",same(b.scope,{groups:1,modules:2,endpoints:3,original_stage_receipts:6,selected_members:17,historical_providers:138}));
 ck("21-bound-source-leaves",b.source_files.length===21&&g.subtree.tree.filter(x=>x.type==="blob").length===21&&g.subtree.sha===source.subtree);
 for(const row of b.source_files){const rel=row.path.slice(input.config.preparation_prefix.length+1),p=H(input.files[rel]),leaf=g.subtree.tree.find(x=>x.path===rel);ck("source-file:"+rel,same(p,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob}));ck("actual-git-leaf:"+rel,leaf&&leaf.mode==="100644"&&leaf.type==="blob"&&leaf.sha===p.git_blob&&leaf.size===p.bytes);}
 ck("21-whole-core-readbacks",g.whole_readback.length===21&&g.whole_readback.every(x=>x.commit===source.commit&&x.exact===true&&x.whole_body_read===true));
 ck("current-contract-identity",c.reviewed_source_commit===source.commit&&c.source_tree===source.tree&&c.source_subtree===source.subtree&&c.status==="ACTUAL_SOURCE_BOUND_CURRENT_CONTROLS_PENDING");
 ck("current-contract-schema",c.report_schema==="p196-one-bundle-next-two-return-frontier-receiver-control-review-v1"&&c.report_directory===input.config.preparation_prefix+"/control-reviews/");
 ck("current-author-excluded",c.author==="Native117 /root/native117_retry"&&b.source_author===c.author&&c.two_distinct_non_author_reviewers_required===true);
 for(const [field,path]of[["receiver_pin","receive_originals.py"],["validator_pin","validate_originals.py"],["workflow_pin","workflow_candidate.yml.txt"],["prepared_plan_pin","RECEIVE_PLAN.json"]]){ck("binding-program:"+field,same(b[field],H(input.files[path])));ck("contract-program:"+field,same(c[field],H(input.files[path])));}
 ck("null-receiving-carrier",b.current_received_carrier===null);
 ck("no-receiver-intake",b.current_receiver_transport_invocations===0&&b.original_transcript_requests===0&&b.transcript_parser_invocations===0&&b.native_processes===0&&b.owned_ref_mutations===0);
 ck("acceptance-authority",b.accepted_result_origin.commit===input.config.acceptance_commit&&b.accepted_result_origin.git_blob===input.refs.result.pin.git_blob&&b.accepted_authority_origin.git_blob===input.refs.authority.pin.git_blob);
 ck("baseline-authority",b.baseline.source_commit===input.config.baseline_source&&b.baseline.binding===input.config.baseline_binding&&b.baseline.author_final===input.config.baseline_author_final);
 const failures=rows.filter(x=>!x.pass);return{schema:"native117-next2-receiver-actual-binding-checks-v1",checks_passed:rows.length-failures.length,checks_failed:failures.length,failures,checks:rows};
}module.exports={run};
