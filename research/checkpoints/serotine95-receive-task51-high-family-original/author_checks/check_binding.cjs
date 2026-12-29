"use strict";
function run(input,H){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass});
 const canonical=x=>JSON.stringify(x,(k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),eq=(a,b)=>canonical(a)===canonical(b);
 const C=input.config,F=input.files,B=input.binding_files,b=JSON.parse(B["binding/ACTUAL_SOURCE_BINDING.json"]),c=JSON.parse(B["binding/REVIEW_CONTRACT.json"]),g=JSON.parse(B["binding/ACTUAL_GIT_TREE.json"]),S=input.actual_source,SC=S.commit,BC=input.actual_binding.commit;
 ck("actual-core-identity",b.source_commit===SC.sha&&b.reviewed_source_commit===SC.sha&&b.source_tree===SC.tree.sha&&b.source_subtree===S.subtree);
 ck("actual-core-parent",SC.parents.length===1&&SC.parents[0].sha===C.parent&&b.parent===C.parent);
 ck("actual-binding-parent",BC.parents.length===1&&BC.parents[0].sha===SC.sha&&BC.sha!==SC.sha);
 ck("metadata-literal-core",eq(g.source_commit,SC)&&eq(g.source_subtree,S.tree)&&g.source_subtree.sha===S.subtree);
 ck("actual-prefix",b.source_prefix===C.preparation_prefix&&g.source_prefix===C.preparation_prefix);
 ck("actual-scope",eq(b.scope,{groups:1,providers:2,endpoints:4,selected_members:17,original_stage_receipts:6,historical_context:139,original_target_count:8}));
 ck("24-actual-leaves",b.source_files.length===24&&g.source_subtree.tree.filter(x=>x.type==="blob").length===24&&g.complete_expected_leaf_count===24&&!g.source_subtree.truncated);
 ck("all-source-file-readbacks",b.core_whole_readback_count===24&&b.source_files.every(x=>x.whole_body_read===true)&&g.all_leaf_pins_match===true);
 for(const row of b.source_files){
  const rel=row.path.slice(C.preparation_prefix.length+1),p=H(F[rel]),leaf=g.source_subtree.tree.find(x=>x.path===rel);
  ck("source-file:"+rel,eq(p,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob}));
  ck("actual-git-leaf:"+rel,leaf&&leaf.mode==="100644"&&leaf.type==="blob"&&leaf.sha===p.git_blob&&leaf.size===p.bytes);
 }
 const segments=C.preparation_prefix.split("/");
 ck("actual-path-depth",g.path_chain.length===segments.length&&eq(g.path_chain,S.path_chain));
 for(let i=0;i<segments.length;i++)ck("actual-path-link:"+i,g.path_chain[i].path===segments[i]&&g.path_chain[i].parent===(i?g.path_chain[i-1].sha:SC.tree.sha));
 ck("actual-subtree-link",g.path_chain.at(-1).sha===b.source_subtree);
 ck("fresh-prefix-absent-at-parent",g.parent_prefix_absence.commit===C.parent&&g.parent_prefix_absence.presence.length===2&&g.parent_prefix_absence.presence.every(x=>x.present===false));
 ck("current-contract-identity",c.reviewed_source_commit===SC.sha&&c.actual_source_tree===SC.tree.sha&&c.actual_source_subtree===S.subtree&&c.status==="ACTUAL_SOURCE_BOUND_CURRENT_CONTROLS_PENDING");
 ck("current-contract-schema",c.report_schema==="p196-one-bundle-task51-high-family-receiver-control-review-v1"&&c.report_directory===C.preparation_prefix+"/control-reviews/");
 ck("current-author-exclusion",c.author==="Native117 /root/native117_retry"&&b.source_author===c.author&&c.two_distinct_non_author_reviewers_required===true);
 for(const [field,path] of [["receiver_pin","receive_originals.py"],["validator_pin","validate_originals.py"],["workflow_pin","workflow_candidate.yml.txt"],["prepared_plan_pin","RECEIVE_PLAN.json"]]){
  ck("binding-program:"+field,eq(b[field],H(F[path])));
  ck("contract-program:"+field,eq(c[field],H(F[path])));
 }
 ck("case-pin",eq(b.case_pin,H(F["cases/run-"+C.run_id+"/CASE.json"])));
 ck("accepted-result-origin",b.accepted_result_origin.commit===C.acceptance_commit&&b.accepted_result_origin.path===input.refs.result.origin.path&&eq({bytes:b.accepted_result_origin.bytes,sha256:b.accepted_result_origin.sha256,git_blob:b.accepted_result_origin.git_blob},input.refs.result.pin));
 ck("accepted-authority-is-result-member",b.accepted_authority_origin.commit===C.acceptance_commit&&b.accepted_authority_origin.git_blob===b.accepted_result_origin.git_blob&&b.accepted_authority_origin.json_member==="accepted_authority");
 ck("closed-intake-origin",b.original_metadata_authority.commit===input.refs["PARSER_INTAKE.json"].origin.commit&&b.original_metadata_authority.path===input.refs["PARSER_INTAKE.json"].origin.path&&b.original_metadata_authority.git_blob===input.refs["PARSER_INTAKE.json"].pin.git_blob);
 ck("reviewed-baseline",b.baseline.source===C.baseline_source&&b.baseline.binding===C.baseline_binding&&b.baseline.author_final===C.baseline_author_final&&b.baseline.current_control.git_blob===input.refs["baseline-current-control"].pin.git_blob);
 ck("no-current-receiver-custody",b.current_received_carrier===null&&b.current_receiver_transport_invocations===0);
 ck("no-intake-native-ref",b.original_transcript_requests===0&&b.transcript_parser_invocations===0&&b.native_processes===0&&b.owned_ref_mutations===0&&g.opaque_body_reads===0);
 const failures=checks.filter(x=>!x.pass);
 return{schema:"native117-task51-high-family-current-binding-checks-v1",checks_passed:checks.length-failures.length,checks_failed:failures.length,failures,checks};
}
module.exports={run};
