"use strict";
function verifyBinding(I,H){
 const C=I.constants,meta=I.current_metadata,files=I.files,core=meta.commit.sha;
 const binding=JSON.parse(I.binding.files["binding/ACTUAL_SOURCE_BINDING.json"]),contract=JSON.parse(I.binding.files["binding/REVIEW_CONTRACT.json"]),P=JSON.parse(files["RECEIVE_PLAN.json"]);
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const checks=[],q=(id,v)=>checks.push({id,pass:!!v}),eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 q("actual-core",binding.source_commit===core&&binding.source_tree===meta.commit.tree.sha);
 q("actual-parent",meta.commit.parents.length===1&&meta.commit.parents[0].sha===C.parent);
 q("whole-20-readbacks",I.core_readbacks.length===20&&I.core_readbacks.every(r=>r.status==="fulfilled"));
 for(const[p,r]of Object.entries(binding.source_files))q("source/"+p,r.actual_leaf.mode==="100644"&&r.actual_leaf.type==="blob"&&r.actual_leaf.sha===r.git_blob&&r.actual_leaf.size===r.bytes);
 q("input-pins",eq(binding.input_pins,P.input_pins)&&Object.keys(P.input_pins).length===12);
 q("contract-current",contract.reviewed_source_commit===core&&eq(contract.prepared_plan_pin,binding.prepared_plan_pin));
 q("contract-binding-pin",eq(contract.actual_binding_pin,H(I.binding.files["binding/ACTUAL_SOURCE_BINDING.json"])));
 q("scope",eq(Object.values(binding.current_scope),[1,3,7,24,9,126,252,129]));
 q("no-self-approval",binding.independent_self_approval===false&&contract.two_distinct_non_author_reviewers_required===true);
 q("unarmed",P.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&P.root_review===null&&P.independent_review===null&&binding.activation_allowed_by_this_packet===false);
 q("archive0",binding.archive_latch.state==="UNREQUESTED0"&&binding.archive_latch.requests===0);
 q("closed-original",binding.original_terminal_latch==="CLOSED_SPENT1"&&binding.saved_parser_latch==="CLOSED_SPENT1");
 q("program-frame-counts",JSON.parse(files["CONTROL_DELTA.json"]).receiver_frames.length===12&&JSON.parse(files["CONTROL_DELTA.json"]).workflow_frames.length===2);
 q("zero-actions",Object.values(binding.operations).every(v=>v===0));
 return {schema:"p196-three-fourth-four-receiver-binding-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
module.exports={verifyBinding};
