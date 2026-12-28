"use strict";
function checkBinding(inputs,{H,equal}){
 const by=Object.fromEntries(inputs.references.map(r=>[r.id,r])),rows=[],ck=(id,ok)=>rows.push({id,pass:!!ok}),get=id=>JSON.parse(by[id].content),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const b=get("binding:actual"),c=get("binding:contract"),a=get("author:report"),raw=get("current:REVIEW_CONTRACT.json"),plan=get("current:RECEIVE_PLAN.json");
 ck("actual-bound-source",b.source_core===inputs.source_commit&&b.source_tree===inputs.source_tree&&b.source_author==="Root95 /root");
 ck("actual-source-commit-record",equal(b.source_commit_metadata,inputs.current_git.records[0].data));
 ck("current-bound-contract",c.reviewed_source_commit===inputs.source_commit&&c.status==="ACTUAL_CORRECTED_SOURCE_BOUND_CURRENT_CONTROLS_PENDING");
 const back={...c,status:raw.status,reviewed_source_commit:raw.reviewed_source_commit};ck("contract-only-identity-bind",equal(back,raw));
 ck("bound-core-file-count",b.whole_core_file_count===27&&b.files.length===27);
 for(const item of b.files){const rel=item.path.slice(inputs.prefix.length+1),r=by["current:"+rel];ck("actual-bound-leaf:"+rel,!!r&&item.commit===inputs.source_commit&&equal(pin(item),H(r.content)));}
 ck("bound-counts",equal(b.scope,{groups:1,providers:5,endpoints:13,selected_members:38,pass_receipts:15,historical_providers:133}));
 ck("bound-order",equal(b.module_order,plan.module_order));
 ck("bound-closed-originals",b.closed_original_and_parser===true&&b.archive_state==="UNREQUESTED0"&&b.native_processes===0&&b.opaque_body_reads===0);
 ck("bound-rejected-history",b.rejected_initial_core==="3f04c9c6966540fb297e9d3cd1e5953f3ac6bcaa"&&b.rejected_initial_binding==="ce7c7ebccb874ff102f034a71cceae55eb83d91a");
 ck("author-disclosure",a.author==="Root95 /root"&&a.source_core===inputs.source_commit&&a.source_binding===by["binding:actual"].ref&&a.current_checks_passed===179&&a.current_checks_failed===0);
 ck("author-archive-unrequested",a.payload_state==="UNREQUESTED0"&&a.operations_current_receiver_preparation.archive_requests===0&&a.operations_current_receiver_preparation.native_processes===0);
 ck("actual-author-final",inputs.author_final==="824feb1efcaed808d3d0b22138e9b05f0c8c3d3d"&&inputs.author_git.commit===inputs.author_final&&inputs.author_git.root_tree==="67036efe2444c84e279076601e0cfdb71d839b23");
 ck("author-final-complete-tree",inputs.author_git.records.filter(r=>r.kind==="tree").every(r=>r.data.truncated===false));
 const finalBy=Object.fromEntries(inputs.author_git.entries.filter(e=>e.type==="blob").map(e=>[e.path,e]));
 for(const e of inputs.current_git.entries.filter(e=>e.type==="blob"))ck("source-retained-at-author-final:"+e.path,finalBy[e.path]?.sha===e.sha&&finalBy[e.path]?.size===e.size);
 for(const id of ["binding:actual","binding:contract","author:report","author:receipt"]){const r=by[id],p=r.path.slice(inputs.prefix.length+1);ck("author-bound-readback:"+id,finalBy[p]?.sha===r.git_blob&&finalBy[p]?.size===r.bytes);}
 return {schema:"p196-five-object-v1-current-binding-checks-v1",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows};
}
module.exports={checkBinding};
