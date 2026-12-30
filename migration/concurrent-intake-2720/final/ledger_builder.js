return function deriveTable(H,sourceRaw,actualRaw,operationsRaw,manifestRaw){
"use strict";
const S=JSON.parse(sourceRaw),A=JSON.parse(actualRaw),O=JSON.parse(operationsRaw),M=JSON.parse(manifestRaw),checks=[];
const ok=(v,id)=>{checks.push({id,pass:!!v});if(!v)throw Error(id);};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const auth=(raw,id,n)=>{const p=H.pin(raw);ok(p.git_blob===id.git_blob&&p.bytes===id.bytes&&p.sha256===id.sha256,n);return p;};
auth(sourceRaw,A.source,"whole-source");
auth(operationsRaw,A.required_inputs.find(x=>x.role==="operations").identity,"whole-operations");
auth(manifestRaw,A.manifest_creation.input_identity,"whole-manifest");
ok(A.candidate.tree===S.expected_tree&&A.candidate.parents[0]===S.canonical_base.commit,"actual-source-base");
ok(M.canonical_base.commit===S.canonical_base.commit&&M.canonical_base.tree===S.canonical_base.tree,"manifest-base");
ok(M.original_interval.after===S.original_interval.after&&M.original_interval.before===S.original_interval.before,"fixed-original-interval");
const stage="first-hit160-terminal58-preservation",moves=new Map(M.moves.filter(x=>!x.existing_content_alias).map(x=>[x.new_path,x])),opPaths=new Set();
const new_files=O.map((o,i)=>{
 ok(o.status==="A"&&o.before===null&&o.after.type==="blob","addition-"+i);
 ok(!opPaths.has(o.path)&&["100644","100755","120000"].includes(o.after.mode),"unique-typed-path-"+i);opPaths.add(o.path);
 const authored=o.path===A.manifest_path,p=authored?H.pin(manifestRaw):null,m=moves.get(o.path);
 ok(authored?(o.after.sha===p.git_blob&&o.after.size===p.bytes):!!m,"declared-origin-"+i);
 if(m)ok(m.old_blob===o.after.sha&&m.new_blob===o.after.sha&&m.old_mode===o.after.mode&&m.new_mode===o.after.mode&&m.bytes===o.after.size,"literal-origin-"+i);
 return{path:o.path,blob:o.after.sha,mode:o.after.mode,bytes:o.after.size,reason:authored?"Preserve the complete fixed-interval origin, alias and status manifest.":"Preserve exact original source or evidence content with its original independent status and verification scope.",post09c8_stage:stage,...(authored?{sha256:p.sha256}:m.sha256?{sha256:m.sha256}:{})};
});
ok(new_files.length===2720&&moves.size===2719,"exact-additions");
ok(M.moves.length===4275&&M.removed_original_aliases.length===0&&M.existing_original_aliases.length===27&&M.opaque_content_aliases.length===1556,"complete-origin-counts");
const retained_predecessor_aliases=M.existing_original_aliases.map(r=>({stage,original_path:r.original_path,canonical_path:r.canonical_path,mode:r.mode,identity:r.identity,original_change:r.original_change,original_before_snapshot:M.original_interval.before,original_after_snapshot:M.original_interval.after,retained_after_original_deletion:r.original_change==="D"}));
const opaque_content_aliases=M.opaque_content_aliases.map((r,i)=>{
 const m=M.moves.find(x=>x.old_path===r.original_path);
 ok(m&&m.existing_content_alias&&m.new_path===r.canonical_path&&m.old_blob===r.git_blob&&m.new_blob===r.git_blob&&m.old_mode===r.mode&&m.new_mode===r.mode&&m.bytes===r.bytes,"opaque-origin-"+i);
 ok(!opPaths.has(r.canonical_path),"opaque-not-new-"+i);
 return{stage,original_path:r.original_path,logical_subject_path:r.logical_subject_path,canonical_path:r.canonical_path,mode:r.mode,identity:{git_blob:r.git_blob,bytes:r.bytes,...(m.sha256?{sha256:m.sha256}:{})},source_snapshot:M.original_interval.after,qualification:"Existing identical content only; original path, independent scope and historical status remain explicit in the complete manifest."};
});
ok(M.moves.filter(r=>r.existing_content_alias).length===1556,"exact-existing-content-partition");
ok(retained_predecessor_aliases.filter(r=>r.original_change==="M").length===27&&retained_predecessor_aliases.filter(r=>r.original_change==="D").length===0,"twenty-seven-modified-predecessors");
for(const r of M.removed_original_aliases)ok(retained_predecessor_aliases.some(a=>a.original_path===r.original_path&&a.canonical_path===r.canonical_path&&a.original_change==="D"&&eq(a.identity,r.identity)),"exact-removed-original-retained");
const table={
 schema:"p196.declared-post09c8-new-files.v1",
 status:"DETACHED_ACTUAL_PENDING_INDEPENDENT_REVIEW_AND_ROOT_ADOPTION",
 source_base:{commit:A.canonical_base.commit,tree:A.canonical_base.tree},
 source_target:{commit:A.candidate.commit,tree:A.candidate.tree},
 stages:[{name:stage,before_commit:A.canonical_base.commit,before_tree:A.canonical_base.tree,after_commit:A.candidate.commit,after_tree:A.candidate.tree,added:2720,original_paths:4275}],
 new_files,retained_predecessor_aliases,within_attachment_aliases:[],inline_originals:[],opaque_content_aliases,
 origin_manifest:H.pin(manifestRaw),
 physical_proof:{source:H.pin(sourceRaw),source_index:A.source_index,actual:H.pin(actualRaw),operations:H.pin(operationsRaw),recipes:A.required_inputs.find(x=>x.role==="recipes").identity,boundaries:A.required_inputs.find(x=>x.role==="boundaries").identity},
 counts:{"added":2720,"modified":0,"deleted":0,"base_files":70409,"target_files":73129,"original_paths":4275,"original_added":4248,"original_modified":27,"original_deleted":0,"original_current_paths":4275,"new_literal_contents":2719,"authored_bodies":1,"existing_predecessor_aliases":27,"preserved_modified_predecessors":27,"preserved_deleted_predecessors":0,"existing_opaque_content_aliases":1556,"within_attachment_aliases":0,"inline_originals":0},
 admission_requirement:"A separate complete independent physical review and genuine Root adoption must bind this exact table, source/actual and candidate before any ledger append. This table supplies no approval.",
 qualification:"Append only these 2,720 declared new_files after the separately accepted 4,073-row, CP268 625-row, first-hit153/terminal56 1,755-row and first-hit155/terminal57 1,959-row stages. Preserve the whole prior map and accepted_post14d_integration exactly. All 4,275 current original paths, 27 modified predecessors and 1,556 existing opaque aliases remain reconstructible. The 73,129-file result is derived from the accepted base plus this exact delta, not a fresh census. SHA256 is included only for a complete observed body; an omitted SHA256 makes no decoded-content claim. Preserve original failed, uninvoked, source-only and admitted historical statuses and all conditional hypotheses. No runtime, Python, native acceptance, authority or ref publication.",
 current_runtime:null,authority:null
};
return{table,checks:{schema:"p196.fixed-ae2f-ledger-table-derivation.v1",conditions:checks.length,checks,failed:checks.filter(x=>!x.pass),table:H.pin(JSON.stringify(table,null,2)+"\n")}};
};