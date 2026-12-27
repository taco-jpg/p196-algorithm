function verifyMiddlePublication(input,H){
"use strict";
const checks=[],ck=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
const eq=(a,b)=>H.canon(a)===H.canon(b);
const {expected:E,git:G,files}=input,P=E.candidate,rows=E.rows;
const norm=r=>({path:r.path,mode:r.mode,git_blob_sha1:r.git_blob_sha1,bytes:r.bytes});
const rawNorm=r=>({path:r.path,mode:r.mode,git_blob_sha1:r.sha,bytes:r.size});
ck("expected_current_count",rows.length===376);
ck("expected_current_unique",new Set(rows.map(r=>r.path)).size===376);
ck("expected_current_bytes",rows.reduce((n,r)=>n+r.bytes,0)===16879561);
ck("raw_commit_identity",G.current.commit.sha===P.commit);
ck("raw_whole_tree_identity",G.current.commit.tree.sha===P.tree);
ck("raw_sole_parent",eq(G.current.commit.parents.map(r=>r.sha),[P.parent]));
ck("raw_packet_identity",G.current.packet.sha===P.packet);
ck("raw_packet_not_truncated",G.current.packet.truncated===false);
ck("raw_parent_commit",G.parent.commit.sha===P.parent);
ck("raw_parent_packet",G.parent.packet.sha===E.parent.packet);
ck("raw_parent_not_truncated",G.parent.packet.truncated===false);
const actual=G.current.packet.tree.filter(r=>r.type==="blob");
const before=G.parent.packet.tree.filter(r=>r.type==="blob");
ck("current_actual_leaf_count",actual.length===376);
ck("parent_actual_leaf_count",before.length===15);
ck("all_actual_entry_kinds",G.current.packet.tree.every(r=>r.type==="blob"||r.type==="tree"));
const byPath=new Map(actual.map(r=>[r.path,r]));
for(const row of rows){
 const a=byPath.get(row.path);
 ck("actual_identity:"+row.path,!!a&&eq(norm(row),rawNorm(a)));
 ck("regular_file_mode:"+row.path,row.mode==="100644");
}
const built=H.buildGitTree(rows,H);
ck("complete_packet_reconstruction",built.sha===P.packet);
ck("complete_nested_tree_count",built.tree_count===G.current.packet.tree.filter(r=>r.type==="tree").length+1);
const treeRows=new Map(G.current.packet.tree.filter(r=>r.type==="tree").map(r=>[r.path,r]));
for(const tr of built.trees){
 if(tr.path==="")continue;
 const a=treeRows.get(tr.path);
 ck("nested_tree_identity:"+tr.path,!!a&&a.mode==="040000"&&a.sha===tr.sha);
}
const oldMap=new Map(before.map(r=>[r.path,r]));
const added=actual.filter(r=>!oldMap.has(r.path)).map(r=>r.path).sort();
const modified=actual.filter(r=>oldMap.has(r.path)&&!eq(rawNorm(r),rawNorm(oldMap.get(r.path)))).map(r=>r.path);
const deleted=before.filter(r=>!byPath.has(r.path)).map(r=>r.path);
ck("exact_361_additions",added.length===361);
ck("zero_modifications",modified.length===0);
ck("zero_deletions",deleted.length===0);
for(const row of before)ck("preserved_parent:"+row.path,eq(rawNorm(row),rawNorm(byPath.get(row.path))));
const segments=["research","checkpoints",P.root.split("/").pop()];
for(const side of ["current","parent"]){
 ck("spine_three_levels:"+side,G.spine[side].length===3);
 for(let i=0;i<3;i++){
  const t=G.spine[side][i];
  ck("spine_untruncated:"+side+":"+i,t.truncated===false);
  ck("spine_hash:"+side+":"+i,H.hashEntries(t.tree,H)===t.sha);
  const e=t.tree.find(r=>r.path===segments[i]);
  const next=i===2?(side==="current"?P.packet:E.parent.packet):G.spine[side][i+1].sha;
  ck("spine_child:"+side+":"+i,!!e&&e.type==="tree"&&e.mode==="040000"&&e.sha===next);
 }
 ck("spine_root:"+side,G.spine[side][0].sha===(side==="current"?P.tree:G.parent.commit.tree.sha));
}
for(let i=0;i<3;i++){
 const clean=tree=>tree.filter(r=>r.path!==segments[i]).map(r=>({path:r.path,type:r.type,mode:r.mode,sha:r.sha,...(r.size===undefined?{}:{size:r.size})})).sort((a,b)=>a.path.localeCompare(b.path));
 ck("no_outside_change:"+i,eq(clean(G.spine.current[i].tree),clean(G.spine.parent[i].tree)));
}
ck("own_body_count",Object.keys(files).length===46);
ck("own_rows_count",E.own_rows.length===46);
for(const row of E.own_rows){
 const body=files[row.path];
 ck("complete_current_body:"+row.path,typeof body==="string"&&eq(H.fingerprint(body),{bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1,mode:row.mode}));
}
ck("fresh_whole_reads",E.fresh_whole_reads.length===30);
ck("exact_prior_whole_reuses",E.prior_whole_reuses.length===16);
const coverage=E.fresh_whole_reads.concat(E.prior_whole_reuses);
ck("own_coverage_exact",eq(coverage.map(r=>r.path).sort(),E.own_rows.map(r=>r.path).sort()));
for(const r of coverage){
 const own=E.own_rows.find(x=>x.path===r.path);
 ck("whole_coverage_identity:"+r.path,!!own&&eq(norm(r),norm(own))&&r.sha256===own.sha256);
}
ck("graft_count",E.grafts.length===2);
let graftCount=0;
for(const graft of E.grafts){
 const old=G.grafts[graft.prefix];
 ck("graft_raw_packet:"+graft.prefix,old.sha===graft.packet_tree&&old.truncated===false);
 const oldRows=old.tree.filter(r=>r.type==="blob");graftCount+=oldRows.length;
 ck("graft_leaf_count:"+graft.prefix,oldRows.length===graft.files);
 const root=treeRows.get(graft.prefix);
 ck("graft_root_identity:"+graft.prefix,!!root&&root.sha===graft.packet_tree);
 for(const r of oldRows){
  const path=graft.prefix+"/"+r.path,a=byPath.get(path);
  ck("graft_leaf_identity:"+path,!!a&&a.mode===r.mode&&a.sha===r.sha&&a.size===r.size);
 }
}
ck("exact330_graft_identities",graftCount===330);
for(const name of ["source","audit"]){
 const r=P[name],body=files[r.file];
 ck("current_"+name+"_whole_identity",eq(H.fingerprint(body),{bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode}));
}
const author=JSON.parse(files["AUTHOR_DATA_CHECKS.json"]);
ck("author_actual2917",author.check_count===2917&&author.checks.length===2917&&author.failed.length===0&&author.checks.every(r=>r.pass===true));
const recipe=JSON.parse(files["AUTHOR_DATA_INPUT_RECIPE.json"]);
const nine=JSON.parse(files["AUTHOR_NINE_ROW_CHECKS.json"]);
ck("strengthening_actual12",nine.check_count===12&&nine.failed.length===0);
ck("native_not_executed",E.execution.native===0&&E.execution.lean===0&&E.execution.model===0&&E.execution.original_endpoint===0&&E.execution.ref===0);
const failed=checks.filter(r=>!r.pass);
return {schema:1,status:failed.length?"FAIL":"PASS_COMPLETE_MIDDLE_SOURCE_PUBLICATION_DATA",check_count:checks.length,checks,failed,coverage:{current_files:376,current_own_whole_bodies:46,fresh_current_whole_reads:30,exact_prior_whole_body_reuses:16,grafted_git_identities:330,author_checks_already_executed:2917},qualification:"Pure DATA publication verification only. No Lean compilation or independent source approval is inferred."};
}
