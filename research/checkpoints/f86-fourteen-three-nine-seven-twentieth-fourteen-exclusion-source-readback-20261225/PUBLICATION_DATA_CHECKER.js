"use strict";
function verifyTwentiethFourteenPublication(I,H){
 const {files,rows,actual,readbacks,early}=I,checks=[],ok=(id,x)=>checks.push({id,passed:x===true}),eq=(id,a,b)=>ok(id,H.canon(a)===H.canon(b));
 const raw=actual.packet,leaves=raw.tree.filter(x=>x.type==="blob"),map=new Map(leaves.map(x=>[x.path,x])),expected=new Map(rows.map(x=>[x.path,x]));
 eq("actual_commit",actual.commit.sha,"31fe343186785a6c3eea9e1e48a870f563d1a8d5");eq("actual_sole_parent",actual.commit.parents.map(x=>x.sha),["8bd2cac54ac8539c54d860ef281608a35d83e89d"]);eq("actual_whole_tree",actual.commit.tree.sha,"33cd61d0da89748b7992952da42eecaa9ab75685");eq("raw_packet_not_truncated",raw.truncated,false);
 eq("actual312_leaves",leaves.length,312);eq("expected312_unique",expected.size,312);eq("exact_actual_paths",leaves.map(x=>x.path).sort(),rows.map(x=>x.path).sort());
 for(const r of rows){const a=map.get(r.path);eq("actual_blob:"+r.path,a?.sha,r.git_blob_sha1);eq("actual_bytes:"+r.path,a?.size,r.bytes);eq("actual_mode:"+r.path,a?.mode,r.mode);eq("actual_leaf_type:"+r.path,a?.type,"blob");}
 const built=H.buildGitTree(rows,H);eq("complete_reconstructed_packet",built.sha,raw.sha);eq("fixed_packet",raw.sha,"be547d6a98c255b92564d924c2b4cafda4e59777");
 const treeMap=new Map(raw.tree.filter(x=>x.type==="tree").map(x=>[x.path,x]));for(const t of built.trees){if(!t.path)continue;eq("nested_tree:"+t.path,treeMap.get(t.path)?.sha,t.sha);eq("nested_tree_mode:"+t.path,treeMap.get(t.path)?.mode,"040000");}
 eq("all360_recursive_entries",raw.tree.length,360);eq("all45_current_whole_paths",Object.keys(files).length,45);eq("all45_current_readback_records",Object.keys(readbacks).length,45);
 for(const [p,s]of Object.entries(files)){const f=H.fingerprint(s),r=expected.get(p),b=readbacks[p];for(const k of ["bytes","sha256","git_blob_sha1","mode"]){eq("whole_serialized:"+p+":"+k,f[k],r[k]);eq("whole_readback:"+p+":"+k,b[k],r[k]);}eq("whole_readback_completed:"+p,b.full_body_verified,true);}
 const mf=JSON.parse(files["SOURCE_MANIFEST.json"]),bb=JSON.parse(files["BODY_BINDINGS.json"]);eq("complete_manifest_rows",mf.rows,rows.filter(r=>r.path!=="SOURCE_MANIFEST.json"));eq("complete_binding_rows",bb.rows,rows.filter(r=>!["SOURCE_MANIFEST.json","BODY_BINDINGS.json"].includes(r.path)));
 const old=early.packet.tree.filter(x=>x.type==="blob"),oldMap=new Map(old.map(x=>[x.path,x]));eq("six_early_leaves",old.length,6);
 for(const r of old){eq("unchanged_early_blob:"+r.path,map.get(r.path)?.sha,r.sha);eq("unchanged_early_mode:"+r.path,map.get(r.path)?.mode,r.mode);eq("unchanged_early_size:"+r.path,map.get(r.path)?.size,r.size);}
 eq("exact306_additions",leaves.filter(x=>!oldMap.has(x.path)).length,306);eq("zero_early_deletions",old.filter(x=>!map.has(x.path)).length,0);eq("zero_early_modifications",old.filter(x=>map.get(x.path)?.sha!==x.sha).length,0);
 const narrow=x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha}),without=(a,p)=>a.filter(x=>x.path!==p).map(narrow).sort((a,b)=>a.path.localeCompare(b.path));
 for(const [label,current,previous,selected]of [["root",actual.root,actual.early_root,"research"],["research",actual.research,actual.early_research,"checkpoints"],["checkpoints",actual.checkpoints,actual.early_checkpoints,"f86-fourteen-three-nine-seven-twentieth-fourteen-exclusion-source-20261225"]]){
  eq("outside_packet_unchanged:"+label,without(current.tree,selected),without(previous.tree,selected));eq("actual_tree_reconstruct:"+label,H.hashEntries(current.tree,H),current.sha);eq("early_tree_reconstruct:"+label,H.hashEntries(previous.tree,H),previous.sha);
 }
 eq("root_spine",actual.root.tree.find(x=>x.path==="research").sha,actual.research.sha);eq("research_spine",actual.research.tree.find(x=>x.path==="checkpoints").sha,actual.checkpoints.sha);eq("packet_spine",actual.checkpoints.tree.find(x=>x.path==="f86-fourteen-three-nine-seven-twentieth-fourteen-exclusion-source-20261225").sha,raw.sha);
 const ar=JSON.parse(files["AUTHOR_DATA_CHECKS.json"]);eq("author2521",ar.check_count,2521);eq("author_failed0",ar.failed,[]);eq("author_scope",[...ar.scope],[59,3,1,63,100,5]);
 const failed=checks.filter(x=>!x.passed);return {schema:1,status:failed.length?"FAIL":"PASS_COMPLETE_SOURCE_PUBLICATION_DATA",check_count:checks.length,failed_count:failed.length,checks,failed,qualification:"Actual immutable Git rows and whole current-body coverage; inherited source grafts are exact identity reuse, not fresh all-body fetches. Source remains uncompiled."};
}
