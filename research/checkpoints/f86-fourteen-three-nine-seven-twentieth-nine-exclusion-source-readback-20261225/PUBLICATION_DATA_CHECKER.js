"use strict";
function verifyTwentiethNinePublication(I,H){
 const c=[],ok=(id,x)=>c.push({id,passed:x===true}),eq=(id,a,b)=>ok(id,H.canon(a)===H.canon(b));
 const {publication:p,currentFiles:files,rows,actual,earlySpine,earlyFiles,coverage}=I;
 eq("actual_commit",actual.commit.sha,p.commit);eq("sole_parent",actual.commit.parents.map(x=>x.sha),[p.parent]);eq("actual_whole_tree",actual.commit.tree.sha,p.tree);
 eq("packet_tree",actual.packet.sha,p.packet_tree);ok("complete_recursive_tree",actual.packet.truncated===false);eq("248_expected_paths",rows.length,248);
 const leaves=actual.packet.tree.filter(x=>x.type==="blob"),trees=actual.packet.tree.filter(x=>x.type==="tree"),map=new Map(leaves.map(x=>[x.path,x]));
 eq("248_actual_leaves",leaves.length,248);eq("unique_rows",new Set(rows.map(x=>x.path)).size,248);
 for(const r of rows){const a=map.get(r.path);ok("actual_path:"+r.path,!!a);if(a){eq("actual_mode:"+r.path,a.mode,r.mode);eq("actual_blob:"+r.path,a.sha,r.git_blob_sha1);eq("actual_bytes:"+r.path,a.size,r.bytes);}}
 const built=H.buildGitTree(rows,H);eq("reconstructed_packet",built.sha,p.packet_tree);eq("nested_tree_count",trees.length,built.tree_count-1);
 for(const t of built.trees)if(t.path){const a=trees.find(x=>x.path===t.path);ok("nested_present:"+t.path,!!a);if(a)eq("nested_identity:"+t.path,a.sha,t.sha);}
 eq("37_current_whole_texts",Object.keys(files).length,37);eq("37_whole_coverage",Object.keys(coverage).length,37);
 for(const [path,text]of Object.entries(files)){const r=rows.find(x=>x.path===path),pin=H.fingerprint(text),v=coverage[path];for(const k of ["bytes","sha256","git_blob_sha1","mode"])eq("current_body:"+path+":"+k,pin[k],r[k]);ok("whole_read_evidence:"+path,v.whole_body_read===true);eq("readback_sha:"+path,v.sha256,pin.sha256);}
 eq("fresh31",Object.values(coverage).filter(x=>x.method==="FRESH_COMPLETE_CURRENT_GIT_BLOB").length,31);eq("early6_reuses",Object.values(coverage).filter(x=>x.method==="EXACT_EARLY_CURRENT_BODY_REUSE").length,6);
 eq("six_early_files",Object.keys(earlyFiles).length,6);for(const [path,text]of Object.entries(earlyFiles))eq("early_unchanged:"+path,files[path],text);
 const earlyPaths=new Set(Object.keys(earlyFiles)),additions=rows.filter(x=>!earlyPaths.has(x.path));eq("242_exact_additions",additions.length,242);ok("no_original_deletions",Object.keys(earlyFiles).every(x=>map.has(x)));
 const clean=xs=>xs.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha})).sort((a,b)=>a.path.localeCompare(b.path));
 const key=p.root.split("/").at(-1);for(const [part,changed]of [["root","research"],["research","checkpoints"],["checkpoints",key]]){const b=earlySpine[part],a=actual[part];ok("complete_spine:"+part,a.truncated===false&&b.truncated===false);eq("outside_unchanged:"+part,clean(a.tree.filter(x=>x.path!==changed)),clean(b.tree.filter(x=>x.path!==changed)));eq("spine_hash:"+part,H.hashEntries(a.tree,H),a.sha);eq("baseline_spine_hash:"+part,H.hashEntries(b.tree,H),b.sha);eq("single_changed_entry:"+part,a.tree.filter(x=>x.path===changed).length,1);}
 eq("root_points_research",actual.root.tree.find(x=>x.path==="research").sha,actual.research.sha);eq("research_points_checkpoints",actual.research.tree.find(x=>x.path==="checkpoints").sha,actual.checkpoints.sha);eq("checkpoints_point_packet",actual.checkpoints.tree.find(x=>x.path===key).sha,p.packet_tree);
 const manifest=JSON.parse(files["SOURCE_MANIFEST.json"]),bindings=JSON.parse(files["BODY_BINDINGS.json"]);
 eq("manifest_excludes_only_itself",manifest.rows,rows.filter(x=>x.path!=="SOURCE_MANIFEST.json"));eq("body_map_excludes_self_and_manifest",bindings.rows,rows.filter(x=>!["SOURCE_MANIFEST.json","BODY_BINDINGS.json"].includes(x.path)));
 const graft=JSON.parse(files["INPUT_GRAFTS.json"]);eq("graft211",graft.rows.length,211);for(const g of graft.rows)eq("graft_unchanged:"+g.path,rows.find(x=>x.path===g.path),g);
 const failed=c.filter(x=>!x.passed);return{schema:1,status:failed.length?"FAIL":"PASS_COMPLETE_SOURCE_PUBLICATION_DATA",check_count:c.length,failed_count:failed.length,checks:c,failed,qualification:"Publication integrity and exact text/tree coverage only; no Lean compilation or independent mathematical approval."};
}
