function verifyQ17Eight20ProfilePublication(E,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>H.canon(a)===H.canon(b);
 const rows=E.expected_rows,actual=E.actual_packet.tree.filter(x=>x.type==="blob"),map=new Map(actual.map(x=>[x.path,x]));
 ck("exact_raw_commit",E.raw_commit.sha===E.candidate.commit);
 ck("exact_raw_tree",E.raw_commit.tree.sha===E.candidate.tree);
 ck("sole_early_parent",eq(E.raw_commit.parents.map(x=>x.sha),[E.early.commit]));
 ck("complete_actual_packet",E.actual_packet.sha===E.candidate.packet&&!E.actual_packet.truncated);
 ck("exact_518_files",rows.length===518&&actual.length===518);
 for(const r of rows){const a=map.get(r.path);ck("git_blob_"+r.path,!!a&&a.sha===r.git_blob_sha1);ck("git_size_"+r.path,!!a&&a.size===r.bytes);ck("git_mode_"+r.path,!!a&&a.mode===r.mode);}
 const tr=H.buildGitTree(rows,H);ck("reconstructed_packet",tr.sha===E.candidate.packet);
 ck("all_90_trees",tr.tree_count===90);
 for(const t of tr.trees){const a=t.path?E.actual_packet.tree.find(x=>x.path===t.path&&x.type==="tree"):E.actual_packet;ck("tree_"+(t.path||"root"),!!a&&a.sha===t.sha);}
 const norm=x=>x.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path));
 const exclusions=["research","checkpoints",E.candidate.root.split("/").at(-1)];
 for(let i=0;i<3;i++){
  const b=E.spine.before[i],a=E.spine.after[i],excluded=exclusions[i];
  ck("outside_unchanged_level_"+i,eq(norm(b.tree.filter(x=>x.path!==excluded)),norm(a.tree.filter(x=>x.path!==excluded))));
  ck("spine_old_"+i,b.tree.some(x=>x.path===excluded&&x.type==="tree"));
  ck("spine_new_"+i,a.tree.some(x=>x.path===excluded&&x.type==="tree"));
 }
 ck("actual_current_path_packet",E.spine.after[2].tree.find(x=>x.path===exclusions[2]).sha===E.candidate.packet);
 ck("actual_early_path_packet",E.spine.before[2].tree.find(x=>x.path===exclusions[2]).sha===E.early.packet);
 const before=E.early_packet.tree.filter(x=>x.type==="blob");
 ck("early_seven_files",before.length===7);
 for(const b of before){const a=map.get(b.path);if(b.path==="TYPE_RETENTION.json"){const saved=map.get("author_history/EARLY_TYPE_RETENTION.json");ck("early_type_retention_preserved",!!saved&&saved.sha===b.sha&&saved.size===b.size&&saved.mode===b.mode);ck("current_type_retention_identity",!!a&&a.sha===E.type_correction.after_identity.git_blob_sha1&&a.size===E.type_correction.after_identity.bytes);}else ck("early_exact_"+b.path,!!a&&a.sha===b.sha&&a.mode===b.mode&&a.size===b.size);}
 const modified=before.filter(b=>map.has(b.path)&&map.get(b.path).sha!==b.sha).map(x=>x.path);
 ck("exact_one_metadata_modification",eq(modified,["TYPE_RETENTION.json"]));
 ck("metadata_inverse",eq({...E.current_type_retention,prior_contract_file:E.type_correction.before_value},E.early_type_retention));
 ck("exact_511_additions",actual.filter(x=>!before.some(y=>y.path===x.path)).length===511);
 ck("no_deleted_early_files",before.every(x=>map.has(x.path)));
 ck("39_fresh_own_reads",E.fresh_whole_reads.length===39);
 ck("seventeen_authenticated_whole_reuses",E.reused_whole_reads.length===17);
 for(const r of [...E.fresh_whole_reads,...E.reused_whole_reads]){const a=rows.find(x=>x.path===r.file);ck("whole_"+r.file,!!a&&a.bytes===r.bytes&&a.sha256===r.sha256&&a.git_blob_sha1===r.git_blob_sha1&&a.mode===r.mode);}
 ck("462_exact_graft_identities",E.graft_rows.length===462);
 for(const r of E.graft_rows){const a=rows.find(x=>x.path===r.path);ck("retained_"+r.path,!!a&&a.bytes===r.bytes&&a.git_blob_sha1===r.git_blob_sha1&&a.mode===r.mode);}
 ck("actual_author_recipe_reproduction",E.author_reproduction.report_byte_exact===true&&E.author_reproduction.checks===1868&&E.author_reproduction.failed===0&&E.author_reproduction.input_texts===62);
 ck("source_and_audit_unchanged",E.source.sha256==="084d8977604c24096f5e38bb4922865c065ba6d29e1d66f75fb7dec6694af7ce"&&E.audit.sha256==="f7236129bb8a02fe899a5e72a4da61239377b3b1e373af50bc73ec18f85e5ee3");
 const bodyExpected=rows.filter(x=>!["BODY_BINDINGS.json","SOURCE_MANIFEST.json"].includes(x.path));
 ck("body_bindings_complete",eq(E.body_bindings.rows,bodyExpected));
 ck("source_manifest_complete",eq(E.source_manifest.rows,rows.filter(x=>x.path!=="SOURCE_MANIFEST.json")));
 ck("source_manifest_total",E.source_manifest.total_files===518);
 for(const [path,obj] of [["BODY_BINDINGS.json",E.body_bindings],["SOURCE_MANIFEST.json",E.source_manifest]]){const p=H.fingerprint(H.canon(obj)+"\n"),r=rows.find(x=>x.path===path);ck("final_map_hash_"+path,p.sha256===r.sha256&&p.git_blob_sha1===r.git_blob_sha1&&p.bytes===r.bytes);}
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_PUBLICATION_DATA":"FAIL",check_count:checks.length,checks,failed:checks.filter(x=>!x.pass),qualification:"Saved Git identity/whole-body readback DATA only; no Lean, model, native or original endpoint execution."};
}