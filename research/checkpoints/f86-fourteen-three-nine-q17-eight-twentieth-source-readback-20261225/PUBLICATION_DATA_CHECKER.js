function verifyQ17Eight20Publication(E,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>H.canon(a)===H.canon(b);
 const rows=E.expected_rows,actual=E.actual_packet.tree.filter(x=>x.type==="blob"),map=new Map(actual.map(x=>[x.path,x]));
 ck("exact_raw_commit",E.raw_commit.sha===E.candidate.commit);
 ck("exact_raw_tree",E.raw_commit.tree.sha===E.candidate.tree);
 ck("sole_early_parent",eq(E.raw_commit.parents.map(x=>x.sha),[E.early.commit]));
 ck("complete_actual_packet",E.actual_packet.sha===E.candidate.packet&&!E.actual_packet.truncated);
 ck("exact_376_files",rows.length===376&&actual.length===376);
 for(const r of rows){const a=map.get(r.path);ck("git_blob_"+r.path,!!a&&a.sha===r.git_blob_sha1);ck("git_size_"+r.path,!!a&&a.size===r.bytes);ck("git_mode_"+r.path,!!a&&a.mode===r.mode);}
 const tr=H.buildGitTree(rows,H);ck("reconstructed_packet",tr.sha===E.candidate.packet);
 ck("all_66_trees",tr.tree_count===66);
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
 for(const b of before){const a=map.get(b.path);ck("early_exact_"+b.path,!!a&&a.sha===b.sha&&a.mode===b.mode&&a.size===b.size);}
 ck("exact_369_additions",actual.filter(x=>!before.some(y=>y.path===x.path)).length===369);
 ck("no_deleted_early_files",before.every(x=>map.has(x.path)));
 ck("39_fresh_own_reads",E.fresh_whole_reads.length===39);
 ck("seven_early_whole_reuses",E.early_whole_reads.length===7);
 for(const r of [...E.fresh_whole_reads,...E.early_whole_reads]){const a=rows.find(x=>x.path===r.file);ck("whole_"+r.file,!!a&&a.bytes===r.bytes&&a.sha256===r.sha256&&a.git_blob_sha1===r.git_blob_sha1&&a.mode===r.mode);}
 ck("330_exact_graft_identities",E.graft_rows.length===330);
 for(const r of E.graft_rows){const a=rows.find(x=>x.path===r.path);ck("retained_"+r.path,!!a&&a.bytes===r.bytes&&a.git_blob_sha1===r.git_blob_sha1&&a.mode===r.mode);}
 ck("actual_author_recipe_reproduction",E.author_reproduction.report_byte_exact===true&&E.author_reproduction.checks===1541&&E.author_reproduction.failed===0&&E.author_reproduction.input_texts===63);
 ck("source_and_audit_unchanged",E.source.sha256==="b7b8a61563a66bdc243424e855c1259628536461dcd83423b86fc75b28469f4d"&&E.audit.sha256==="7f00d17d0625e4fc01c1bc3c57583d5cd5f68815f156991211b679022c755aeb");
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_PUBLICATION_DATA":"FAIL",check_count:checks.length,checks,failed:checks.filter(x=>!x.pass),qualification:"Saved Git identity/whole-body readback DATA only; no Lean, model, native or original endpoint execution."};
}