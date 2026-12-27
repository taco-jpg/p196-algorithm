function verifyThirteenEightPublication(E,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>H.canon(a)===H.canon(b);
 const rows=E.expected_rows,actual=E.actual_packet.tree.filter(x=>x.type==="blob"),map=new Map(actual.map(x=>[x.path,x]));
 ck("exact_raw_commit",E.raw_commit.sha===E.candidate.commit);
 ck("exact_raw_tree",E.raw_commit.tree.sha===E.candidate.tree);
 ck("sole_preexecution_parent",eq(E.raw_commit.parents.map(x=>x.sha),[E.preexecution.commit]));
 ck("complete_actual_packet",E.actual_packet.sha===E.candidate.packet&&!E.actual_packet.truncated);
 ck("exact_721_files",rows.length===721&&actual.length===721);
 ck("unique_expected_paths",new Set(rows.map(x=>x.path)).size===rows.length);
 for(const r of rows){const a=map.get(r.path);ck("git_blob_"+r.path,!!a&&a.sha===r.git_blob_sha1);ck("git_size_"+r.path,!!a&&a.size===r.bytes);ck("git_mode_"+r.path,!!a&&a.mode===r.mode);}
 const tr=H.buildGitTree(rows,H);ck("reconstructed_packet",tr.sha===E.candidate.packet);
 ck("all_107_trees",tr.tree_count===107);
 for(const t of tr.trees){const a=t.path?E.actual_packet.tree.find(x=>x.path===t.path&&x.type==="tree"):E.actual_packet;ck("tree_"+(t.path||"root"),!!a&&a.sha===t.sha);}
 const norm=x=>x.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path));
 const exclusions=["research","checkpoints",E.candidate.root.split("/").at(-1)];
 for(let i=0;i<3;i++){const b=E.spine.before[i],a=E.spine.after[i],excluded=exclusions[i];ck("outside_unchanged_level_"+i,eq(norm(b.tree.filter(x=>x.path!==excluded)),norm(a.tree.filter(x=>x.path!==excluded))));ck("spine_old_"+i,b.tree.some(x=>x.path===excluded&&x.type==="tree"));ck("spine_new_"+i,a.tree.some(x=>x.path===excluded&&x.type==="tree"));}
 ck("actual_current_path_packet",E.spine.after[2].tree.find(x=>x.path===exclusions[2]).sha===E.candidate.packet);
 ck("actual_early_path_packet",E.spine.before[2].tree.find(x=>x.path===exclusions[2]).sha===E.early.packet);
 const before=E.early_packet.tree.filter(x=>x.type==="blob");ck("early_seven_files",before.length===7);
 for(const b of before){const a=map.get(b.path);ck("early_exact_"+b.path,!!a&&a.sha===b.sha&&a.mode===b.mode&&a.size===b.size);}
 ck("no_modifications",before.every(b=>map.has(b.path)&&map.get(b.path).sha===b.sha));
 ck("exact_714_additions",actual.filter(x=>!before.some(y=>y.path===x.path)).length===714);
 ck("no_deleted_early_files",before.every(x=>map.has(x.path)));
 ck("38_fresh_own_reads",E.fresh_whole_reads.length===38);
 ck("7_authenticated_whole_reuses",E.reused_whole_reads.length===7);
 ck("45_unique_whole_own_bodies",new Set([...E.fresh_whole_reads,...E.reused_whole_reads].map(x=>x.file)).size===45);
 for(const r of [...E.fresh_whole_reads,...E.reused_whole_reads]){const a=rows.find(x=>x.path===r.file);ck("whole_"+r.file,!!a&&a.bytes===r.bytes&&a.sha256===r.sha256&&a.git_blob_sha1===r.git_blob_sha1&&a.mode===r.mode);}
 ck("676_exact_graft_identities",E.graft_rows.length===676);
 for(const r of E.graft_rows){const a=rows.find(x=>x.path===r.path);ck("retained_"+r.path,!!a&&a.bytes===r.bytes&&a.git_blob_sha1===r.git_blob_sha1&&a.mode===r.mode);}
 ck("actual_current_author_execution",E.author_execution.check_count===2245&&E.author_execution.failed===0&&E.author_execution.recipe_whole_texts===55&&E.author_execution.executed_in==="Cloud functions JavaScript"&&E.author_execution.portable_node_wrapper_executed===false);
 ck("source_and_audit_unchanged",E.source.sha256==="2935cf3286b36b5c3ba6dea7242103376c4039d48ade026c45533d8b813b7b93"&&E.audit.sha256==="9d2bc5e873679b57e92f4648954a0d5c4343d2e779e735310b8f27b068d9c18b");
 const bodyExpected=rows.filter(x=>!["BODY_BINDINGS.json","SOURCE_MANIFEST.json"].includes(x.path));
 ck("body_bindings_complete",eq(E.body_bindings.rows,bodyExpected));
 ck("source_manifest_complete",eq(E.source_manifest.rows,rows.filter(x=>x.path!=="SOURCE_MANIFEST.json")));
 ck("source_manifest_total",E.source_manifest.total_files===721);
 for(const [path,obj] of [["BODY_BINDINGS.json",E.body_bindings],["SOURCE_MANIFEST.json",E.source_manifest]]){const p=H.fingerprint(H.canon(obj)+"\n"),r=rows.find(x=>x.path===path);ck("final_map_hash_"+path,p.sha256===r.sha256&&p.git_blob_sha1===r.git_blob_sha1&&p.bytes===r.bytes);}
 ck("preexecution_exact_parent",E.preexecution.raw.sha===E.preexecution.commit&&eq(E.preexecution.raw.parents.map(x=>x.sha),[E.early.commit]));
 ck("actual_final_five_additions",E.final_delta.files.length===5&&E.final_delta.files.every(x=>x.status==="added"&&x.filename.startsWith(E.candidate.root+"/")));
 ck("current_author_report_pass",E.author_report.check_count===2245&&E.author_report.checks.length===2245&&E.author_report.failed.length===0&&E.author_report.checks.every(x=>x.pass));
 const ap=H.fingerprint(H.canon(E.author_report)+"\n"),ar=rows.find(x=>x.path==="AUTHOR_DATA_CHECKS.json");
 ck("author_report_whole_pin",ap.bytes===ar.bytes&&ap.sha256===ar.sha256&&ap.git_blob_sha1===ar.git_blob_sha1);
 ck("no_independent_or_native_claim",E.completion.independent_review===null&&E.completion.native_acceptance===null&&E.completion.new_object===null);
 ck("prior_suites_not_reexecuted",E.author_execution.prior_suites_reexecuted===false);
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_PUBLICATION_DATA":"FAIL",check_count:checks.length,checks,failed:checks.filter(x=>!x.pass),qualification:"Saved Git identity/whole-body readback DATA only; no Lean, model, native or original endpoint execution."};
}
