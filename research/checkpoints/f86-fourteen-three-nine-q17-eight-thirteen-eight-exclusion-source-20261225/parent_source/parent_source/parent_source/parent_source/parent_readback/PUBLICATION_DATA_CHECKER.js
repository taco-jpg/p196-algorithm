function verifyQ17EightPublication(input,H){
 const {files,expected_rows,actual_packet,raw_commit,compare,early_files,spine,fresh_reads}=input;
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>H.canon(a)===H.canon(b);
 const root="research/checkpoints/f86-fourteen-three-nine-q17-eight-continuation-source-20261225";
 const em=new Map(expected_rows.map(r=>[r.path,r])),am=new Map(actual_packet.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
 add("raw_current_commit",raw_commit.sha==="a66738c25b2d3d10824b0867a2bdba6f0846bcda");
 add("raw_sole_e184_parent",raw_commit.parents.length===1&&raw_commit.parents[0].sha==="e18430e7c175f7f95ace0e16d31d98a59188c02a");
 add("raw_current_whole_tree",raw_commit.tree.sha==="0925b88fc198e4bf617e0318305f2519537f54b3");
 add("whole_packet_identity",actual_packet.sha==="39325f45bb4856ff52007fd064af4c84005c32a2"&&actual_packet.truncated===false);
 add("all309_current_leaves",expected_rows.length===309&&em.size===309&&am.size===309);
 for(const r of expected_rows){const a=am.get(r.path);add("actual_blob:"+r.path,!!a&&a.sha===r.git_blob_sha1);add("actual_mode:"+r.path,a?.mode===r.mode);add("actual_bytes:"+r.path,a?.size===r.bytes);}
 const built=H.buildGitTree(expected_rows,H);add("packet_tree_reconstructed",built.sha===actual_packet.sha);
 const tm=new Map(actual_packet.tree.filter(r=>r.type==="tree").map(r=>[r.path,r.sha]));
 for(const t of built.trees)add("nested_tree:"+t.path,t.path===""?t.sha===actual_packet.sha:tm.get(t.path)===t.sha);
 add("nested_tree_count",built.tree_count===tm.size+1);
 for(const[p,t]of Object.entries(files)){const r=em.get(p),pin=H.fingerprint(t);add("whole_text_sha:"+p,!!r&&pin.sha256===r.sha256);add("whole_text_git:"+p,pin.git_blob_sha1===r?.git_blob_sha1);add("whole_text_bytes:"+p,pin.bytes===r?.bytes);}
 add("complete_whole_text_count134",Object.keys(files).length===134);
 add("identity_only_reuse_count175",expected_rows.filter(r=>!(r.path in files)).length===175);
 for(const[p,t]of Object.entries(early_files))add("preserved_e184_whole:"+p,files[p]===t);
 add("all51_e184_bodies_preserved",Object.keys(early_files).length===51);
 const additions=expected_rows.filter(r=>!(r.path in early_files)).map(r=>root+"/"+r.path).sort(),d=compare.files;
 add("compare_complete_258_additions",d.length===258&&d.every(r=>r.status==="added")&&eq(d.map(r=>r.filename).sort(),additions));
 for(const r of d)add("compare_exact_blob:"+r.filename,em.get(r.filename.slice(root.length+1))?.git_blob_sha1===r.sha);
 const levels=[["root","research"],["research","checkpoints"],["checkpoints",root.split("/").at(-1)]];
 for(const [level,key]of levels){const before=spine["parent_"+level],after=spine["current_"+level],clean=r=>({path:r.path,mode:r.mode,type:r.type,sha:r.sha});
  add("spine_complete:"+level,before.truncated===false&&after.truncated===false);
  add("outside_unchanged:"+level,eq(before.tree.filter(r=>r.path!==key).map(clean),after.tree.filter(r=>r.path!==key).map(clean)));
  add("spine_before_hash:"+level,H.hashEntries(before.tree.map(clean),H)===before.sha);
  add("spine_after_hash:"+level,H.hashEntries(after.tree.map(clean),H)===after.sha);
  add("spine_target_exists:"+level,before.tree.filter(r=>r.path===key).length===1&&after.tree.filter(r=>r.path===key).length===1);
 }
 add("spine_root_raw_binding",spine.current_root.sha===raw_commit.tree.sha);
 add("spine_research_join",spine.current_root.tree.find(r=>r.path==="research").sha===spine.current_research.sha);
 add("spine_checkpoints_join",spine.current_research.tree.find(r=>r.path==="checkpoints").sha===spine.current_checkpoints.sha);
 add("spine_packet_join",spine.current_checkpoints.tree.find(r=>r.path===root.split("/").at(-1)).sha===actual_packet.sha);
 add("fresh34_whole_reads",Object.keys(fresh_reads).length===34);
 for(const[p,r]of Object.entries(fresh_reads)){const e=em.get(p);add("fresh_current_read:"+p,r.full_text_equal===true&&r.sha256===e.sha256&&r.git_blob_sha1===e.git_blob_sha1&&r.bytes===e.bytes);}
 const author=JSON.parse(files["AUTHOR_DATA_CHECKS.json"]),contract=JSON.parse(files["EXACT_ENDPOINT_CONTRACT.json"]);
 add("actual_author2246_pass",author.check_count===2246&&author.failed.length===0&&author.checks.every(r=>r.pass));
 add("full17_14_five",contract.original_binders===17&&contract.original_premises===14&&contract.original_conclusion_implications===5&&eq(contract.additional_public_premises,[]));
 add("current_five_plus_nine",contract.new_necessary_rows.two.length===5&&contract.new_necessary_rows.three.length===9);
 add("source_e184_exact",H.fingerprint(files[contract.source.file]).sha256==="c2c1ff5d0c0a29d0641fb09894d63d437ef0e5709862792cf800c90e7d8c7270");
 add("audit_e184_exact",H.fingerprint(files[contract.audit.file]).sha256==="c488d4dbce42bbbd2e9a3e1323e055f1ad072950218a8003cc6615deeab4f7f7");
 add("source_only_no_self_approval",JSON.parse(files["FINAL_STATUS.json"]).current_independent_source_approval===null&&JSON.parse(files["FINAL_STATUS.json"]).native_acceptance===null);
 return {schema:1,status:checks.every(r=>r.pass)?"PASS_AUTHOR_PUBLICATION_DATA":"FAIL",check_count:checks.length,failed:checks.filter(r=>!r.pass),checks,coverage:{physical_files:309,whole_texts:134,fresh_current_whole_reads:34,exact_held_whole_body_reuses:100,prior_Git_identity_only:175,exact_additions:258,unchanged_early_bodies:51},source_compiled:false,independent_source_approval:null,native_acceptance:null};
}
