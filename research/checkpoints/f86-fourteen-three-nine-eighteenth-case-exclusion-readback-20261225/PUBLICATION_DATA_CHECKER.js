function verifyCasePublication(e,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>H.canon(a)===H.canon(b);
 const expected=new Map(e.rows.map(r=>[r.file,r])),actual=new Map(e.packet.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
 ck("raw_current_commit",e.commit.sha===e.candidate&&e.commit.tree.sha===e.tree&&same(e.commit.parents.map(x=>x.sha),[e.source_freeze]));
 ck("raw_source_parent",e.source_commit.sha===e.source_freeze&&same(e.source_commit.parents.map(x=>x.sha),[e.fragment_freeze]));
 ck("raw_fragment_parent",e.fragment_commit.sha===e.fragment_freeze&&same(e.fragment_commit.parents.map(x=>x.sha),[e.prior_commit]));
 ck("complete_actual_packet_tree",e.packet.sha===e.packet_tree&&e.packet.truncated===false&&actual.size===162&&actual.size===expected.size);
 for(const[p,r]of expected){const a=actual.get(p);ck("actual_blob:"+p,!!a&&a.sha===r.git_blob_sha1&&a.size===r.bytes&&a.mode===r.mode);}
 const computed=H.buildGitTree(e.rows.map(r=>({...r,path:r.file})),H);
 ck("reconstructed_packet_root",computed.sha===e.packet_tree);
 const sub=new Map(e.packet.tree.filter(r=>r.type==="tree").map(r=>[r.path,r]));
 ck("all_nested_tree_count",sub.size===computed.trees.length-1);
 for(const t of computed.trees)if(t.path!==""){const a=sub.get(t.path);ck("nested_tree:"+t.path,!!a&&a.sha===t.sha&&a.mode==="040000");}
 ck("three_path_spine_steps",e.path_spine.length===3&&e.path_spine[0].parent===e.tree&&e.path_spine.at(-1).child===e.packet_tree);
 for(let i=1;i<e.path_spine.length;i++)ck("path_spine_join:"+i,e.path_spine[i].parent===e.path_spine[i-1].child);
 const cases=[["fragment",e.fragment_delta,e.fragment_paths,e.prior_commit,e.fragment_freeze],["source",e.source_delta,e.source_paths,e.fragment_freeze,e.source_freeze],["metadata",e.final_delta,e.metadata_paths,e.source_freeze,e.candidate],["aggregate",e.aggregate_delta,e.rows.map(r=>r.file),e.prior_commit,e.candidate]];
 for(const[n,d,paths,base,head]of cases){ck("delta_heads:"+n,d.base===base&&d.head===head&&d.behind_by===0&&d.too_large!==true);ck("exact_added_path_set:"+n,same(d.files.map(r=>r.filename).sort(),paths.map(p=>e.root+"/"+p).sort())&&d.files.every(r=>r.status==="added"&&r.deletions===0));}
 const seen=new Set();
 for(const r of e.complete_new_body_readbacks){const p=r.file??r.path,a=expected.get(p);seen.add(p);ck("complete_new_body_readback:"+p,!!a&&["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===r[k])&&(r.complete_remote_readback===true||(r.full_body===true&&r.pass===true)));}
 ck("42_distinct_authored_whole_readbacks",seen.size===42&&e.complete_new_body_readbacks.length===42);
 for(const r of e.retained_prior_rows){const a=expected.get(r.file);ck("retained_prior_exact:"+r.file,!!a&&["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===r[k])&&!seen.has(r.file));}
 ck("complete_162_body_coverage",seen.size+e.retained_prior_rows.length===expected.size&&e.retained_prior_rows.length===120);
 ck("source_unchanged",same(expected.get(e.source.file),e.source.row));
 ck("audit_unchanged",same(expected.get(e.audit.file),e.audit.row));
 ck("author_DATA_pass",e.author_data.status==="PASS_SOURCE_ONLY_DATA"&&e.author_data.check_count===1044&&e.author_data.failed===0);
 ck("no_execution_admission",e.source_status==="SOURCE_ONLY_UNCOMPILED"&&e.current_source_review===null&&e.current_native_acceptance===null&&e.original_requests===0&&e.native_runs===0&&e.model_runs===0&&e.ref_mutations===0);
 const failed=checks.filter(r=>!r.pass);return {schema:1,status:failed.length?"FAIL_PUBLICATION_DATA":"PASS_PUBLICATION_DATA",check_count:checks.length,checks,failed,qualification:"Exact raw Git metadata, whole-body readback and preserved-identity DATA checks. No Lean, model, controller, helper, original provider or reference action; no independent source approval or native acceptance."};
}