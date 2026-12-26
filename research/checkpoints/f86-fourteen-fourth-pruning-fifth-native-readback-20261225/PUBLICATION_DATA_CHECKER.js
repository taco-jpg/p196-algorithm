function verifyFPP51Publication(I,H) {
 const checks=[],ids=new Set(),eq=(a,b)=>H.canon(a)===H.canon(b);
 const ck=(id,value)=>{if(ids.has(id))throw Error("Duplicate publication check");ids.add(id);checks.push({id,passed:!!value});};
 const norm=xs=>xs.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path));
 const rows=Object.fromEntries(I.expectedRows.map(r=>[r.path,r])),raw=I.actual.raw,packet=I.actual.packet;
 ck("raw_candidate_commit",raw.sha===I.candidate.commit&&raw.tree.sha===I.candidate.tree&&eq(raw.parents.map(p=>p.sha),[I.candidate.parent]));
 ck("packet_untruncated",packet.sha===I.candidate.packet_tree&&packet.truncated===false);
 const actual=packet.tree.filter(r=>r.type==="blob");
 ck("actual2364_and_exact_paths",actual.length===2364&&eq(actual.map(r=>r.path).sort(),Object.keys(rows).sort()));
 for(const r of actual){const p=rows[r.path];ck("blob_"+r.path,!!p&&r.sha===p.git_blob_sha1&&r.size===p.bytes&&r.mode===p.mode);}
 const computed=H.treeFromFiles(actual.map(({path,mode,sha})=>({path,mode,git_blob_sha1:sha})));
 ck("recomputed_whole_packet",computed.sha===packet.sha);
 for(const r of packet.tree.filter(r=>r.type==="tree"))ck("subtree_"+r.path,r.mode==="040000"&&computed.trees[r.path]?.sha===r.sha);
 const keys=["root","research","checkpoints","early_checkpoints"];
 for(const k of keys){const t=I.actual[k];ck("whole_shallow_"+k,t.truncated===false&&H.gitTreeHash(t.tree)===t.sha);}
 const name=I.candidate.root.split("/").at(-1),root=I.actual.root,research=I.actual.research,checkpoints=I.actual.checkpoints,old=I.actual.early_checkpoints;
 ck("root_chain",root.sha===I.candidate.tree&&root.tree.find(x=>x.path==="research")?.sha===research.sha&&research.tree.find(x=>x.path==="checkpoints")?.sha===checkpoints.sha&&checkpoints.tree.find(x=>x.path===name)?.sha===packet.sha);
 ck("outside_root_unchanged",eq(norm(root.tree.filter(x=>x.path!=="research")),norm(I.prior.root.tree.filter(x=>x.path!=="research"))));
 ck("outside_research_unchanged",eq(norm(research.tree.filter(x=>x.path!=="checkpoints")),norm(I.prior.research.tree.filter(x=>x.path!=="checkpoints"))));
 ck("outside_current_checkpoint_unchanged",eq(norm(checkpoints.tree.filter(x=>x.path!==name)),norm(old.tree.filter(x=>x.path!==name))));
 ck("early5_exact",I.prior.earlyRows.length===5&&I.prior.earlyRows.every(r=>eq(rows[r.path],r)));
 const oldPaths=new Set(I.prior.earlyRows.map(r=>r.path)),added=Object.keys(rows).filter(p=>!oldPaths.has(p));
 ck("exact2359_additions_zero_edits",added.length===2359&&Object.keys(rows).length-oldPaths.size===2359&&I.prior.earlyRows.every(r=>eq(rows[r.path],r)));
 const seen=new Set();for(const r of I.wholeReads){const p=rows[r.path];ck("whole_read_"+r.path,!seen.has(r.path)&&r.passed===true&&r.complete_body===true&&r.route==="immutable_ref_contents"&&!!p&&r.actual.bytes===p.bytes&&r.actual.sha256===p.sha256&&r.actual.git_blob_sha1===p.git_blob_sha1);seen.add(r.path);}
 ck("fresh51_whole_reads",seen.size===51);
 const partition=I.coverage;
 ck("coverage_partition",partition.fresh_whole===51&&partition.early_whole_reuse===5&&partition.baseline_graft===2229&&partition.source_graft===59&&partition.selected_custody_graft===20&&51+5+2229+59+20===2364);
 ck("fresh_path_partition",Object.keys(rows).every(p=>seen.has(p)||oldPaths.has(p)||["original50/","source_current/","selected_custody/"].some(x=>p.startsWith(x))));
 ck("five_old_early_same_whole_read_receipts",I.prior.earlyReads.length===5&&I.prior.earlyReads.every(r=>r.whole===true));
 return {schema:1,status:checks.every(r=>r.passed)?"PASS_CURRENT_GIT_PUBLICATION_DATA":"FAIL_CURRENT_GIT_PUBLICATION_DATA",check_count:checks.length,failed:checks.filter(r=>!r.passed).map(r=>r.id),checks,
 execution:{controller:0,helper:0,Python_AST:0,Lean:0,replay:0,mathematical_model:0,original_provider:0,ref:0}};
}
