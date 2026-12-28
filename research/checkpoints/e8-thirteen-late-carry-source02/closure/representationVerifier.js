(function verifyQ13ContentsRepresentation(B,G,H){
 const plan=JSON.parse(B.plan),recovery=JSON.parse(B.contents),rootRecovery=JSON.parse(B.rootRecovery),checkpoints=[],checks=[];
 const check=(name,value)=>checks.push({name,status:value?"PASS":"FAIL"});
 const nodes=[];
 for(const r of recovery.records){const n=plan.nodes[r.i],rows=H.unwrap(r.raw);check("complete Contents array "+r.path,Array.isArray(rows)&&rows.length===n.entries.length&&rows.length<1000);
 if(!Array.isArray(rows))throw Error("missing complete Contents response");
 check("candidate ref exact "+r.path,r.url.endsWith("?ref="+recovery.candidate));
 const entries=rows.map(e=>{check("full direct path "+e.path,e.path===r.path+"/"+e.name);check("supported directory entry type "+e.path,e.type==="dir"||e.type==="file");check("full object SHA "+e.path,/^[0-9a-f]{40}$/.test(e.sha));check("Git URL exact "+e.path,e.git_url==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/"+(e.type==="dir"?"trees/":"blobs/")+e.sha);return{path:e.name,mode:e.type==="dir"?"040000":"100644",type:e.type==="dir"?"tree":"blob",sha:e.sha,...(e.type==="file"?{size:e.size}:{})};});
 check("reconstructed canonical tree "+r.path,G.treeHash(entries)===n.after);
 check("mode inference matches actual pinned tree "+r.path,n.entries.every(e=>e.mode===(e.type==="tree"?"040000":"100644")));
 check("distinct complete direct entries "+r.path,new Set(entries.map(e=>e.path)).size===entries.length);
 nodes.push({path:r.path,metadata:{sha:G.treeHash(entries),tree:entries,truncated:false},representation:"Complete directory Contents response at exact candidate; modes040000/100644 reconstructed and bound by canonical Git tree hash.",source_url:r.url});
 }
 const rr=rootRecovery.results.find(x=>x.role==="root_commit_alias"),root=H.unwrap(rr.raw);
 check("actual complete root alias",Array.isArray(root.tree)&&!root.truncated&&G.treeHash(root.tree)===plan.candidate_tree);
 nodes.push({path:"",metadata:root,representation:"Complete Git tree response via exact commit alias; returned sha is the commit alias, canonical content hashes to the selected root tree.",source_url:rr.url});
 return{schema:"p196.e8-thirteen-late-carry-source02.contents-representation-checks.v1",status:checks.every(c=>c.status==="PASS")?"PASS":"FAIL",candidate:recovery.candidate,passed:checks.filter(c=>c.status==="PASS").length,failed:checks.filter(c=>c.status==="FAIL").length,checks,observed:{schema:"p196.e8-thirteen-late-carry-source02.complete-node-metadata.v1",nodes,qualification:"Three lower complete trees are reconstructed from untruncated Contents arrays below the1000-entry limit. All file and tree modes are bound by equality to the canonical Git tree SHA referenced by the verified parent chain. No direct-SHA read is claimed for those lower trees.",direct_SHA_reads_available:false,no_recreation:true}};
})
