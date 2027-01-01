return function checkFixedTailAncestry(H,T,chainRaw,compareRaw,boundsRaw){
 const checks=[],ok=(v,k)=>{checks.push({label:k,pass:!!v});if(!v)throw Error("FIXED_TAIL_ANCESTRY:"+k);},J=x=>JSON.stringify(x),same=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256,eq=(a,b)=>J(a)===J(b),C=JSON.parse(chainRaw),P=JSON.parse(compareRaw),B=JSON.parse(boundsRaw);
 const from="54da205c5da1f573e5b4916d997c5ef56d7c4ddd",to="b6d4c338632532d3ccd0fe2af21dc20ba7e007f7";
 ok(C.before.commit===from&&C.after.commit===to&&B.interval.from===from&&B.interval.to===to,"fixed-endpoints");
 ok(same(H.pin(compareRaw),C.comparison)&&same(H.pin(compareRaw),B.comparison),"whole-comparison");
 ok(P.status==="ahead"&&P.ahead_by===230&&P.behind_by===0&&P.total_commits===230&&P.commits.length===230&&P.base_commit.sha===from&&P.merge_base_commit.sha===from,"complete-comparison-ancestry-domain");
 ok(C.stages.length===230&&same(H.pin(C.base.complete_provider_utf8),C.base.identity),"whole-base-commit");
 const base=JSON.parse(C.base.complete_provider_utf8);ok(base.sha===from&&base.tree.sha===C.before.tree,"native-base-tree");
 let previous=from;const seen=new Set([from]),rows=[];
 for(let i=0;i<C.stages.length;i++){const s=C.stages[i],p=P.commits[i],r=s.complete_native_commit;
 ok(s.stage===i+1&&s.before===previous&&s.after===p.sha&&!seen.has(s.after),"strict-ordered-distinct-stage:"+i);
 ok(same(H.pin(r.complete_provider_utf8),r.identity),"whole-native-provider:"+i);const q=JSON.parse(r.complete_provider_utf8);
 ok(q.sha===s.after&&q.tree.sha===s.tree&&q.parents.length===1&&q.parents[0].sha===previous,"native-simple-parent:"+i);
 ok(p.parents.length===1&&p.parents[0].sha===previous&&p.commit.tree.sha===s.tree&&p.commit.message===q.message,"complete-comparison-native-join:"+i);
 rows.push({stage:s.stage,before:previous,after:s.after,tree:s.tree,native_provider:r.identity});seen.add(s.after);previous=s.after;}
 ok(previous===to&&C.stages.at(-1).tree===C.after.tree,"exact-last-commit-and-tree");
 const roots={};for(const side of ["from","to"]){const r=B.complete_raw_roots[side];ok(same(H.pin(r.complete_provider_utf8),r.identity),"whole-root-provider:"+side);const p=JSON.parse(r.complete_provider_utf8);ok(p.truncated===false&&T(H,p.tree).sha===p.sha,"complete-native-root:"+side);ok(p.sha===C[side==="from"?"before":"after"].tree,"root-commit-binding:"+side);roots[side]=p;}
 const bm=new Map(roots.from.tree.map(e=>[e.path,e])),am=new Map(roots.to.tree.map(e=>[e.path,e])),changes=[],literal=[];
 const tuple=e=>e?{path:e.path,mode:e.mode,type:e.type,sha:e.sha}:null;
 for(const path of [...new Set([...bm.keys(),...am.keys()])].sort()){const a=bm.get(path),b=am.get(path);if(eq(tuple(a),tuple(b)))literal.push(path);else changes.push({path,before:a||null,after:b||null});}
 ok(eq(changes.map(x=>x.path),[".github","docs","research"])&&literal.length===34,"complete-three-root-change-domain");
 ok(eq(changes,B.changed_root_entries)&&eq(literal,B.literal_root_entries),"exact-root-observation-reproduction");
 ok(["lean","P196","source","tools"].every(x=>literal.includes(x)),"literal-endpoint-active-source-roots");
 return{schema:"p196.fixed54da-to-b6d-ancestry-replay.v1",status:"PASS_COMPLETE_230_NATIVE_COMMIT_CHAIN_AND_ENDPOINT_ROOTS",before:C.before,after:C.after,conditions:checks.length,complete_native_commits:231,strict_stages:230,rows,root_changes:changes,literal_root_entries:literal,comparison_file_list:{count:P.files.length,truncated:true,used_for_inventory:false},intermediate_tree_or_source_status_acceptance:null,original_Actions_endpoint_requests:0,ref_mutations:0,checks};
};