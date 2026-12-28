function reviewSeamHeadsWhole(I,G){
 const checks=[],norm=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),entries=a=>JSON.stringify(a.map(norm).sort((x,y)=>x.path<y.path?-1:x.path>y.path?1:0)),eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(a)===JSON.stringify(b),actual:a,expected:b}),ok=(id,p,e)=>checks.push({id,pass:!!p,evidence:e});
 const h=I.handoff,C=I.commits[h.candidate.commit],P=I.commits[h.candidate.parent],B=I.commits[h.provenance.executed_baseline.commit],D=I.commits[h.detached.commit];
 eq("candidate.sha",C.sha,h.candidate.commit);eq("candidate.tree",C.tree.sha,h.candidate.tree);eq("candidate.parent",C.parents.map(x=>x.sha),[h.candidate.parent]);eq("parent.tree",P.tree.sha,h.candidate.parent_tree);
 eq("predicted.candidate_tree",I.overlay.expected_tree,h.candidate.tree);eq("candidate.ordinary_additions",I.packet.members.length+1,110);eq("candidate.total_additions",I.overlay.entries.length,111);eq("candidate.changed_nodes",I.overlay.nodes.length,29);
 function nodes(label,intent,fresh){const table=Object.fromEntries(intent.nodes.map(n=>[n.path,n]));eq(label+".fresh_count",fresh.length,intent.nodes.length);
  for(const n of intent.nodes){const f=fresh.find(x=>x.path===n.path);ok(label+".exact_entries."+n.path,!!f&&entries(f.entries)===entries(n.expected_entries),n.expected_sha);eq(label+".expected_hash."+n.path,G.treeHash(n.expected_entries),n.expected_sha);eq(label+".actual_hash."+n.path,f?G.treeHash(f.entries):null,n.expected_sha);ok(label+".base_hash."+n.path,n.base_sha===null?n.base_entries.length===0:G.treeHash(n.base_entries)===n.base_sha,n.base_sha);
   for(const b of n.base_entries){const full=n.path?n.path+"/"+b.path:b.path,a=n.expected_entries.find(x=>x.path===b.path),child=table[full];ok(label+".preserve."+full,!!a&&(JSON.stringify(norm(a))===JSON.stringify(norm(b))||(a.type==="tree"&&b.type==="tree"&&a.mode===b.mode&&child?.base_sha===b.sha&&child.expected_sha===a.sha)),{before:b.sha,after:a?.sha});}
  }
 }
 nodes("candidate",I.overlay,I.fresh);nodes("author_closure",I.author_closure,I.author_closure_fresh);
 for(const n of I.resolution.nodes)eq("runtime.canonical_node."+n.path,G.treeHash(n.entries),n.sha);
 for(const f of [...I.packet.members,{role:"packet",path:h.checkpoint+"/PACKET.json",pin:h.packet}]){const r=I.resolution.resolved[f.path];ok("candidate.leaf."+f.path,!!r&&r.sha===f.pin.git_blob&&r.mode==="100644"&&r.type==="blob"&&r.size===f.pin.bytes,{sha:r?.sha,bytes:r?.size});}
 eq("runtime.path_count",I.runtime.checkout_paths.length,122);eq("runtime.unique_paths",new Set(I.runtime.checkout_paths).size,122);eq("runtime.inventory_count",Object.keys(I.runtime.runtime_leaves).length,122);
 for(const path of I.runtime.checkout_paths){const e=I.runtime.runtime_leaves[path],r=I.resolution.resolved[path];ok("runtime.exact_leaf."+path,!!r&&r.sha===e.sha&&r.type===e.type&&r.mode===e.mode&&r.size===e.size,{sha:r?.sha,bytes:r?.size});}
 const g=I.resolution.resolved[h.input_scope.original_subtree.path];ok("original.exact_graft",g?.type==="tree"&&g.sha===h.input_scope.original_subtree.tree,g);eq("original.audited_count",I.original_scope.files,150);eq("original.admitted_tree",I.original_scope.tree,h.input_scope.original_subtree.tree);eq("original.admitted_path",I.original_scope.path,h.input_scope.original_subtree.path);eq("original.authority",I.original_scope.complete_whole,h.input_scope.original_subtree.whole);
 eq("executed_baseline.sha",B.sha,h.provenance.executed_baseline.commit);eq("executed_baseline.tree",B.tree.sha,h.provenance.executed_baseline.tree);
 for(const n of I.baseline_resolution.nodes)eq("baseline.canonical_node."+n.path,G.treeHash(n.entries),n.sha);
 for(const[path,pin]of Object.entries(I.baseline_expected)){const r=I.baseline_resolution.resolved[path];ok("baseline.deployed_code."+path,!!r&&r.type==="blob"&&r.sha===pin.git_blob&&r.size===pin.bytes,{sha:r?.sha,bytes:r?.size});}
 eq("author_closure.sha",D.sha,h.detached.commit);eq("author_closure.parent",D.parents.map(x=>x.sha),[h.candidate.commit]);eq("author_closure.tree",D.tree.sha,I.author_closure.expected_tree);eq("author_closure.scope",I.author_closure.entries.length,5);
 eq("manifest.count",I.manifest.payloads.length,113);eq("manifest.bytes",I.manifest.payloads.reduce((s,x)=>s+x.pin.bytes,0),17936511);
 for(const f of I.manifest.payloads){const p=I.readbacks.find(x=>x.git_blob===f.pin.git_blob);ok("manifest.full_body."+f.path,!!p&&p.sha256===f.pin.sha256&&p.bytes===f.pin.bytes,f.pin);}
 const bad=checks.filter(x=>!x.pass);return{schema:"p196.e8.seam-heads-left624-independent-canonical-whole.v1",status:bad.length?"BLOCKED":"PASS",check_count:checks.length,failed_count:bad.length,checks,original_requests:0,opaque_reads:0,LOCAL_remote_gets:0,ref_writes:0,runtime_actions:0};
}
