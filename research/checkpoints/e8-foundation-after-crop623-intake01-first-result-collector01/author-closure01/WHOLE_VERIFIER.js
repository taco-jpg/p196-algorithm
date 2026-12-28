function verifyFoundationCollectorWhole(B,H,G){
 const checks=[],canon=x=>JSON.stringify(H.canon(x)),eq=(id,a,b)=>checks.push({id,pass:canon(a)===canon(b),...(canon(a)===canon(b)?{}:{actual:a,expected:b})});
 const clean=xs=>xs.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path)),S=B.subject,C=B.config;
 eq("candidate.identity",S.full_commit.sha,S.commit);eq("candidate.tree",S.full_commit.tree.sha,S.tree);eq("candidate.sole_parent",S.full_commit.parents.map(x=>x.sha),[C.fixed_parent.commit]);eq("parent.tree",S.parent_tree,C.fixed_parent.tree);eq("parent.actual_sha",S.parent_commit.sha,C.fixed_parent.commit);eq("parent.actual_tree",S.parent_commit.tree.sha,C.fixed_parent.tree);
 eq("exact_file_count",B.files.length,30);eq("unique_paths",new Set(B.files.map(x=>x.path)).size,30);eq("selected_count",S.selected.length,30);eq("added_count",S.added.length,30);eq("reused",S.reused,[]);eq("no_opaque_aliases",S.opaque_existing_alias_count,0);eq("no_grafts",S.audited_graft_count,0);
 eq("selected_exact",S.selected.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path)),B.files.map(f=>({path:f.path,mode:"100644",type:"blob",sha:f.pin.git_blob})).sort((a,b)=>a.path.localeCompare(b.path)));
 const want=new Set([""]);for(const f of B.files){const q=f.path.split("/");for(let i=1;i<q.length;i++)want.add(q.slice(0,i).join("/"));}
 eq("exact_node_paths",S.nodes.map(x=>x.path).sort(),[...want].sort());eq("node_count",S.nodes.length,11);
 for(const n of S.nodes){
  const id="node."+(n.path||"ROOT"),m=new Map(n.before_entries.map(e=>[e.path,{path:e.path,mode:e.mode,type:e.type,sha:e.sha}]));
  if(n.before_sha)eq(id+".canonical_before",G.treeHash(n.before_entries),n.before_sha);else eq(id+".empty_before",n.before_entries,[]);
  for(const f of B.files)if(f.path.slice(0,f.path.lastIndexOf("/"))===n.path){const name=f.path.split("/").pop();eq(id+".new_leaf."+name,m.has(name),false);m.set(name,{path:name,mode:"100644",type:"blob",sha:f.pin.git_blob});}
  for(const ch of S.nodes)if(ch.path&&(ch.path.slice(0,ch.path.lastIndexOf("/"))===n.path||(!n.path&&!ch.path.includes("/")))){const name=ch.path.split("/").pop();eq(id+".child_before."+name,m.get(name)?.sha||null,ch.before_sha);m.set(name,{path:name,mode:"040000",type:"tree",sha:ch.sha});}
  eq(id+".full_overlay",clean([...m.values()]),clean(n.expected_entries));eq(id+".canonical_expected",G.treeHash(n.expected_entries),n.sha);eq(id+".fresh_sha",n.fresh_complete_metadata.sha,n.sha);eq(id+".fresh_complete",n.fresh_complete_metadata.truncated,false);eq(id+".fresh_entries",clean(n.fresh_complete_metadata.tree),clean(n.expected_entries));eq(id+".fresh_canonical",G.treeHash(n.fresh_complete_metadata.tree),n.sha);
 }
 const nm=new Map(S.nodes.map(x=>[x.path,x]));
 for(const f of B.files){
  const n=nm.get(f.path.slice(0,f.path.lastIndexOf("/"))),e=n.fresh_complete_metadata.tree.find(x=>x.path===f.path.split("/").pop());
  eq("file."+f.role+".full_pin",G.textPin(f.text),f.pin);eq("file."+f.role+".blob",e.sha,f.pin.git_blob);eq("file."+f.role+".mode",e.mode,"100644");eq("file."+f.role+".type",e.type,"blob");eq("file."+f.role+".bytes",e.size,f.pin.bytes);
 }
 for(const r of B.runtime_rows){let tree=S.tree;const parts=r.path.split("/");eq("runtime."+r.path+".length",r.chain.length,parts.length);for(let i=0;i<r.chain.length;i++){const c=r.chain[i];eq("runtime."+r.path+".tree."+i,c.tree,tree);const meta=B.runtime_nodes[tree],e=meta.tree.find(x=>x.path===parts[i]);eq("runtime."+r.path+".node_hash."+i,G.treeHash(meta.tree),tree);eq("runtime."+r.path+".entry."+i,clean([e]),clean([c.entry]));tree=e.sha;}eq("runtime."+r.path+".final_blob",tree,r.pin.git_blob);}
 eq("runtime.exact_paths",B.runtime_rows.map(x=>x.path).sort(),[C.workflow,C.control_directory+"/publish_original_artifacts.py"].sort());eq("runtime.sparse_leaf_count",B.sparse_paths.length,1);eq("runtime.sparse_leaf",B.sparse_paths,[C.control_directory+"/publish_original_artifacts.py"]);
 for(const k of["overwrites","deletions","ref_writes","original_requests","opaque_body_reads","local_remote_gets","runtime_actions"])eq("authority."+k,S[k],0);
 return{schema:"p196.foundation-first-large-collector-complete-whole-checks-v1",status:checks.every(x=>x.pass)?"PASS_COMPLETE_ADDITIVE_CANDIDATE_AND_CHECKOUT":"FAIL",checks,check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass)};
}

