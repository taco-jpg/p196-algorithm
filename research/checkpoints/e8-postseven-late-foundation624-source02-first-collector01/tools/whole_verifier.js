function verifyPostLateSource02CollectorWhole(S,files,config,R,I,H,G){
 const checks=[],canon=x=>JSON.stringify(H.canon(x)),eq=(id,a,b)=>checks.push({id,pass:canon(a)===canon(b),actual:a,expected:b}),ok=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
 const clean=a=>a.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 eq("fixed parent",S.parent,config.parent);eq("fixed parent tree",S.parent_tree,config.parent_tree);
 eq("fresh parent commit",S.parent_commit.sha,config.parent);eq("fresh parent root",S.parent_commit.tree.sha,config.parent_tree);
 eq("fresh candidate commit",S.full_commit.sha,S.commit);eq("fresh candidate root",S.full_commit.tree.sha,S.tree);eq("sole parent",S.full_commit.parents.map(x=>x.sha),[config.parent]);
 eq("unique source unit paths",new Set(files.map(f=>f.path)).size,files.length);
 const trie={children:{}},ancestors=new Set([""]),nodes=new Map(S.nodes.map(n=>[n.path,n]));
 for(const f of files){eq("complete ordinary body "+f.path,G.textPin(f.text),f.pin);ok("ordinary safe path "+f.path,!f.opaque&&(f.path.startsWith(config.CP+"/")||f.path.startsWith(config.CI+"/")||f.path===config.workflow)&&f.path.split("/").every(x=>x&&x!=="."&&x!==".."),null);let n=trie;const parts=f.path.split("/");for(let i=0;i<parts.length;i++){const k=parts[i];if(i===parts.length-1){ok("unique leaf "+f.path,!n.children[k],null);n.children[k]={leaf:f};}else{ancestors.add(parts.slice(0,i+1).join("/"));n.children[k]??={children:{}};ok("no leaf ancestor "+f.path,!n.children[k].leaf,null);n=n.children[k];}}}
 eq("exact changed ancestor paths",[...nodes.keys()].sort(),[...ancestors].sort());
 for(const n of S.nodes){eq("complete canonical current node "+n.path,G.treeHash(n.fresh_complete_metadata.tree),n.sha);ok("untruncated current node "+n.path,n.fresh_complete_metadata.truncated===false,null);if(n.before_sha)eq("complete canonical parent node "+n.path,G.treeHash(n.before_entries),n.before_sha);else eq("new empty directory "+n.path,n.before_entries,[]);}
 function recur(t,path,oldSha){const n=nodes.get(path);ok("node evidence "+path,!!n,null);if(!n)return null;eq("node parent identity "+path,n.before_sha,oldSha);const rows=new Map(n.before_entries.map(x=>[x.path,{...x}]));for(const [k,c]of Object.entries(t.children)){const full=path?path+"/"+k:k,old=rows.get(k);if(c.leaf){ok("additive source leaf "+full,!old,null);rows.set(k,{path:k,type:"blob",mode:"100644",sha:c.leaf.pin.git_blob});}else{ok("ancestor remains tree "+full,!old||old.type==="tree",null);rows.set(k,{path:k,type:"tree",mode:"040000",sha:recur(c,full,old?.sha||null)});}}const expected=clean([...rows.values()]);eq("full immediate entry set "+path,clean(n.fresh_complete_metadata.tree),expected);eq("canonical exact overlay "+path,G.treeHash(expected),n.sha);return n.sha;}
 eq("independent overlay equals candidate",recur(trie,"",config.parent_tree),S.tree);
 eq("all selected additions exact",S.added.map(x=>x.path).sort(),files.map(x=>x.path).sort());
 eq("no overwrite or deletion",[S.overwrites,S.deletions],[0,0]);eq("no opaque or original graft",[S.opaque_existing_alias_count,S.audited_graft_count],[0,0]);
 for(const k of["ref_writes","original_requests","opaque_body_reads","local_remote_gets","runtime_actions"])eq("no "+k,S[k],0);
 eq("runtime root equals candidate",R.root,S.tree);
 eq("exact runtime selector set",Object.keys(R.leaves).sort(),[...I.checkout_paths].sort());
 for(const [path,n]of Object.entries(R.nodes)){
  ok("runtime node complete "+path,n.complete_metadata.truncated===false,null);
  eq("runtime canonical node "+path,G.treeHash(n.complete_metadata.tree),n.sha);
 }
 for(const path of I.checkout_paths){
  const expected=I.runtime_leaves[path],leaf=R.leaves[path];
  eq("runtime leaf identity "+path,[leaf.mode,leaf.type,leaf.sha,leaf.size],[expected.mode,expected.type,expected.sha,expected.size]);
  const parts=path.split("/");let root="",sha=S.tree;
  for(let i=0;i<parts.length;i++){
   const n=R.nodes[root];eq("runtime ancestor binding "+path+" "+i,n.sha,sha);
   const e=n.complete_metadata.tree.find(x=>x.path===parts[i]);ok("runtime exact entry "+path+" "+i,!!e,null);
   if(i+1===parts.length)eq("runtime final pin "+path,e.sha,expected.sha);
   else{eq("runtime directory type "+path+" "+i,e.type,"tree");sha=e.sha;root=root?root+"/"+parts[i]:parts[i];}
  }
 }
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.e8.postlate02-first-source-collector-complete-whole.v1",status:failed.length?"BLOCKED":"PASS_COLLECTOR_AUTHOR_TREE_UNINVOKED",candidate:{commit:S.commit,tree:S.tree,parent:S.parent,parent_tree:S.parent_tree},check_count:checks.length,failed_count:failed.length,checks,ordinary_additions:files.map(({role,path,pin})=>({role,path,pin})),complete_changed_nodes:S.nodes,complete_parent_commit:S.parent_commit,complete_candidate_commit:S.full_commit,complete_runtime_bindings:R,runtime_paths:I.checkout_paths.length,compiled:false};
}
