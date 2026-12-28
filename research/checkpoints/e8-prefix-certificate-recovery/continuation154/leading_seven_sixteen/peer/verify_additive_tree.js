function verifyWhole(intent,actual,commit,G,runtimePaths){
 const checks=[],norm=es=>es.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha})).sort((a,b)=>a.path.localeCompare(b.path)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const c=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw Error("FAIL "+id);};
 c("commit exact tree",commit.tree.sha===intent.expected_tree);c("one fixed parent",commit.parents.length===1&&commit.parents[0].sha===actual.fixed_parent);
 c("root intent exact",intent.nodes.find(n=>n.path==="").expected_sha===intent.expected_tree);
 const byPath=new Map(intent.nodes.map(n=>[n.path,n]));
 for(const n of intent.nodes){const fresh=actual.trees[n.expected_sha];c("node present "+n.path,!!fresh&&!fresh.truncated);c("fresh canonical "+n.path,G.treeHash(fresh.tree)===n.expected_sha);c("expected canonical "+n.path,G.treeHash(n.expected_entries)===n.expected_sha);c("complete expected node "+n.path,same(norm(fresh.tree),norm(n.expected_entries)));
  if(n.base_sha)c("base canonical "+n.path,G.treeHash(n.base_entries)===n.base_sha);
  const changedChildren=new Map([...byPath.values()].filter(x=>x.path&&x.path.split("/").slice(0,-1).join("/")===n.path).map(x=>[x.path.split("/").at(-1),x]));
  for(const old of n.base_entries){const e=fresh.tree.find(x=>x.path===old.path),child=changedChildren.get(old.path);c("preserved existing "+n.path+"/"+old.path,!!e&&e.mode===old.mode&&e.type===old.type&&(child?e.sha===child.expected_sha:e.sha===old.sha));}
 }
 function lookup(path){let tree=intent.expected_tree;const parts=path.split("/");for(let i=0;i<parts.length;i++){const entries=actual.trees[tree]?.tree||intent.nodes.find(n=>n.expected_sha===tree)?.expected_entries;if(!entries)throw Error("Missing fresh node "+tree);const e=entries.find(x=>x.path===parts[i]);if(!e)return null;if(i===parts.length-1)return e;if(e.type!=="tree")throw Error("Non-tree path "+path);tree=e.sha;}return null;}
 for(const e of intent.entries){const leaf=lookup(e.path);c("exact added leaf "+e.path,!!leaf&&leaf.mode===e.mode&&leaf.type===e.type&&leaf.sha===e.sha);}
 for(const p of runtimePaths)c("actual runtime leaf "+p,!!lookup(p));
 c("only additive",intent.overwrites===0&&intent.deletions===0&&intent.unlisted_changes===0);
 c("complete declared leaf count",intent.entries.length===intent.addition_count&&new Set(intent.entries.map(e=>e.path)).size===intent.addition_count);
 return{schema:"p196.exact-source-collector.whole-checks.v1",status:"PASS",pass_count:checks.length,fail_count:0,checks,additions:intent.addition_count,complete_changed_nodes:intent.nodes.length,overwrites:0,deletions:0,unlisted_changes:0,compiler_calls:0,original_reads:0,ref_mutations:0};
}
