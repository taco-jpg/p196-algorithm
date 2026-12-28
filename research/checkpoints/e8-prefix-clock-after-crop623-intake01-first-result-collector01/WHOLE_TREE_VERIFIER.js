function verifyWhole(I,H,G){
 const checks=[],canon=x=>JSON.stringify(H.canon(x)),ck=(id,ok,detail)=>checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})}),eq=(id,a,b)=>ck(id,canon(a)===canon(b),{actual:a,expected:b});
 eq("candidate:tree",I.commit.tree.sha,I.expected_tree);eq("candidate:sole-parent",I.commit.parents.map(x=>x.sha),[I.parent.commit]);
 eq("member-count",I.members.length,30);eq("node-count",I.nodes.length,11);eq("runtime-one-leaf",I.runtime_paths.length,1);
 const byPath=new Map(I.nodes.map(n=>[n.path,n]));
 for(const n of I.nodes){
  eq("node:canonical:"+n.path,G.treeHash(n.actual.tree),n.new_tree);eq("node:advertised:"+n.path,n.actual.sha,n.new_tree);eq("node:not-truncated:"+n.path,n.actual.truncated,false);
  const old=n.old_tree?I.old_trees[n.old_tree]:null;if(old)eq("old:canonical:"+n.path,G.treeHash(old.tree),n.old_tree);
  const expected=new Map((old?.tree||[]).map(e=>[e.path,{path:e.path,mode:e.mode,type:e.type,sha:e.sha}]));
  for(const m of I.members){const rel=n.path?m.path.startsWith(n.path+"/")?m.path.slice(n.path.length+1):null:m.path;if(rel&&!rel.includes("/")){ck("leaf:originally-absent:"+m.path,!expected.has(rel));expected.set(rel,{path:rel,mode:"100644",type:"blob",sha:m.pin.git_blob});}}
  for(const child of I.nodes){const rel=n.path?child.path.startsWith(n.path+"/")?child.path.slice(n.path.length+1):null:child.path;if(rel&&!rel.includes("/")){const prev=expected.get(rel);ck("child:previous-kind:"+child.path,!prev||prev.type==="tree");eq("child:old-binding:"+child.path,prev?.sha||null,child.old_tree);expected.set(rel,{path:rel,mode:"040000",type:"tree",sha:child.new_tree});}}
  eq("node:exact-entry-count:"+n.path,n.actual.tree.length,expected.size);eq("node:regenerated:"+n.path,G.treeHash([...expected.values()]),n.new_tree);
  for(const actual of n.actual.tree){const e={path:actual.path,mode:actual.mode,type:actual.type,sha:actual.sha};eq("node:full-entry:"+n.path+"/"+actual.path,e,expected.get(actual.path));}
 }
 for(const m of I.members){const at=m.path.lastIndexOf("/"),dir=m.path.slice(0,at),name=m.path.slice(at+1),node=byPath.get(dir);ck("leaf:parent-node:"+m.path,!!node);const e=node?.actual.tree.find(x=>x.path===name);eq("leaf:exact:"+m.path,e?{mode:e.mode,type:e.type,sha:e.sha}:null,{mode:"100644",type:"blob",sha:m.pin.git_blob});const read=I.readbacks.find(x=>x.path===m.path);ck("leaf:full-readback:"+m.path,read?.full_text_readback_exact);eq("leaf:three-part-pin:"+m.path,read?.actual,m.pin);}
 for(const p of I.absence){ck("parent-absence:"+p.path,p.missing===true&&!p.entry);for(const c of p.chain)eq("parent-absence:canonical:"+c.path,G.treeHash(c.entries),c.sha);}
 eq("runtime:path",I.runtime_paths,[I.control_directory+"/publish_original_artifacts.py"]);
 const sparse=I.workflow.match(/sparse-checkout: \|\n([ \S\n]*?)\n          sparse-checkout-cone-mode/);ck("runtime:sparse-block",!!sparse);
 if(sparse)eq("runtime:checkout-exact",sparse[1].split("\n").map(x=>x.trim()).filter(Boolean).map(x=>x.replace(/^\//,"")),I.runtime_paths);
 eq("runtime:publisher-leaf",I.members.find(x=>x.path===I.runtime_paths[0]).pin,I.publisher_pin);
 return{schema:"p196.prefix-clock-large-collector-whole-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,additions:I.members.length,overwrites:0,deletions:0,changed_nodes:I.nodes.length};
}
