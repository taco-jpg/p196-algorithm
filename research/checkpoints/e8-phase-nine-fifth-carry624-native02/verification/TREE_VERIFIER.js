function verifyTree(input,G){
 const checks=[];function ck(id,b,detail){checks.push({check:id,result:b?"PASS":"FAIL",detail});}
 const norm=es=>es.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha})).sort((a,b)=>a.path.localeCompare(b.path));
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const nodes=new Map(input.nodes.map(x=>[x.path,x]));
 ck("unique_node_paths",nodes.size===input.nodes.length,input.nodes.length);
 const files=new Map(input.files.map(x=>[x.path,x]));ck("unique_file_paths",files.size===input.files.length,input.files.length);
 const root=nodes.get("");ck("base_root",root?.before_sha===input.parent.tree,input.parent.tree);ck("candidate_root",root?.after_sha===input.tree,input.tree);
 for(const n of input.nodes){
  ck("after_hash:"+n.path,G.treeHash(n.after_entries)===n.after_sha,n.after_sha);
  ck("before_hash:"+n.path,n.before_sha===null?n.before_entries.length===0:G.treeHash(n.before_entries)===n.before_sha,n.before_sha);
  const before=new Map(n.before_entries.map(e=>[e.path,e])),after=new Map(n.after_entries.map(e=>[e.path,e]));
  ck("node_unique:"+n.path,before.size===n.before_entries.length&&after.size===n.after_entries.length,[before.size,after.size]);
  for(const [name,e] of before){
   const p=n.path?n.path+"/"+name:name,child=nodes.get(p),a=after.get(name);
   ck("preserve:"+p,child?Boolean(a&&e.type==="tree"&&child.before_sha===e.sha&&a.type==="tree"&&a.sha===child.after_sha&&a.mode==="040000"):Boolean(a&&eq([a],[e])),child?"exact descendant node":"unchanged entry");
  }
  for(const [name,e]of after){
   const p=n.path?n.path+"/"+name:name;
   if(before.has(name))continue;
   const child=nodes.get(p),f=files.get(p);
   ck("new_entry:"+p,child?e.type==="tree"&&e.mode==="040000"&&e.sha===child.after_sha&&child.before_sha===null:Boolean(f&&e.type===(f.type||"blob")&&e.mode===((f.type||"blob")==="tree"?"040000":"100644")&&e.sha===(f.sha||f.git_blob)&&((f.type||"blob")!=="tree"||(f.subtree_identity_only&&f.authoritative_audit))),e.sha);
  }
 }
 for(const f of input.files){
  const cut=f.path.lastIndexOf("/"),parent=f.path.slice(0,cut),name=f.path.slice(cut+1),n=nodes.get(parent);
  ck("new_file_binding:"+f.path,Boolean(n&&!n.before_entries.some(e=>e.path===name)&&n.after_entries.some(e=>e.path===name&&e.sha===(f.sha||f.git_blob)&&e.mode===((f.type||"blob")==="tree"?"040000":"100644")&&e.type===(f.type||"blob"))),f.sha||f.git_blob);
 }
 return{schema:"p196.e8.fifth-carry624-native02.additive-tree-checks.v1",status:checks.every(x=>x.result==="PASS")?"PASS_EXACT_ADDITIVE_TREE":"FAIL",check_count:checks.length,checks};
}
