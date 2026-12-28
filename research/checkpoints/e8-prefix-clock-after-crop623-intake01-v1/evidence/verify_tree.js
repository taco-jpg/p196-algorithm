async function predictOverlay(parentTree,additions,getTree,G){
 const trie={children:new Map()},seen=new Set();
 for(const e of additions){if(seen.has(e.path))throw Error("duplicate path");seen.add(e.path);const ps=e.path.split("/");if(ps.some(x=>!x||x==="."||x===".."))throw Error("unsafe path");let n=trie;for(let i=0;i<ps.length;i++){if(n.leaf)throw Error("overlapping leaf");let q=n.children.get(ps[i]);if(!q){q={children:new Map()};n.children.set(ps[i],q);}n=q;if(i===ps.length-1){if(n.children.size)throw Error("overlapping descendants");n.leaf=e;}}}
 const nodes=[],checks=[];function ck(check,ok,detail){if(!ok)throw Error(check);checks.push({check,result:"PASS",detail});}
 const project=entries=>entries.map(({path,mode,type,sha})=>({path,mode,type,sha}));
 async function build(n,oldSha,dir){
  const old=oldSha?(await getTree(oldSha)).tree:[],map=new Map(project(old).map(x=>[x.path,x]));
  for(const [name,child] of n.children){const before=map.get(name),path=dir?dir+"/"+name:name;
   if(child.leaf){ck("additive path "+path,!before,{old:before||null,new:child.leaf.sha});map.set(name,{path:name,mode:child.leaf.mode,type:child.leaf.type,sha:child.leaf.sha});}
   else{ck("tree ancestor "+path,!before||before.type==="tree",{old:before?.sha||null});const result=await build(child,before?.sha||null,path);map.set(name,{path:name,mode:"040000",type:"tree",sha:result});}
  }
  const after=[...map.values()],sha=G.treeHash(after);
  for(const e of old)if(!n.children.has(e.path))ck("unchanged sibling "+(dir?dir+"/":"")+e.path,map.get(e.path).sha===e.sha&&map.get(e.path).mode===e.mode&&map.get(e.path).type===e.type,e.sha);
  nodes.push({directory:dir,before_sha:oldSha||null,before_entries:project(old),after_sha:sha,after_entries:after,changed_children:[...n.children.keys()]});return sha;
 }
 const tree=await build(trie,parentTree,"");return{schema:"p196.e8.prefix-clock-crop624.canonical-additive-tree-prediction.v1",parent_tree:parentTree,tree,additions,nodes,checks,check_count:checks.length,ordinary_overwrites:0,deletions:0};
}
