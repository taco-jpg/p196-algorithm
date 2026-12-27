function projectHead13Evidence(baseProjection,files,H,T){
const gate=baseProjection.owned_prefix,ready=baseProjection.ready_projection,oldOwned=ready.owned_tree_records.find(x=>x.path==="");
if(!oldOwned||oldOwned.tree.some(x=>x.path==="evidence"))throw Error("existing evidence or missing owned root");
const relatives=files.map(x=>({path:"evidence/52141826805/inline/"+x.path,mode:"100644",type:"blob",sha:x.git_blob,size:x.bytes}));
if(new Set(relatives.map(x=>x.path)).size!==31||relatives.length!==31)throw Error("exact31 additions");
const dirs=new Map([["",[]]]);
for(const f of relatives){const p=f.path.split("/");for(let i=1;i<p.length;i++){const d=p.slice(0,i).join("/");if(!dirs.has(d))dirs.set(d,[]);}dirs.get(p.slice(0,-1).join("/")).push({path:p.at(-1),mode:f.mode,type:f.type,sha:f.sha});}
const records=[];
for(const d of [...dirs.keys()].filter(x=>x!=="").sort((a,b)=>b.split("/").length-a.split("/").length||(a<b?-1:a>b?1:0))){const result=T(dirs.get(d),H);records.push({path:d,...result});const p=d.split("/"),parent=p.slice(0,-1).join("/");dirs.get(parent).push({path:p.at(-1),mode:"040000",type:"tree",sha:result.sha});}
if(dirs.get("").length!==1||dirs.get("")[0].path!=="evidence")throw Error("one evidence subtree");
const owned={path:gate,...T([...oldOwned.tree,...dirs.get("")],H)};records.push(owned);
const previous=new Map(ready.ancestor_records.map(x=>[x.path,x]));
function replace(path,name,sha){const b=previous.get(path);if(!b||b.tree.filter(x=>x.path===name&&x.type==="tree").length!==1)throw Error("ancestor replacement");return{path,...T(b.tree.map(x=>x.path===name?{...x,sha}:x),H)};}
const cp=replace("research/checkpoints",gate.split("/").at(-1),owned.sha),research=replace("research","checkpoints",cp.sha),root=replace("","research",research.sha);
return{schema:"p196-head13-custody-tree-projection-v1",parent_commit:"849d49d9d2318b3e6a87a8c95c293b0678b71486",parent_tree:ready.root_tree,owned_prefix:gate,evidence_prefix:gate+"/evidence/52141826805/inline",base_owned_tree:oldOwned.sha,new_owned_tree:owned.sha,expected_root_tree:root.sha,additions:relatives.map(x=>({...x,path:gate+"/"+x.path})),owned_records:records,ancestor_records:[root,research,cp],unchanged_github_ancestors:ready.ancestor_records.filter(x=>x.path.startsWith(".github")),prior_owned_leaves:320,new_owned_leaves:351,added_leaves:31,modified_existing_leaves:0,deleted_leaves:0};
}