async function planHeadsAdditiveOverlay(root,files,grafts,getTree,G){
 const trie={dirs:{},files:{},grafts:{}},valid=p=>p&&!p.startsWith("/")&&!p.split("/").some(x=>!x||x==="."||x==="..");
 for(const f of [...files.map(x=>({...x,kind:"file"})),...grafts.map(x=>({...x,kind:"graft"}))]){
  if(!valid(f.path))throw Error("invalid additive path "+f.path);
  let t=trie;const seg=f.path.split("/");
  for(const name of seg.slice(0,-1)){if(t.files[name]||t.grafts[name])throw Error("path prefix collision");t=t.dirs[name]||(t.dirs[name]={dirs:{},files:{},grafts:{}});}
  const name=seg.at(-1);if(t.files[name]||t.grafts[name]||t.dirs[name])throw Error("duplicate additive path "+f.path);
  if(f.kind==="file"){if(f.mode!=="100644"||f.type!=="blob"||!f.pin?.git_blob)throw Error("ordinary file descriptor");t.files[name]=f;}else{if(!/^[0-9a-f]{40}$/.test(f.tree)||!(f.files>0))throw Error("fixed graft descriptor");t.grafts[name]=f;}
 }
 const nodes=[];
 async function visit(t,path,oldSHA){
  const old=oldSHA?(await getTree(oldSHA)).tree:[],by=new Map(old.map(e=>[e.path,{...e}])),updates=[];
  for(const [name,child]of Object.entries(t.dirs).sort(([a],[b])=>a.localeCompare(b))){const prev=by.get(name);if(prev&&prev.type!=="tree")throw Error("ancestor file collision");const sha=await visit(child,path?path+"/"+name:name,prev?.sha||null),e={path:name,mode:"040000",type:"tree",sha};by.set(name,e);updates.push(e);}
  for(const [name,f]of Object.entries(t.files).sort(([a],[b])=>a.localeCompare(b))){if(by.has(name))throw Error("ordinary overwrite forbidden "+f.path);const e={path:name,mode:"100644",type:"blob",sha:f.pin.git_blob,size:f.pin.bytes};by.set(name,e);updates.push(e);}
  for(const [name,g]of Object.entries(t.grafts).sort(([a],[b])=>a.localeCompare(b))){if(by.has(name))throw Error("graft overwrite forbidden "+g.path);const e={path:name,mode:"040000",type:"tree",sha:g.tree};by.set(name,e);updates.push(e);}
  const after=[...by.values()].sort((a,b)=>a.path.localeCompare(b.path)),sha=G.treeHash(after);
  if(sha===oldSHA)throw Error("unexpected unchanged additive node");
  nodes.push({path,before_sha:oldSHA,after_sha:sha,before_entries:old,after_entries:after,updates:updates.map(({size,...e})=>e)});
  return sha;
 }
 const after=await visit(trie,"",root);
 return {schema:"p196.e8.heads-source02-seam625-complete-overlay-plan.v1",root_before:root,root_after:after,files,grafts,ordinary_additions:files.length,graft_files:grafts.reduce((n,g)=>n+g.files,0),added_files:files.length+grafts.reduce((n,g)=>n+g.files,0),changed_nodes:nodes.length,nodes,overwrites:0,deletions:0,opaque_body_reads:0};
}