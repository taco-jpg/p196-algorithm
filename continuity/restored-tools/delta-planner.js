return async function planDelta(G,base,operations){
 const clean=x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha}),trie={children:{}},records=[],boundaries=[];
 for(const o of operations){
  if(!o.path||o.path.startsWith("/")||o.path.split("/").some(x=>!x||x==="."||x==="..")||o.before===null&&o.after===null)throw Error("Operation path/domain");
  let n=trie;const pp=o.path.split("/");for(let i=0;i<pp.length-1;i++){if(n.op)throw Error("Ancestor file conflict");n=n.children[pp[i]]||(n.children[pp[i]]={children:{}});}
  const name=pp.at(-1);if(n.children[name]||n.op)throw Error("Duplicate/ancestor operation");n.children[name]={op:o};
 }
 async function walk(path,sha,node){
  const before=sha===null?null:await G.get("tree",sha);
  const entries=before?before.parsed.tree.map(clean):[],by=new Map(entries.map(e=>[e.path,e])),after=new Map(entries.map(e=>[e.path,{...e}])),changes=[];
  for(const[name,child]of Object.entries(node.children)){
   const old=by.get(name),full=path?path+"/"+name:name;
   if(child.op){
    const o=child.op;if(o.before===null){if(old)throw Error("Addition exists "+full);}
    else if(!old||old.type!==o.type||old.mode!==o.mode||old.sha!==o.before)throw Error("Preimage mismatch "+full);
    const neo=o.after===null?null:{path:name,mode:o.mode,type:o.type,sha:o.after};
    if(neo)after.set(name,neo);else after.delete(name);changes.push({name,path:full,before:old||null,after:neo});
   }else{
    if(old&&old.type!=="tree")throw Error("Directory is blob "+full);
    const target=await walk(full,old?old.sha:null,child),neo=target===null?null:{path:name,mode:old?old.mode:"040000",type:"tree",sha:target};
    if(neo)after.set(name,neo);else after.delete(name);changes.push({name,path:full,before:old||null,after:neo});
   }
  }
  for(const e of entries)if(!Object.hasOwn(node.children,e.path))boundaries.push({...e,path:path?path+"/"+e.path:e.path});
  const result=Array.from(after.values()),target=result.length?G.treeHash(result):null,inverse=new Map(result.map(e=>[e.path,{...e}]));
  for(const c of changes){if(c.before)inverse.set(c.name,c.before);else inverse.delete(c.name);}
  if(sha===null?inverse.size!==0:G.treeHash(Array.from(inverse.values()))!==sha)throw Error("Directory inverse "+path);
  records.push({path,before,after_sha:target,after_entries:result,changes});return target;
 }
 const tree=await walk("",base.tree,trie);if(tree===null)throw Error("Empty repository");
 return{schema:"p196.exact-physical-delta-plan.v1",base,tree,operations,records,boundaries,delta:{added:operations.filter(x=>x.before===null).length,modified:operations.filter(x=>x.before!==null&&x.after!==null).length,deleted:operations.filter(x=>x.after===null).length}};
};