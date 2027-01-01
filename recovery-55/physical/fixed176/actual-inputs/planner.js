return function(H,T,operationsRaw,beforeInputRaw){
const O=JSON.parse(operationsRaw),I=JSON.parse(beforeInputRaw),checks=[];function c(x,m){if(!x)throw Error(m);checks.push(m);}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),dirs=new Map(I.directories.map(d=>[d.path,d.sha])),providers=new Map();
for(const r of I.providers){c(eq(H.pin(r.complete_provider_utf8),r.identity),"whole_provider:"+r.sha);const d=JSON.parse(r.complete_provider_utf8);c(d.sha===r.sha&&!d.truncated&&T(H,d.tree).sha===r.sha,"native_before:"+r.sha);providers.set(r.sha,d);}
c(O.base.commit===I.base.commit&&O.base.tree===I.base.tree&&dirs.get("")===I.base.tree,"base_join");
c(O.operations.length===2252&&O.counts.A===2252&&O.counts.M===0&&O.counts.D===0,"A_only_domain");
const names=new Set(),changed=new Set([""]),children=new Map(),leafOps=new Map();
for(const o of O.operations){
 c(o.operation==="A"&&o.before===null&&!names.has(o.path),"unique_A:"+o.path);names.add(o.path);
 c(o.after.type==="blob"&&/^(100644|100755|120000)$/.test(o.after.mode)&&/^[0-9a-f]{40}$/.test(o.after.git_blob)&&Number.isSafeInteger(o.after.bytes)&&o.after.bytes>=0,"typed_A:"+o.path);
 const parts=o.path.split("/");c(!parts.some(p=>!p||p==="."||p===".."),"canonical_path:"+o.path);
 for(let i=0;i<parts.length-1;i++){
  const path=parts.slice(0,i+1).join("/"),parent=parts.slice(0,i).join("/");
  changed.add(path);if(!children.has(parent))children.set(parent,new Set());children.get(parent).add(path);
 }
 const parent=parts.slice(0,-1).join("/");if(!leafOps.has(parent))leafOps.set(parent,[]);leafOps.get(parent).push(o);
 let path="",sha=I.base.tree,missing=false;
 for(let i=0;i<parts.length;i++){
  const d=providers.get(sha);c(!!d,"whole_A_ancestor:"+o.path+":"+i);
  const e=d.tree.find(e=>e.path===parts[i]);
  if(!e){missing=true;break;}
  c(i<parts.length-1&&e.type==="tree","new_path_absence:"+o.path+":"+i);
  path=parts.slice(0,i+1).join("/");c(dirs.get(path)===e.sha,"ancestor_binding:"+path);sha=e.sha;
 }
 c(missing,"absent_A_leaf:"+o.path);
}
const ordered=[...changed].sort((a,b)=>b.split("/").length-a.split("/").length||b.localeCompare(a)),built=new Map(),recipes=[];
for(const path of ordered){
 const oldSha=dirs.get(path)||null,old=oldSha?providers.get(oldSha):null;
 c(!oldSha||!!old,"old_directory_available:"+path);
 const entries=new Map((old?.tree||[]).map(e=>[e.path,{path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.size===undefined?{}:{size:e.size})}]));
 for(const child of children.get(path)||[]){
  const name=child.slice(child.lastIndexOf("/")+1),b=built.get(child);c(!!b,"child_built:"+child);
  const existing=entries.get(name);c(!existing||existing.type==="tree","directory_not_leaf:"+child);
  entries.set(name,{path:name,mode:"040000",type:"tree",sha:b.sha});
 }
 for(const o of leafOps.get(path)||[]){const name=o.path.slice(o.path.lastIndexOf("/")+1);c(!entries.has(name),"no_leaf_overwrite:"+o.path);entries.set(name,{path:name,mode:o.after.mode,type:o.after.type,sha:o.after.git_blob,size:o.after.bytes});}
 const after=T(H,[...entries.values()]),rec={path,before_sha:oldSha,after_sha:after.sha,before_entries:old?.tree||[],after_entries:[...entries.values()],direct_A:(leafOps.get(path)||[]).map(o=>o.path),changed_children:[...(children.get(path)||[])].sort()};
 const inverse=new Map(rec.after_entries.map(e=>[e.path,e]));
 for(const o of leafOps.get(path)||[])inverse.delete(o.path.slice(o.path.lastIndexOf("/")+1));
 for(const child of children.get(path)||[]){
  const name=child.slice(child.lastIndexOf("/")+1),s=dirs.get(child);
  if(s)inverse.set(name,{path:name,mode:"040000",type:"tree",sha:s});else inverse.delete(name);
 }
 const oldNative=T(H,[...inverse.values()]);
 c(oldSha?oldNative.sha===oldSha:inverse.size===0,"complete_directory_inverse:"+path);
 built.set(path,after);recipes.push(rec);
}
const root=built.get("");c(!!root,"built_root");
return{schema:"p196.fixed176.additive-native-tree-plan.v1",status:"PASS",inputs:{operations:H.pin(operationsRaw),before:H.pin(beforeInputRaw)},base:I.base,target_tree:root.sha,counts:{A:2252,M:0,D:0,R:0,base_files:I.base.files,target_files:I.base.files+2252,changed_directories:recipes.length,existing_changed_directories:recipes.filter(r=>r.before_sha).length,new_directories:recipes.filter(r=>!r.before_sha).length},conditions:checks.length,recipes,complete_inverse_tree:I.base.tree,qualification:"Complete exact A-path forward/inverse with every before-directory native hash; unchanged boundary subtrees retain their entire contents. No full-map fit, runtime or native acceptance is inferred."};
};