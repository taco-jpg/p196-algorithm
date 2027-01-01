return function(H,T){
"use strict";
function same(a,b){if(a===b)return true;if(a===null||b===null||typeof a!==typeof b)return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>same(v,b[i]));if(typeof a!=="object")return false;const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return same(ak,bk)&&ak.every(k=>same(a[k],b[k]));}

function parent(path){const i=path.lastIndexOf("/");return i<0?"":path.slice(0,i);}
function basename(path){return path.slice(path.lastIndexOf("/")+1);}
function tuple(entry){return{mode:entry.mode,type:entry.type,git_blob:entry.sha,bytes:entry.size};}
function leaf(forest,path){const e=(forest[parent(path)]||[]).find(e=>e.path===basename(path));if(!e||e.type!=="blob")throw Error("Missing complete leaf "+path);return e;}

function cloneForest(f){return Object.fromEntries(Object.entries(f).map(([k,v])=>[k,v.map(e=>({...e}))]));}
function changeLeaf(f,path,replacement,expectPresent){
 const parts=path.split("/");
 function walk(dir,i){
  if(!Object.hasOwn(f,dir))f[dir]=[];
  const entries=f[dir],name=parts[i],idx=entries.findIndex(e=>e.path===name);
  if(i===parts.length-1){
   if(expectPresent&&idx<0)throw Error("Mutation missing source");
   if(!expectPresent&&idx>=0)throw Error("Mutation destination exists");
   if(replacement===null)entries.splice(idx,1);
   else if(idx>=0)entries[idx]={path:name,...replacement};
   else entries.push({path:name,...replacement});
  }else{
   if(idx>=0&&entries[idx].type!=="tree")throw Error("Non-directory ancestor");
   const child=dir?dir+"/"+name:name;
   if(idx>=0&&!Object.hasOwn(f,child))throw Error("Unprovided changed ancestor");
   walk(child,i+1);
   if(f[child].length===0){if(idx>=0)entries.splice(idx,1);delete f[child];}
   else{
    const e={path:name,mode:"040000",type:"tree",sha:T(H,f[child]).sha};
    if(idx>=0)entries[idx]=e;else entries.push(e);
   }
  }
 }
 walk("",0);
}
function applyStage(f,ops){
 const seen=new Set();
 for(const op of ops){
  if(seen.has(op.path))throw Error("Duplicate/self-map extension");
  seen.add(op.path);
  const got=tuple(leaf(f,op.path));
  if(!same(got,op.before))throw Error("Exact operation before tuple");
  if(op.operation==="R"){
   if(seen.has(op.destination))throw Error("Extension relocation destination");
   seen.add(op.destination);
   if(!same(op.before,op.after))throw Error("Extension relocation must preserve the complete tuple");
   changeLeaf(f,op.path,null,true);
   changeLeaf(f,op.destination,{mode:op.after.mode,type:"blob",sha:op.after.git_blob,size:op.after.bytes},false);
  }else if(op.operation==="M"){
   if(same(op.before,op.after))throw Error("Extension modification preimage");
   changeLeaf(f,op.path,{mode:op.after.mode,type:"blob",sha:op.after.git_blob,size:op.after.bytes},true);
  }else throw Error("Unsupported finite operation");
 }
 return f;
}

function diff(a,b,path=""){
 const aa=new Map((a[path]||[]).map(e=>[e.path,e])),bb=new Map((b[path]||[]).map(e=>[e.path,e])),out=[];
 for(const name of [...new Set([...aa.keys(),...bb.keys()])].sort()){
  const x=aa.get(name),y=bb.get(name),full=path?path+"/"+name:name;
  if(x&&y&&x.type===y.type&&x.mode===y.mode&&x.sha===y.sha)continue;
  if((!x||x.type==="tree")&&(!y||y.type==="tree")){
   if(x&&!a[full]||y&&!b[full])throw Error("Incomplete changed subtree "+full);
   out.push(...diff(a,b,full));
  }else{
   if(x?.type==="tree"||y?.type==="tree")throw Error("Unexpected file/directory change");
   out.push({operation:x?(y?"M":"D"):"A",path:full,before:x?tuple(x):null,after:y?tuple(y):null});
  }
 }
 return out;
}

function clean(entries){return entries.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})}));}
return{same,clean,parent,basename,tuple,leaf,cloneForest,changeLeaf,applyStage,diff};
};
