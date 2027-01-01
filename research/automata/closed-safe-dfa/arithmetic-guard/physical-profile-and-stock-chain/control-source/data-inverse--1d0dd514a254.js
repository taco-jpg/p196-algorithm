function deriveGuard26DataInverse(name,beforeRaw,afterRaw,presplice,H){
 const structuredClone=x=>JSON.parse(JSON.stringify(x));
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const before=JSON.parse(beforeRaw),after=JSON.parse(afterRaw);let state=structuredClone(before);const operations=[];
 const val=(root,path)=>path.reduce((a,k)=>a[k],root);
 const replace=(root,path,value)=>{if(!path.length)return value;const p=val(root,path.slice(0,-1));p[path.at(-1)]=value;return root;};
 const apply=(root,o,reverse=false)=>{
  if(o.op==="replace")return replace(root,o.path,structuredClone(reverse?o.before:o.after));
  if(o.op==="splice"){const a=val(root,o.path);a.splice(o.index,(reverse?o.after:o.before).length,...structuredClone(reverse?o.before:o.after));return root;}
  const parent=val(root,o.path.slice(0,-1)),key=o.path.at(-1);
  if(o.op==="add"||o.op==="remove"){
   const adding=(o.op==="add")!==reverse;
   if(!adding){delete parent[key];return root;}
   const rebuilt={};let entries=Object.entries(parent);entries.splice(o.index,0,[key,structuredClone(o.value)]);
   for(const [k,v]of entries)rebuilt[k]=v;return replace(root,o.path.slice(0,-1),rebuilt);
  }
  if(o.op==="order"){const old=val(root,o.path),next={};for(const k of(reverse?o.before:o.after))next[k]=old[k];return replace(root,o.path,next);}
  throw Error("Unknown data operation");
 };
 const emit=o=>{operations.push(o);state=apply(state,o);};
 for(const p of presplice){const a=val(state,p.path);emit({op:"splice",path:p.path,index:p.index,before:structuredClone(a.slice(p.index,p.index+p.remove)),after:p.add||[]});}
 const walk=(path,target)=>{const old=val(state,path);if(same(old,target))return;
  if(Array.isArray(old)&&Array.isArray(target)){if(old.length===target.length){for(let j=0;j<old.length;j++)walk([...path,j],target[j]);return;}
   let first=0,last=0;while(first<Math.min(old.length,target.length)&&same(old[first],target[first]))first++;
   while(last<Math.min(old.length,target.length)-first&&same(old[old.length-1-last],target[target.length-1-last]))last++;
   emit({op:"splice",path,index:first,before:structuredClone(old.slice(first,old.length-last)),after:structuredClone(target.slice(first,target.length-last))});return;}
  if(old&&target&&typeof old==="object"&&typeof target==="object"&&!Array.isArray(old)&&!Array.isArray(target)){
   for(const k of Object.keys(old))if(!Object.hasOwn(target,k))emit({op:"remove",path:[...path,k],index:Object.keys(val(state,path)).indexOf(k),value:structuredClone(old[k])});
   for(const [k,v]of Object.entries(target)){if(!Object.hasOwn(val(state,path),k))emit({op:"add",path:[...path,k],index:Object.keys(target).indexOf(k),value:structuredClone(v)});else walk([...path,k],v);}
   const keys=Object.keys(val(state,path)),want=Object.keys(target);if(JSON.stringify(keys)!==JSON.stringify(want))emit({op:"order",path,before:keys,after:want});return;
  }
  emit({op:"replace",path,before:structuredClone(old),after:structuredClone(target)});
 };
 walk([],after);
 const render=x=>JSON.stringify(x,null,2)+"\n";
 if(render(state)!==afterRaw)throw Error(name+" complete forward mismatch");
 let reverse=structuredClone(state);for(const o of operations.slice().reverse())reverse=apply(reverse,o,true);
 if(render(reverse)!==beforeRaw)throw Error(name+" complete reverse mismatch");
 return{component:name,before:H.textPin(beforeRaw),after:H.textPin(afterRaw),coordinate_system:"SEQUENTIAL_CURRENT_JSON_PATHS_AND_ARRAY_INDICES",operations,forward_exact:true,reverse_exact:true};
}
