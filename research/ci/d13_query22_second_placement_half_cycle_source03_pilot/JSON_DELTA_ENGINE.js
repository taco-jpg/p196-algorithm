function exactStructuralDeltaEngine(){
 const copy=x=>JSON.parse(JSON.stringify(x));
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const object=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
 const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 function make(oldValue,newValue){
  const operations=[],key_orders=[];
  function walk(a,b,path){
   if(object(a)&&object(b)){
    const old_keys=Object.keys(a),new_keys=Object.keys(b);
    for(const k of old_keys)if(!own(b,k))operations.push({kind:"remove",path:path.concat(k),old:copy(a[k])});
    for(const k of new_keys){
     if(!own(a,k))operations.push({kind:"add",path:path.concat(k),new:copy(b[k])});
     else walk(a[k],b[k],path.concat(k));
    }
    if(!same(old_keys,new_keys))key_orders.push({path:path.slice(),old_keys,new_keys});
   }else if(!same(a,b))operations.push({kind:"replace",path:path.slice(),old:copy(a),new:copy(b)});
  }
  walk(oldValue,newValue,[]);
  return{operations,key_orders};
 }
 function apply(value,delta,inverse=false){
  let result=copy(value);
  const operations=inverse?delta.operations.slice().reverse():delta.operations;
  function at(path){let v=result;for(const k of path)v=v[k];return v;}
  for(const op of operations){
   const path=op.path,kind=inverse?(op.kind==="add"?"remove":op.kind==="remove"?"add":"replace"):op.kind;
   const before=inverse?op.new:op.old,after=inverse?op.old:op.new;
   if(path.length===0){if(kind!=="replace"||!same(result,before))throw Error("Root delta mismatch");result=copy(after);continue;}
   const parent=at(path.slice(0,-1)),key=path[path.length-1];
   if(kind==="add"){if(own(parent,key))throw Error("Add target exists");parent[key]=copy(after);}
   else{if(!own(parent,key)||!same(parent[key],before))throw Error("Delta operand mismatch");if(kind==="remove")delete parent[key];else parent[key]=copy(after);}
  }
  const orders=delta.key_orders.slice().sort((a,b)=>b.path.length-a.path.length);
  for(const order of orders){
   const keys=inverse?order.old_keys:order.new_keys,current=at(order.path);
   if(!object(current)||keys.length!==Object.keys(current).length||keys.some(k=>!own(current,k)))throw Error("Key order domain mismatch");
   const reordered={};for(const k of keys)reordered[k]=current[k];
   if(order.path.length===0)result=reordered;
   else at(order.path.slice(0,-1))[order.path[order.path.length-1]]=reordered;
  }
  return result;
 }
 return{make,apply};
}

