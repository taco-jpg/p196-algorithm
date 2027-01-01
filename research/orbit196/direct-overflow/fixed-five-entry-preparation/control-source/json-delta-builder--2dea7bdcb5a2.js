"use strict";
return function structuredDelta(original,selected,H){
  const clone=x=>JSON.parse(JSON.stringify(x)), exact=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const a=JSON.parse(original.body),b=JSON.parse(selected.body),ops=[];
  const encode=x=>JSON.stringify(x,null,2)+"\n";
  if(encode(a)!==original.body||encode(b)!==selected.body)throw Error("Noncanonical supplied JSON formatting");
  function diff(x,y,path){
    if(exact(x,y))return;
    if(Array.isArray(x)&&Array.isArray(y)){
      const shared=Math.min(x.length,y.length);
      for(let i=0;i<shared;i++)diff(x[i],y[i],path.concat(i));
      for(let i=x.length-1;i>=y.length;i--)ops.push({kind:"array_remove",path,index:i,old:x[i]});
      for(let i=x.length;i<y.length;i++)ops.push({kind:"array_add",path,index:i,value:y[i]});
      return;
    }
    if(x&&y&&typeof x==="object"&&typeof y==="object"&&!Array.isArray(x)&&!Array.isArray(y)){
      const xk=Object.keys(x),yk=Object.keys(y);
      const commonOld=xk.filter(k=>Object.hasOwn(y,k)),commonNew=yk.filter(k=>Object.hasOwn(x,k));
      if(!exact(commonOld,commonNew)){ops.push({kind:"replace",path,old:x,value:y});return;}
      for(const k of commonOld)diff(x[k],y[k],path.concat(k));
      for(let i=xk.length-1;i>=0;i--){const k=xk[i];if(!Object.hasOwn(y,k))
        ops.push({kind:"object_remove",path,key:k,index:i,old:x[k]});}
      for(let i=0;i<yk.length;i++){const k=yk[i];if(!Object.hasOwn(x,k))
        ops.push({kind:"object_add",path,key:k,index:i,value:y[k]});}
      return;
    }
    ops.push({kind:"replace",path,old:x,value:y});
  }
  diff(a,b,[]);
  function apply(input,operations,reverse){
    let root=clone(input);
    function get(path){let v=root;for(const p of path)v=v[p];return v;}
    function put(path,value){if(!path.length)root=value;else{const p=get(path.slice(0,-1));p[path.at(-1)]=value;}}
    for(const op of reverse?[...operations].reverse():operations){
      const kind=reverse?({array_add:"array_remove",array_remove:"array_add",
        object_add:"object_remove",object_remove:"object_add",replace:"replace"})[op.kind]:op.kind;
      const old=reverse?op.value:op.old,value=reverse?op.old:op.value;
      if(kind==="replace"){if(!exact(get(op.path),old))throw Error("Replacement precondition");
        put(op.path,clone(value));}
      else if(kind==="array_add"){const v=get(op.path);if(op.index>v.length)throw Error("Array insertion index");
        v.splice(op.index,0,clone(value));}
      else if(kind==="array_remove"){const v=get(op.path);if(!exact(v[op.index],old))throw Error("Array removal precondition");
        v.splice(op.index,1);}
      else if(kind==="object_add"){const v=get(op.path);if(Object.hasOwn(v,op.key))throw Error("Existing added key");
        const entries=Object.entries(v);entries.splice(op.index,0,[op.key,clone(value)]);
        put(op.path,Object.fromEntries(entries));}
      else if(kind==="object_remove"){const v=get(op.path);if(!exact(v[op.key],old))throw Error("Object removal precondition");
        delete v[op.key];}
    }
    return root;
  }
  const forward=encode(apply(a,ops,false)),inverse=encode(apply(b,ops,true));
  if(forward!==selected.body||inverse!==original.body)throw Error("Whole JSON forward/inverse differs");
  return {schema:"P196_EXACT_ORDER_PRESERVING_JSON_DELTA_V1",original:original.pin,
    selected:selected.pin,operations:ops,forward_pin:H.pin(forward),inverse_pin:H.pin(inverse),
    whole_forward:true,whole_inverse:true};
};
