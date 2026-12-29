"use strict";
const clone=x=>JSON.parse(JSON.stringify(x));
const canonical=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
const eq=(a,b)=>canonical(a)===canonical(b);
function differences(before,after,path=[]){
 if(eq(before,after))return[];
 if(Array.isArray(before)&&Array.isArray(after)){
  if(after.length>before.length&&eq(before,after.slice(0,before.length)))return[{op:"append",path,before_length:before.length,after_length:after.length,items:clone(after.slice(before.length))}];
  return[{op:"replace",path,before:clone(before),after:clone(after)}];
 }
 if(before&&after&&typeof before==="object"&&typeof after==="object"&&!Array.isArray(before)&&!Array.isArray(after)){
  const out=[];
  for(const key of Object.keys(before))if(!(key in after))out.push({op:"delete",path:path.concat(key),before:clone(before[key])});
  for(const key of Object.keys(after))if(!(key in before))out.push({op:"add",path:path.concat(key),after:clone(after[key])});else out.push(...differences(before[key],after[key],path.concat(key)));
  return out;
 }
 return[{op:"replace",path,before:clone(before),after:clone(after)}];
}
function apply(value,frames,inverse=false){
 let result=clone(value);
 for(const f of inverse?frames.slice().reverse():frames){
  let parent=result;for(const k of f.path.slice(0,-1)){if(parent===null||typeof parent!=="object"||!(k in parent))throw Error("Missing JSON frame path");parent=parent[k];}
  const k=f.path.at(-1),get=()=>f.path.length?parent[k]:result,set=v=>{if(f.path.length)parent[k]=clone(v);else result=clone(v);};
  if(f.op==="append"){
   const old=get();if(!Array.isArray(old))throw Error("Append target is not array");
   if(inverse){if(old.length!==f.after_length||!eq(old.slice(f.before_length),f.items))throw Error("Append inverse tail");set(old.slice(0,f.before_length));}
   else{if(old.length!==f.before_length)throw Error("Append base length");set(old.concat(clone(f.items)));}
  }else if(f.op==="replace"){if(!eq(get(),inverse?f.after:f.before))throw Error("Replacement old value");set(inverse?f.before:f.after);
  }else if((f.op==="add")!==inverse){if(!f.path.length||k in parent)throw Error("Added key exists");parent[k]=clone(inverse?f.before:f.after);
  }else{if(!f.path.length||!(k in parent)||!eq(parent[k],inverse?f.after:f.before))throw Error("Deleted key differs");delete parent[k];}
 }
 return result;
}
function pair(name,beforeText,afterText,H){
 const before=JSON.parse(beforeText),after=JSON.parse(afterText),frames=differences(before,after);
 if(!eq(apply(before,frames),after)||!eq(apply(after,frames,true),before))throw Error("Whole JSON reversible pair "+name);
 return{name,before_pin:H(beforeText),after_pin:H(afterText),frames,forward_semantics_exact:true,inverse_semantics_exact:true,before_text_is_pretty2:JSON.stringify(before,null,2)+"\n"===beforeText,after_text_is_pretty2:JSON.stringify(after,null,2)+"\n"===afterText};
}
module.exports={differences,apply,pair};
