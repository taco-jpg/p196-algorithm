function exactJSONDelta(beforeText,afterText,H){
 const a=JSON.parse(beforeText),b=JSON.parse(afterText),ops=[];
 const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y),isObj=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
 function walk(x,y,path){if(same(x,y))return;if(isObj(x)&&isObj(y)){for(const k of Object.keys(x)){if(!(k in y))ops.push({op:"remove",path:[...path,k],before:x[k]});else walk(x[k],y[k],[...path,k]);}for(const k of Object.keys(y))if(!(k in x))ops.push({op:"add",path:[...path,k],after:y[k]});}else ops.push({op:"replace",path,before:x,after:y});}
 walk(a,b,[]);
 function apply(input,operations,inverse){let value=JSON.parse(JSON.stringify(input));for(const o of inverse?[...operations].reverse():operations){let kind=o.op,from=o.before,to=o.after;if(inverse){kind=kind==="add"?"remove":kind==="remove"?"add":"replace";from=o.after;to=o.before;}if(!o.path.length){if(!same(value,from))throw Error("Root preimage");value=to;continue;}let parent=value;for(const k of o.path.slice(0,-1))parent=parent[k];const k=o.path[o.path.length-1];if(kind==="add"){if(k in parent)throw Error("Add preimage");parent[k]=to;}else{if(!same(parent[k],from))throw Error("Value preimage");if(kind==="remove")delete parent[k];else parent[k]=to;}}return value;}
 const forward=apply(a,ops,false),inverse=apply(b,ops,true);
 const canonical=x=>{if(Array.isArray(x))return x.map(canonical);if(isObj(x))return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;};
 if(!same(canonical(forward),canonical(b))||!same(canonical(inverse),canonical(a)))throw Error("JSON inverse");
 function orderLike(value,template){if(Array.isArray(template))return value.map((x,i)=>orderLike(x,template[i]));if(isObj(template))return Object.fromEntries(Object.keys(template).map(k=>[k,orderLike(value[k],template[k])]));return value;}
 if(JSON.stringify(orderLike(forward,b),null,2)+"\n"!==afterText||JSON.stringify(orderLike(inverse,a),null,2)+"\n"!==beforeText)throw Error("JSON byte inverse");
 return {before:H.fingerprint(beforeText),after:H.fingerprint(afterText),operations:ops,operation_count:ops.length,full_semantic_forward_inverse:true,whole_byte_inverse_with_retained_key_order:true,original_raw_preimage_retained:true};
}