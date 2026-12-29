function createMetadataTools(hash){
 const copy=x=>JSON.parse(JSON.stringify(x));
 const fmt=x=>JSON.stringify(x,null,2)+"\n";
 function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
 const H={...hash,canon:x=>JSON.stringify(canonical(x))};
 function diff(b,a,p=""){if(H.canon(b)===H.canon(a))return[];if(Array.isArray(b)&&Array.isArray(a)){let out=[];for(let k=0;k<Math.min(b.length,a.length);k++)out.push(...diff(b[k],a[k],p+"/"+k));for(let k=b.length-1;k>=a.length;k--)out.push({op:"remove",path:p+"/"+k,before:b[k]});for(let k=b.length;k<a.length;k++)out.push({op:"add",path:p+"/"+k,after:a[k]});return out;}if(b&&a&&typeof b==="object"&&typeof a==="object"&&!Array.isArray(b)&&!Array.isArray(a)&&!(b.module&&a.module&&b.module!==a.module)){let out=[];for(const k of Object.keys(b)){const q=p+"/"+k.replace(/~/g,"~0").replace(/\//g,"~1");if(!Object.hasOwn(a,k))out.push({op:"remove",path:q,before:b[k]});else out.push(...diff(b[k],a[k],q));}for(const k of Object.keys(a))if(!Object.hasOwn(b,k))out.push({op:"add",path:p+"/"+k.replace(/~/g,"~0").replace(/\//g,"~1"),after:a[k]});return out;}return[{op:"replace",path:p,before:b,after:a}];}
function ordered(v,shape){if(Array.isArray(shape))return shape.map((s,k)=>ordered(v[k],s));if(shape&&typeof shape==="object")return Object.fromEntries(Object.keys(shape).map(k=>[k,ordered(v[k],shape[k])]));return v;}
function apply(raw,ops,shape,reverse=false){const r=JSON.parse(raw);for(const o0 of reverse?[...ops].reverse():ops){const o=reverse?{...o0,op:o0.op==="add"?"remove":o0.op==="remove"?"add":"replace",before:o0.after,after:o0.before}:o0,path=o.path.slice(1).split("/").map(x=>x.replace(/~1/g,"/").replace(/~0/g,"~"));let p=r;for(const k of path.slice(0,-1))p=p[k];const key=path.at(-1);if(o.op!=="add"&&H.canon(p[key])!==H.canon(o.before))throw new Error("Metadata preimage "+o.path);if(o.op==="remove"){if(Array.isArray(p))p.splice(Number(key),1);else delete p[key];}else if(o.op==="add"&&Array.isArray(p))p.splice(Number(key),0,copy(o.after));else p[key]=copy(o.after);}return fmt(ordered(r,shape));}

 function shape(x){if(Array.isArray(x))return x.map(shape);if(x&&typeof x==="object")return Object.fromEntries(Object.entries(x).map(([k,v])=>[k,shape(v)]));return null;}
 return {diff,ordered,apply,shape};
}
