const clone=x=>JSON.parse(JSON.stringify(x));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function diff(a,b){
 const changes=[],key_orders=[];
 function walk(x,y,path){
  if(eq(x,y))return;
  if(Array.isArray(x)&&Array.isArray(y)&&x.length===y.length){for(let i=0;i<x.length;i++)walk(x[i],y[i],path.concat(i));return;}
  if(x&&y&&typeof x==="object"&&typeof y==="object"&&!Array.isArray(x)&&!Array.isArray(y)){
   const kx=Object.keys(x),ky=Object.keys(y);
   if(!eq(kx,ky))key_orders.push({path,before:kx,after:ky});
   for(const k of [...kx,...ky.filter(k=>!Object.hasOwn(x,k))]){
    const hx=Object.hasOwn(x,k),hy=Object.hasOwn(y,k);
    if(hx&&hy)walk(x[k],y[k],path.concat(k));
    else changes.push({path:path.concat(k),has_before:hx,has_after:hy,...(hx?{before:x[k]}:{}),...(hy?{after:y[k]}:{})});
   }return;
  }
  changes.push({path,has_before:true,has_after:true,before:x,after:y});
 }
 walk(a,b,[]);return{changes,key_orders};
}
function apply(value,ledger,direction){
 let out=clone(value);const reverse=direction==="inverse",changes=reverse?[...ledger.changes].reverse():ledger.changes;
 const get=path=>path.reduce((v,k)=>v[k],out);
 for(const row of changes){
  const has=reverse?row.has_before:row.has_after,v=reverse?row.before:row.after;
  if(row.path.length===0){if(!has)throw Error("root missing");out=clone(v);continue;}
  const parent=get(row.path.slice(0,-1)),key=row.path.at(-1);
  if(has)parent[key]=clone(v);else delete parent[key];
 }
 for(const row of [...ledger.key_orders].sort((a,b)=>b.path.length-a.path.length)){
  const v=get(row.path),keys=reverse?row.before:row.after,reordered={};
  if(!eq([...Object.keys(v)].sort(),[...keys].sort()))throw Error("key set mismatch");
  for(const k of keys)reordered[k]=v[k];
  if(row.path.length===0)out=reordered;else get(row.path.slice(0,-1))[row.path.at(-1)]=reordered;
 }return out;
}
return{diff,apply};
