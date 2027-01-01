function(inv,beforeRaw,afterRaw,H){
const checks=[];const eq=(a,b)=>H.canonical(a)===H.canonical(b);const ck=(id,a,b=true)=>checks.push({id:inv.name+": "+id,pass:eq(a,b)});
const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
ck("before bytes",pin(H.textPin(beforeRaw)),inv.before);ck("after bytes",pin(H.textPin(afterRaw)),inv.after);
function path(root,p){return p.reduce((v,k)=>v?.[k],root);}
function apply(root,edits,from,to){
 for(let i=0;i<edits.length;i++){const e=edits[i];const target=e.path.length?path(root,e.path.slice(0,-1)):null,key=e.path.at(-1),got=e.path.length?{present:Object.prototype.hasOwnProperty.call(target,key),value:target[key]}:{present:true,value:root};
 ck(to+" exact disjoint old value "+i,got.present===e[from].present&&(!got.present||eq(got.value,e[from].value)));
 if(e.path.length===0)root=JSON.parse(JSON.stringify(e[to].value));else if(e[to].present)target[key]=JSON.parse(JSON.stringify(e[to].value));else delete target[key];}
 return root;
}
function order(root,which){
 for(let i=0;i<inv.key_order_regions.length;i++){const r=inv.key_order_regions[i],value=path(root,r.path),keys=r[which];
 ck(which+" ordered key set "+i,Object.keys(value).sort(),[...keys].sort());const next=Object.fromEntries(keys.map(k=>[k,value[k]]));
 if(r.path.length)path(root,r.path.slice(0,-1))[r.path.at(-1)]=next;else root=next;}
 return root;
}
const forward=order(apply(JSON.parse(beforeRaw),inv.edits,"before","after"),"after");
const reverse=order(apply(JSON.parse(afterRaw),[...inv.edits].reverse(),"after","before"),"before");
ck("whole exact forward bytes",JSON.stringify(forward,null,2)+"\n",afterRaw);ck("whole exact reverse bytes",JSON.stringify(reverse,null,2)+"\n",beforeRaw);
return{schema:"FRONTIER_GUARD31_SINGLE_DATA_INVERSE_CHECKS_V1",name:inv.name,comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}
