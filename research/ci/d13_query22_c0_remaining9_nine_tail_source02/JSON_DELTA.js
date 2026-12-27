(function(U,H){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const plain=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
 function diff(a,b,path,out){
  if(eq(a,b))return;
  if(Array.isArray(a)&&Array.isArray(b)){
   for(let i=0;i<Math.min(a.length,b.length);i++)diff(a[i],b[i],[...path,i],out);
   for(let i=a.length-1;i>=b.length;i--)out.push({op:"remove",path:[...path,i],before:a[i]});
   for(let i=a.length;i<b.length;i++)out.push({op:"add",path:[...path,i],after:b[i]});
  }else if(plain(a)&&plain(b)){
   for(const k of Object.keys(a))if(!(k in b))out.push({op:"remove",path:[...path,k],before:a[k]});
   for(const k of Object.keys(b)){if(!(k in a))out.push({op:"add",path:[...path,k],after:b[k]});else diff(a[k],b[k],[...path,k],out);}
  }else out.push({op:"replace",path,before:a,after:b});
 }
 function apply(base,ops,inverse){
  let x=U.clone(base);
  for(const o of inverse?[...ops].reverse():ops){
   const op=inverse?({add:"remove",remove:"add",replace:"replace"})[o.op]:o.op;
   const val=inverse?o.before:o.after;let par=x;
   for(const k of o.path.slice(0,-1))par=par[k];const k=o.path.at(-1);
   if(op==="remove"){if(Array.isArray(par))par.splice(k,1);else delete par[k];}
   else if(op==="add"){if(Array.isArray(par))par.splice(k,0,U.clone(val));else par[k]=U.clone(val);}
   else if(o.path.length)par[k]=U.clone(val);else x=U.clone(val);
  }return x;
 }
 function orders(actual,wanted,path,out){
  if(plain(actual)&&plain(wanted)){
    const ak=Object.keys(actual),wk=Object.keys(wanted);
    if(!eq(ak,wk))out.push({path,keys:wk});
    for(const k of wk)orders(actual[k],wanted[k],[...path,k],out);
  }else if(Array.isArray(actual)&&Array.isArray(wanted))for(let i=0;i<wanted.length;i++)orders(actual[i],wanted[i],[...path,i],out);
 }
 function reorder(x,recs){
  for(const r of recs){let obj=x;for(const k of r.path)obj=obj[k];const z={};for(const k of r.keys)z[k]=obj[k];if(r.path.length){let p=x;for(const k of r.path.slice(0,-1))p=p[k];p[r.path.at(-1)]=z;}else x=z;}
  return x;
 }
 function delta(beforeText,afterText){
  const a=JSON.parse(beforeText),b=JSON.parse(afterText),ops=[];diff(a,b,[],ops);
  const f=apply(a,ops,false),v=apply(b,ops,true),fo=[],io=[];orders(f,b,[],fo);orders(v,a,[],io);
  if(U.json(reorder(f,fo))!==afterText||U.json(reorder(v,io))!==beforeText)throw Error("caller exact inverse");
  return {schema:"p196.exact-caller-json-delta.v1",before:H.pinText(beforeText),after:H.pinText(afterText),operations:ops,serialization:{indent:2,trailing_lf:true,ensure_ascii:false,forward_key_orders:fo,inverse_key_orders:io},whole_forward_inverse_exact:true};
 }
 return {delta,apply,reorder};
})
