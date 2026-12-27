function utilities(S,D,I,H){
 const ren=s=>S.names.reduce((v,[a,b])=>v.split(a).join(b),s),clone=x=>JSON.parse(JSON.stringify(x));
 const putRaw=(path,raw,origin="NEW_CURRENT_SOURCE_OR_METADATA")=>{S.raws[path]={raw,pin:H.pinText(raw),origin};};
 const put=(path,v)=>putRaw(path,JSON.stringify(v,null,2)+"\n");
 const val=path=>JSON.parse(S.raws[path].raw),pin=path=>S.raws[path].pin;
 const desc=path=>({path,bytes:pin(path).bytes,sha256:pin(path).sha256});
 const derived=path=>{S.derivations[path]={donor:D[path].pin,operations:[],kind:"EXACT_LITERAL_SOURCE_DERIVATIVE"};S.raws[path]={...D[path]};for(const[a,b]of S.names)patch(path,a,b,null,"target namespace and fixed paths");};
 const patch=(path,old,replacement,count=null,reason="current exact binding")=>{
  const raw=S.raws[path].raw,n=raw.split(old).length-1;if(n===0||count!==null&&count!==n)throw Error(path+" substitution count "+n+" expected "+count+" for "+old);
  const after=raw.split(old).join(replacement);
  S.derivations[path].operations.push({before:old,after:replacement,count:n,reason});
  putRaw(path,after,"EXACT_DERIVED_PROGRAM_SOURCE");
 };
 const patchIf=(path,a,b,reason)=>{if(S.raws[path].raw.includes(a))patch(path,a,b,null,reason);};
 const repins=path=>{for(const[n,v]of Object.entries(S.raws)){if(D[n]){patchIf(path,D[n].pin.sha256,v.pin.sha256,"exact dependent SHA256");patchIf(path,D[n].pin.git_blob,v.pin.git_blob,"exact dependent Git identity");}}};
 const mapJson=x=>{
  if(typeof x==="string"){for(const[n,v]of Object.entries(S.raws)){if(D[n]){if(x===D[n].pin.sha256)return v.pin.sha256;if(x===D[n].pin.git_blob)return v.pin.git_blob;}}return ren(x);}
  if(Array.isArray(x))return x.map(mapJson);
  if(x&&typeof x==="object"){let y={};for(const[k,v]of Object.entries(x))y[k]=mapJson(v);
   for(const[n,v]of Object.entries(S.raws)){if(D[n]&&x.sha256===D[n].pin.sha256){if("bytes"in y)y.bytes=v.pin.bytes;if("git_blob"in y)y.git_blob=v.pin.git_blob;}}
   return y;}return x;};
 return{ren,clone,putRaw,put,val,pin,desc,derived,patch,patchIf,repins,mapJson};
}