function verifyProfile16Metadata(pairs,delta,utf8,sha,gitBlob) {
  const clone=x=>JSON.parse(JSON.stringify(x));
  const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
  const equal=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const ordered=(value,template)=>{
    if(Array.isArray(template))return template.map((t,i)=>ordered(value[i],t));
    if(template&&typeof template==="object")return Object.fromEntries(Object.keys(template).map(k=>[k,ordered(value[k],template[k])]));
    return value;
  };
  const apply=(value,patches,reverse)=>{
    const out=clone(value);
    for(const p of reverse?[...patches].reverse():patches){
      const parts=p.path.split("/").slice(1).map(x=>x.replace(/~1/g,"/").replace(/~0/g,"~"));
      let obj=out;for(const k of parts.slice(0,-1)){if(!Object.hasOwn(obj,k))throw Error("missing parent "+p.path);obj=obj[k];}
      const k=parts.at(-1),exists=reverse?p.after_exists:p.before_exists,old=reverse?p.after:p.before;
      if(Object.hasOwn(obj,k)!==exists||(exists&&!equal(obj[k],old)))throw Error("value guard "+p.path);
      if(reverse?p.before_exists:p.after_exists)obj[k]=clone(reverse?p.before:p.after);else delete obj[k];
    }
    return out;
  };
  const pin=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha(b),git_blob:gitBlob(b)};};
  const checks=[];
  for(const [name,p] of Object.entries(pairs)){
    for(const reverse of [false,true]){
      const source=reverse?p.after:p.before,target=reverse?p.before:p.after;
      const transformed=apply(JSON.parse(source),delta.files[name].changes,reverse),targetValue=JSON.parse(target);
      if(!equal(transformed,targetValue))throw Error("value reconstruction "+name);
      const rebuilt=JSON.stringify(ordered(transformed,targetValue),null,2)+"\n";
      const pass=rebuilt===target&&equal(pin(target),reverse?delta.files[name].before:delta.files[name].after);
      checks.push({name:name+(reverse?" complete inverse":" complete forward"),pass});
      if(!pass)throw Error(checks.at(-1).name);
    }
  }
  return {schema:"p196-profile-finite16-metadata-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks};
}
