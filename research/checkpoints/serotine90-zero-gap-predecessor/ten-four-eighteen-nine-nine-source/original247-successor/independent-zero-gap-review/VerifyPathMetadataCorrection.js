function utf8(text) {
  const raw = unescape(encodeURIComponent(text));
  const bytes = new Uint8Array(raw.length);
  for (let i=0;i<raw.length;i++) bytes[i]=raw.charCodeAt(i);
  return bytes;
}
function sha1Bytes(bytes) {
  const length=bytes.length, size=Math.ceil((length+9)/64)*64, data=new Uint8Array(size);
  data.set(bytes);data[length]=128;
  const bits=BigInt(length)*8n;
  for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(i*8))&255n);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<size;off+=64){
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30)>>>0;b=a;a=t;
    }
    h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
  }
  return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlob(text){
  const bytes=utf8(text), prefix=utf8("blob "+bytes.length+"\0"), all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return sha1Bytes(all);
}
function pyfn(source,name) {
  const m=new RegExp("^def "+name+"\\(","m").exec(source);
  if(!m)throw Error("Missing function "+name);
  const r=/^(?:def |if __name__)/gm;r.lastIndex=m.index+1;
  const end=r.exec(source);
  return source.slice(m.index,end?end.index:source.length);
}
function pyConstants(source){
  const ms=[...source.matchAll(/^([A-Z_0-9]+)\s*=\s*/gm)],out={};
  for(let i=0;i<ms.length;i++){
    const m=ms[i],raw=source.slice(m.index+m[0].length,ms[i+1]?.index??source.length).trim();
    out[m[1]]=JSON.parse(raw);
  }
  return out;
}
function splitHeader(header){
  const lead=/^theorem ([A-Za-z0-9_'.]+)/.exec(header);
  if(!lead)throw Error("Missing theorem");
  const names=[];let i=lead[0].length;
  while(i<header.length){
    while(/\s/.test(header[i]||""))i++;
    if(header[i]===":")return {name:lead[1],args:names,result:header.slice(i+1).trim()};
    if(header[i]!=="(")throw Error("Unexpected binder "+i);
    const start=++i;let depth=1;
    for(;i<header.length&&depth;i++){if(header[i]==="(")depth++;if(header[i]===")")depth--;}
    if(depth)throw Error("Unbalanced binder");
    const body=header.slice(start,i-1),colon=body.indexOf(":");
    if(colon<1)throw Error("Missing binder type");
    names.push(...body.slice(0,colon).trim().split(/\s+/));
  }
  throw Error("No theorem result");
}
function runPair(before,after,stages){
  let f=before;
  for(const s of stages){
    if(gitBlob(f)!==s.before_git_blob)throw Error("Stage before "+s.label);
    if(s.occurrences!==s.positions.length)throw Error("Stage count "+s.label);
    for(const p of [...s.positions].reverse()){
      if(f.slice(p,p+s.old_text.length)!==s.old_text)throw Error("Stage old "+s.label);
      f=f.slice(0,p)+s.new_text+f.slice(p+s.old_text.length);
    }
    if(gitBlob(f)!==s.after_git_blob)throw Error("Stage after "+s.label);
  }
  if(f!==after)throw Error("Full forward");
  let b=after;
  for(const s of [...stages].reverse()){
    if(gitBlob(b)!==s.after_git_blob)throw Error("Reverse before");
    const delta=s.new_text.length-s.old_text.length,positions=s.positions.map((p,i)=>p+i*delta);
    for(const p of [...positions].reverse()){
      if(b.slice(p,p+s.new_text.length)!==s.new_text)throw Error("Inverse new "+s.label);
      b=b.slice(0,p)+s.old_text+b.slice(p+s.new_text.length);
    }
    if(gitBlob(b)!==s.before_git_blob)throw Error("Reverse after");
  }
  if(b!==before)throw Error("Full inverse");
  return true;
}
function verifyMetadata247(raw) {
 const checks=[],j=JSON.parse(raw);
 function ok(name,value,detail=null){if(!value)throw Error(name);checks.push({name,status:"PASS",detail});}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ok("exact correction inverse identity",gitBlob(raw)==="da599829305927c383966036321d0fd309695bce");
 ok("eight documents only and no runtime changes",j.files.length===8&&j.runtime_source_changes===0&&j.old_current_path_count===169&&j.new_current_path_count===170);
 const by=Object.fromEntries(j.files.map(x=>[x.key,x]));
 for(const f of j.files){
  ok(f.key+" before and after identities",gitBlob(f.before)===f.before_git&&gitBlob(f.after)===f.after_git);
  const s=f.stage,p=s.position;
  ok(f.key+" complete forward and inverse",f.before.slice(p,p+s.before.length)===s.before&&f.before.slice(0,p)+s.after+f.before.slice(p+s.before.length)===f.after&&f.after.slice(p,p+s.after.length)===s.after&&f.after.slice(0,p)+s.before+f.after.slice(p+s.after.length)===f.before);
 }
 const oldP=JSON.parse(by.pathsArtifact.before),newP=JSON.parse(by.pathsArtifact.after);
 ok("only current central registry path added",eq(newP.paths,oldP.paths.concat("lean/registry.json").sort())&&newP.count===170&&eq(newP.sparse_patterns,oldP.sparse_patterns)&&eq(newP.ancestor_instruction_paths,oldP.ancestor_instruction_paths));
 const oldI=JSON.parse(by.authorInput.before),newI=JSON.parse(by.authorInput.after);
 ok("all runtime bodies and data frozen",eq(oldI.selected,newI.selected)&&eq(oldI.baseline,newI.baseline)&&eq(oldI.complete_inverse,newI.complete_inverse));
 ok("author input changes only path closure",eq(Object.keys(newI).filter(k=>!eq(newI[k],oldI[k])),["path_closure"])&&eq(newI.path_closure,newP));
 const oldV=by.verifierArtifact.before,newV=by.verifierArtifact.after;
 const oldGuard='  check("all169-source-routes-covered", input.path_closure.paths.length === 169 &&';
 const newGuard='  check("all170-source-routes-covered", input.path_closure.paths.length === 170 &&\n        input.path_closure.paths.includes(manifest.supplier_central_owner.path) &&';
 ok("verifier strengthens only exact central-owner path coverage",oldV.replace(oldGuard,newGuard)===newV);
 const reproduced=Function(newV+";return verifyNativeNine247;")()(newI);
 ok("corrected515 result reproduces exactly",reproduced.passed===515&&JSON.stringify(reproduced,null,2)+"\n"===by.checksArtifact.after);
 const c0=JSON.parse(by.contract.before),c1=JSON.parse(by.contract.after),l0=JSON.parse(by.layout.before),l1=JSON.parse(by.layout.after);
 ok("contract all19 runtime identities and target scope unchanged",eq(c0.selected_files,c1.selected_files)&&eq(c0.scope,c1.scope)&&eq(c0.resources,c1.resources)&&eq(c0.targets,c1.targets)&&eq(c0.full_imported_audits,c1.full_imported_audits)&&eq(c0.parent239,c1.parent239));
 ok("layout all runtime and activation mappings unchanged",eq(l0.current_runtime_files,l1.current_runtime_files)&&eq(l0.activation_paths,l1.activation_paths)&&eq(l0.retirement_paths,l1.retirement_paths)&&eq(l0.sparse_patterns,l1.sparse_patterns));
 ok("layout current paths exactly correct",eq(l1.required_current_paths,newP.paths));
 return {schema:"p196-original247-peer-path-metadata-correction-v1",status:"PASS",checks_passed:checks.length,checks,metadata_inverse:"da599829305927c383966036321d0fd309695bce",runtime_changes:0,current_paths:170,corrected_author_result:by.checksArtifact.after_git,author_reproduced:515};
}
if(typeof module!=="undefined")module.exports={verifyMetadata247};
