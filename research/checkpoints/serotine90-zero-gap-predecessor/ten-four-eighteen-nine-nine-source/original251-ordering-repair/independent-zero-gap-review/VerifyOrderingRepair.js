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

function sha256Text(text) {
 const bytes=utf8(text), K=[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
 ], state=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const pad=new Uint8Array(Math.ceil((bytes.length+9)/64)*64);
 pad.set(bytes); pad[bytes.length]=0x80;
 const hi=Math.floor(bytes.length/0x20000000),lo=(bytes.length*8)>>>0;
 for(let i=0;i<4;i++){pad[pad.length-8+i]=(hi>>>(24-8*i))&255;pad[pad.length-4+i]=(lo>>>(24-8*i))&255;}
 const w=new Uint32Array(64),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let base=0;base<pad.length;base+=64) {
  for(let i=0;i<16;i++)w[i]=((pad[base+4*i]<<24)|(pad[base+4*i+1]<<16)|(pad[base+4*i+2]<<8)|pad[base+4*i+3])>>>0;
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))>>>0;}
  let [a,b,c,d,e,f,g,h]=state;
  for(let i=0;i<64;i++) {
   const t1=(h+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;
   const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
   h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
  }
  [a,b,c,d,e,f,g,h].forEach((x,i)=>state[i]=(state[i]+x)>>>0);
 }
 return state.map(x=>x.toString(16).padStart(8,"0")).join("");
}

function reviewOrderRepair(input){
 const checks=[];function check(name,p,detail=null){checks.push({name,passed:!!p,detail});if(!p)throw Error(name);}
 function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 const raw={};for(const[k,v]of Object.entries(input.records)){check("exact raw "+k,gitBlob(v.text)===v.git_blob);raw[k]=v.text;}
 const e=JSON.parse(raw.evidence),m=JSON.parse(raw.manifest),s=JSON.parse(raw.spec);
 check("historical identities",e.historical_manifest===input.records.manifest.git_blob&&e.historical_spec===input.records.spec.git_blob&&e.historical_core===input.records.core.git_blob);
 check("before byte/hash/SHA",e.before.bytes===utf8(raw.baseline).length&&e.before.computed_git_blob===gitBlob(raw.baseline)&&e.before.sha256===sha256Text(raw.baseline));
 check("after byte/hash/SHA",e.after.bytes===utf8(raw.selected).length&&e.after.computed_git_blob===gitBlob(raw.selected)&&e.after.sha256===sha256Text(raw.selected));
 const z=e.inverse;
 check("unique old span",raw.baseline.split(z.before).length===2&&raw.baseline.indexOf(z.before)===z.position);
 check("unique new span",raw.selected.split(z.after).length===2&&raw.selected.indexOf(z.after)===z.position);
 check("complete forward",raw.baseline.slice(0,z.position)+z.after+raw.baseline.slice(z.position+z.before.length)===raw.selected);
 check("complete inverse",raw.selected.slice(0,z.position)+z.before+raw.selected.slice(z.position+z.after.length)===raw.baseline);
 check("only sorted equality and label",z.before==='    require(expected_modules == SPEC["all_parent_modules"]\n            and len(expected_modules) == len(set(expected_modules)) == 63,\n            "Original239 complete module ordering differs")'&&z.after==='    require(sorted(expected_modules) == sorted(SPEC["all_parent_modules"])\n            and len(expected_modules) == len(set(expected_modules)) == 63,\n            "Original239 complete unique module membership differs")');
 const oldFuncs=[...raw.baseline.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(x=>x[1]);
 const newFuncs=[...raw.selected.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(x=>x[1]);
 check("same public function inventory",eq(oldFuncs,newFuncs)&&oldFuncs.length===14);
 const changed=[];for(const name of oldFuncs){if(pyfn(raw.baseline,name)!==pyfn(raw.selected,name))changed.push(name);}
 check("only selected semantics function changes",eq(changed,["authenticate_original239_semantics"]));
 check("other13 whole function bodies exact",oldFuncs.filter(x=>x!=="authenticate_original239_semantics").every(x=>pyfn(raw.baseline,x)===pyfn(raw.selected,x)));
 const iteration='    expected_modules = [*t.APPLICATION_ACCEPTED_MODULES, *t.APPLICATION_MODULES]';
 check("runtime module order retained",raw.selected.includes(iteration)&&raw.selected.includes('    for module in expected_modules:')&&!raw.selected.includes('for module in sorted(expected_modules)'));
 check("historical manifest guards unchanged",pyfn(raw.baseline,"authenticate_parent_directory")===pyfn(raw.selected,"authenticate_parent_directory")&&raw.selected.includes('manifest == parent.expected_manifest(PINS["restore_inputs.py"], SPEC["base_commit"])'));
 check("full original acceptance function exact",pyfn(raw.baseline,"validate_complete_parent_acceptance")===pyfn(raw.selected,"validate_complete_parent_acceptance"));
 const required=['len(products) == 441','t.replay_key(products[stem + ".olean"], products[stem + ".trace"])','== SPEC["all_parent_keys"][module]','t.regular_bytes(checkout, name) == source','raw_record(data) == context["binding"]["files"][name]','before == after and set(after) == set(products)','validate_complete_parent_acceptance(context)'];
 check("complete source/product/key/acceptance checks retained",required.every(x=>raw.baseline.includes(x)&&raw.selected.includes(x)));
 const accepted=Object.keys(m.accepted_dependencies),fresh=m.targets.map(x=>x.module),imports=Object.keys(m.imported_dependencies);
 check("actual scope45plus18",accepted.length===45&&fresh.length===18&&new Set([...accepted,...fresh]).size===63);
 check("fresh original order unchanged",eq(fresh,s.original_eighteen_modules));
 check("exact all63 member identity",eq([...accepted,...fresh].sort(),s.all_parent_modules.slice().sort()));
 const keyMap={...m.accepted_dependencies,...s.new_original_eighteen_keys};
 check("all63 accepted key bindings exact",Object.keys(keyMap).length===63&&eq(Object.entries(keyMap).sort(),Object.entries(s.all_parent_keys).sort()));
 const retained=m.retained_not_imported_modules;
 const specProjection=s.all_parent_modules.filter(x=>accepted.includes(x)&&!imports.includes(x));
 const diff=retained.flatMap((x,i)=>x===specProjection[i]?[]:[{index:i,manifest:x,spec:specProjection[i]}]);
 check("manifest retained42 has exact membership",retained.length===42&&eq(retained.slice().sort(),accepted.filter(x=>!imports.includes(x)).sort()));
 check("actual core retained definition",raw.core.includes('APPLICATION_RETAINED_NOT_IMPORTED_MODULES = [\n    m for m in APPLICATION_ACCEPTED_MODULES if m not in APPLICATION_IMPORTED_MODULES]'));
 check("actual manifest uses same retained projection",raw.core.includes('"retained_not_imported_modules": list(APPLICATION_RETAINED_NOT_IMPORTED_MODULES)'));
 check("independent3-position witness",diff.length===3&&eq(diff.map(x=>x.index),[29,31,32]));
 check("root witness reproduces",eq(retained,e.ordering_witness.manifest_retained)&&eq(specProjection,e.ordering_witness.spec_retained_projection)&&eq(diff,e.ordering_witness.different_positions));
 check("old list-equality predicate necessarily false",!eq(retained,specProjection),{reason:"Equal complete lists would have equal projection after filtering the same imported-module set. The frozen manifest and core establish the actual projection, which differs at three positions."});
 function pred(a,b){return a.length===63&&new Set(a).size===63&&eq(a.slice().sort(),b.slice().sort());}
 const fullWitness=[...accepted,...fresh];
 check("new scope predicate passes observed membership",pred(fullWitness,s.all_parent_modules));
 check("comparison does not mutate inputs",(()=>{const x=fullWitness.slice(),y=s.all_parent_modules.slice();pred(x,y);return eq(x,fullWitness)&&eq(y,s.all_parent_modules);})());
 const rejected=[];
 for(let i=0;i<63;i++){
  const missing=s.all_parent_modules.filter((_,j)=>j!==i);
  const duplicate=s.all_parent_modules.slice();duplicate[i]=duplicate[(i+1)%63];
  const substitute=s.all_parent_modules.slice();substitute[i]="Invalid.Substituted.Module";
  rejected.push({index:i,module:s.all_parent_modules[i],missing_rejected:!pred(missing,s.all_parent_modules),duplicate_rejected:!pred(duplicate,s.all_parent_modules),substitution_rejected:!pred(substitute,s.all_parent_modules)});
 }
 check("all63 missing-module cases rejected",rejected.every(x=>x.missing_rejected));
 check("all63 duplicate-module cases rejected",rejected.every(x=>x.duplicate_rejected));
 check("all63 substitution cases rejected",rejected.every(x=>x.substitution_rejected));
 check("extra module rejected",!pred([...s.all_parent_modules,"Invalid.Extra.Module"],s.all_parent_modules));
 check("duplicate extra module rejected",!pred([...s.all_parent_modules,s.all_parent_modules[0]],s.all_parent_modules));
 check("permutation accepted as intended",pred(s.all_parent_modules.slice().reverse(),s.all_parent_modules));
 check("malformed specification membership rejected",!pred(s.all_parent_modules,s.all_parent_modules.slice(1))&&!pred(s.all_parent_modules,[...s.all_parent_modules,s.all_parent_modules[0]]));
 check("frozen SPEC uniqueness guard remains exact",pyfn(raw.baseline,"require_parent_scope")===pyfn(raw.selected,"require_parent_scope")&&raw.selected.includes('len(s["all_parent_modules"]) == len(set(s["all_parent_modules"])) == 63'));
 check("no runtime or ref activation",e.native_activated===false&&Object.values(input.actions).every(x=>x===0));
 return {schema:"p196-original239-order-only-repair-independent-checks-v1",status:"PASS_SOURCE_ONLY_UNEXECUTED",checks_passed:checks.length,checks,ordering_witness:{actual_retained_projection:retained,frozen_spec_projection:specProjection,different_positions:diff,old_predicate_false_by_projection:true},negative_cases:rejected,negative_case_count:rejected.length*3+4,selected_source:input.records.selected.git_blob,preserved_functions:oldFuncs.filter(x=>x!=="authenticate_original239_semantics"),observed_original_failure_root_only:true,actions:input.actions};
}
