function utf8(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return new Uint8Array(a);}
function padHash(b){const n=Math.ceil((b.length+9)/64)*64,a=new Uint8Array(n);a.set(b);a[b.length]=128;const dv=new DataView(a.buffer);dv.setUint32(n-8,Math.floor(b.length/536870912));dv.setUint32(n-4,(b.length*8)>>>0);return a;}
function hexHash(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(80),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+4*i);for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rot(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rot(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return hexHash(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=r(x,7)^r(x,18)^(x>>>3),s1=r(y,17)^r(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const S1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+w[i])>>>0,S0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}H=[a,b,c,d,e,f,g,h].map((x,i)=>(x+H[i])>>>0);}return hexHash(H);}
function textPin(s){const b=utf8(s),h=utf8("blob "+b.length+"\0"),g=new Uint8Array(h.length+b.length);g.set(h);g.set(b,h.length);return{git_blob:sha1(g),bytes:b.length,sha256:sha256(b)};}

function parseSimpleLean(source,module,H){
 const re=/^(private\s+)?(def|theorem)\s+([A-Za-z0-9_]+)/gm,starts=[...source.matchAll(re)],out=[];
 for(let i=0;i<starts.length;i++){
  const m=starts[i],start=m.index;let stop=i+1<starts.length?starts[i+1].index:source.indexOf("\n#print axioms",start);
  if(stop<0)throw Error("Missing end boundary");
  let whole=source.slice(start,stop);const doc=whole.indexOf("\n/--");if(doc>=0)whole=whole.slice(0,doc);
  whole=whole.trimEnd();const end=start+whole.length;let eq=whole.indexOf(":=");if(eq<0)eq=whole.indexOf("\n  |");
  if(eq<0)throw Error("No declaration body "+m[3]);
  const header=whole.slice(0,eq).trimEnd(),prefix=m[0],rest=header.slice(prefix.length).trimStart();
  let depth=0,cut=-1;
  for(let j=0;j<rest.length;j++){const c=rest[j];if("({[".includes(c))depth++;else if(")}]".includes(c))depth--;else if(c===":"&&depth===0){cut=j;break;}}
  if(cut<0)throw Error("No result type "+m[3]);
  const binders=rest.slice(0,cut).trim(),type=rest.slice(cut+1).trim();
  const args=[];let j=0;
  while(j<binders.length){if(/\s/.test(binders[j])){j++;continue;}const open=binders[j],close={"(":")","{":"}","[":"]"}[open];if(!close)throw Error("Binder syntax "+m[3]);let n=1,k=j+1;while(k<binders.length&&n){if(binders[k]===open)n++;if(binders[k]===close)n--;k++;}if(n)throw Error("Binder end");const group=binders.slice(j+1,k-1);if(open==="("){const p=group.indexOf(":");if(p<0)throw Error("Binder type");args.push(...group.slice(0,p).trim().split(/\s+/));}j=k;}
  out.push({module,source:H.textPin(source),kind:m[2],name:m[3],qualified_name:module+"."+m[3],visibility:m[1]?"private":"public",source_start_utf16:start,source_end_utf16:end,full_header:header,binders,return_type:type,full_type:binders?"∀ "+binders+",\n  "+type:type,full_declaration:whole,header_identity:H.textPin(header),declaration_identity:H.textPin(whole),explicit_arguments:args});
 }
 return out;
}


function reviewGrowth(source,driver,A,bank,inventory,adoption,H,parse){
 const checks=[],ok=(name,p)=>checks.push({name,pass:!!p});
 const eq=(n,a,b)=>ok(n,JSON.stringify(a)===JSON.stringify(b));
 const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const normal=s=>s.replace(/\s+/g," ").trim();
 const ns="N152CarrySeparation.CarrySwitchOriginalProfileGrowth";
 eq("Whole selected source",H.textPin(source),pin(A.subject.source));
 eq("Whole selected driver",H.textPin(driver),pin(A.complete_public_type_driver.source));
 eq("Whole driver embedded bytes",driver,A.complete_public_type_driver.full_source);
 const decls=parse(source,ns,H),pub=decls.filter(x=>x.visibility==="public");
 eq("Exactly13 public and2 private declarations",[pub.length,decls.length-pub.length],[13,2]);
 eq("All public names in order",pub.map(x=>x.qualified_name),A.public_type_order);
 for(const d of decls){
  const r=A.own_declarations.find(x=>x.name===d.name);
  ok("Complete API declaration "+d.name,!!r);
  if(!r)continue;
  eq("Source whole declaration "+d.name,d.full_declaration,r.full_declaration);
  eq("Source whole header "+d.name,d.full_header,r.full_header);
  eq("Source header identity "+d.name,H.textPin(r.full_header),pin(r.header_identity));
  eq("Source visibility "+d.name,d.visibility,r.visibility);
 }
 for(const d of pub){
  const t=A.complete_public_type_driver.types.find(x=>x.name===d.qualified_name);
  ok("Complete imported type "+d.name,!!t);
  if(!t)continue;
  eq("Literal full type "+d.name,normal(d.full_type),normal(t.full_type));
  eq("Literal full header "+d.name,t.full_header,d.full_header);
  eq("Driver exact example span "+d.name,
      driver.slice(t.driver_start_utf16,t.driver_end_utf16),t.imported_example);
  eq("Example exactly binds intended theorem "+d.name,
      normal(t.imported_example),normal("example : "+t.full_type+" := "+d.qualified_name));
 }
 const sourceAudits=[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>ns+"."+m[1]);
 const driverAudits=[...driver.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 eq("All11 source audit names",sourceAudits,A.ordered_audits);
 eq("All11 imported audit names",driverAudits,A.ordered_audits);
 eq("Single exact subject import",driver.split("\n").filter(l=>l.startsWith("import ")),
    ["import P196.CarrySwitchOriginalProfileGrowth"]);
 ok("Driver noncomputable section",driver.includes("\nnoncomputable section\n"));
 ok("Source remains uncompiled",A.complete_public_type_driver.executed===false);
 ok("No forbidden proof declarations",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(source));
 for(const c of A.direct_defining_contracts.project_contracts){
  const s=bank[c.source.git_blob];
  ok("Exact supplier bytes available "+c.qualified_name,typeof s==="string");
  if(typeof s!=="string")continue;
  eq("Exact supplier pin "+c.qualified_name,H.textPin(s),pin(c.source));
  eq("Literal defining contract "+c.qualified_name,
     s.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  eq("Whole defining contract identity "+c.qualified_name,
     H.textPin(c.full_declaration),pin(c.declaration_identity));
 }
 eq("Current actual Guard22 adoption",A.exact_current_authority.guard22_adoption,
    {git_blob:"8618e254c3d6a2d77dc4800a07b908eca89f903b",bytes:33534,
     sha256:"79dfaa0cabe3a58db75dffd0e3fd7f8fc083a16a3403b741987b6ed599e07dfc"});
 const mods=A.complete_source_closure.modules,ready=new Set(["Std","Lean"]);
 for(const m of mods){
  ok("Topological supplier closure "+m.module,m.imports.every(x=>ready.has(x)));
  ready.add(m.module);
  const prior=inventory.available.find(x=>x.module===m.module);
  if(prior){eq("Retained exact qualified source "+m.module,pin(m.source),pin(prior.source));
             eq("Retained exact qualified object "+m.module,pin(m.object),pin(prior.object));}
  if(!prior)ok("No invented current object "+m.module,m.object===null||m.object===undefined||
      m.module==="P196.CarrySwitchRunNormalize");
 }
 eq("All45 exact module names",mods.map(m=>m.module),A.complete_source_closure.topological_order);
 eq("Published original outcome unchanged",adoption.accepted.length,5);
 return {schema:"P196_ORIGINAL_PROFILE_GROWTH_ROOT_STATIC_REVIEW_V1",comparisons:checks.length,
         checks,findings:checks.filter(x=>!x.pass),native_execution:0};
}
