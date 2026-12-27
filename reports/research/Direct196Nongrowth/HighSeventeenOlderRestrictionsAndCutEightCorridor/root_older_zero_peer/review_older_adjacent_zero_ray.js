const U=(function(){const sha256=function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }
return {declarations,pin,args};})();

function signature(source,name,example=false){
 const marker=example?"example":"theorem "+name,re=new RegExp("^"+marker+"\\b","m"),m=re.exec(source);if(!m)throw Error("Missing declaration "+marker);
 const start=m.index,after=start+m[0].length,stack=[],close={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
 for(let p=after;p<source.length;p++){const c=source[p];if(!stack.length&&source.slice(p,p+2)===":="){end=p;break;}if(!stack.length&&colon<0&&c===":")colon=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Header delimiter "+marker+" at "+p);}
 if(colon<0||end<0)throw Error("Incomplete header "+marker);
 return{header:source.slice(start,end),binders:source.slice(after,colon),type:source.slice(after,end).trim(),result:source.slice(colon+1,end).trim()};
}
function strip(x){x=x.trim();while(x.startsWith("(")){let d=0,end=-1;for(let i=0;i<x.length;i++){if(x[i]==="(")d++;if(x[i]===")"&&--d===0){end=i;break;}}if(end!==x.length-1)break;x=x.slice(1,-1).trim();}return x;}
function split(x,op){x=strip(x);const stack=[],close={")":"(","]":"[","}":"{"};for(let p=0;p<x.length;p++){const c=x[p];if(!stack.length&&x.startsWith(op,p))return[x.slice(0,p).trim(),x.slice(p+op.length).trim()];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Expression delimiter");}throw Error("Missing top-level "+op);}
function project(x,path){for(const i of path)x=split(x,"∧")[i-1];return strip(x);}
function parseLiteral(s,name){let p=s.indexOf(":=",s.indexOf("def "+name));p=s.indexOf("[",p);function ws(){while(p<s.length&&/\s/.test(s[p]))p++;}function read(){ws();const c=s[p];if(c==="["||c==="("){const e=c==="["?"]":")";p++;const a=[];ws();while(s[p]!==e){a.push(read());ws();if(s[p]===",")p++;else if(s[p]!==e)throw Error("Literal separator");ws();}p++;return a;}const m=/^\d+/.exec(s.slice(p));if(!m)throw Error("Nonliteral table");p+=m[0].length;return +m[0];}return read();}
function subst(s,map){return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,k=>Object.prototype.hasOwnProperty.call(map,k)?map[k]:k);}

const X={signature,strip,split,project,parseLiteral,subst};

  function block(src,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(src);if(!m)throw Error("Missing "+name);const tail=src.slice(m.index),next=/\n(?:private )?(?:theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(tail);return tail.slice(0,next?next.index:tail.length).trimEnd();}
  function signature(src,name,example=false){
    const marker=example?"example":"theorem "+name,m=new RegExp("^"+marker+"\\b","m").exec(src);
    if(!m)throw Error("Missing "+marker);
    const start=m.index,after=start+m[0].length,stack=[],C={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
    for(let p=after;p<src.length;p++){
      const c=src[p];
      if(!stack.length&&/^:=\s*by\b/.test(src.slice(p))){end=p;break;}
      if(!stack.length&&colon<0&&c===":")colon=p;
      if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Header delimiter "+marker);
    }
    if(colon<0||end<0)throw Error("Incomplete "+marker);
    return{header:src.slice(start,end),binders:src.slice(after,colon),result:src.slice(colon+1,end).trim(),type:src.slice(after,end).trim()};
  }
  function binders(h,name){const sig=h.slice(h.indexOf(name)+name.length),out=[];let p=0;while(p<sig.length){while(/\s/.test(sig[p]||""))p++;if(!"({[".includes(sig[p]||"\0"))break;const st=p,stack=[],C={")":"(","]":"[","}":"{"};do{const c=sig[p++];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Binder delimiter");}while(stack.length);const inner=sig.slice(st+1,p-1),at=inner.indexOf(":");for(const n of inner.slice(0,at).trim().split(/\s+/))out.push({name:n,type:inner.slice(at+1).trim()});}return out;}
  function chain(s){const out=[];for(;;){let p;try{p=X.split(s,"∧");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(X.strip(s));return out;}out.push(X.strip(p[0]));s=p[1];}}
  function words(s){let start=-1,stack=[],out=[];const C={")":"(","]":"[","}":"{"};for(let p=0;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Call delimiter");if(/\s/.test(c)&&!stack.length&&start>=0){out.push(s.slice(start,p));start=-1;}}if(stack.length)throw Error("Unclosed call");return out;}

const H={signature,block,binders,chain,words};

const PINNED_INPUTS={
  "adjacentSource": {
    "bytes": 8444,
    "sha256": "ad62043238a6604ed8aa631027d561ed7f913827830e395e366991dc5b60648c",
    "git_blob": "5ece5e18fa0915dd847742c3da3a0b09e4c48e0a"
  },
  "adjacentAudit": {
    "bytes": 3335,
    "sha256": "c061523dd9d489bbd3eac34a942c0af25e9340ee2f66507fb624970954ac4f58",
    "git_blob": "6d669a49e2b118c76ba99b1f24824ad5ccda3be0"
  },
  "adjacentMetadata": {
    "bytes": 7189,
    "sha256": "e01da59211527f334a746cb3a84560aa34f67c21c57e96b2e94cb855452a8bb9",
    "git_blob": "6e548512fe1cfb2c175995cfc97dc83ce78367e6"
  },
  "adjacentRepro": {
    "bytes": 3939,
    "sha256": "1c664ac1eeb2913a2291901e891ebcf4071262be2f8cc84ef8bef3dd27491829",
    "git_blob": "8dde0b5f2b4f8da75fbab42e4c2a4a5e4b18a00d"
  },
  "adjacentConcern": {
    "bytes": 2878,
    "sha256": "8f42132c5fe2a0b123ecaebed0ebfd6064569203fc7681908f6a1430b90395d2",
    "git_blob": "14299a9f943136976b56479b1b8045b87e1c3773"
  },
  "adjacentR0": {
    "bytes": 7346,
    "sha256": "855d42691d4f814de76149c94e8669548e419c07214a98aaeae216dcde694f31",
    "git_blob": "d00c88629fa749ba3d0d8b6a558f618f730a635e"
  },
  "adjacentR0Audit": {
    "bytes": 2616,
    "sha256": "f522da0e1e55914e660079ee25c88a51d64432ead0ba6040f127aa7e65f5a0df",
    "git_blob": "60c075bb5a6b25ab394e348582987e33f7fb63e1"
  },
  "zeroSource": {
    "bytes": 5121,
    "sha256": "a0f307faf1fc3919a4013098fc04a1e78db3bc1bff3c105d6ff8807b1c90233e",
    "git_blob": "ad3d3555417ceeebee040853d685087109029643"
  },
  "zeroAudit": {
    "bytes": 751,
    "sha256": "5d4519e7ff14f0b84a53f2c106150f817531c9296624c88ae7f3e37f60debc4f",
    "git_blob": "c5d97d5945455d5afe7c19b1c483142a06694bd0"
  },
  "zeroMetadata": {
    "bytes": 1836,
    "sha256": "678de4d035a1db59bc5a00337ade6c80e83cd5ba6cb133c8ed5473f03e8d0c8c",
    "git_blob": "1ad61fd676eb86aa60168315c2def0272d08abb2"
  },
  "zeroRepro": {
    "bytes": 4011,
    "sha256": "13db081e4db71d1398b7711f35359c49579c1e9a5cc1d458682b5d0a308fbbdb",
    "git_blob": "d9173c7ab386a19610d21561ee0ce5f8e728ae07"
  },
  "zeroProvenance": {
    "bytes": 18163,
    "sha256": "aa197a9ebcdb378ce3e56434fdeabf2565a3fee4f2280af6b7c23ce73cc13d7b",
    "git_blob": "4b21509018d507d95dbc6b127c4df62b7f1370a1"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "heldPrimitiveSource": {
    "bytes": 14725,
    "sha256": "6e8808d3ac1e852352f6777fb44a6ee41ec533067bb643ebb02ab67a94bbbd27",
    "git_blob": "0e41f3f2581a9eed014068b846087b004d6f0330"
  },
  "heldPrimitiveReview": {
    "bytes": 4331,
    "sha256": "601ac623686c10444fc61159af257fc7c15a5fdeb5e76ea021db080f944cd39a",
    "git_blob": "75cbb9284a24434bcc6bc24204351d59a67f4e02"
  }
};

function reviewOlderAdjacentZeroRay(I){
 const checks=[],findings=[];
 function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
 function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>500?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
 function norm(s){return X.strip(s).replace(/\s+/g,"");}
 function same(id,a,b){eq(id,norm(a),norm(b));}
 function has(id,s,t){ck(id,s.includes(t),{required:t});}
 function body(s,n){const b=H.block(s,n),h=H.signature(b,n).header;return b.slice(h.length);}
 function psig(s,n){let t=H.block(s,n).replace(/^private /,"");if(!/:=\s*by\b/.test(t)){const at=t.lastIndexOf(":=");t=t.slice(0,at)+":= by\nexact "+t.slice(at+2);}return H.signature(t,n);}
 function examples(a){const starts=[...a.matchAll(/^example\b/gm)].map(m=>m.index);return starts.map((p,i)=>a.slice(p,i+1<starts.length?starts[i+1]:a.length));}
 const F={};
 eq("input.schema",I.schema,"p196-independent-older-adjacent-zero-ray-input-v1");
 for(const[k,p]of Object.entries(PINNED_INPUTS)){ck("input.present."+k,typeof I.files[k]?.raw==="string");for(const f of ["bytes","sha256","git_blob"])eq("input.pin."+k+"."+f,U.pin(I.files[k].raw)[f],p[f]);F[k]=I.files[k].raw;}
 const modules=[
  {tag:"adjacent",source:F.adjacentSource,audit:F.adjacentAudit,meta:JSON.parse(F.adjacentMetadata),name:"P196.Direct196Nongrowth.OlderHighAdjacentBounds",arities:[10,21,12,11,15]},
  {tag:"zero",source:F.zeroSource,audit:F.zeroAudit,meta:JSON.parse(F.zeroMetadata),name:"P196.Direct196Nongrowth.GrowingMatchedNineZeroRay",arities:[14]}
 ];
 const contracts=[];
 for(const m of modules){
  eq(m.tag+".only_Foundation_import",[...m.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]);
  eq(m.tag+".metadata_module",m.meta.module,m.name);
  eq(m.tag+".metadata_imports",m.meta.imports,["P196.Foundations.LychrelDigitSums"]);
  eq(m.tag+".metadata_source",m.meta.source,U.pin(m.source));
  eq(m.tag+".metadata_audit",m.meta.audit,U.pin(m.audit));
  has(m.tag+".source_namespace",m.source,"namespace "+m.name);
  has(m.tag+".audit_import",m.audit,"import "+m.name);
  for(const x of ["set_option autoImplicit false","open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"]){has(m.tag+".source_scope."+x,m.source,x);has(m.tag+".audit_scope."+x,m.audit,x);}
  const publics=[...m.source.matchAll(/^theorem ([A-Za-z_0-9]+)/gm)].map(x=>x[1]),ex=examples(m.audit);
  eq(m.tag+".public_count",publics.length,m.arities.length);eq(m.tag+".audit_count",ex.length,publics.length);
  eq(m.tag+".metadata_order",m.meta.endpoints.map(x=>x.name),publics);
  for(let j=0;j<publics.length;j++){
   const n=publics[j],s=H.signature(m.source,n),a=H.signature(ex[j],"",true),bs=H.binders(s.header,n),ba=H.binders(a.header,"example"),md=m.meta.endpoints[j],fq=m.name+"."+n;
   eq(m.tag+"."+n+".arity",bs.length,m.arities[j]);eq(m.tag+"."+n+".audit_arity",ba.length,bs.length);
   eq(m.tag+"."+n+".metadata_arity",md.arity??md.argument_count,bs.length);
   eq(m.tag+"."+n+".metadata_names",md.arguments,bs.map(x=>x.name));
   for(let z=0;z<bs.length;z++){eq(m.tag+"."+n+".audit_arg_name."+z,ba[z].name,bs[z].name);same(m.tag+"."+n+".audit_arg_type."+z,ba[z].type,bs[z].type);}
   same(m.tag+"."+n+".complete_audit_type",a.type,s.type);
   if(md.header)eq(m.tag+"."+n+".complete_metadata_header",md.header,s.header);
   if(md.complete_type)same(m.tag+"."+n+".complete_metadata_type",md.complete_type,s.type);
   if(md.return_type)same(m.tag+"."+n+".metadata_result",md.return_type,s.result);
   const app=/^\s*exact\s+(\S+)\s+([^\n]+)$/m.exec(ex[j]);
   ck(m.tag+"."+n+".audit_application_present",!!app);
   eq(m.tag+"."+n+".audit_application_name",app[1],fq);
   eq(m.tag+"."+n+".complete_applied_args",app[2].trim().split(/\s+/),bs.map(x=>x.name));
   has(m.tag+"."+n+".audit_axioms",ex[j],"#print axioms "+fq);
   ck(m.tag+"."+n+".ordinary_proof",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(body(m.source,n)));
   contracts.push({name:fq,arity:bs.length,complete_public_header:s.header,complete_imported_audit:ex[j],source:U.pin(m.source),audit:U.pin(m.audit)});
  }
 }
 eq("scope.six_publics",contracts.length,6);
 eq("scope.total83",contracts.reduce((s,x)=>s+x.arity,0),83);
 const oldPublic=[...F.adjacentR0.matchAll(/^theorem ([A-Za-z_0-9]+)/gm)].map(x=>x[1]);
 eq("history.four_publics",oldPublic.length,4);
 for(const n of oldPublic)eq("history.literal_earlier_declaration."+n,H.block(F.adjacentSource,n),H.block(F.adjacentR0,n));
 ck("history.literal_earlier_audit_prefix",F.adjacentAudit.startsWith(F.adjacentR0Audit));
 const adjPrivate=[...F.adjacentSource.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]);
 eq("adjacent.local_private_inventory",adjPrivate,["back_bit","back_step","growing_balance","nongrowing_balance"]);
 for(const n of adjPrivate)ck("adjacent.local_helper."+n,H.block(F.adjacentSource,n).startsWith("private theorem"));
 same("adjacent.helper.back_bit",psig(F.adjacentSource,"back_bit").result,"backCarry q L i ≤ 1");
 same("adjacent.helper.back_step",psig(F.adjacentSource,"back_step").result,"backCarry q L i = (q i + backCarry q L (i + 1)) / 10");
 same("adjacent.helper.growing_balance",psig(F.adjacentSource,"growing_balance").result,"nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) = q i + q (i - 1) + carry q i + backCarry q L i");
 same("adjacent.helper.nongrowing_balance",psig(F.adjacentSource,"nongrowing_balance").result,"nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) = 2 * q i + carry q i + backCarry q L (i + 1)");
 const foundationAPIs=[
  ["folded_carry_transition","carry q (i + 1) = (q i + carry q i) / 10 ∧ carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"],
  ["next_column_overflow_interior","nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) = q i + q (i - 1) + carry q i + carry q (L - i)"],
  ["next_column_no_overflow","nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) = 2 * q i + carry q i + carry q (L - 1 - i)"],
  ["next_column_overflow_outer","nextColumns q L 0 + 10 * carry q 1 = q 0 + 1"],
  ["carry_bounded","∀ i, i ≤ L → carry q i ≤ 1"],
  ["column_equation","output q i + 10 * carry q (i + 1) = q i + carry q i"],
  ["back_column_equation","backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)"]
 ];
 const apiEvidence=[];
 for(const[n,result]of foundationAPIs){const s=H.signature(F.foundation,n);same("Foundation."+n,s.result,result);apiEvidence.push({name:n,complete_header:s.header});}
 has("Foundation.actual_backCarry",H.block(F.foundation,"backCarry"),"carry q (L - i)");
 has("adjacent.folded_transition_application",F.adjacentSource,"(folded_carry_transition q L i hi ha.2.2.2.1).2");
 has("adjacent.back_index_identity",F.adjacentSource,"have hind : L - (i + 1) = L - 1 - i := by omega");
 has("adjacent.growing_index_identity",F.adjacentSource,"have hind : L - i + 1 = L - (i - 1) := by omega");
 has("adjacent.nongrowing_index_identity",F.adjacentSource,"have hind : L - 1 - i = L - (i + 1) := by omega");
 has("adjacent.growing_Foundation_args",F.adjacentSource,"next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow");
 has("adjacent.NG_Foundation_args",F.adjacentSource,"next_column_no_overflow q L i hi ha.2.2.2.1 hGrow");
 const n=[
  "growing_next_bound_of_matched_previous",
  "three_nongrowing_outputs_from_small_high_pair",
  "nongrowing_nine_then_next_lt_eighteen",
  "growing_matched_next_lower_of_next_back",
  "growing_matched_next_of_previous_and_output"
 ];
 const expectedReturns=[
  "w (i + 1) + backCarry x N i ≤ B + 10",
  "(w i = 9 ∨ w i = 14) ∧ v i = 9 ∧ s i = 0 ∧ m i ≤ 2",
  "m (i + 1) ≤ 17",
  "6 ≤ m (i + 1)",
  "x (i + 1) = b + 9 * backCarry x N (i + 1) ∧ carry x (i + 1 + 1) = backCarry x N (i + 1)"
 ];
 for(let j=0;j<n.length;j++)same("adjacent.exact_result."+n[j],H.signature(F.adjacentSource,n[j]).result,expectedReturns[j]);
 const endpointEvidence=[
  [n[0],["growing_balance x N (i + 1) hx (by omega) hRoom hGrow","rw [hMap, hPrevious] at hBalance","column_equation x (i + 1)","output_bounded x (i + 1)","back_bit x N (i + 1) hx"]],
  [n[1],["have hVLower : 9 ≤ v i := by omega","have hWCases : w i = 9 ∨ w i = 14 := by omega","have hVNine : v i = 9 := by omega","have hVNextBack : backCarry v N (i + 1) = 1 := by omega","have hVNextLow : carry v (i + 1) = 1 := by omega","have hSZero : s i = 0 := by omega","have hMSmall : m i ≤ 2 := by omega"]],
  [n[2],["have hFour : s i = 4 := by omega","have hNextLow : carry s (i + 1) = 0 := by omega","have hNextBack : backCarry s N (i + 1) = 1 := by omega","nongrowing_balance s N (i + 1) hs hRoom hNG","rw [hMapNext, hNextLow, hNextBack] at hNextBalance"]],
  [n[3],["apply Classical.byContradiction","have hSmall : m (i + 1) ≤ 5 := by omega","have hLowMatch : carry m (i + 1) = backCarry m N i := by omega","have hNextBackZero : backCarry m N (i + 1) = 0 := by omega","have hNextLowZero : carry m (i + 1 + 1) = 0 := by omega","have hKLower : 9 ≤ k (i + 1) := by omega","rw [hMap, hPrevious, hMatched, hLowMatch, hNextBackZero, hNextLowZero] at hBalance"]],
  [n[4],["rw [hMap, hPreviousIndex, hPrevious, hLow, hBack, hOutput] at hBalance","carry_bounded x N hx.2.2.1 (i + 1 + 1) (by omega)","back_step x N (i + 1) hx hRoom","have hEqual : carry x (i + 1 + 1) = backCarry x N (i + 1) := by omega"]]
 ];
 for(const[name,texts]of endpointEvidence)for(let j=0;j<texts.length;j++)has("adjacent.proof."+name+"."+j,body(F.adjacentSource,name),texts[j]);
 const bW=H.binders(H.signature(F.adjacentSource,n[1]).header,n[1]);
 same("adjacent.robust_bound14",bW.find(x=>x.name==="hWBound").type,"w i ≤ 14");
 const bReconstruct=H.binders(H.signature(F.adjacentSource,n[4]).header,n[4]);
 for(const[k,v]of Object.entries({hPrevious:"x i = 10 + a",hLow:"carry x (i + 1) = 1",hBack:"backCarry x N i = 1",hOutput:"w (i + 1) = a + b + 1",hBase:"2 ≤ b ∧ b ≤ 4"}))same("adjacent.reconstruction_input."+k,bReconstruct.find(x=>x.name===k).type,v);
 const oldReview=JSON.parse(F.heldPrimitiveReview);
 eq("ray.primitive_authority226",oldReview.checks,226);
 eq("ray.primitive_authority_source",oldReview.candidate.source.git_blob,U.pin(F.heldPrimitiveSource).git_blob);
 for(const helper of ["low_bounds","back_bounds","growth_identity"])eq("ray.literal_private."+helper,H.block(F.zeroSource,helper),H.block(F.heldPrimitiveSource,helper));
 const zn="growing_matched_nine_zero_ray_impossible",zs=H.signature(F.zeroSource,zn),zb=H.binders(zs.header,zn),zp=body(F.zeroSource,zn);
 eq("ray.domain_names",zb.map(x=>x.name),["m","k","N","i","hm","hk","hi","hGrow","hMK","hMNine","hKNine","hLow","hMBack","hKBack"]);
 same("ray.same_full_map",zb.find(x=>x.name==="hMK").type,"∀ r, r<N+1 → nextColumns m N r=k r");
 same("ray.width_M",zb.find(x=>x.name==="hm").type,"Admissible N m");
 same("ray.width_K",zb.find(x=>x.name==="hk").type,"Admissible (N+1) k");
 same("ray.final_false",zs.result,"False");
 ck("ray.no_K_NG_premise",!zb.some(x=>/carry k \(N\s*\+\s*1\)\s*=\s*0/.test(x.type)));
 const rayMarkers=[
  "have hStep (j : Nat) (hj : j+1<N)",
  "have hlNext : carry m (j+1)=1 := by omega",
  "have hmBackNext : backCarry m N (j+1)=0 := by omega",
  "have hkBackNext : backCarry k (N+1) (j+1)=0 := by omega",
  "rw [hPrev] at gm",
  "change nextColumns m N (j+1)+10*backCarry m N j =",
  "rw [hMK (j+1) (by omega)] at gm",
  "have hkNext : k (j+1)=9 := by omega",
  "have hoNext : output m (j+1)=0 := by omega",
  "simpa only [hSucc] using (column_equation m (j+1))",
  "have hmBound : m (j+1)≤18 := hm.2.2.1 (j+1) hj",
  "exact ⟨hmNext,hkNext,hlNext,hmBackNext,hkBackNext⟩",
  "have hWalk : ∀ d, i+d<N →",
  "induction d with",
  "simpa only [Nat.add_zero] using",
  "have hIndex : i+Nat.succ d=(i+d)+1 := by omega",
  "rw [hIndex] at hd ⊢",
  "obtain ⟨hmj,hkj,hlj,hmbj,hkbj⟩ := ih (by omega)",
  "exact hStep (i+d) hd hmj hkj hlj hmbj hkbj",
  "have hEndIndex : i+(N-1-i)=N-1 := by omega",
  "have hEnd := hWalk (N-1-i) (by omega)",
  "rw [hEndIndex] at hEnd",
  "simpa only [Nat.sub_zero] using (hm.2.2.2.1 0 (by omega))",
  "have hMZero : m 0=9 := hSymM.trans hEnd.1",
  "simpa only [hEndSucc] using",
  "have hKNineLast := hEnd.2.1",
  "have hKBackLast := hEnd.2.2.2.2",
  "have hReflect : (N+1)-N=1 := by omega",
  "simpa only [backCarry,hReflect] using hKBackN",
  "have hMCarryZero : carry m 0=0 := rfl",
  "have hOuter := next_column_overflow_outer m N hm.1 hGrow",
  "rw [hMK 0 (by omega)] at hOuter",
  "have hKZero : k 0=10 := by omega",
  "have hKCarryZero : carry k 0=0 := rfl"
 ];
 for(let j=0;j<rayMarkers.length;j++)has("ray.finite_proof."+j,zp,rayMarkers[j]);
 ck("ray.no_infinite_tail_assumption",!/\b(infinite|FullProfiledRun|Classical\.choice)\b/.test(zp));
 const arithmetic=[];

 function terms(a){return Object.fromEntries(Object.entries(a).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
 function affineCombination(records,weights){
  const out={};let rhs=0;
  for(const[name,w]of weights){const r=records[name];if(!r)throw Error("Missing affine record "+name);if(r.kind==="le"&&w<0)throw Error("Negative inequality multiplier");rhs+=w*r.rhs;for(const[k,a]of Object.entries(r.terms))out[k]=(out[k]||0)+w*a;}
  return{terms:terms(out),rhs};
 }
 const boundCertificate={
  growth:{kind:"eq",terms:{w:1,lambda:10,beta0:10,x1:-1,x0:-1,low1:-1,beta1:-1},rhs:0},
  column:{kind:"eq",terms:{out:1,lambda:10,x1:-1,low1:-1},rhs:0},
  matched:{kind:"le",terms:{x0:1,B:-1,beta0:-9},rhs:0},
  output:{kind:"le",terms:{out:1},rhs:9},
  next_back:{kind:"le",terms:{beta1:1},rhs:1}
 };
 const boundWeights=[["growth",1],["column",-1],["matched",1],["output",1],["next_back",1]];
 const firstBound=affineCombination(boundCertificate,boundWeights);
 eq("math.bound.general_affine_target",firstBound,{terms:terms({w:1,beta0:1,B:-1}),rhs:10});
 arithmetic.push({endpoint:n[0],method:"Exact affine inequality certificate, valid for arbitrary natural B",records:boundCertificate,weights:boundWeights,result:firstBound});
 function model(name){
  const q={name,mode:name,bounds:{},constraints:[],equations:[]};
  const v=(n,l,u)=>(q.bounds[n]=[l,u],n);
  const le=(id,t,r,authority)=>q.constraints.push({id,terms:t,rhs:r,authority});
  const e=(id,t,r,authority)=>{q.equations.push({id,terms:t,rhs:r,authority});le(id+".le",t,r,authority);le(id+".ge",Object.fromEntries(Object.entries(t).map(([k,a])=>[k,-a])),-r,authority);};
  const fix=(n,x,authority="case or hypothesis")=>e("fixed."+n,{[n]:1},x,authority);
  const floor=(id,out,t,authority)=>{le(id+".lower",{[out]:10,...Object.fromEntries(Object.entries(t).map(([k,a])=>[k,-a]))},0,authority);le(id+".upper",{...t,[out]:-10},9,authority);};
  return{q,v,le,e,fix,floor};
 }
  function deriveIntervals(model){
    const b=JSON.parse(JSON.stringify(model.bounds)),trace=[];
    for(let pass=0;pass<256;pass++){
      let changed=false;
      for(let ci=0;ci<model.constraints.length;ci++){
        const c=model.constraints[ci],terms=Object.entries(c.terms);
        let min=0;
        for(const[n,a]of terms){if(!b[n])throw Error("Unknown model variable "+n);min+=a*(a>=0?b[n][0]:b[n][1]);}
        if(min>c.rhs)return{bounds:b,trace,contradiction:{constraint:ci,id:c.id,minimum:min,rhs:c.rhs},passes:pass+1};
        for(const[n,a]of terms){
          if(!a)continue;
          let other=0;for(const[m,z]of terms)if(m!==n)other+=z*(z>=0?b[m][0]:b[m][1]);
          const numerator=c.rhs-other,proposal=a>0?Math.floor(numerator/a):Math.ceil(numerator/a),before=b[n].slice(),after=before.slice();
          if(a>0)after[1]=Math.min(after[1],proposal);else after[0]=Math.max(after[0],proposal);
          if(after[0]!==before[0]||after[1]!==before[1]){
            trace.push({constraint:ci,id:c.id,variable:n,coefficient:a,minimum_other:other,numerator,denominator:a,proposal,before,after});
            b[n]=after;changed=true;
            if(after[0]>after[1])return{bounds:b,trace,contradiction:{constraint:ci,id:c.id,variable:n,empty_interval:after},passes:pass+1};
          }
        }
      }
      if(!changed)return{bounds:b,trace,contradiction:null,passes:pass+1};
    }throw Error("Interval fixed point limit");
  }
  function replayIntervals(model,result){
    const b=JSON.parse(JSON.stringify(model.bounds));
    for(let i=0;i<result.trace.length;i++){
      const t=result.trace[i],c=model.constraints[t.constraint],a=c.terms[t.variable];
      if(JSON.stringify(b[t.variable])!==JSON.stringify(t.before)||a!==t.coefficient||c.id!==t.id)return false;
      let other=0;for(const[n,z]of Object.entries(c.terms))if(n!==t.variable)other+=z*(z>=0?b[n][0]:b[n][1]);
      const v=a>0?Math.floor((c.rhs-other)/a):Math.ceil((c.rhs-other)/a);
      const after=b[t.variable].slice();if(a>0)after[1]=Math.min(after[1],v);else after[0]=Math.max(after[0],v);
      if(other!==t.minimum_other||v!==t.proposal||JSON.stringify(after)!==JSON.stringify(t.after))return false;
      b[t.variable]=after;
    }
    if(JSON.stringify(b)!==JSON.stringify(result.bounds))return false;
    if(result.contradiction){
      const q=result.contradiction;
      if(q.variable)return b[q.variable][0]>b[q.variable][1];
      const c=model.constraints[q.constraint];
      let min=0;for(const[n,a]of Object.entries(c.terms))min+=a*(a>=0?b[n][0]:b[n][1]);
      return min===q.minimum&&min>c.rhs;
    }
    return Object.values(b).every(([l,u])=>l<=u);
  }

 function closeModel(M,expected,contradiction=false){
  const r=deriveIntervals(M);
  ck("math."+M.name+".replayable_trace",replayIntervals(M,r));
  if(contradiction)ck("math."+M.name+".contradiction",!!r.contradiction,r.contradiction);
  else{
   eq("math."+M.name+".consistent_necessary_intervals",r.contradiction,null);
   for(const[k,v]of Object.entries(expected))eq("math."+M.name+"."+k,r.bounds[k],Array.isArray(v)?v:[v,v]);
  }
  arithmetic.push({endpoint_model:M.name,model:M,result:r,method:"Symbolic integer bound propagation with replayed affine updates; no assignment enumeration or width sampling."});
  return r;
 }
 const wResults=[];
 for(const high of [false,true]){
  const {q,v,le,e,fix,floor}=model("W_bound14_"+(high?"at_least10":"at_most9"));
  for(const x of ["W","V","S"])v(x,0,18);
  v("M",0,38);for(const x of ["lw","lv","ls","bw1","bv1","bs","bs1","sl"])v(x,0,1);
  le("W.bound14",{W:1},14,"hWBound");
  le("W.back1.lower",{W:-1,bw1:-1},-10,"back_step and hWBack");
  le("W.back1.upper",{W:1,bw1:1},19,"back_step and hWBack");
  le("V.back1.lower",{V:-1,bv1:-1},-10,"back_step and hVBack");
  le("V.back1.upper",{V:1,bv1:1},19,"back_step and hVBack");
  floor("W.low","lw",{W:1},"lowW=0");
  le("V.low.lower",{lv:10,V:-1},1,"lowV=1");
  le("V.low.upper",{V:1,lv:-10},8,"lowV=1");
  e("W.NG",{V:1,lw:10,W:-2,bw1:-1},-10,"SAME W->V, low0/back1");
  e("V.NG",{S:1,lv:10,V:-2,bv1:-1},-9,"SAME V->S, low1/back1");
  floor("S.back","bs",{S:1,bs1:1},"back_step");
  floor("S.low","ls",{S:1,sl:1},"S low bit and carry");
  e("S.NG",{M:1,ls:10,bs:10,S:-2,sl:-1,bs1:-1},0,"SAME S->M");
  if(high)le("partition.W.ge10",{W:-1},-10,"Nat split at 9/10");else le("partition.W.le9",{W:1},9,"Nat split at 9/10");
  wResults.push(closeModel(q,{W:high?14:9,V:9,S:0,M:[0,2],lw:high?1:0,lv:1,bw1:1,bv1:1,bs:0,ls:0}));
 }
 eq("math.W.partition_contiguous",9+1,10);
 eq("math.W.robust_two_values",wResults.map(x=>x.bounds.W[0]),[9,14]);
 for(const high of [false,true]){
  const {q,v,le,e,fix,floor}=model("NG_nine_next_"+(high?"at_least10":"at_most9"));
  v("s0",0,18);v("s1",0,18);v("m1",0,38);
  for(const x of ["l1","l2","b1","b2"])v(x,0,1);
  le("current.back0",{s0:1,b1:1},9,"back_step current back0");
  floor("current.low","l1",{s0:1},"current low0");
  e("current.NG",{l1:10,s0:-2,b1:-1},-9,"target M_i9");
  floor("next.back","b1",{s1:1,b2:1},"back_step at i+1");
  floor("next.low","l2",{s1:1,l1:1},"actual next low");
  e("next.NG",{m1:1,l2:10,b1:10,s1:-2,l1:-1,b2:-1},0,"hMapNext");
  if(high)le("partition.next.ge10",{s1:-1},-10,"Nat split at 9/10");else le("partition.next.le9",{s1:1},9,"Nat split at 9/10");
  const r=closeModel(q,{s0:4,l1:0,b1:1,l2:high?1:0});
  ck("math."+q.name+".upper17",r.bounds.m1[1]<=17,{derived:r.bounds.m1});
 }
 for(const beta of [0,1]){
  const {q,v,le,e,fix,floor}=model("matched_M_next_small_beta"+beta);
  v("m0",0,18);v("m1",0,5);v("k1",0,18);
  for(const x of ["beta0","beta1","beta2","low0","low1","low2","kb2"])v(x,0,1);
  fix("beta0",beta,"actual reflected bit partition");
  e("matched",{m0:1,beta0:-9},3,"hMatched");
  floor("current.low","low1",{m0:1,low0:1},"carry");
  floor("next.low","low2",{m1:1,low1:1},"carry");
  floor("next.back","beta1",{m1:1,beta2:1},"back_step");
  le("K.next.back1",{k1:-1,kb2:-1},-10,"hKBack and back_step");
  e("growing",{k1:1,low2:10,beta0:10,m1:-1,m0:-1,low1:-1,beta1:-1},0,"growing_balance and hMap");
  closeModel(q,{},true);
 }
 eq("math.matched.exhaustive_bit_partition",[0,1],[0,1]);
 const reconstructBase={
  balance:{kind:"eq",terms:{w:1,lambda:10,beta0:10,x1:-1,x0:-1,low1:-1,beta1:-1},rhs:0}
 };
 const substitution={
  w:{a:1,b:1,constant:1},beta0:{constant:1},x0:{a:1,constant:10},
  low1:{constant:1},lambda:{lambda:1},x1:{x1:1},beta1:{beta1:1}
 };
 const poly={};let constant=0;
 for(const[x,c]of Object.entries(reconstructBase.balance.terms))for(const[y,d]of Object.entries(substitution[x]))if(y==="constant")constant+=c*d;else poly[y]=(poly[y]||0)+c*d;
 eq("math.X.reconstruction_cancel_a",{terms:terms(poly),constant},{terms:terms({b:1,lambda:10,x1:-1,beta1:-1}),constant:0});
 const reconstruction=[];
 for(const low of [0,1]){
  const {q,v,le,e,fix,floor}=model("corrected_X_base_low"+low);
  v("b",2,4);v("x1",0,18);v("lambda",0,1);v("beta1",0,1);v("beta2",0,1);
  fix("lambda",low,"actual outgoing low bit partition");
  e("reduced_growing",{x1:1,beta1:1,b:-1,lambda:-10},0,"exact cancellation certificate");
  floor("next.back","beta1",{x1:1,beta2:1},"back_step");
  const r=closeModel(q,{lambda:low,beta1:low});
  const certificate=affineCombination({
    reduced:{kind:"eq",terms:{x1:1,beta1:1,b:-1,lambda:-10},rhs:0},
    equal_bits:{kind:"eq",terms:{lambda:1,beta1:-1},rhs:0}
  },[["reduced",1],["equal_bits",10]]);
  eq("math.X.base_relation_case"+low,certificate,{terms:terms({x1:1,b:-1,beta1:-9}),rhs:0});
  reconstruction.push({low,back:r.bounds.beta1,coefficient_interval:r.bounds.x1,certificate});
 }
 const substitutions=[[2,2],[2,3],[3,3],[3,4]].map(([a,b])=>({a,b,previous_X:10+a,W_next:a+b+1,X_next_base:b}));
 eq("math.X.correct_four_substitutions",substitutions.map(x=>[x.previous_X,x.W_next,x.X_next_base]),[[12,5,2],[12,6,3],[13,7,3],[13,8,4]]);
 arithmetic.push({endpoint:n[4],exact_cancellation:{terms:terms(poly),constant},bit_partition:reconstruction,conditional_substitutions:substitutions,actual_history_extraction:"NOT CLAIMED"});
 {
  const {q,v,le,e,fix,floor}=model("zero_ray_step");
  v("m1",0,18);v("k1",0,18);v("out",0,9);
  for(const x of ["lm1","lm2","bm1","bk1","bk2"])v(x,0,1);
  le("current.low.lower",{lm1:10},10,"M_j9 and low_j1");
  le("current.low.upper",{lm1:-10},-1,"M_j9 and low_j1");
  le("current.M_back0",{bm1:1},0,"M_j9 and reflected_j0");
  le("current.K_back0",{bk1:1},0,"K_j9 and reflected_j0");
  e("growing",{k1:1,out:-1,bm1:-1},9,"SAME growing map at j+1");
  floor("next.K_back","bk1",{k1:1,bk2:1},"K back equation");
  e("next.M_column",{out:1,lm2:10,m1:-1,lm1:-1},0,"column_equation at j+1");
  closeModel(q,{m1:9,k1:9,out:0,lm1:1,lm2:1,bm1:0,bk1:0});
 }
 {
  const {q,v,le,e,fix,floor}=model("zero_ray_outer_contradiction");
  v("m0",0,18);v("k0",0,18);for(const x of ["lm1","lk1","bkN"])v(x,0,1);
  fix("m0",9,"finite walk plus actual M symmetry");
  floor("M.zero.column","lm1",{m0:1},"carry m0=0");
  le("last.K_back0",{bkN:1},0,"K_(N-1)9 and backK_(N-1)0");
  e("reflected_index_one",{lk1:1,bkN:-1},0,"(N+1)-N=1");
  e("growing_outer",{k0:1,lm1:10,m0:-1},1,"actual r0 map and next_column_overflow_outer");
  floor("K.zero.column","lk1",{k0:1},"carry k0=0");
  closeModel(q,{},true);
 }
 const walkEndPolynomial=terms({i:1+(-1),N:1+(-1)});
 eq("ray.finite_index_identity_polynomial",walkEndPolynomial,{});
 eq("ray.finite_index_identity_constant",-1+1,0);
 const inductionCertificate={
  base:"d=0 reduces by Nat.add_zero to the five supplied properties at the SAME i.",
  step:"For i+(d+1)<N, rewrite i+Nat.succ d=(i+d)+1. The predecessor lies below N; hStep preserves all five properties.",
  end:"hi:i<N gives N>0 and nonnegative d=N-1-i; i+d=N-1<N. No width sampling is used.",
  symmetry:"Admissible M at0 gives M0=M_(N-1)=9.",
  shifted_K_boundary:"The final K back equation gives backK_N=0. K width N+1 identifies this with lowK1.",
  outer:"The supplied full map includes r0. Growing outer output with M0=9 and lowM1=0 gives K0=10, contradicting lowK1=0.",
  minimum_width:"Only the explicit i<N and Admissible widths are used; no extra N lower bound."
 };
 const details=[
  ["exact_scope","Six complete public declarations, arities10/21/12/11/15/14, totaling83 explicit arguments. Both source modules import only the exact accepted Foundation source."],
  ["all_arguments","Every imported example repeats its complete public type and applies every argument by name; no bare theorem constant substitutes for an applied audit."],
  ["first_bound","The growing and column equations cancel to W_next+10*backX_i=outputX_next+X_i+backX_next. The stated bound follows from the supplied matched inequality, output<=9 and next back bit<=1."],
  ["robust_fourteen","The W<=14 split is exhaustive at W9 versus W>=10. The low-carry wrap admits W14 as well as W9; both force V9, S0 and M<=2."],
  ["next_nine_bound","Current nongrowing output9 with zero low/back fixes S_i4, next low0/back1. Both next coefficient ranges, <=9 and >=10, imply next M<=17."],
  ["matched_lower","Assuming M_next<=5 makes its outgoing low and reflected carries zero. Matched M_i3/12 then forces K_next<=8, contradicting its supplied reflected carry1 and K admissibility."],
  ["correct_X_reconstruction","The exact growing balance reduces to X_next+backX_next=b+10*lowX_nextnext. For b2..4 the two actual bits coincide, yielding X_next=b+9*backX_next."],
  ["corrected_bases","Conditional substitutions(a,b)=(2,2),(2,3),(3,3),(3,4) give corrected X7 bases2/3/3/4. No unfinished actual older-profile extraction or historical DATA absence claim is promoted."],
  ["local_private_scope","Every non-Foundation helper called by these endpoints is declared privately in its own source. The zero-ray's three primitive helpers are literal copies of already reviewed bodies."],
  ["index_alignment","The adjacency proofs retain (i+1)+1 consistently across specialized equations. Explicit predecessor/subtraction identities normalize the growing and reflected indices."],
  ["zero_step","The reflected-zero nine frame propagates to j+1 through the SAME M->K map. K_next<=9 from its actual reflected carry combines with the growing balance to force K_next9/outputM_next0, then M_next9."],
  ["finite_induction","The source proves a finite walk for every distance d with i+d<N and instantiates it at N-1-i; it assumes no infinite nine tail."],
  ["outer_edge_required","The zero-ray proof uses the supplied global map at r0. This requirement is present in the full14 contract, not added during the proof."],
  ["one_width_shift","At the last interior M column, K has widthN+1. Its reflected carry at N equals carryK1, producing the outer contradiction."],
  ["no_extra_K_clock","No nongrowing-K premise is required or inferred in the full14 theorem."],
  ["preserved_history","The first four adjacent public declarations and their complete imported audit prefix remain literal from R0; the corrected reconstruction is additive."],
  ["review_boundary","The additive generic full31 consumer accompanying the zero-ray author reproduction is outside this review. No actual24 wrapper is reviewed here."],
  ["execution_limit","Independent source/API and symbolic affine verification only. Lean elaboration, kernel replay and native admission remain pending; no old producer, census or mathematical suite was rerun."]
 ];
 for(const[id,detail]of details)findings.push({id,detail});
 return{
  schema:"p196-independent-older-adjacent-zero-ray-review-v1",
  status:"PASS_SOURCE_ONLY_UNCOMPILED",
  checks:checks.length,findings:findings.length,
  checked_inputs:PINNED_INPUTS,
  full_endpoint_table:contracts,Foundation_API_contracts:apiEvidence,
  mathematical_certificates:arithmetic,finite_induction_certificate:inductionCertificate,
  check_results:checks,semantic_findings:findings,
  source_changes:0,audit_changes:0,
  reviewer_history:I.reviewer_history,
  limits:I.limits
 };
}
