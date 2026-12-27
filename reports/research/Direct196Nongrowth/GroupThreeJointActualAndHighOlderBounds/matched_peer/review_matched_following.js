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
  "source": {
    "bytes": 14725,
    "sha256": "6e8808d3ac1e852352f6777fb44a6ee41ec533067bb643ebb02ab67a94bbbd27",
    "git_blob": "0e41f3f2581a9eed014068b846087b004d6f0330"
  },
  "audit": {
    "bytes": 3242,
    "sha256": "1deedb2e95b40b0d35f7b7d5ce6d2892a4a794530c2f0f790222008adb7380f5",
    "git_blob": "147f9d2deab8d1b5c77cc058bef50a7fa142dbf5"
  },
  "metadata": {
    "bytes": 6767,
    "sha256": "656c11cc3760931d44ee7d13fd5ef240786c9aa1bd6d20b42b0cb3b68a8f1024",
    "git_blob": "aedf3aa05f8b535be0e793083590e2e63867370f"
  },
  "packet": {
    "bytes": 12488,
    "sha256": "0098253b4e5c7c032432ded4781ca0807cfe4d1dbc4ea103776af4def9f4f51c",
    "git_blob": "81595b84f897c0df8ce8f5be280646bbd9c9649e"
  },
  "authorRepro": {
    "bytes": 3723,
    "sha256": "3b2f0a814a75b24218d8737edff9652a5a8b464fcdd6a7a9c64832f8ea231d96",
    "git_blob": "901c9dd5739a47ac0a9f8c904c078debbd9fb607"
  },
  "provenance": {
    "bytes": 6028,
    "sha256": "12e88307d4583c5f04a110205aef7d3a7d9df823bed5fadb9da0ae853a553c7a",
    "git_blob": "1dff19c509a84bc93228eef7b80139bfa452bc54"
  },
  "pointRepro": {
    "bytes": 4108,
    "sha256": "295f2d19d5df1c3de24297de7a64dc3f861c97a97a2bbf342d6dd4bb5bdd65da",
    "git_blob": "4749347ea8fecde43244b3482869135b91f7e423"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "helperSource": {
    "bytes": 25718,
    "sha256": "3f68ac98c47a2a41cf0e9e7cb153cd744a8216dee7e840c4733e2dffc92e4f9e",
    "git_blob": "60a36d598cb38e1036cb4195067e540a844eaff5"
  },
  "pointSource": {
    "bytes": 26719,
    "sha256": "dfef9c2bed0f13918c12350f415c1999dd6d0db6aeddecd5d1fa72617d1673cf",
    "git_blob": "48c48de8360b63c64a33071cc3f00429ff2d8277"
  },
  "pointAudit": {
    "bytes": 4670,
    "sha256": "5a1774ea9b8fd81e6768efb3823461006c1e6cab50003522d43290f3e56a6c61",
    "git_blob": "7b4c149f64db67d147e30af3ced52464c896a5f1"
  },
  "pointMetadata": {
    "bytes": 8234,
    "sha256": "b0acb17a1f89e5dc766d65e424543ced7a6e6e87cd4c89c754d10b7d2716f6c7",
    "git_blob": "c8190cbcf73979a1b8ffcf6bd26d628e41c4f341"
  }
};

function reviewMatchedFollowing(input){
 const raw=k=>input.files[k].raw,norm=s=>s.replace(/\s+/g,""),checks=[],findings=[],contracts=[],evidence={};
 function ck(id,b,d){if(!b)throw Error("REVIEW_FAILED "+id+(d?" "+JSON.stringify(d):""));checks.push({id,status:"PASS"});}
 function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});}
 function has(id,s,t){ck(id,norm(s).includes(norm(t)),t);}
 const dec=(s,n)=>H.block(s,n),sig=(s,n)=>H.signature(s,n),psig=(s,n)=>{let t=dec(s,n).replace(/^private /,"");if(!/:=\s*by\b/.test(t)){const at=t.lastIndexOf(":=");if(at<0)throw Error("Missing proof delimiter "+n);t=t.slice(0,at)+":= by\n exact "+t.slice(at+2);}return H.signature(t,n);};
 function conjs(t,n){const r=[];for(let i=0;i<n-1;i++){const p=X.split(t,"∧");r.push(X.strip(p[0]));t=p[1];}r.push(X.strip(t));return r;}
 for(const[k,p]of Object.entries(PINNED_INPUTS)){eq("input."+k,U.pin(raw(k)),p);eq("descriptor."+k,input.files[k].pin,p);}
 const s=raw("source"),a=raw("audit"),meta=JSON.parse(raw("metadata")),prov=JSON.parse(raw("provenance")),point=raw("pointSource"),foundation=raw("foundation");
 eq("current.source",U.pin(s).git_blob,"0e41f3f2581a9eed014068b846087b004d6f0330");eq("current.audit",U.pin(a).git_blob,"147f9d2deab8d1b5c77cc058bef50a7fa142dbf5");
 eq("exact.foundation",U.pin(foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
 eq("exact.point",U.pin(point).git_blob,"48c48de8360b63c64a33071cc3f00429ff2d8277");
 eq("exact.peer667",U.pin(raw("pointRepro")).git_blob,"4749347ea8fecde43244b3482869135b91f7e423");
 eq("imports",[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.GroupThreeCutEightFourFollowing"]);
 has("all.scopes",s,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
 has("autoImplicit.false",s,"set_option autoImplicit false");has("async.false",s,"set_option Elab.async false");
 ck("no.untrusted.proof",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(s));
 const helpers=["ng_emission","low_bounds","back_bounds","ng_relation","low_bit","back_bit","growth_identity"];
 for(const n of helpers){eq("helper.literal."+n,dec(s,n),dec(raw("helperSource"),n));eq("helper.point.literal."+n,dec(s,n),dec(point,n));}
 eq("helper.origin",U.pin(raw("helperSource")).git_blob,"60a36d598cb38e1036cb4195067e540a844eaff5");
 eq("public.inventory",[...s.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),["matched_fourth_following_impossible","matched_fifth_following_tightens_bounds"]);
 const examples=a.split(/(?=^example\b)/m).slice(1),zs=[];
 eq("audit.examples",examples.length,2);eq("metadata.endpoints",meta.endpoints.length,2);
 for(let i=0;i<2;i++){
  const e=meta.endpoints[i],z=sig(s,e.name),bs=H.binders(z.header,e.name),example=examples[i].slice(0,examples[i].indexOf("#check")).trim(),at=example.lastIndexOf(":="),az=H.signature(example.slice(0,at)+":= by\n exact "+example.slice(at+2),"",true);
  eq("arity."+i,bs.length,[29,28][i]);eq("metadata.arity."+i,e.argument_count,[29,28][i]);eq("argument.names."+i,bs.map(b=>b.name),e.arguments);
  eq("metadata.type."+i,norm(z.type),norm(e.complete_type));eq("metadata.audit.type."+i,norm(z.type),norm(e.expanded_audit_type));
  eq("audit.domain."+i,norm(az.binders),norm(z.binders));eq("audit.result."+i,norm(az.result),norm(z.result));
  eq("audit.complete.application."+i,norm(example.slice(at+2)),norm("@"+e.fully_qualified_name+" "+bs.map(b=>b.name).join(" ")));
  has("audit.check.name."+i,examples[i],"#check @"+e.fully_qualified_name);has("audit.axioms.name."+i,examples[i],"#print axioms "+e.fully_qualified_name);
  contracts.push({name:e.fully_qualified_name,argument_count:bs.length,arguments:bs,complete_header:z.header.trim(),complete_audit:examples[i].trim()});zs.push(z);
 }
 const args0=H.binders(zs[0].header,meta.endpoints[0].name),args1=H.binders(zs[1].header,meta.endpoints[1].name);
 eq("shared.domain.first26",args0.slice(0,26),args1.slice(0,26));
 const expected={
 hRoom:"i+1<N",hMGrow:"carry m N=1",hKNG:"carry k (N+1)=0",hJNG:"carry j (N+1)=0",hCNG:"carry c (N+1)=0",hBNG:"carry b (N+1)=0",
 hMKNext:"nextColumns m N (i+1)=k (i+1)",
 hKJ:"∀ r, r<N+1 → nextColumns k (N+1) r=j r",hJC:"∀ r, r<N+1 → nextColumns j (N+1) r=c r",hCB:"∀ r, r<N+1 → nextColumns c (N+1) r=b r",
 hBF:"nextColumns b (N+1) i=f i",
 hLow:"carry k i=0 ∧ carry j i=1 ∧ carry c i=0 ∧ carry b i=1",
 hBack:"backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=1 ∧ backCarry c (N+1) i=0 ∧ backCarry b (N+1) i=0",
 hMatched:"m i=k i+9*backCarry m N i"
 };
 for(const[n,t]of Object.entries(expected))for(let i=0;i<2;i++)eq("domain."+i+"."+n,norm([args0,args1][i].find(x=>x.name===n).type),norm(t));
 eq("fourth.excluded.explicit",norm(args0.find(x=>x.name==="hExcluded").type),norm("f i≠1 ∧ f i≠3 ∧ f i≠4"));
 eq("fourth.result",zs[0].result,"False");
 const p=sig(point,"physical_fourth_following_unique_ports"),pointFields=conjs(p.result,12);
 eq("point.arity",H.binders(p.header,"physical_fourth_following_unique_ports").length,24);
 eq("point.complete.values",pointFields.map(norm),["j i=9","c i=0","b i=0","f i=2","carry k (i+1)=0","carry j (i+1)=1","carry c (i+1)=0","carry b (i+1)=0","backCarry k L (i+1)=1","backCarry j L (i+1)=1","backCarry c L (i+1)=0","backCarry b L (i+1)=1"].map(norm));
 const four=dec(s,"matched_fourth_following_impossible"),five=dec(s,"matched_fifth_following_tightens_bounds");
 const pointArgs="k j c b f (N+1) i hk hj hc hb (by omega) hKNG hJNG hCNG hBNG (hKJ i (by omega)) (hJC i (by omega)) (hCB i (by omega)) hBF hLow hBack hKFour hExcluded";
 has("point.actual.application",four,"GroupThreeCutEightFourFollowing.physical_fourth_following_unique_ports "+pointArgs);
 eq("point.actual.all24",H.words(pointArgs).length,24);
 for(const[n,ret]of [["physical_following_high_frame_lower_fifteen","15≤k i"],["physical_zero_back_frame_initial_zero","k i=0"],["physical_three_high_back_frame_lower_seventeen","17≤k i"],["matched_four_growth_next_upper_fourteen","k (i+1)≤14"],["matched_five_growth_next_range","4≤k (i+1) ∧ k (i+1)≤15 ∧ k (i+1)+backCarry m N i≤15"]])eq("private.result."+n,norm(psig(s,n).result),norm(ret));
 const high15=dec(s,"physical_following_high_frame_lower_fifteen"),zero=dec(s,"physical_zero_back_frame_initial_zero"),high17=dec(s,"physical_three_high_back_frame_lower_seventeen");
 for(const[n,block,chain]of [
 ["lower15",high15,["9≤b i","c i≤9","carry c (i+1)=0","4≤c i","9≤j i","carry j (i+1)=1","11≤j i","carry k (i+1)=1"]],
 ["zero",zero,["carry k (i+1)=0","carry c (i+1)=0","b i≤9","c i≤4","carry j (i+1)=0"]],
 ["lower17",high17,["9≤c i","9≤j i","carry j (i+1)=1","14≤j i","carry k (i+1)=1"]]
 ])for(let i=0;i<chain.length;i++)has(n+".analytic.step."+i,block,chain[i]);
 // Pure interval inequalities establish the three frame lemmas.
 eq("lower15.C.lower",Math.ceil((9-1)/2),4);
 eq("lower15.J.lower",Math.ceil((4+20-1-1)/2),11);
 ck("lower15.Knext0.contradiction",2*9+1-10<11);
 eq("lower15.K.lower",Math.ceil((11+20-1)/2),15);
 eq("lower17.J.lower",Math.ceil((9+20-1-1)/2),14);
 ck("lower17.Knext0.contradiction",2*9+1-10<14);
 eq("lower17.K.lower",Math.ceil((14+20-1)/2),17);
 eq("zero.C.upper",Math.floor(9/2),4);
 ck("zero.Jnext1.contradiction",2*9+1-10>4);
 eq("zero.J.upper",Math.floor((4-1)/2),1);eq("zero.K.upper",Math.floor(1/2),0);
 evidence.frame_interval_proofs={
 lower15:"Back B=1 implies B>=9. Back C=0 and low C=0 imply C<=9 and low Cnext=0. B=2C+nextbackC gives C>=4. Back J=1 implies J>=9 and low Jnext=1; C+20=2J+1+nextbackJ gives J>=11. Low Knext=0 would force K<=9 and J<=9, contradiction. Then J+20=2K+nextbackK forces K>=15.",
 lower17:"Back C=1 gives C>=9. Back J=1 gives J>=9 and next low J=1; C+20=2J+1+nextbackJ gives J>=14. The same K equation gives K>=17.",
 zero:"All current back bits zero bound K,J,C,B by9. Low Cnext=0 and B<=9 imply C<=4. Next low J=1 would imply J>=9 and C>=9, contradiction. Therefore C=2J+1+nextbackJ and J<=1. Low Knext=0 and J=2K+nextbackK imply K=0."};

 const growth4=dec(s,"matched_four_growth_next_upper_fourteen"),growth5=dec(s,"matched_five_growth_next_range");
 for(const [n,block,base] of [["four",growth4,4],["five",growth5,5]]){
  has("growth."+n+".same.index",block,"have hPrev : (i+1)-1=i := by omega");
  has("growth."+n+".actual.identity",block,"growth_identity m N (i+1) hm hGrow (by omega) hRoom");
  has("growth."+n+".rewrite.before.atoms",block,"rw [hPrev] at he");
  has("growth."+n+".literal.back.atoms",block,"change nextColumns m N (i+1)+10*backCarry m N i= output m (i+1)+m i+backCarry m N (i+1) at he");
  has("growth."+n+".actual.MK",block,"rw [hMK] at he");
  eq("growth."+n+".matched.domain",norm(H.binders(psig(s,n==="four"?"matched_four_growth_next_upper_fourteen":"matched_five_growth_next_range").header,n==="four"?"matched_four_growth_next_upper_fourteen":"matched_five_growth_next_range").find(b=>b.name==="hMatched").type),norm("m i="+base+"+9*backCarry m N i"));
  eq("growth."+n+".beta.coefficient",10-9,1);
  eq("growth."+n+".upper",9+base+1,base+10);
 }
 eq("growth.five.lower",0+5+0-1,4);
 evidence.matched_growth="The retained actual M->K equation at i+1 gives Knext+beta=outputMnext+base+nextbackM. Output lies in [0,9], beta and nextbackM in [0,1]. Base4 yields Knext<=14. Base5 yields 4<=Knext and Knext+beta<=15. Both current beta values remain allowed until the conditional F=18 conclusion.";
 const applicationChecks=[
 ["four.lower15",four,"physical_following_high_frame_lower_fifteen",
  "k j c b (N+1) (i+1) hk hj hc hb (by omega) hKNG hJNG hCNG (hKJ (i+1) (by omega)) (hJC (i+1) (by omega)) (hCB (i+1) (by omega)) ⟨hKLNext,hJLNext,hCLNext,hBLNext⟩ ⟨hKBNext,hJBNext,hCBNext,hBBNext⟩"],
 ["four.upper14",four,"matched_four_growth_next_upper_fourteen","m k N i hm hMGrow hRoom hMKNext hMBase"],
 ["five.matched.range",five,"matched_five_growth_next_range","m k N i hm hMGrow hRoom hMKNext hMBase"],
 ["five.exclude.B9",five,"physical_three_high_back_frame_lower_seventeen",
  "k j c (N+1) (i+1) hk hj hc (by omega) hKNG hJNG (hKJ (i+1) (by omega)) (hJC (i+1) (by omega)) ⟨hKNext,hJNext⟩ ⟨hKOne,hJOne,hCOne⟩"],
 ["five.exclude.B2.back0",five,"physical_zero_back_frame_initial_zero",
  "k j c b (N+1) (i+1) hk hj hc hb (by omega) hKNG hJNG hCNG (hKJ (i+1) (by omega)) (hJC (i+1) (by omega)) (hCB (i+1) (by omega)) ⟨hKNext,hJNext,hCNext,hBNext⟩ ⟨hKZero,hJZero,hCZero,hBZero⟩"],
 ["five.F18.lower15",five,"physical_following_high_frame_lower_fifteen",
  "k j c b (N+1) (i+1) hk hj hc hb (by omega) hKNG hJNG hCNG (hKJ (i+1) (by omega)) (hJC (i+1) (by omega)) (hCB (i+1) (by omega)) ⟨hKNext,hJNext,hCNext,hBNext⟩ ⟨hKOne,hJOne,hCZero,hBOne⟩"]
 ];
 for(const [id,block,n,args] of applicationChecks){
  has(id+".literal.call",block,n+" "+args);
  eq(id+".complete.arity",H.words(args).length,H.binders(psig(s,n).header,n).length);
 }
 for(const [n,room] of [["physical_following_high_frame_lower_fifteen","i<L"],["physical_zero_back_frame_initial_zero","i<L"],["physical_three_high_back_frame_lower_seventeen","i<L"],["matched_four_growth_next_upper_fourteen","i+1<N"],["matched_five_growth_next_range","i+1<N"]]){
  eq("helper.room."+n,norm(H.binders(psig(s,n).header,n).find(b=>b.name==="hRoom").type),norm(room));
 }
 // Integer implication certificates, independent of the author's scalar program.
 evidence.room_transport={premise:"i+1<N",needed:["i<N+1","i+1<N+1","i+2<=N+1","0<i+1"],reason:"Integer addition preserves strict order; all source point calls use i or i+1. M growth uses the stronger original i+1<N directly."};
 has("four.matched.rewrite",four,"have hMBase := hMatched rw [hKFour] at hMBase");
 has("five.matched.rewrite",five,"have hMBase := hMatched rw [hKFive] at hMBase");
 ck("four.inconsistent.next.interval",15>14);
 const fields=conjs(zs[1].result,12),expectedFields=[
 "2≤b i","b i≤8","f i=2*b i+1+backCarry b (N+1) (i+1)","6≤f i","f i≤18","carry b (i+1)=0",
 "(b i=2 → backCarry b (N+1) (i+1)=1)","4≤k (i+1)","k (i+1)≤15","k (i+1)+backCarry m N i≤15",
 "(f i=18 → m i=5 ∧ backCarry m N i=0 ∧ k (i+1)=15)",
 "(f i≠10 ∧ f i≠12 ∧ f i≠13 → f i=6 ∨ f i=7 ∨ f i=8 ∨ f i=9 ∨ f i=11 ∨ f i=14 ∨ f i=15 ∨ f i=16 ∨ f i=17 ∨ f i=18)"
 ];
 eq("five.all12.conclusions",fields.map(x=>norm(X.strip(x))),expectedFields.map(x=>norm(X.strip(x))));
 const fiveSteps=[
 "have hKNext : carry k (i+1)=0 := by omega",
 "have hJValue : j i=10+backCarry k (N+1) (i+1) := by omega",
 "have hJNext : carry j (i+1)=1 := by omega",
 "have hCValue : c i=1+2*backCarry k (N+1) (i+1)+backCarry j (N+1) (i+1) := by omega",
 "have hCNext : carry c (i+1)=0 := by omega",
 "have hBValue : b i=2*c i+backCarry c (N+1) (i+1) := by omega",
 "have hBRange : 2≤b i ∧ b i≤9 := by omega",
 "have hBUpper : b i≤8 := by omega",
 "have hBNext : carry b (i+1)=0 := by omega",
 "have hFEquation : f i=2*b i+1+backCarry b (N+1) (i+1) := by omega",
 "have hFLower : 6≤f i := by",
 "have hFUpper : f i≤18 := by omega",
 "have hMZero : backCarry m N i=0 := by omega"
 ];
 fiveSteps.forEach((t,i)=>has("five.chain."+i,five,t));
 // The three reflected bits give B=2+4*kappa+2*lambda+mu.
 const affine={constant:2,kappa:4,lambda:2,mu:1};
 eq("five.affine.B.minimum",affine.constant,2);
 eq("five.affine.B.maximum",Object.values(affine).reduce((a,b)=>a+b,0),9);
 eq("five.B9.maximum.requires.allones",9-2,4+2+1);
 ck("five.B9.kappa0.cannot",2+0+2+1<9);
 ck("five.B9.lambda0.cannot",2+4+0+1<9);
 ck("five.B9.mu0.cannot",2+4+2+0<9);
 ck("five.B2.kappa1.cannot",2+4>2);ck("five.B2.lambda1.cannot",2+2>2);ck("five.B2.mu1.cannot",2+1>2);
 ck("five.B8.kappa0.cannot",2+2+1<8);ck("five.B8.lambda0.cannot",2+4+1<8);
 eq("five.B8.mu0.required",8-(2+4+2),0);
 ck("five.B9.next.interval.contradiction",17>15);
 ck("five.B2.nu0.next.interval.contradiction",0<4);
 eq("five.F.minimum.at.B2",2*2+1+1,6);
 ck("five.F.minimum.at.Bgt2",2*3+1+0>=6);
 eq("five.F.maximum",2*8+1+1,18);
 ck("five.F18.Bbelow8.cannot",2*7+1+1<18);
 eq("five.F18.nu.must.one",18-(2*8+1),1);
 ck("five.F18.beta1.cannot",15+1>15);
 eq("five.F18.M.base",5+9*0,5);
 const residual=Array.from({length:13},(_,i)=>6+i).filter(x=>![10,12,13].includes(x));
 eq("five.final.conditional.residue.list",residual,[6,7,8,9,11,14,15,16,17,18]);
 has("five.full.tuple.order",five,"refine ⟨hBRange.1,hBUpper,hFEquation,hFLower,hFUpper,hBNext,hTwoBit, hMRange.1,hMRange.2.1,hMRange.2.2,hEighteen,?_⟩");
 has("five.exclusions.only.at.end",five,"intro hExcluded omega");
 ck("five.no.excluded.public.premise",!args1.some(b=>b.name==="hExcluded"));
 ck("five.no.public.Mbit.selection",!args1.some(b=>/^backCarry m N i\s*=/.test(b.type)));
 eq("new.private.inventory",[...s.matchAll(/^private (?:theorem|def) (\w+)/gm)].map(m=>m[1]),[...helpers,"physical_following_high_frame_lower_fifteen","matched_four_growth_next_upper_fourteen","physical_zero_back_frame_initial_zero","physical_three_high_back_frame_lower_seventeen","matched_five_growth_next_range"]);
 for(const n of ["column_equation","output_bounded","back_column_equation","carry_bounded","next_column_overflow_interior"]){
  ck("foundation.public."+n,new RegExp("^(?:theorem|def) "+n+"\\b","m").test(foundation));
 }
 eq("packet.status",JSON.parse(raw("packet")).status,"SOURCE_ONLY_UNCOMPILED");
 eq("metadata.status",meta.status,"SOURCE_ONLY_UNCOMPILED");
 evidence.fifth_affine_proof={symbols:{kappa:"backK(i+1)",lambda:"backJ(i+1)",mu:"backC(i+1)",nu:"backB(i+1)",beta:"backM(i)"},
 formulas:["J=10+kappa","C=1+2*kappa+lambda","B=2+4*kappa+2*lambda+mu","F=2*B+1+nu"],
 bounds:["B9 forces kappa=lambda=mu=1; nextK>=17 contradicts nextK<=15.","B2 forces kappa=lambda=mu=0; nu0 would force nextK0, contradicting nextK>=4.","Thus 2<=B<=8 and B2 implies nu1; hence6<=F<=18.","F18 forces B8,nu1,kappa=lambda=1,mu0. The next frame forces nextK>=15, and matched range forces nextK15,beta0,M5."]};
 evidence.private_contracts=[...s.matchAll(/^private theorem (\w+)/gm)].map(m=>({name:m[1],complete_header:psig(s,m[1]).header,complete_result:psig(s,m[1]).result}));
 evidence.reused_prior_review={report:"02149662f1611f58beab14b0acf6c675e2bf2846",reproduction:U.pin(raw("pointRepro")),status:"667 checks + 20 findings reused by exact source identity; no old review or author producer replay"};
 findings.push(
  {id:"scope",text:"Only the new full29 and full28 generic matched-continuation source and imported audits are reviewed. No actual24 attachment or native acceptance is asserted."},
  {id:"point_reuse",text:"The exact reviewed full24 K4 point supplier is reused with all actual arguments; its complete twelve correlated fields supply the next frame."},
  {id:"actual_next_edge",text:"The next SAME M-to-K transition is an explicit hypothesis, not inferred from an unbound clock or a point at another index."},
  {id:"widths",text:"M has widthN; K/J/C/B have widthN+1. Original room i+1<N is sufficient for every current and next point application."},
  {id:"growth_identity",text:"Both matched growth helpers explicitly rewrite (i+1)-1=i and change the backCarry atoms before arithmetic."},
  {id:"K4",text:"K4 produces nextK>=15 from the retained NG frame and nextK<=14 from the actual matched M edge; the conditional branch is impossible."},
  {id:"K5_current",text:"The current K5 row gives the exact affine J/C/B formulas, with all three reflected carry bits retained."},
  {id:"B9",text:"B9 forces the three next reflected bits high and nextK>=17, contradicting the matched-five next upper15."},
  {id:"B2",text:"B2 with next reflected B bit zero forces nextK0, contradicting the matched-five lower4."},
  {id:"B_F_bounds",text:"The resulting public bounds are B2..8 and F6..18, with F=2B+1+nextbackB and B2 requiring nextbackB1."},
  {id:"F18",text:"F18 alone forces the high next frame, nextK15, current backM0 and M5. No unconditional M-phase exclusion is claimed."},
  {id:"remaining_F",text:"The final explicit F list remains under its stated exclusions F!=10,12,13; those exclusions are not new caller hypotheses."},
  {id:"private_visibility",text:"Every invoked private helper is local or copied literally into this source; the imported point endpoint is public."},
  {id:"audit_application",text:"Both imported examples repeat the complete statement and explicitly apply all29 or28 binders."},
  {id:"native_boundary",text:"No Lean compiler, kernel replay, native process, provider-original intake, ref change or historical proof suite was executed."},
  {id:"independent_method",text:"Independent interval inequalities and affine endpoint reasoning check the new implications. No author's scalar enumeration, builder or prior point suite was rerun."}
 );
 return {schema:"p196-independent-matched-following-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",review_scope:"new generic full29/full28; exact prior point review reused",counts:{checks:checks.length,findings:findings.length},candidate:{source:U.pin(s),audit:U.pin(a),metadata:U.pin(raw("metadata")),packet:U.pin(raw("packet"))},input_pins:PINNED_INPUTS,checks,findings,complete_public_contracts:contracts,evidence,execution_limits:{native:0,host:0,provider_original_intake:0,ref_mutations:0,author_builder_runs:0,prior_suite_runs:0},reviewer_corrections:input.reviewer_history||[]};
}
