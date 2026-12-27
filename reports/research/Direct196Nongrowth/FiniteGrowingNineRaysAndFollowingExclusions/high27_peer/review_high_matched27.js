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
    "bytes": 16080,
    "sha256": "d445861ccfe2afb2496d3fc9d93c074c6caeeb0cd9f3e0cbef1ffa208afd93fb",
    "git_blob": "a3064cbc439725be8601bd4925090e40067cc930"
  },
  "audit": {
    "bytes": 1810,
    "sha256": "05a838d918225d1a10f507784da05090025573b7e32021dc9aa54d2b065e2221",
    "git_blob": "56959c024a3e9ea28725111c0801b70bcda1ad3d"
  },
  "packet": {
    "bytes": 8356,
    "sha256": "b39fcb8c1dca8d41e0ea5802b5b509afcea9fd4a1b068ded2b602a5453542342",
    "git_blob": "8e33b923dd284a0d0e69c1d4e6be357ef79b5757"
  },
  "repro": {
    "bytes": 5364,
    "sha256": "7b9fa6809adc3d5fea6d0554036cbbceb0193b583b6f6d2f3b8f242bd2699038",
    "git_blob": "58d74d2ed085c76f0312c163e5ac8ef9a4d2da4f"
  },
  "metadata": {
    "bytes": 4346,
    "sha256": "ef2e19548f18c82776bea07d73576cd94768fb063f795e727a24d7abd23ec1eb",
    "git_blob": "20cbf43a706b9ddfd36668117e85ce37d0abb785"
  },
  "ledger": {
    "bytes": 2777,
    "sha256": "fbca4203dae6c3a3075790bfb63ea26e13a9116a8c36e604d98933fcaaebc36a",
    "git_blob": "500165a2142660f00d7f28d4ee4989b45f7d9dc2"
  },
  "frontier": {
    "bytes": 1008,
    "sha256": "c37e5f7674d49753b3552e60320c745aa9c056e9fb7f79c74b7068a5a7718142",
    "git_blob": "d37f952eb7f5f762614b670376d8c37e146eb6c2"
  },
  "analyticOrigin": {
    "bytes": 4137,
    "sha256": "675648b80b8e893b1ae32d15a4493f69ea9e4889c395a211fef98ae719945b0f",
    "git_blob": "02d4a51401ad92bc666635220779550d63320e4c"
  },
  "statementOrigin": {
    "bytes": 1673,
    "sha256": "ad516f41b143d50f9302dd47a496e834d0e8bf1a837b1174b4a3bf1b808c174e",
    "git_blob": "cf6a908b4fc05b57eeea87ce314827dd8eff3eda"
  },
  "Foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "old14_source": {
    "bytes": 3514,
    "sha256": "8cd9704c7649ebc147e3ee648d5048c376f4b8c22c0ff7e172b7a28fffabf80d",
    "git_blob": "d61638c754337cd7a9e15854895d8a2f260d30cb"
  },
  "old14_audit": {
    "bytes": 856,
    "sha256": "f9c4a5660cd20bb40731b4216ed333579f4e8952963b70fbd851a3caf588dbc8",
    "git_blob": "e5fd6317edd9f62cdc0a62dfb4cbb414a99edc50"
  },
  "helper_donor": {
    "bytes": 87096,
    "sha256": "f4fab6c53b5ef676d7e320efac1834ab29d15ca09decfd2ea8d7a868a78227cf",
    "git_blob": "2907a23203ee9da02944de35523af65fc3024466"
  },
  "old14Peer": {
    "bytes": 2699,
    "sha256": "4b97e44e6c5aea5f4b11ba86577e0ce80e2ca7ab7696280f55c1cd871a6b8145",
    "git_blob": "ed0a126006ff82bfdd7763d8aa1cfb42ea76f6da"
  }
};

function reviewHighMatched27(I){
 const checks=[],findings=[],math=[];
 function ck(id,t,detail=""){if(!t)throw Error(id+(detail?": "+detail:""));checks.push({id,status:"PASS"});}
 const eq=(id,a,b)=>ck(id,a===b,"comparison differs");
 const norm=s=>s.replace(/\s+/g,"");
 const same=(id,a,b)=>eq(id,norm(a),norm(b));
 const has=(id,s,t)=>ck(id,norm(s).includes(norm(t)));
 const F={};
 eq("input.schema",I.schema,"p196-independent-high-matched27-input-v1");
 for(const [k,p]of Object.entries(PINNED_INPUTS)){ck("input.present."+k,typeof I.files[k]?.raw==="string");const q=U.pin(I.files[k].raw);for(const f of["bytes","sha256","git_blob"])eq("input.identity."+k+"."+f,q[f],p[f]);F[k]=I.files[k].raw;}
 const S=F.source,A=F.audit,n="high_matched_adjacent_following_restrictions",ns="P196.Direct196Nongrowth.GroupThreeHighMatchedFollowing",sig=H.signature(S,n),bs=H.binders(sig.header,n),proof=H.block(S,n).slice(sig.header.length),M=JSON.parse(F.metadata),P=JSON.parse(F.packet);
 const args=["m","k","j","c","b","f","N","hm","hk","hj","hc","hb","hRoom","hMGrow","hKNG","hJNG","hCNG","hBNG","hMK","hKJ","hJC","hCB","hBF","hLow","hBack","hMatched","hExit"];
 const types=[
 "Nat → Nat","Nat → Nat","Nat → Nat","Nat → Nat","Nat → Nat","Nat → Nat","Nat",
 "Admissible N m","Admissible (N+1) k","Admissible (N+1) j","Admissible (N+1) c","Admissible (N+1) b","9 < N",
 "carry m N = 1","carry k (N+1) = 0","carry j (N+1) = 0","carry c (N+1) = 0","carry b (N+1) = 0",
 "∀ r, r < N → nextColumns m N r = k r",
 "∀ r, r < N+1 → nextColumns k (N+1) r = j r",
 "∀ r, r < N+1 → nextColumns j (N+1) r = c r",
 "∀ r, r < N+1 → nextColumns c (N+1) r = b r",
 "∀ r, r < N+1 → nextColumns b (N+1) r = f r",
 "carry k 8 = 0 ∧ carry j 8 = 1 ∧ carry c 8 = 0 ∧ carry b 8 = 1",
 "backCarry k (N+1) 8 = 1 ∧ backCarry j (N+1) 8 = 0",
 "m 7 = 3 + 9 * backCarry m N 7",
 "f 7 = 14 + 2 * backCarry c (N+1) 8 + backCarry b (N+1) 8"];
 eq("domain.arity",bs.length,27);
 for(let i=0;i<27;i++){eq("domain.name."+i,bs[i].name,args[i]);same("domain.type."+i,bs[i].type,types[i]);}
 const origin=F.statementOrigin.slice(F.statementOrigin.indexOf("theorem "+n)).trimEnd();
 eq("statement.original27_and_whole_return",sig.header.trimEnd(),origin);
 eq("metadata.header",sig.header.trimEnd(),M.header);
 eq("metadata.argument_names",JSON.stringify(M.argument_names),JSON.stringify(args));
 eq("metadata.arguments",JSON.stringify(M.arguments),"[27]");
 eq("packet.source",P.source.git_blob,PINNED_INPUTS.source.git_blob);
 eq("packet.audit",P.audit.git_blob,PINNED_INPUTS.audit.git_blob);
 const asig=H.signature(A,"",true);
 same("audit.complete_type",asig.type,sig.type);
 const exBody=A.slice(A.indexOf(":= by",A.indexOf("example"))+5,A.indexOf("#print")).trim();
 same("audit.complete27_application",exBody,"exact "+ns+"."+n+" "+args.join(" "));
 has("audit.axioms",A,"#print axioms "+ns+"."+n);
 eq("audit.one_example",(A.match(/^example\b/gm)||[]).length,1);
 eq("source.public_one",(S.match(/^theorem\b/gm)||[]).length,1);
 eq("imports.exact",JSON.stringify([...S.matchAll(/^import (\S+)/gm)].map(x=>x[1])),JSON.stringify(["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.GroupThreeHighOlderFollowing"]));
 for(const text of ["open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization","set_option autoImplicit false","set_option Elab.async false"])has("scope."+text,S,text);
 ck("source.no_placeholder_or_native_decide",!/\b(sorry|admit|native_decide|axiom)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")));
 for(const h of ["back_bit","back_step","growing_balance","nongrowing_balance"])
  eq("helper.literal."+h,H.block(S,h),H.block(F.helper_donor,h));
 has("helper.back_step.actual_symmetric_API",H.block(S,"back_step"),"(folded_carry_transition q L i hi ha.2.2.2.1).2");
 has("helper.back_step.subtraction_rewrite",H.block(S,"back_step"),"have hind : L - (i + 1) = L - 1 - i := by omega");
 has("helper.growth.public_API",H.block(S,"growing_balance"),"next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow");
 has("helper.growth.reflected_index",H.block(S,"growing_balance"),"have hind : L - i + 1 = L - (i - 1) := by omega");
 has("helper.nongrowth.public_API",H.block(S,"nongrowing_balance"),"next_column_no_overflow q L i hi ha.2.2.2.1 hGrow");
 has("helper.nongrowth.reflected_index",H.block(S,"nongrowing_balance"),"have hind : L - 1 - i = L - (i + 1) := by omega");
 for(const x of ["folded_carry_transition","next_column_overflow_interior","next_column_no_overflow","column_equation","carry_bounded","output_bounded"]){
  has("Foundation.public."+x,F.Foundation,"theorem "+x);
  ck("Foundation.no_private."+x,!F.Foundation.includes("private theorem "+x));
 }
 const rows=[["m","M","N","hm"],["k","K","(N+1)","hk"],["j","J","(N+1)","hj"],["c","C","(N+1)","hc"],["b","B","(N+1)","hb"]];
 for(const [q,t,w,ha]of rows){
  for(const i of [8,9]){
   has("bounds.coefficient."+t+i,proof,"have h"+t+i+"Bound : "+q+" "+i+"≤18 := "+ha+".2.2.1 "+i+" (by omega)");
   has("bounds.back_normalized."+t+i,proof,"change backCarry "+q+" "+w+" "+i+"=("+q+" "+i+"+backCarry "+q+" "+w+" "+(i+1)+")/10 at h"+t+"Back"+i+"Eq");
   has("bounds.low_normalized."+t+i,proof,"have h"+t+"Low"+(i+1)+"Eq : carry "+q+" "+(i+1)+"=("+q+" "+i+"+carry "+q+" "+i+")/10 := rfl");
  }
  for(const i of [8,9,10]){
   has("bounds.actual_back."+t+i,proof,"back_bit "+q+" "+w+" "+i+" "+ha);
   has("bounds.actual_low."+t+i,proof,"carry_bounded "+q+" "+w+" "+ha+".2.2.1 "+i+" (by omega)");
  }
 }
 for(const [i,prev,next]of [[8,7,9],[9,8,10]]){
  has("equation.growing_normalized."+i,proof,"change k "+i+"+10*(carry m "+next+"+backCarry m N "+prev+")= m "+i+"+m "+prev+"+carry m "+i+"+backCarry m N "+i+" at hM"+i+"Eq");
  has("equation.actual_M_map."+i,proof,"rw [hMK "+i+" (by omega)] at hM"+i+"Eq");
  has("equation.M_output_normalized."+i,proof,"change output m "+i+"+10*carry m "+next+"=m "+i+"+carry m "+i+" at hMOut"+i);
 }
 for(const [q,t,r,map]of [["k","K","j","hKJ"],["j","J","c","hJC"],["c","C","b","hCB"],["b","B","f","hBF"]]){
  for(const i of [8,9]){
   has("equation.ng_normalized."+t+i,proof,"change "+r+" "+i+"+10*(carry "+q+" "+(i+1)+"+backCarry "+q+" (N+1) "+i+")= 2*"+q+" "+i+"+carry "+q+" "+i+"+backCarry "+q+" (N+1) "+(i+1)+" at h"+t+i+"Eq");
   has("equation.actual_ng_map."+t+i,proof,"rw ["+map+" "+i+" (by omega)] at h"+t+i+"Eq");
  }
 }


 const old=H.signature(F.old14_source,"high_exit_older_following_bounds");
 eq("dependency.full14_arity",H.binders(old.header,"high_exit_older_following_bounds").length,14);
 has("dependency.exact_application14",proof,"GroupThreeHighOlderFollowing.high_exit_older_following_bounds c b f (N+1) hc hb (by omega) hCNG hBNG (hCB 8 (by omega)) (hBF 8 (by omega)) hCLow8 hBLow8 hExit");
 has("dependency.F16_correct_branch",proof,"exact hOld.1 (Or.inr hSixteen)");
 const peer=JSON.parse(F.old14Peer);
 eq("dependency.prior_peer103",peer.checks,103);
 eq("dependency.prior_peer_source",peer.candidate.source.git_blob,PINNED_INPUTS.old14_source.git_blob);
 const tokenPoly=o=>Object.fromEntries(Object.entries(o).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));
 function combine(...terms){const r={};for(const [weight,p]of terms)for(const [k,v]of Object.entries(p))r[k]=(r[k]||0)+weight*v;return tokenPoly(r);}
 const mg={K8:1,aM9:10,bM7:10,M8:-1,M7:-1,aM8:-1,bM8:-1};
 const out={O8:1,aM9:10,M8:-1,aM8:-1};
 const match={M7:1,bM7:-9,one:-3};
 eq("algebra.K8_output_exact_cancel",JSON.stringify(combine([1,mg],[-1,out],[1,match])),JSON.stringify(tokenPoly({K8:1,bM7:1,O8:-1,bM8:-1,one:-3})));
 has("proof.K8_output",proof,"have hK8Out : k 8+backCarry m N 7=output m 8+3+backCarry m N 8 := by");
 has("proof.M8_low_matching",proof,"have hMLow8 : carry m 8=backCarry m N 7 := by change (m 7+carry m 7)/10=backCarry m N 7 rw [hMatched] omega");
 eq("bound.K8_upper",9+3+1,13);
 eq("bound.K8_lower_from_back1",10-1,9);
 ck("room.M9_interior_from_N10",9<10);
 ck("room.carry10_allowed_from_N10",10<=10);
 eq("common.K9case_J8",2*9+1-10,9);
 eq("common.J9case_C8",2*9+1-10,9);
 eq("common.K10to13_J8_min",2*10-20,0);
 eq("common.K10to13_J8_max",2*13+1-20,7);
 eq("common.Jsmall_C8_min",2*0+1,1);
 eq("common.Jsmall_C8_max",2*7+1+1,16);
 has("proof.common_J8_dichotomy",proof,"have hJ8Cases : j 8=9 ∨ j 8≤7 := by omega");
 has("proof.common_C8_lower",proof,"have hC8Lower : 1≤c 8 := by omega");
 has("proof.common_C8_upper",proof,"have hC8Upper : c 8≤16 := by omega");
 math.push({stage:"common",identities:["lowM8=backM7","K8+backM7=outputM8+3+backM8"],bounds:["9≤K8","K8+backM7≤13"],split:[{condition:"K8=9",forces:["backK9=1","lowK9=0","J8=9","backJ9=0","lowJ9=1","C8=9"]},{condition:"10≤K8≤13",forces:["lowK9=1","0≤J8≤7","lowJ9=0","1≤C8≤16"]}]});
 for(const k8 of [10,11]){
  const low=k8-3,high=k8+6,lower=k8-4;
  ck("M8_match.excludes_beta0_alpha1."+k8,k8-3+10>9);
  ck("M8_match.excludes_beta1_alpha0."+k8,k8-4+1<10);
  eq("M8_match.beta0_value."+k8,low,k8===10?7:8);
  eq("M8_match.beta1_value."+k8,high,k8===10?16:17);
  eq("K9_growth.lower_beta1."+k8,high-10,lower);
  ck("K9_growth.lower_beta0."+k8,low>=lower);
  has("proof.M8_cases."+k8,proof,"(m 8="+low+" ∧ backCarry m N 8=0) ∨ (m 8="+high+" ∧ backCarry m N 8=1)");
  has("proof.K9_lower."+k8,proof,"k 8="+k8+" → "+lower+"≤k 9");
  math.push({stage:"adjacent_growing_lower",K8:k8,M8_beta0:low,M8_beta1:high,K9_min:lower,identity:"K9=outputM9+M8+backM9−10backM8"});
 }
 function blockFrom(start,end){const a=proof.indexOf(start),b=end?proof.indexOf(end,a+start.length):proof.length;if(a<0||b<0)throw Error("Proof region missing");return proof.slice(a,b);}
 const p14=blockFrom("  · intro hFourteen","  · intro hFifteen");
 const p15=blockFrom("  · intro hFifteen","  · intro hSixteen");
 const p17=blockFrom("  · intro hSeventeen",null);
 has("F14.classical_API",p14,"apply Classical.byContradiction");
 has("F14.negation_to_upper",p14,"have hSmall : f 8≤7 := by omega");
 const f14facts=[
 ["hCBack8","backCarry c (N+1) 8=0"],["hBBack8","backCarry b (N+1) 8=0"],
 ["hC8","c 8=1"],["hB8Cases","b 8=2 ∨ b 8=3"],["hJ8","j 8=0"],["hK8","k 8=10"],
 ["hKBack9","backCarry k (N+1) 9=0"],["hJBack9","backCarry j (N+1) 9=0"],
 ["hKLow9","carry k 9=1"],["hJLow9","carry j 9=0"],["hCLow9","carry c 9=0"],
 ["hK9","k 9=9"],["hKBack10","backCarry k (N+1) 10=0"],["hJ9","j 9=9"],
 ["hJBack10","backCarry j (N+1) 10=0"],["hJLow10","carry j 10=0"],["hC9","c 9=18"],
 ["hCBack9","backCarry c (N+1) 9=1"],["hB8","b 8=3"],["hCLow10","carry c 10=1"],
 ["hB9Lower","16≤b 9"],["hBBack9","backCarry b (N+1) 9=1"]];
 for(const [name,type]of f14facts)has("F14.source_step."+name,p14,"have "+name+" : "+type+" := by omega");
 has("F14.uses_adjacent_lower",p14,"have hK9Lower : 6≤k 9 := hK9LowerTen hK8");
 eq("F14.small_B8_upper",Math.floor((7-1)/2),3);
 eq("F14.C8_one_upper",Math.floor(3/2),1);
 ck("zero_J9.K9_small_contradiction6",2*6+1>9);
 ck("zero_J9.K9_small_contradiction7",2*7+1>9);
 eq("zero_J9.K9nine_to_J9",2*9+1-10,9);
 eq("zero_J9.J9nine_to_C9",2*9,18);
 eq("zero_J9.C9eighteen_to_B9_min",2*18-20,16);
 eq("F14.B8_from_C8_and_reflection",2*1+1,3);
 eq("F14.actual_F8_forced",2*3+1+1,8);
 ck("F14.contradicts_small",8>7);
 math.push({stage:"F14",assumption:"F7=14 and F8≤7",inlet:["backC8=0","backB8=0"],forced8:{C8:1,B8:3,J8:0,K8:10},adjacent:["K9≥6","backK9=backJ9=0","K9=J9=9","C9=18","B9≥16","backB9=1"],contradiction:"F8=8>7"});
 has("F15.retains_large",p15,"by_cases hLarge : 6≤f 8");
 has("F15.retains_zero",p15,"by_cases hZero : f 8=0");
 has("F15.retains_four",p15,"by_cases hFour : f 8=4");
 for(const [name,type]of [["hSmall","f 8≤5"],["hCBack8","backCarry c (N+1) 8=0"],["hBBack8","backCarry b (N+1) 8=1"],["hK8","k 8=11"],["hJ8","j 8=2"],["hC8Cases","c 8=5 ∨ c 8=6"],["hKBack9","backCarry k (N+1) 9=0"]])
  has("F15.source_step."+name,p15,"have "+name+" : "+type+" := by omega");
 has("F15.uses_adjacent_lower",p15,"have hK9Lower : 7≤k 9 := hK9LowerEleven hK8");
 eq("F15.B9_wrap_F0",2*9+1+1-20,0);
 eq("F15.B13_min_F7",2*13+1-20,7);
 eq("F15.C8_lower_for_B10",Math.ceil((10-1)/2),5);
 eq("F15.C8_upper_for_B12",Math.floor(12/2),6);
 eq("F15.C8five_forces_B11",2*5+1,11);
 eq("F15.C8five_forces_F4",2*11+1+1-20,4);
 const p15b=p15.slice(p15.indexOf("    · have hB8 : b 8=12"));
 for(const [name,type]of [["hB8","b 8=12"],["hCBack9","backCarry c (N+1) 9=0"],["hBBack9","backCarry b (N+1) 9=0"],["hF8","f 8=5"],["hJBack9","backCarry j (N+1) 9=1"],["hJ9Cases","j 9=9 ∨ 15≤j 9"]])
  has("F15.C6_step."+name,p15b,"have "+name+" : "+type+" := by omega");
 eq("F15.C6_small_K7_J9lower",2*7+1,15);
 eq("F15.C6_J9nine_to_C9",2*9+1-10,9);
 eq("F15.C6_C9nine_to_B9",2*9,18);
 ck("F15.C6_B9_eighteen_contradiction",18>9);
 eq("F15.C6_large_J9_C9lower",2*15-20,10);
 ck("F15.C6_C9_ten_contradiction",10>9);
 math.push({stage:"F15",assumption:"F7=15 and F8<6, F8≠0, F8≠4",forced8:{K8:11,J8:2,C8:[5,6]},cases:[{C8:5,chain:"K9=J9=9,C9=18,B9≥16,backB9=1,B8=11",contradiction:"F8=4"},{C8:6,chain:"B8=12,backC9=backB9=0,J9=9 or J9≥15",contradictions:["J9=9 gives C9=9 and B9=18>9","J9≥15 gives C9≥10>9"]}]});


 has("F17.zero_arm_kept",p17,"by_cases hZero : f 8=0");
 has("F17.zero_arm_return",p17,"· exact Or.inl hZero");
 const f17facts=[
 ["hCBack8","backCarry c (N+1) 8=1"],["hBBack8","backCarry b (N+1) 8=1"],
 ["hC8Cases","c 8=15 ∨ c 8=16"],["hJ8","j 8=7"],["hK8","k 8=13"],
 ["hKBack9","backCarry k (N+1) 9=1"],["hMBack7","backCarry m N 7=0"],["hM7","m 7=3"],
 ["hMLow8Zero","carry m 8=0"],["hMBack8","backCarry m N 8=1"],["hM8","m 8=9"],
 ["hMLow9","carry m 9=0"],["hMBack9","backCarry m N 9=1"],["hK9Output","k 9=output m 9"],
 ["hK9Upper","k 9≤9"],["hK9","k 9=9"],["hM9","m 9=9"],
 ["hKBack10","backCarry k (N+1) 10=1"],["hKLow9","carry k 9=1"],["hKLow10","carry k 10=1"],
 ["hJ9","j 9=0"],["hJBack9","backCarry j (N+1) 9=0"],["hC8","c 8=15"],
 ["hJLow9","carry j 9=0"],["hJLow10","carry j 10=0"],["hC9Upper","c 9≤1"],
 ["hCBack9","backCarry c (N+1) 9=0"],["hCLow9","carry c 9=1"],["hB8","b 8=10"],
 ["hCLow10","carry c 10=0"],["hB9Upper","b 9≤4"],["hBBack9","backCarry b (N+1) 9=0"],
 ["hBLow9","carry b 9=1"],["hF8","f 8=1"]];
 for(const [name,type]of f17facts)has("F17.source_step."+name,p17,"have "+name+" : "+type+" := by omega");
 eq("F17.C8nine_B8max",2*9+1-10,9);
 eq("F17.B8nine_F8zero",2*9+1+1-20,0);
 eq("F17.C8ten_to_thirteen_B8max",2*13+1-20,7);
 ck("F17.C8ten_to_thirteen_impossible",7<9);
 eq("F17.C8fourteen_B8max",2*14+1-20,9);
 eq("F17.C8fifteen_to_sixteen_J8",Math.floor((16-1)/2),7);
 eq("F17.J8seven_K8thirteen",2*13+1-20,7);
 eq("F17.K8thirteen_reflectedM7",13-13,0);
 eq("F17.M7three",3+9*0,3);
 eq("F17.growth_output8_if_backM8zero",13-3,10);
 ck("F17.backM8zero_impossible",10>9);
 eq("F17.M8nine",13-3-1,9);
 ck("F17.M8_low9one_impossible",9+10>18);
 eq("F17.M8nine_forces_backM9one",Math.floor((9+1)/10),1);
 eq("F17.growth9_offset_cancels",9+1-10,0);
 eq("F17.K9nine_from_back1",10-1,9);
 ck("F17.M9nineteen_excluded_by_Admissible",19>18);
 eq("F17.K9nine_low10one",Math.floor((9+1)/10),1);
 eq("F17.K9nine_J9zero",2*9+1+1-20,0);
 eq("F17.J9zero_back9zero",Math.floor((0+1)/10),0);
 eq("F17.J8seven_C8fifteen",2*7+1+0,15);
 eq("F17.C9upper",2*0+0+1,1);
 eq("F17.C9small_back9zero",Math.floor((1+1)/10),0);
 eq("F17.C8fifteen_B8ten",2*15+0-20,10);
 eq("F17.C9small_low10zero",Math.floor((1+1)/10),0);
 eq("F17.B9upper",2*1+1+1,4);
 eq("F17.B9small_back9zero",Math.floor((4+1)/10),0);
 eq("F17.B8ten_F8one",2*10+1+0-20,1);
 function seq(s,op,n){const out=[];for(let i=0;i<n-1;i++){const q=X.split(X.strip(s),op);out.push(X.strip(q[0]));s=q[1];}out.push(X.strip(s));return out;}
 const resultFields=seq(sig.result,"∧",7),f17=X.split(resultFields[6],"→"),branches=X.split(f17[1],"∨"),positive=seq(branches[1],"∧",12);
 same("return.F17_guard",f17[0],"f 7=17");
 same("return.F17_zero_arm",branches[0],"f 8=0");
 const expectedPositive=["f 8=1","m 7=3","m 8=9","m 9=9","k 8=13","k 9=9","j 8=7","j 9=0","c 8=15","c 9≤1","b 8=10","b 9≤4"];
 for(let z=0;z<12;z++)same("return.F17_correlated_field."+z,positive[z],expectedPositive[z]);
 same("return.F14_guard_bound",resultFields[3],"f 7=14 → 8≤f 8");
 same("return.F15_three_alternatives",resultFields[4],"f 7=15 → f 8=0 ∨ f 8=4 ∨ 6≤f 8");
 same("return.F16_positive",resultFields[5],"f 7=16 → 1≤f 8");
 same("return.common_K8",resultFields[0],"k 8+backCarry m N 7≤13");
 same("return.common_C8_lower",resultFields[1],"1≤c 8");
 same("return.common_C8_upper",resultFields[2],"c 8≤16");
 math.push({stage:"F17",assumption:"F7=17; retain F8=0 separately",nonzero_chain:["backC8=backB8=1","C8∈{15,16}","J8=7,K8=13,backK9=1","backM7=0,M7=3","M8=M9=9,K9=9","J9=0,backJ9=0,C8=15","C9≤1,backC9=0,B8=10","B9≤4,backB9=0,F8=1"],complete_positive_return:expectedPositive,unfixed_ports:["C9 remains bounded rather than assigned","B9 remains bounded rather than assigned"],zero_branch:"Retained without these positive-branch ports."});
 ck("provenance.Root_DATA_not_executed",P.root_data.executed_here===false);
 eq("provenance.original27",P.original27_preserved,true);
 eq("provenance.native_count",P.native_stages,0);


 findings.push(
 {id:"full_contract",finding:"One full27 public theorem is identical to its original statement fragment. All arguments, five same-row maps, the matching relation, low/reflected inlets and entire conclusion are preserved."},
 {id:"scope",finding:"The theorem is a physical necessary restriction, with no actual196 occurrence, selected witness, tail or palindrome premise. It does not establish a global branch exclusion."},
 {id:"width_room",finding:"Only 9<N is required. This supplies actual coefficient9 and carry10 for M and all wider rows. No stronger width assumption is introduced."},
 {id:"imports",finding:"The exact Foundation import and separately source-reviewed full14 supplier are used. All four private helper bodies are locally copied literally; no unavailable imported private name is called."},
 {id:"normalization",finding:"Every low/reflected recurrence and all ten growth/nongrowth balances are explicitly specialized to literal8/9/10 before arithmetic. Reflected predecessor indices use the existing public Foundation formulas."},
 {id:"common",finding:"The actual growing relation gives K8+backM7=outputM8+3+backM8≤13. The fixed K reflected inlet gives K8≥9; the K/J steps then force J8=9 or J8≤7 and 1≤C8≤16."},
 {id:"adjacent_bounds",finding:"K8=10 forces M8=7/16 and K9≥6; K8=11 forces M8=8/17 and K9≥7. These use the same M→K map at9, not an independently chosen following row."},
 {id:"F14",finding:"Assuming F7=14 and F8≤7 forces the K9=J9=9,C9=18,B9≥16 chain, which changes the actual B reflected inlet and forces F8=8. Thus F8≥8."},
 {id:"F15",finding:"For F7=15, only F8=0, F8=4 or F8≥6 survives. The C8=5 branch forces F8=4; the C8=6 branch contradicts the same C/B reflected9 carries in both J9 cases."},
 {id:"F16",finding:"F7=16→F8≥1 is the direct complete14 application of the existing d616 supplier. Its prior independent103/11 review is reused without rerun."},
 {id:"F17",finding:"The F8=0 branch is retained. Its complement forces the exact12-field positive return, including M7/8/9=3/9/9,K8/9=13/9,J8/9=7/0,C8=15,B8=10,F8=1."},
 {id:"free_ports",finding:"C9≤1 and B9≤4 remain inequalities. The result does not silently select their free values or assign extra tail carries."},
 {id:"audit",finding:"The imported example has the entire public27 type and explicitly applies every argument. The same fully qualified endpoint is the sole axiom-audit target."},
 {id:"independence",finding:"The review uses new analytic cancellation, interval and branch checks plus direct source inspection. Root's23104 assignments/7968 records, all author programs and the old103 suite were not executed."},
 {id:"history",finding:"The earlier statement-only fragment and preliminary argument remain explicitly historical. Their text is not promoted to native proof evidence."},
 {id:"status",finding:"Source/API review only. Lean elaboration, ordinary kernel replay and original native evidence remain pending with Native179; no host, native, provider-original, ref or activation action occurred."}
 );
 return{schema:"p196-independent-high-matched27-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",candidate:{packet:PINNED_INPUTS.packet,source:PINNED_INPUTS.source,audit:PINNED_INPUTS.audit},counts:{checks:checks.length,findings:findings.length,full_endpoints:1,explicit_arguments:27},checks,findings,analytic_records:math,complete_public_header:sig.header,complete_literal_audit:A,inputs:PINNED_INPUTS,reused:{full14_peer:PINNED_INPUTS.old14Peer,source:PINNED_INPUTS.old14_source,audit:PINNED_INPUTS.old14_audit},reviewer_history:I.reviewer_history,limits:{lean_elaboration:false,kernel_replay:false,native_calls:0,host_calls:0,provider_original_intake:0,ref_actions:0,activation_actions:0,author_builder_runs:0,old_data_or_census_runs:0,prior_suite_replays:0,model_searches:0}};
}
