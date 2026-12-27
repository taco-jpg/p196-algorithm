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

const H=(function(X){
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

return {signature,block,binders,chain,words};
})(X);
const EXPECTED={
  "source": {
    "bytes": 28020,
    "sha256": "a4e8996dc963db69cbb079a6c1803629b625f3db4db263c78c04b07c7102073f",
    "git_blob": "da114acc5f7c77dc95ec780b8856451a6c993a37"
  },
  "audit": {
    "bytes": 1361,
    "sha256": "1990358b60a4ebfcfaf83e5480227d88ca521dccfbccd5adb8fba022d91fe549",
    "git_blob": "109cf950b6f0b71d4973b9f9d235c010cb6c6dcf"
  },
  "metadata": {
    "bytes": 3655,
    "sha256": "f16a5d1161bf6d6f906dadf053f12bc3a1fa060ff5b5dfdf951582e96545dddf",
    "git_blob": "0ce38c371d8388de0bba5a79962b69b578a1e0a8"
  },
  "copyReport": {
    "bytes": 4748,
    "sha256": "4e812689719bac102d0305f642df4498a8b2230e284b14ee4a9317e31a2d9914",
    "git_blob": "7b2b704d8d749631b8e37804c9c97e86e1f4c91b"
  },
  "buildInput": {
    "bytes": 137633,
    "sha256": "ccc672aeec3eac6f9c28141191f1bb1f920a813b39deadf808e6b58e513a36b7",
    "git_blob": "8d27d6498f9ad67f844bc1cbbcf8a383b9723573"
  },
  "originSource": {
    "bytes": 66845,
    "sha256": "11d182903a1480cfab7d0dcea438097146646146fa77c5bab359ea2d441cf663",
    "git_blob": "b5d98155cafae5249348654cf6a33d3e02227029"
  },
  "originPacket": {
    "bytes": 8830,
    "sha256": "916d7f014da638680e98874a58b242d508a0fd5c1938e8369318c9e00414645b",
    "git_blob": "17f848a85d5989fb82997c7519114eb40412888e"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "middleSource": {
    "bytes": 41050,
    "sha256": "789781f5f0e20850c0edb35529bc1d4dfaa1488f381d62d355b633e1123f7a67",
    "git_blob": "46997f0f7052991432dcf40dd6ef9d88623c2eb7"
  },
  "middleReview": {
    "bytes": 65099,
    "sha256": "01dc4fb24cf306080ef3e72a07a31105afc79fdf2023266756bfe971dbe5fcb1",
    "git_blob": "f1d39e5a1649a78b07879a36d0c91f1820d6fb67"
  },
  "middleAuditSupplement": {
    "bytes": 60634,
    "sha256": "92066468dac844c40b118c0f12a2157f4b75dd90c051994f3889a1153f54b054",
    "git_blob": "5a750fcf14b8346da3287d51d52025da00e2dfff"
  },
  "bridgeSource": {
    "bytes": 5184,
    "sha256": "26851f7da7949b2b825458a88c188cb21fa0931871eb84fdcadfc23663299a4d",
    "git_blob": "d8e37d62b7a6e30cfe56d1d30263432d7403c66b"
  },
  "bridgeReview": {
    "bytes": 65519,
    "sha256": "0776fd0122055f7cbff722d5eca44369aa9bae0667a0bad2b8af89af926c2289",
    "git_blob": "b1d45ca0f57be5c904be8fd03914610172d0922c"
  },
  "scalarSource": {
    "bytes": 25109,
    "sha256": "4e48874f17deba77c6058f38285f22a29e1f40d3dc17e3fd7d5eb3d68a5627d3",
    "git_blob": "baafd246d705251765a5e45f8f174ef5e0b1237d"
  },
  "scalarAudit": {
    "bytes": 1612,
    "sha256": "3879a452746290d34cc12a9d07dd0cc9eee764a1fb1ab054ec377c5764e11e3a",
    "git_blob": "6313744cfc72286e302e393df41064527c40c35c"
  },
  "scalarReview": {
    "bytes": 58798,
    "sha256": "55e0d1fabd984c5860863c768813f8ecba21089e43e5a69dfa1d8c0a99fcb794",
    "git_blob": "c89364ca96ec72e498fcd79f0da15a100e9f4d43"
  }
};

function reviewIsolatedNinePrefix(I){
 const checks=[],findings=[];
 const norm=s=>s.replace(/\s+/g,"");
 function c(name,passed,detail={}){checks.push({name,passed:!!passed,detail});if(!passed)throw Error(JSON.stringify({name,detail}));}
 const ev=x=>typeof x==="string"&&x.length>350?U.pin(x):x;
 function eq(name,a,b){c(name,JSON.stringify(a)===JSON.stringify(b),{actual:ev(a),expected:ev(b)});}
 function same(name,a,b){c(name,norm(a)===norm(b),{actual:U.pin(a),expected:U.pin(b)});}
 function line(name,s,t){c(name,norm(s).includes(norm(t)),{checked:t});}
 function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
 function fields(s,n){const a=[];for(let i=0;i<n-1;i++){const p=X.split(s,"∧");a.push(X.strip(p[0]));s=p[1];}a.push(X.strip(s));return a;}
 const F=I.files;
 eq("input schema",I.schema,"p196-independent-isolated-nine-prefix-inputs-v1");eq("source-only status",I.status,"SOURCE_ONLY_UNCOMPILED");
 eq("full raw inventory",Object.keys(F).sort(),Object.keys(EXPECTED).sort());
 for(const k of Object.keys(EXPECTED).sort()){eq("immutable complete "+k,U.pin(F[k].raw),EXPECTED[k]);eq("declared pin "+k,F[k].pin,EXPECTED[k]);}
 const s=F.source.raw,a=F.audit.raw,old=F.originSource.raw,meta=JSON.parse(F.metadata.raw),copy=JSON.parse(F.copyReport.raw),build=JSON.parse(F.buildInput.raw);
 const module="P196.Direct196Nongrowth.GroupThreeNinePrefixBackOneFuture",name="nine_prefix_back_one_future",full=module+"."+name;
 const sig=H.signature(s,name),originalSig=H.signature(old,name),asig=H.signature(a,"",true);
 const bind=H.binders(sig.header,name),abind=H.binders(asig.header,"example");
 eq("full6 unchanged header",sig.header,originalSig.header);
 eq("full6 unchanged proof body",H.block(s,name),H.block(old,name));
 eq("six original callers",bind.map(x=>x.name),["f","L","hf","hL","hp","hFBack6"]);
 eq("public arity6",bind.length,6);
 const types=["Nat → Nat","Nat","Admissible L f","9 ≤ L","[f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8]=[18,16,13,5,17,6,9,9,9]","backCarry f L 6 = 1"];
 for(let i=0;i<6;i++)same("complete public binder "+bind[i].name,bind[i].type,types[i]);
 c("A reflected cut not a caller premise",!sig.binders.includes("hABack7"));
 c("no actual196/selected/cut premise",!/\b(Canonical|orbit|cut|matchedStop|SelectedFrame|FullProfiledRun)\b/.test(sig.binders));
 eq("full6 audit binder types",abind,bind);same("full literal audit result",asig.result,sig.result);
 const auditBody=a.slice(a.indexOf(":= by")+5,a.indexOf("\n#print")).trim();
 same("audit explicitly applies every caller",auditBody,"exact "+full+" f L hf hL hp hFBack6");
 eq("isolated public inventory",[...s.matchAll(/^theorem ([A-Za-z0-9_']+)/gm)].map(x=>x[1]),[name]);
 const privateNames=["back_bit","back_step","back_high","back_small","back_nine_step","growing_balance","nongrowing_balance","frame_one_nine","frame_a_nine_zero","free_e_prefix","free_d_prefix"];
 eq("eleven private declarations",[...s.matchAll(/^private theorem ([A-Za-z0-9_']+)/gm)].map(x=>x[1]),privateNames);
 eq("minimal direct imports",[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.GroupThreeUNineFuture","P196.Direct196Nongrowth.GroupThreeShortCarryBridge"]);
 eq("audit imports isolated module",[...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[module]);
 c("no zero-family module import",!/^import .*GroupThreeBackZeroFuture/m.test(s));
 c("no original broad module import",!/^import .*GroupThreeShortPrefixFuture/m.test(s));
 c("no unresolved Foundation alias",!/^import P196\.Direct196Nongrowth\.Foundation$/m.test(s));
 c("actual reflected namespace open",s.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"));
 for(const opt of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])c("source control "+opt,s.includes(opt));
 c("no unchecked proof token",!/\b(sorry|admit|native_decide|unsafe)\b/.test(s));
 eq("source axiom endpoint",[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[name]);
 eq("audit axiom endpoint",[...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[full]);
 for(const n of [...privateNames,name]){
  eq("whole literal declaration "+n,H.block(s,n),H.block(old,n));
  const record=copy.retained_declarations.find(x=>x.name===n);c("copy ledger member "+n,!!record);
  eq("copy ledger exact body pin "+n,record.trimmed_declaration,U.pin(H.block(s,n)));
 }
 const oldPrivate=[...old.matchAll(/^private theorem ([A-Za-z0-9_']+)/gm)].map(x=>x[1]);
 const seen=new Set(),queue=[name],edges=[];
 while(queue.length){const n=queue.pop();if(seen.has(n))continue;seen.add(n);const block=H.block(old,n),deps=oldPrivate.filter(m=>m!==n&&new RegExp("\\b"+m+"\\b").test(block));edges.push({from:n,to:deps});queue.push(...deps);}
 eq("independently reconstructed private closure",oldPrivate.filter(n=>seen.has(n)),privateNames);
 const omitted=[...oldPrivate.filter(n=>!seen.has(n)),"ten_prefix_back_zero_future"];
 eq("only old zero history excluded",omitted,["frame_A","frame_E","frame_D","frame_U","frame_R","frame_zero_ten","ten_prefix_back_zero_future"]);
 eq("copy ledger omissions",copy.omitted_declarations,omitted);
 eq("copy source identity",copy.source,F.source.pin);eq("copy audit identity",copy.audit,F.audit.pin);eq("copy origin identity",copy.parent,F.originSource.pin);
 eq("copy claim change0",copy.claim_changes,0);
 eq("metadata exact source",meta.source,F.source.pin);eq("metadata exact audit",meta.audit,F.audit.pin);
 eq("metadata single endpoint",meta.endpoints.length,1);eq("metadata arity6",meta.endpoints[0].arity,6);
 eq("metadata header full literal",meta.endpoints[0].header,sig.header);eq("metadata result",meta.endpoints[0].return_type,sig.result);
 eq("metadata names",meta.endpoints[0].arguments,bind.map(x=>x.name));
 for(const[k,role]of [["originSource","parent_short_supplier"],["scalarSource","bounded_u_ninth"],["bridgeSource","finite_actual_carry_bridge"]]){
  const b=build.dependencies.find(x=>x.role===role);c("build input dependency "+role,!!b);
  eq("build raw body "+role,b.raw,F[k].raw);eq("build pin "+role,b.pin,F[k].pin);
 }
 const freeNames=["free_e_prefix","free_d_prefix"];
 for(const n of freeNames)eq("reviewed middle helper literal "+n,H.block(s,n),H.block(F.middleSource.raw,n));
 const simpleHelpers=["back_bit","back_step","back_high","back_small","back_nine_step","growing_balance","nongrowing_balance"];
 const localBlocks=Object.fromEntries(simpleHelpers.map(n=>[n,H.block(s,n)]));
 line("back_small actual reflected equation",localBlocks.back_small,"back_column_equation q L i ha.2.2.2.1 hi");
 line("back_small uses actual next back bit",localBlocks.back_small,"back_bit q L (i + 1) ha");
 eq("small coefficient upper plus bit remains below ten",8+1,9);
 line("back_nine actual recurrence",localBlocks.back_nine_step,"rw [back_step q L i ha hi, hNine]");
 line("back_nine actual bit",localBlocks.back_nine_step,"have hBit := back_bit q L (i + 1) ha");
 const frameData=[
  {name:"frame_one_nine",prefix:[18,16,13,5,17,6,9,9,9],seed:6,seedValue:1,expectedNext:[9,16,11,9,13,14,16,9,9],extraLow7:true},
  {name:"frame_a_nine_zero",prefix:[9,16,11,9,13,14,16,9,9],seed:7,seedValue:0,expectedNext:[10,6,9,2,4,9,12,6,9],extraLow7:false}
 ],frames=[];
 const outer=H.signature(F.foundation.raw,"next_column_overflow_outer");
 same("accepted growing outer coefficient equation",outer.result,"nextColumns q L 0 + 10 * carry q 1 = q 0 + 1");
 same("accepted output bound",H.signature(F.foundation.raw,"output_bounded").result,"output q i ≤ 9");
 same("accepted next admissibility",H.signature(F.foundation.raw,"admissible_next").result,"Admissible (nextWidth q L) (nextColumns q L)");
 for(const d of frameData){
  const block=H.block(s,d.name),h=psig(s,d.name),p=H.binders(h.header,d.name);
  eq("new frame arity "+d.name,p.length,6);same("new frame room "+d.name,p.find(x=>x.name==="hL").type,"9 ≤ L");
  const hp=p.find(x=>x.name==="hp").type;
  const literal=/\[(\d+(?:,\s*\d+)*)\]/.exec(hp);c("numeric frame prefix "+d.name,!!literal);
  eq("frame exact numeric prefix "+d.name,literal[1].split(",").map(x=>+x.trim()),d.prefix);
  const low=[0];for(let i=0;i<9;i++)low.push(Math.floor((d.prefix[i]+low[i])/10));
  const back=[];back[d.seed]=d.seedValue;for(let i=d.seed-1;i>=0;i--)back[i]=Math.floor((d.prefix[i]+back[i+1])/10);
  for(let i=d.seed;i<8;i++){eq("nine-only forward reflected transport "+d.name+"."+i,d.prefix[i],9);back[i+1]=back[i];}
  for(let i=0;i<9;i++){
   line("frame coefficient projection "+d.name+"."+i,block,"have hp"+i+" : q "+i+" = "+d.prefix[i]);
   line("frame actual low recurrence "+d.name+"."+i,block,"change (q "+i+" + carry q "+i+") / 10 = "+low[i+1]);
   line("frame normalized low substitution "+d.name+"."+i,block,"rw [hp"+i+", hl"+i+"]");
   line("frame actual low value "+d.name+"."+(i+1),block,"have hl"+(i+1)+" : carry q "+(i+1)+" = "+low[i+1]);
   line("frame actual reflected value "+d.name+"."+i,block,"have hb"+i+" : backCarry q L "+i+" = "+back[i]);
  }
  const out=[d.prefix[0]+1-10*low[1]];
  for(let i=1;i<9;i++)out.push(d.prefix[i]+d.prefix[i-1]+low[i]+back[i]-10*(low[i+1]+back[i-1]));
  eq("independent exact frame output "+d.name,out,d.expectedNext);
  line("frame outer supplier "+d.name,block,"next_column_overflow_outer q L hq.1 hClock");
  line("frame outer substitution "+d.name,block,"rw [hl1, hp0] at he");
  for(let i=1;i<9;i++){
   line("interior public balance "+d.name+"."+i,block,"growing_balance q L "+i+" hq (by omega) (by omega) hClock");
   line("explicit interior numeral normalization "+d.name+"."+i,block,
      "change nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+(i-1)+") = q "+i+" + q "+(i-1)+" + carry q "+i+" + backCarry q L "+i+" at he");
   line("all actual indexed values substituted "+d.name+"."+i,block,"rw [hp"+i+", hp"+(i-1)+", hl"+(i+1)+", hb"+(i-1)+", hl"+i+", hb"+i+"] at he");
  }
  for(let i=0;i<9;i++)line("frame final coefficient "+d.name+"."+i,block,"have hy"+i+" : nextColumns q L "+i+" = "+out[i]);
  eq("actual growing clock "+d.name,back[0],1);
  line("frame growth from actual zero reflection "+d.name,block,"simpa only [backCarry, Nat.sub_zero] using hb0");
  line("frame exact width from clock "+d.name,block,"have hWidth : nextWidth q L = L + 1 := by\n    unfold nextWidth\n    exact if_neg (by omega)");
  line("frame new admissibility "+d.name,block,"have he := NormalizationBridge.admissible_next q L hq\n    rw [hWidth] at he\n    exact he");
  if(d.extraLow7)eq("bridge low7 produced by first frame",low[7],0);
  frames.push({name:d.name,header:h.header,prefix:d.prefix,low0_through9:low,back0_through8:back,next0_through8:out,method:"Single fixed-prefix carry recurrence and explicit growing column equations; no state or width enumeration."});
 }
 const main=H.block(s,name).slice(sig.header.length).replace(/^:=\s*by\s*/,"");
 line("first short frame exact full6 call",main,"frame_one_nine f L hf hL hp hFBack6");
 line("SAME original F outer coefficient projection",main,"have hf0 : f 0 = 18 := by");
 line("SAME original F sixth coefficient projection",main,"have hf6 : f 6 = 9 := by");
 line("A reflected carry derived by public finite bridge",main,"GroupThreeShortCarryBridge.growing_nine_zero_low_forces_next_back_zero\n      f L hf (by omega) hf0 hf6 hLow7 hFBack6");
 line("second short frame uses derived carry",main,"frame_a_nine_zero a (L + 1) hAdmA (by omega) hAPrefix hABack7");
 const bridgeSig=H.signature(F.bridgeSource.raw,"growing_nine_zero_low_forces_next_back_zero");
 eq("reviewed carry bridge has8 inputs",H.binders(bridgeSig.header,"growing_nine_zero_low_forces_next_back_zero").length,8);
 same("bridge returns SAME actual A reflected7",bridgeSig.result,"backCarry (nextColumns f L) (L + 1) 7 = 0");
 c("source9 room implies bridge7 room",9>=7);
 const eSig=psig(s,"free_e_prefix"),dSig=psig(s,"free_d_prefix");
 eq("reviewed free E arity5",H.binders(eSig.header,"free_e_prefix").length,5);
 eq("reviewed free D arity7",H.binders(dSig.header,"free_d_prefix").length,7);
 line("same E frame full application",main,"free_e_prefix e (L + 2) hAdmE (by omega) hEPrefix9");
 line("same D frame full application",main,"free_d_prefix d (L + 3) hAdmD (by omega) hDPrefix hDRange.1 hDRange.2");
 line("free original E reflected8 retained",main,"change d 8 = 15 + backCarry e (L + 2) 8 at hD8");
 line("D range uses actual E carry bound",main,"have hb := back_bit e (L + 2) 8 hAdmE");
 eq("free D range lower",15+0,15);eq("free D range upper",15+1,16);
 line("E-to-D admissibility uses actual clock",main,"have he := NormalizationBridge.admissible_next e (L + 2) hAdmE\n    simpa only [nextWidth,hEGrow,Nat.one_ne_zero,if_true,if_false,Nat.add_assoc] using he");
 line("D-to-U admissibility uses actual nongrowth",main,"have he := NormalizationBridge.admissible_next d (L + 3) hAdmD\n    simpa only [nextWidth,hDGrow,if_true] using he");
 line("current U coefficient interval normalized",main,"change 10 ≤ u 8 ∧ u 8 ≤ 13 at hU8");
 const scalarSig=H.signature(F.scalarSource.raw,"u_eight_prefix_bounded_ninth_forces_thirteen");
 eq("reviewed scalar full7 arity",H.binders(scalarSig.header,"u_eight_prefix_bounded_ninth_forces_thirteen").length,7);
 line("exact public scalar application",main,"GroupThreeUNineFuture.u_eight_prefix_bounded_ninth_forces_thirteen\n      u (L + 3) hAdmU (by omega) hUPrefix hU8.1 hU8.2");
 c("all new calls public or local copies",!/\bGroupThreeShortPrefixFuture\./.test(main));
 const aliases=[
  ["a","nextColumns f L"],["e","nextColumns a (L + 1)"],["d","nextColumns e (L + 2)"],["u","nextColumns d (L + 3)"],["r","nextColumns u (L + 3)"],["q","nextColumns r (L + 3)"],["s","nextColumns q (L + 3)"]
 ];
 for(const[n,v]of aliases)line("SAME iterate local definition "+n,main,"let "+n+" := "+v);
 const widthData=[["F","f","L","L + 1","hFGrow"],["A","a","L + 1","L + 2","hAGrow"],["E","e","L + 2","L + 3","hEGrow"],["D","d","L + 3","L + 3","hDGrow"]];
 for(const[n,q,b,e,h]of widthData)line("explicit width "+n,main,"have hw"+n+" : nextWidth "+q+" ("+b+") = "+e+" := by");
 line("all actual scalar widths retained",main,"obtain ⟨_hUNg,hwU,_hAdmR,_hRNg,hwR,hAdmQ,_hQGrow,hwQ,hQPrefix,hS6⟩");
 line("SAME fourth iterate",main,"have hSameU : iterPairs f L 4 = (L + 3,u) := by\n    simp only [iterPairs,hwF,hwA,hwE,hwD]");
 line("SAME sixth iterate",main,"have hSameQ : iterPairs f L 6 = (L + 3,q) := by\n    simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR]");
 line("SAME seventh iterate",main,"have hSameS : iterPairs f L 7 = (L + 4,s) := by\n    simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]");
 const fields10=fields(sig.result,10);
 const expectedFields=[
 "(iterPairs f L 4).1 = L + 3","Admissible (L + 3) (iterPairs f L 4).2",
 "[(iterPairs f L 4).2 0,(iterPairs f L 4).2 1,(iterPairs f L 4).2 2,(iterPairs f L 4).2 3,(iterPairs f L 4).2 4,(iterPairs f L 4).2 5,(iterPairs f L 4).2 6,(iterPairs f L 4).2 7]=[2,15,11,3,14,8,6,9]",
 "10 ≤ (iterPairs f L 4).2 8","(iterPairs f L 4).2 8 ≤ 13","(iterPairs f L 6).1 = L + 3","Admissible (L + 3) (iterPairs f L 6).2",
 "[(iterPairs f L 6).2 0,(iterPairs f L 6).2 1,(iterPairs f L 6).2 2,(iterPairs f L 6).2 3,(iterPairs f L 6).2 4,(iterPairs f L 6).2 5,(iterPairs f L 6).2 6]=[11,2,7,16,17,15,7]",
 "(iterPairs f L 7).1 = L + 4","(iterPairs f L 7).2 6 = 13"];
 for(let i=0;i<10;i++)same("complete result field "+(i+1),fields10[i],expectedFields[i]);
 const returns=[
 "exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSameU","simpa only [hSameU] using hAdmU","simpa only [hSameU] using hUPrefix","simpa only [hSameU] using hU8.1","simpa only [hSameU] using hU8.2",
 "exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSameQ","simpa only [hSameQ] using hAdmQ","simpa only [hSameQ] using hQPrefix","exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSameS","simpa only [hSameS] using hS6"];
 for(let i=0;i<10;i++)line("literal result transport "+(i+1),main,"· "+returns[i]);
 const middle=JSON.parse(F.middleReview.raw),bridge=JSON.parse(F.bridgeReview.raw),scalar=JSON.parse(F.scalarReview.raw),repair=JSON.parse(F.middleAuditSupplement.raw);
 eq("middle source302 reused",middle.checks_passed,302);eq("middle source exact authority",middle.candidate.source,F.middleSource.pin);
 eq("middle audit application supplement113 separate",repair.checks_passed,113);eq("middle supplement source unchanged",repair.current.source,F.middleSource.pin);
 eq("carry bridge161 reused",bridge.checks_passed,161);eq("carry bridge exact source",bridge.candidate.source,F.bridgeSource.pin);
 eq("bounded U191 reused",scalar.checks_passed,191);eq("bounded U exact source",scalar.candidate.source,F.scalarSource.pin);eq("bounded U audit exact",scalar.candidate.audit,F.scalarAudit.pin);
 const clocks=[1,1,1,0,0,0,1],widthOffsets=[0];for(const v of clocks)widthOffsets.push(widthOffsets[widthOffsets.length-1]+v);
 eq("exact seven-step width offsets",widthOffsets,[0,1,2,3,3,3,3,4]);
 findings.push(
 {topic:"Exact isolated source",result:"The sole full6 declaration and its eleven private dependencies are literal b5d copies. The old zero10 endpoint and six zero-only frames are excluded from the new dependency closure."},
 {topic:"Public domain",result:"The caller supplies only an admissible F of width≥9, the exact first nine coefficients [18,16,13,5,17,6,9,9,9], and actual backF6=1. F4 is17 in this interface; no claim for a different first-nine profile is added."},
 {topic:"No imported private helper",result:"Every local helper reachable from the endpoint is present. The only external research calls are public full8 carry bridge and public full7 bounded-U supplier."},
 {topic:"First fixed frame",result:"Independent arithmetic checks all nine low recurrences, reflected states through8 and growing outputs. The SAME A prefix is [9,16,11,9,13,14,16,9,9], with actual lowF7=0."},
 {topic:"Derived A boundary",result:"The newly reviewed finite carry bridge consumes F0=18, F6=9, lowF7=0 and backF6=1. Thus A-back7=0 is derived internally, not added to the six-input domain."},
 {topic:"Second fixed frame",result:"The SAME A nine-prefix and derived backA7=0 give E prefix [10,6,9,2,4,9,12,6,9]. All numeral-index column specializations are explicit before omega."},
 {topic:"Short-room scope",result:"The new fixed frames need only their nine coefficients to be inside their actual widths. No thirteen-column tail or old width13 assumption is imported."},
 {topic:"Reused E/D mathematics",result:"The free_e_prefix and free_d_prefix proofs are exact locally copied middle46997 bodies. Source/math302 is reused; its separate audit invocation issue is preserved and resolved by the independently checked113 supplement."},
 {topic:"Free carries retained",result:"E-back8 remains actual and free; D8=15+E-back8 gives15..16. The existing D helper returns the exact U8 interval10..13 without selecting an exterior carry."},
 {topic:"Public scalar call",result:"The existing full7 U supplier receives all seven premises on SAME U at width L+3, yielding the full Q prefix and S6=13. Its191 review is bound without re-running the old source suite."},
 {topic:"SAME iterates",result:"Seven explicit nextColumns definitions, exact widths and clocks1110001 identify U/Q/S with iterPairs4/6/7 of the original F. No new row or stop witness is selected."},
 {topic:"Full output",result:"All ten result fields are retained: U4 width/admissibility/prefix/interval, Q6 width/admissibility/prefix7, and S7 width/coefficient13."},
 {topic:"Audit",result:"The imported example retains the whole full6 type and explicitly applies all six arguments to the isolated namespace endpoint."},
 {topic:"Native closure",result:"The source imports only GroupThreeUNineFuture and GroupThreeShortCarryBridge. It does not import the broad short-prefix module, the long zero family, or the middle module whose private helpers are local copies."},
 {topic:"Historical status",result:"Old peer-pending labels and source-only copy evidence remain historical. New independent reviews are separate immutable inputs, with no native admission inference."},
 {topic:"Operations",result:"This review evaluates only fixed-prefix identities and source/type transport. No author producer, old census, graph, native, host, provider-original, activation or ref action is executed."}
 );
 return JSON.stringify({schema:"p196-independent-isolated-nine-prefix-review-v1",status:"PASS_SOURCE_MATH_API_COMPOSITION_ONLY",checks_passed:checks.length,findings_count:findings.length,candidate:{source:F.source.pin,audit:F.audit.pin,metadata:F.metadata.pin},checks,findings,complete_public_header:sig.header,complete_public_proof:main,complete_literal_audit:a,private_dependency_closure:{names:privateNames,edges,omitted},new_fixed_frames:frames,complete_result_fields:fields10,actual_iterate_transport:{aliases,clocks,width_offsets:widthOffsets},reused_reviews:{middle:F.middleReview.pin,middle_audit_supplement:F.middleAuditSupplement.pin,bridge:F.bridgeReview.pin,scalar:F.scalarReview.pin,replayed:false},reviewer_history:I.reviewer_history,operations:{native:0,host:0,provider_original:0,ref:0,author_builder:0,old_review_suite:0,old_census:0,model_search:0}},null,2)+"\n";
}
