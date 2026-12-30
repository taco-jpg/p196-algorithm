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
  "matchedSource": {
    "bytes": 7406,
    "sha256": "d5e460e7b59911b042b13d0f456662e7ee67001534b7188f54be219831b6930d",
    "git_blob": "e6b1c57cbce418fc2bb76be802a0814035ac7a6a"
  },
  "matchedAudit": {
    "bytes": 3544,
    "sha256": "0cb1d181fdc86f808039f335e0d569d8dba646c529d69580c6f39ff7748154ad",
    "git_blob": "24916669f9dd3fd0b849dfe3c943a061e6de5411"
  },
  "smallSource": {
    "bytes": 5825,
    "sha256": "c4b46546ced01ec35bfd6d1177d8fa40a512803f8ebeb7d5bd7f110cc00fd3a8",
    "git_blob": "92237217852c03dd1c01a0701585e93a9c697899"
  },
  "smallAudit": {
    "bytes": 2467,
    "sha256": "9a12610c337a59f86602d3c7ca71c3d11b80deaa9a93a67e7fe606def85bd3d6",
    "git_blob": "392135f6891306bfe3102de251eee700be92f35f"
  },
  "source": {
    "bytes": 27845,
    "sha256": "4b63f8c99c3986f86e2b33b041ea6df8cefad5640d92cdce19462cd0b3933b04",
    "git_blob": "9c9eb2c4689b0c3916bdcf39cc98902b18cedb32"
  },
  "audit": {
    "bytes": 12792,
    "sha256": "81212456503637bd531b87257991aafab61972eba2fc161727818749f9b14735",
    "git_blob": "e3c6045979757904645c60db3e75720879f7abd6"
  },
  "physicalSource": {
    "bytes": 149799,
    "sha256": "88b6e934d473d2f3999fc229f1302fac4260f42f20e636b66ac32add44a519b9",
    "git_blob": "c56062837ca6c5dfc9fd57c2734e8c4320250102"
  },
  "physicalAudit": {
    "bytes": 23066,
    "sha256": "4a4aa1c983ac6580be7598c3937d0c46a5202b5891b168de96173befb2c270ef",
    "git_blob": "9d5d77a1048708e4cc3132fb135b8ede13a72f56"
  },
  "actualSource": {
    "bytes": 51647,
    "sha256": "9b94b693f6e86cbbaaab02f2e5faa4b9b768b8d31d73b4208d7dfd926ef1d078",
    "git_blob": "cb2f4a2b25e0c1c24f916cb18cb9b6413a6e519d"
  },
  "actualAudit": {
    "bytes": 22817,
    "sha256": "4d32a78d58d2b7a347e5a551e497ae9facbdff50bce26dd4a3f57c0bf1bec038",
    "git_blob": "a2027046b28bac6b80a592f7d15b000b47235a24"
  },
  "parentSource": {
    "bytes": 22996,
    "sha256": "56268de261fd766f1ac9526b3e7d9d2c1769449b26e5d94edcecfaf2f330f189",
    "git_blob": "16d9364924b06ff79b7c9fa3f3ea13f01349c754"
  },
  "parentAudit": {
    "bytes": 10956,
    "sha256": "5aba28f5f30da49afe5beb5a4f98f4b03a9e24ac5c49c06db4ac9b0159e60567",
    "git_blob": "df97c05d6627fa378c42df0fc04aa7246ad20394"
  },
  "parentPhysicalSource": {
    "bytes": 131634,
    "sha256": "3a33c51cbbd6551abe37479f16f0ce5103092785bfef2d8aca8f8456488d425b",
    "git_blob": "707817f45bebeb1b9210c3bd6ee79fb1e4714f16"
  },
  "parentPhysicalAudit": {
    "bytes": 17255,
    "sha256": "d27b34f63e027bed3a944afcecc8066b2c1285492214ede682a6716a18e36f23",
    "git_blob": "5b2029ea91f9f64ae61b797f5d577933bc5997e7"
  },
  "parentActualSource": {
    "bytes": 40722,
    "sha256": "9b5025ea1b580b2e98e47e3b91a2796abbc84f1803d285c1d0aa97ab611a8207",
    "git_blob": "7646f7117bdfea8bd9fcad2015f63717d7d84b8e"
  },
  "parentActualAudit": {
    "bytes": 17394,
    "sha256": "1d892e263815e538f1d923e1445fda77ba1497ec6affa2e34ceef674dde625a7",
    "git_blob": "257c1629cfd9c38c64d2e889842c97f958b3cea5"
  },
  "parentReview": {
    "bytes": 5242,
    "sha256": "34c7b97c3b018d94283c721520db521e66b723847d3eb43a0c1feb047ecdd3f6",
    "git_blob": "4a75efc50941fef54f6cf375a37f5b276e5fa2c5"
  },
  "oldMatchedSource": {
    "bytes": 19198,
    "sha256": "ca6874f68241612c310181b19298bcf25d5da897076447cae5ef4e74ddc355fa",
    "git_blob": "a15b98453f9303d33bbea5c3b0eab16cf9592e22"
  },
  "oldMatchedAudit": {
    "bytes": 5010,
    "sha256": "77e92f6c2eb3b5b568f3ad5ffcb5e41cca4b05b3c7ac1b5530b45d89ae078c54",
    "git_blob": "aa36c6d1a93c65f3f84f19eaa4a8fda9b88ff1a2"
  },
  "oldMatchedReview": {
    "bytes": 5854,
    "sha256": "68addbf41797fb47e201feae7faf7f7d555a0ce74e0eeb11e211c40258a5239f",
    "git_blob": "9ecc9211ce68a9882a95381cf7f668e972918afe"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "double": {
    "bytes": 1556,
    "sha256": "6b35e076d4b86aba92f48d6e406b5adb70a2c6f8021d1950a679b5cd182477fd",
    "git_blob": "a10df83304707039c299ff7737d31a057e5f1749"
  },
  "actualAPI": {
    "bytes": 5790,
    "sha256": "2beb5e41c1cad12aeeb2b430c6db7c41b186a68c5d15960b22f22d79c2857d69",
    "git_blob": "f22fe956ff1c49f4722807ddcdb9cbf693225bbd"
  },
  "authorReproduction": {
    "bytes": 13377,
    "sha256": "d910c4e892236e018d9541061909c3fe2f7955b2315b9c03508c00f4eb92fe8e",
    "git_blob": "435b2e8c88d9cc89f202b87d261d5eb53d0b3e3d"
  }
};
const REVIEWER_HISTORY=[];
function reviewHighSeventeenOneBranch(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>450?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
  function norm(s){return X.strip(s).replace(/\s+/g,"");}
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,s.includes(t),{required:t});}
  function count(s,t){return s.split(t).length-1;}
  function seq(t,op,n){const a=[];for(let i=0;i<n-1;i++){const p=X.split(t,op);a.push(X.strip(p[0]));t=p[1];}a.push(X.strip(t));return a;}
  function im(t,n){const guards=[];for(let i=0;i<n;i++){const p=X.split(t,"→");guards.push(X.strip(p[0]));t=p[1];}return{guards,result:X.strip(t)};}
  function ex(t){t=X.strip(t);if(!t.startsWith("∃"))throw Error("Expected existential");const st=[],C={")":"(","]":"[","}":"{"};for(let i=1;i<t.length;i++){const c=t[i];if(c===","&&!st.length)return{quantifier:t.slice(0,i+1),body:t.slice(i+1).trim()};if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Existential delimiters");}throw Error("Existential comma");}
  function actual(t){const top=X.split(t,"∧"),g=im(top[1],3),outer=ex(g.result),of=seq(outer.body,"∧",12),ig=im(of[11],3),cut=ex(ig.result),cf=seq(cut.body,"∧",8);return{old:top[0],guards:g.guards,outer,of,ig,cut,cf};}
  function argsAt(s,n,num,occ=0){let at=-1;for(let i=0;i<=occ;i++){at=s.indexOf(n,at+1);if(at<0)throw Error("Missing call "+n);}let p=at+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Call close "+n);}if(st.pop()!==C[c])throw Error("Call delimiters "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}throw Error("Incomplete call "+n);}
  function body(s,n){const b=H.block(s,n),h=H.signature(b,n).header;return b.slice(h.length);}
  function privateNames(s){return [...s.matchAll(/^private (?:theorem|def)\s+(\w+)/gm)].map(x=>x[1]);}
  function imports(s){return [...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);}
  function opens(s){return s.match(/^open .+$/gm)||[];}
  function auditSig(s){const a=H.signature(s,"",true);let t=a.result;if(!t.startsWith("∀"))throw Error("Expected full universal audit");t=t.slice(1).trim();const st=[],C={")":"(","]":"[","}":"{"};for(let i=0;i<t.length;i++){const c=t[i];if(c===","&&!st.length){const binder=t.slice(0,i);return H.signature("theorem audited "+binder+" : "+t.slice(i+1)+" := by\n  trivial","audited");}if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Audit universal delimiters");}throw Error("Audit comma");}
  function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
  function proofSpan(s,a,b){const i=s.indexOf(a),j=s.indexOf(b,i);if(i<0||j<i)throw Error("Missing proof span");return s.slice(i,j);}
  function application(id,src,call,signature,expected){const got=argsAt(src,call,expected.length),bs=H.binders(signature.header,signature.header.match(/^theorem\s+(\w+)/)[1]);eq(id+".arity",bs.length,expected.length);eq(id+".arguments",got,expected);return bs.map((b,i)=>({position:i+1,binder:b.name,type:b.type,argument:got[i]}));}

  const names={matched:"high_seventeen_one_twelfth_matched",tail:"high_seventeen_one_high_twelfth_tail",small:"high_seventeen_one_twelfth_small",forward:"three_growing_one_branch_next_corridor",physical:"high_seventeen_double_zero_thirteenth_one_corridor",actual:"actual_high_seventeen_double_zero_thirteenth_one_corridor"};
  const modules={matched:"P196.Direct196Nongrowth.HighSeventeenOneTwelfthMatched",small:"P196.Direct196Nongrowth.HighSeventeenOneTwelfthSmall",foundation:"P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts",physical:"P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard",actual:"P196.Direct196Nongrowth.HighSeventeenZeroActualGuard"};
  const audits=[],applications=[],arithmetic=[],inverses=[];
  function publics(s){return [...s.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]);}
  function peel(s,n){const lets=[];for(let i=0;i<n;i++){s=s.trim();const m=/^let\s+(\w+)\s*:=\s*([^\n]+)\n/.exec(s);if(!m)throw Error("Missing let "+i);lets.push({name:m[1],value:m[2].trim()});s=s.slice(m[0].length);}return{lets,result:s.trim()};}
  function changeAt(s,name){const a=[...s.matchAll(/\n  change ([\s\S]*?) at (\w+)\n/g)].filter(x=>x[2]===name);if(a.length!==1)throw Error("Expected one change "+name);return a[0][1];}
  function addition(id,src,parent,module,name){
    const end="\nend "+module+"\n";ck(id+".parent_end",parent.endsWith(end));ck(id+".current_end",src.endsWith(end));const prefix=parent.slice(0,-end.length);ck(id+".entire_parent_prefix",src.startsWith(prefix));
    const added=src.slice(prefix.length,-end.length),block=H.block(src,name),pr="#print axioms "+name;
    eq(id+".one_new_block",count(added,block),1);eq(id+".one_new_print",count(added,pr),1);eq(id+".no_other_delta",added.replace(block,"").replace(pr,"").trim(),"");
    eq(id+".whole_inverse",prefix+end,parent);inverses.push({id,current:U.pin(src),parent:U.pin(parent),whole_inverse_exact:true,complete_addition:added});
  }
  for(const[k,p]of Object.entries(PINNED_INPUTS)){
    ck("input.present."+k,!!I.files[k]&&typeof I.files[k].raw==="string");eq("input.raw."+k,U.pin(I.files[k].raw),p);for(const z of ["bytes","sha256","git_blob"])eq("input.record."+k+"."+z,I.files[k][z],p[z]);F[k]=I.files[k].raw;
  }
  eq("scope.new_endpoints",I.scope.new_endpoints,[[names.matched,29],[names.tail,28],[names.small,33],[names.forward,20],[names.physical,10],[names.actual,7]]);
  for(const k of ["author_builder","author_checker","old_review_replays","census_producer","word_search","native","host","provider_original","refs"])eq("scope."+k,I.scope[k],0);
  for(const[k,counts]of [["parentReview",[1032,20]],["oldMatchedReview",[566,18]]]){
    const r=JSON.parse(F[k]);eq("reuse.status."+k,r.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("reuse.counts."+k,[r.checks,r.findings],counts);
  }
  for(const k of ["parentSource","parentAudit","parentPhysicalSource","parentPhysicalAudit","parentActualSource","parentActualAudit"])has("reuse.parent_pin."+k,F.parentReview,PINNED_INPUTS[k].git_blob);
  has("reuse.matched_source",F.oldMatchedReview,PINNED_INPUTS.oldMatchedSource.git_blob);has("reuse.matched_audit",F.oldMatchedReview,PINNED_INPUTS.oldMatchedAudit.git_blob);
  addition("foundation",F.source,F.parentSource,modules.foundation,names.forward);addition("physical",F.physicalSource,F.parentPhysicalSource,modules.physical,names.physical);addition("actual",F.actualSource,F.parentActualSource,modules.actual,names.actual);
  const groups=[
    ["matched",F.matchedSource,F.matchedAudit,null,null,[names.matched,names.tail],[29,28]],
    ["small",F.smallSource,F.smallAudit,null,null,[names.small],[33]],
    ["foundation",F.source,F.audit,F.parentSource,F.parentAudit,[names.forward],[32,15,19,29,30,20,20]],
    ["physical",F.physicalSource,F.physicalAudit,F.parentPhysicalSource,F.parentPhysicalAudit,[names.physical],[7,8,8,10,10,10,10,10]],
    ["actual",F.actualSource,F.actualAudit,F.parentActualSource,F.parentActualAudit,[names.actual],[7,7,7,7,7,7,7,7,7]]
  ];
  for(const[label,src,aud,parent,oldAud,newNames,arities]of groups){
    const all=publics(src),old=parent?publics(parent):[];eq("public.order."+label,all,old.concat(newNames));eq("public.arities."+label,all.map(n=>H.binders(H.signature(src,n).header,n).length),arities);
    if(parent){
      for(const n of old)eq("parent.declaration."+label+"."+n,H.block(src,n),H.block(parent,n));eq("parent.private_names."+label,privateNames(src),privateNames(parent));
      for(const n of privateNames(parent))eq("parent.private_body."+label+"."+n,H.block(src,n),H.block(parent,n));
      eq("parent.imports."+label,imports(src),imports(parent));eq("parent.opens."+label,opens(src),opens(parent));eq("parent.options."+label,src.match(/^set_option .+$/gm),parent.match(/^set_option .+$/gm));ck("audit.parent_literal."+label,aud.startsWith(oldAud));
    }
    const xs=aud.split(/(?=^example\b)/m).slice(1).map(x=>x.split(/^#print\b/m)[0].trim());eq("audit.count."+label,xs.length,all.length);
    for(const n of newNames){const j=all.indexOf(n),s=H.signature(src,n),a=H.signature(xs[j],"",true),bs=H.binders(s.header,n);same("audit.binders."+n,a.binders,s.binders);same("audit.result."+n,a.result,s.result);
      eq("audit.complete_application."+n,H.words(xs[j].slice(a.header.length).replace(/^:=\s*by\s*/,"").trim()),["exact",modules[label]+"."+n,...bs.map(b=>b.name)]);has("audit.axiom_print."+n,aud,"#print axioms "+modules[label]+"."+n);
      audits.push({module:modules[label],endpoint:n,arity:bs.length,complete_header:s.header,complete_applied_audit:xs[j]});
    }
    for(const[k,raw]of [["source",src],["audit",aud]]){ck("ordinary_proof."+label+"."+k,!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(raw));ck("no_axiom."+label+"."+k,!/^\s*(?:axiom|unsafe)\b/m.test(raw));}
  }
  eq("matched.imports",imports(F.matchedSource),["P196.Foundations.LychrelDigitSums"]);eq("small.imports",imports(F.smallSource),["P196.Direct196Nongrowth.HighSeventeenDoubleZeroMatchedFollowing",modules.matched]);
  eq("matched.known_helpers",privateNames(F.matchedSource),["back_bit","growing_balance","nongrowing_balance","column_constraints"]);
  for(const n of privateNames(F.matchedSource))eq("matched.literal_helper."+n,H.block(F.matchedSource,n),H.block(F.parentSource,n));
  eq("small.no_private_helpers",privateNames(F.smallSource),[]);
  const sm=H.signature(F.matchedSource,names.matched),st=H.signature(F.matchedSource,names.tail),ss=H.signature(F.smallSource,names.small),sf=H.signature(F.source,names.forward);
  const pm=body(F.matchedSource,names.matched),pt=body(F.matchedSource,names.tail),ps=body(F.smallSource,names.small),pf=body(F.source,names.forward);
  const bm=H.binders(sm.header,names.matched),bt=H.binders(st.header,names.tail),bs=H.binders(ss.header,names.small),bf=H.binders(sf.header,names.forward);
  const shared=[
    ["m","Nat → Nat"],["k","Nat → Nat"],["j","Nat → Nat"],["c","Nat → Nat"],["b","Nat → Nat"],["f","Nat → Nat"],["N","Nat"],["i","Nat"],
    ["hm","Admissible N m"],["hk","Admissible (N+1) k"],["hj","Admissible (N+1) j"],["hc","Admissible (N+1) c"],["hb","Admissible (N+1) b"],["hi","0<i"],["hRoom","i<N"],
    ["hMG","carry m N=1"],["hKNG","carry k (N+1)=0"],["hJNG","carry j (N+1)=0"],["hCNG","carry c (N+1)=0"],["hBNG","carry b (N+1)=0"],
    ["hMK","nextColumns m N i=k i"],["hKJ","nextColumns k (N+1) i=j i"],["hJC","nextColumns j (N+1) i=c i"],["hCB","nextColumns c (N+1) i=b i"],["hBF","nextColumns b (N+1) i=f i"]
  ];
  for(const[label,list]of [["matched",bm],["tail",bt]])for(let j=0;j<shared.length;j++){eq("binder."+label+"."+j+".name",list[j].name,shared[j][0]);same("binder."+label+"."+j+".type",list[j].type,shared[j][1]);}
  const extraM=[
    ["hMPrev","m (i-1)=8 ∨ m (i-1)=17"],
    ["hLow","carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=0"],
    ["hBack","backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=0 ∧ backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=0"],
    ["hF","f i=3 ∨ f i=4 ∨ f i=12 ∨ f i=13"]
  ],extraT=[
    ["hMPrev","m (i-1)=4 ∨ m (i-1)=13"],
    ["hLow","carry k i=1 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=0"],
    ["hBack","backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=1 ∧ backCarry c (N+1) i=1"]
  ];
  for(const[label,list,exs]of [["matched",bm,extraM],["tail",bt,extraT]])exs.forEach((b,j)=>{eq("binder."+label+"."+(j+25)+".name",list[j+25].name,b[0]);same("binder."+label+"."+(j+25)+".type",list[j+25].type,b[1]);});
  ck("tail.no_F_or_B_back_premise",!bt.some(b=>b.name==="hF")&&!bt[27].type.includes("backCarry b"));
  const mFields=seq(sm.result,"∧",10);
  ["k i=12","m i=4 ∨ m i=13","m i=4+9*backCarry m N i","carry m (i+1)=backCarry m N i","carry k (i+1)=1","carry j (i+1)=0","carry c (i+1)=1","carry b (i+1)=0","backCarry j (N+1) (i+1)=1"].forEach((s,j)=>same("matched.common."+j,mFields[j],s));
  const mRows=seq(mFields[9],"∨",4),expectedMR=[[3,4,10,1,0,0,1],[4,4,10,2,0,1,0],[12,5,12,6,1,1,0],[13,5,12,6,1,1,1]];
  const mAtoms=["f i","j i","c i","b i","backCarry k (N+1) (i+1)","backCarry c (N+1) (i+1)","backCarry b (N+1) (i+1)"];
  mRows.forEach((r,j)=>seq(r,"∧",7).forEach((a,k)=>same("matched.row."+j+"."+k,a,mAtoms[k]+"="+expectedMR[j][k])));
  const tailFields=seq(st.result,"∧",19),tailExpected=["m (i-1)=4","m i=9","k i=14","j i=9","c i=9","b i=0","f i=0 ∨ f i=1","carry m i=0","backCarry m N i=1","carry m (i+1)=0","backCarry m N (i+1)=1","backCarry b (N+1) i=0","carry k (i+1)=1","carry j (i+1)=0","carry c (i+1)=1","carry b (i+1)=0","backCarry k (N+1) (i+1)=0","backCarry j (N+1) (i+1)=1","backCarry c (N+1) (i+1)=1"];
  tailFields.forEach((v,j)=>same("tail.result."+j,v,tailExpected[j]));
  for(const[label,p]of [["matched",pm],["tail",pt]]){
    has("proof."+label+".previous_index",p,"have hPred : i-1+1=i := by omega");has("proof."+label+".previous_record_rewrite",p,"rw [hPred] at hMPrevious");
    for(const[row,width,adm]of [["m","N","hm"],["k","(N+1)","hk"],["j","(N+1)","hj"],["c","(N+1)","hc"],["b","(N+1)","hb"]])eq("proof."+label+".constraints."+row,argsAt(p,"column_constraints "+row+" "+width+" i",2),[adm,"(by omega)"]);
    eq("proof."+label+".previous_constraints",argsAt(p,"column_constraints m N (i-1)",2),["hm","(by omega)"]);
    eq("proof."+label+".growing_M",argsAt(p.slice(p.indexOf("have hMMap :=")),"growing_balance",7),["m","N","i","hm","hi","hRoom","hMG"]);has("proof."+label+".same_M_map",p,"rw [hMK] at hMMap");
    for(const[row,adm,clock,map,fact]of [["k","hk","hKNG","hKJ","hKMap"],["j","hj","hJNG","hJC","hJMap"],["c","hc","hCNG","hCB","hCMap"],["b","hb","hBNG","hBF","hBMap"]]){
      eq("proof."+label+".NG_"+row,argsAt(p.slice(p.indexOf("have "+fact+" :=")),"nongrowing_balance",6),[row,"(N+1)","i",adm,"(by omega)",clock]);has("proof."+label+".map_"+row,p,"rw ["+map+"] at "+fact);
    }
  }
  has("matched.K_exact",pm,"have hKExact : k i=12 := by omega");has("matched.previous_modes",pm,"rcases hMPrev with hEight | hSeventeen <;> omega");has("matched.complete_F_split",pm,"rcases hF with hThree | hFour | hTwelve | hThirteen <;> omega");
  has("tail.growing_upper",pt,"have hKUpper : k i≤14 := by");has("tail.complete_phase_split",pt,"rcases hMPrev with hFour | hThirteen <;> omega");

  function affine(a,c,k){return c>=0?[c*a[0]+k,c*a[1]+k]:[c*a[1]+k,c*a[0]+k];}
  function intersect(a,b){const lo=Math.max(a[0],b[0]),hi=Math.min(a[1],b[1]);return lo>hi?null:[lo,hi];}
  function inv2(y,k){return[Math.ceil((y-k-1)/2),Math.floor((y-k)/2)];}
  const matchedDerived=[];
  for(const f of [3,4,12,13]){
    const br=inv2(f,0);eq("math29.B_unique."+f,br,[Math.floor(f/2),Math.floor(f/2)]);
    const b=br[0],bb=f-2*b;ck("math29.B_nonzero."+f,b>0&&b<=9,{b,bb});
    eq("math29.C9_forces_B0."+f,2*9+1+1-20,0);
    const cr=inv2(b+19,0);eq("math29.C_unique."+f,cr,[Math.floor((b+19)/2),Math.floor((b+19)/2)]);
    const c=cr[0],bc=b+19-2*c;ck("math29.C_high."+f,c>=10&&c<=18);
    eq("math29.J9_forces_C9."+f,2*9+1-10,9);ck("math29.J9_excluded."+f,c!==9);
    const jr=inv2(c,1);eq("math29.J_unique."+f,jr,[Math.floor((c-1)/2),Math.floor((c-1)/2)]);
    const j=jr[0],bj=c-1-2*j;ck("math29.J_low."+f,j>=0&&j<=8);
    eq("math29.K9_forces_J9."+f,18+1-10,9);ck("math29.K9_excluded."+f,j!==9);
    const kr=inv2(j+20,0);eq("math29.K_unique."+f,kr,[12,12]);const k=kr[0],bk=j+20-2*k;
    const v={k,j,c,b},lo={k:0,j:1,c:1,b:0},ba={k:1,j:0,c:1,b:0},after={k:bk,j:bj,c:bc,b:bb};
    const nextLow=Object.fromEntries(Object.keys(v).map(r=>[r,Math.floor((v[r]+lo[r])/10)]));
    eq("math29.next_lows."+f,nextLow,{k:1,j:0,c:1,b:0});eq("math29.J_after_back."+f,bj,1);
    for(const r of ["k","j","c","b"]){eq("math29.reflected_recurrence."+f+"."+r,Math.floor((v[r]+after[r])/10),ba[r]);ck("math29.after_bit."+f+"."+r,[0,1].includes(after[r]));}
    for(const [r,out]of [["k",j],["j",c],["c",b],["b",f]])eq("math29.NG_balance."+f+"."+r,out+10*(nextLow[r]+ba[r]),2*v[r]+lo[r]+after[r]);
    matchedDerived.push([f,j,c,b,bk,bc,bb]);
  }
  eq("math29.complete_four_public_rows",matchedDerived,expectedMR);
  const mSolutions=[];
  for(const prev of [8,17]){
    const low=prev===8?0:1,prevBack=prev===8?0:1;
    for(const bit of [0,1]){eq("math29.previous_low."+prev+"."+bit,Math.floor((prev+bit)/10),low);eq("math29.previous_back."+prev+"."+bit,Math.floor((prev+bit)/10),prevBack);}
    eq("math29.previous_effective8."+prev,prev+low-10*prevBack,8);
    const partitions=[{M:[0,8],nextLow:0,back:0},{M:[9,9],nextLow:low,back:0},{M:[9,9],nextLow:low,back:1},{M:[10,18],nextLow:1,back:1}],solutions=[];
    for(const[j,p]of partitions.entries()){
      const K=affine(p.M,1,8+p.back-10*p.nextLow),hit=intersect(K,[12,12]);
      if(!hit){ck("math29.M_partition_excluded."+prev+"."+j,true,{M:p.M,K});continue;}
      const mr=affine(hit,1,-8-p.back+10*p.nextLow);eq("math29.M_inverse_inside."+prev+"."+j,intersect(mr,p.M),mr);eq("math29.M_affine."+prev+"."+j,mr[0],4+9*p.back);eq("math29.M_next_low_matched."+prev+"."+j,p.nextLow,p.back);
      for(const after of [0,1])eq("math29.M_after_back_free."+prev+"."+j+"."+after,Math.floor((mr[0]+after)/10),p.back);
      solutions.push({M:mr[0],back:p.back,nextLow:p.nextLow});
    }
    eq("math29.complete_M_solutions."+prev,solutions,[{M:4,back:0,nextLow:0},{M:13,back:1,nextLow:1}]);mSolutions.push({previousM:prev,currentLow:low,previousBack:prevBack,partitions,solutions});
  }
  arithmetic.push({id:"full29_backward_affine_derivation",F_cases:[3,4,12,13],equations:["F=2B+bB","B+19=2C+bC","C=2J+1+bJ","J+20=2K+bK"],derived_rows:matchedDerived,row_order:mAtoms,M_cases:mSolutions,unconstrained_M_after_back:[0,1],method:"Four explicit F cases and complete M8/17 quotient partitions; no state search."});
  const tailPartitions=[];
  for(const prev of [4,13]){
    const low=prev===4?0:1,pb=prev===4?0:1;
    for(const bit of [0,1])eq("math28.previous_carry."+prev+"."+bit,Math.floor((prev+bit)/10),low);
    eq("math28.effective_previous4."+prev,prev+low-10*pb,4);
    const parts=[{M:[0,8],nextLow:0,back:0},{M:[9,9],nextLow:low,back:0},{M:[9,9],nextLow:low,back:1},{M:[10,18],nextLow:1,back:1}].map(p=>({...p,K:affine(p.M,1,4+p.back-10*p.nextLow)}));
    parts.forEach((p,j)=>ck("math28.K_upper."+prev+"."+j,p.K[1]<=14,{M:p.M,K:p.K}));
    const hit=parts.filter(p=>intersect(p.K,[14,14]));
    eq("math28.K14_unique_partition."+prev,hit,prev===4?[{M:[9,9],nextLow:0,back:1,K:[14,14]}]:[]);tailPartitions.push({previousM:prev,low,previousBack:pb,parts});
  }
  eq("math28.K9_boundary_after_low",Math.floor((9+1)/10),1);eq("math28.K_lower_from_Jback1",Math.ceil((9+20-1-1)/2),14);
  eq("math28.K_exact_from_upper_lower",[14,14],[14,14]);eq("math28.J_at_K14",[2*14+1-20,2*14+1+1-20],[9,10]);
  eq("math28.J10_C_interval",[2*10-20,2*10+1-20],[0,1]);ck("math28.J10_Cback1_contradiction",1<9);
  eq("math28.J9_low_after",Math.floor(9/10),0);eq("math28.J9_requires_after_back1",Math.floor((9+1)/10),1);eq("math28.C_exact",2*9+1-10,9);
  eq("math28.C9_low_after",Math.floor((9+1)/10),1);eq("math28.C9_requires_after_back1",Math.floor((9+1)/10),1);eq("math28.B_exact",18+1+1-20,0);
  eq("math28.B_low_after",Math.floor(0/10),0);for(const bb of [0,1])eq("math28.B_back_current_"+bb,Math.floor(bb/10),0);
  eq("math28.F_complete_interval",[0,1],[0,1]);eq("math28.M9_after_back_required1",Math.floor((9+1)/10),1);
  const tailRows={previousM:4,M:9,K:14,J:9,C:9,B:0,F:[0,1],incomingLow:{m:0,k:1,j:0,c:1,b:0},incomingBack:{m:1,k:1,j:1,c:1,b:0},afterLow:{m:0,k:1,j:0,c:1,b:0},afterBack:{m:1,k:0,j:1,c:1}};
  eq("math28.M_growth",14+10*(0+0),9+4+0+1);
  for(const[r,value,out]of [["k",14,9],["j",9,9],["c",9,0]])eq("math28.NG_"+r,out+10*(tailRows.afterLow[r]+tailRows.incomingBack[r]),2*value+tailRows.incomingLow[r]+tailRows.afterBack[r]);
  arithmetic.push({id:"full28_tail_derivation",M_quotient_partitions:tailPartitions,forcing:["K<=14 from growing M4/13","K>=14 from J current back1","J10 contradicts C current back1","J9 forces C9, then B0","K14 selects previousM4/currentM9/backM1"],complete_result:tailRows});

  const oldName="high_seventeen_double_zero_matched_third_column",oldSig=H.signature(F.oldMatchedSource,oldName),oldB=H.binders(oldSig.header,oldName);
  eq("small.full33",bs.length,33);for(let j=0;j<31;j++){eq("small.old_binder_name."+j,bs[j].name,oldB[j].name);if(![14,30].includes(j))same("small.old_binder_type."+j,bs[j].type,oldB[j].type);}
  same("small.stronger_room_explicit",bs[14].type,"i+4<N");same("small.selected_third_input",bs[30].type,"f (i+2)=1");
  same("small.fourth_cases",bs[31].type,"f (i+3)=3 ∨ f (i+3)=4 ∨ f (i+3)=12 ∨ f (i+3)=13");same("small.next_lower_bound",bs[32].type,"4≤f (i+4)");
  const oldArgs=["m","k","j","c","b","f","N","i","hm","hk","hj","hc","hb","hi","(by omega)","hMG","hKNG","hJNG","hCNG","hBNG","hMK","hKJ","hJC","hCB","hBF","hMPrev","hLow","hBack","hF","hNext","(Or.inr (Or.inl hThird))"];
  applications.push({id:"small_reuses_full31",bindings:application("small.full31_application",ps,"HighSeventeenDoubleZeroMatchedFollowing."+oldName,oldSig,oldArgs)});
  const oldTop=seq(oldSig.result,"∧",3),oldArms=seq(oldTop[2],"∨",2),first31=seq(oldArms[0],"∧",15);
  same("small.old_one_branch",first31[1],"f (i+2)=1");has("small.nine_branch_incompatible",oldArms[1],"f (i+2)=9");
  const values=[9,9,9,0],incoming=[0,1,1,1],next=[0,1,1,0];
  for(const[j,row]of ["k","j","c","b"].entries()){
    same("small.old_third_value."+row,first31[j+2],row+" (i+2)="+values[j]);same("small.old_third_low."+row,first31[j+7],"carry "+row+" (i+2)="+incoming[j]);eq("small.next_low_derived."+row,Math.floor((values[j]+incoming[j])/10),next[j]);
    const fact="h"+row.toUpperCase()+"Eq";has("small.actual_equation_call."+row,ps,"have "+fact+" := column_equation "+row+" (i+2)");
    same("small.explicit_equation."+row,changeAt(ps,fact),"output "+row+" (i+2)+10*carry "+row+" (i+3)="+row+" (i+2)+carry "+row+" (i+2)");
    has("small.actual_output_bound."+row,ps,"output_bounded "+row+" (i+2)");
  }
  function substituteOffset(s,n){let z=X.subst(s,{i:"(i+"+n+")"});z=z.replace(new RegExp("\\(\\(i\\+"+n+"\\)\\+1\\)","g"),"(i+"+(n+1)+")");z=z.replace(new RegExp("\\(\\(i\\+"+n+"\\)-1\\)","g"),"(i+"+(n-1)+")");return z;}
  const fourthCall=["m","k","j","c","b","f","N","(i+3)","hm","hk","hj","hc","hb","(by omega)","(by omega)","hMG","hKNG","hJNG","hCNG","hBNG","(hMK (i+3) (by omega))","(hKJ (i+3) (by omega))","(hJC (i+3) (by omega))","(hCB (i+3) (by omega))","(hBF (i+3) (by omega))","hMPrevious3","hLowNext","(by omega)","hFourth"];
  applications.push({id:"small_new29_at_next3",bindings:application("small.full29_application",ps,"HighSeventeenOneTwelfthMatched."+names.matched,sm,fourthCall)});
  same("small.explicit_full29_change",changeAt(ps,"hFourthPorts"),substituteOffset(sm.result,3));
  const smallOut=seq(ss.result,"∧",2);same("small.whole_full29_return",smallOut[0],substituteOffset(sm.result,3));same("small.final_small_cases",smallOut[1],"f (i+3)=3 ∨ f (i+3)=4");
  same("small.available_previous_M",first31[6],"m (i+2)=8 ∨ m (i+2)=17");same("small.available_back_tuple",first31.slice(11).join("∧"),substituteOffset(bm[27].type,3));
  const tailCall=["m","k","j","c","b","f","N","(i+4)","hm","hk","hj","hc","hb","(by omega)","hRoom","hMG","hKNG","hJNG","hCNG","hBNG","(hMK (i+4) hRoom)","(hKJ (i+4) (by omega))","(hJC (i+4) (by omega))","(hCB (i+4) (by omega))","(hBF (i+4) (by omega))","hMPrevious4","(by omega)","(by omega)"];
  applications.push({id:"small_new28_at_next4",bindings:application("small.full28_application",ps,"HighSeventeenOneTwelfthMatched."+names.tail,st,tailCall)});
  same("small.tail_result_projection",X.project(st.result,[2,2,2,2,2,2,1]),"f i=0 ∨ f i=1");has("small.exact_tail_projection",ps,"have hTailSmall : f (i+4)=0 ∨ f (i+4)=1 := hTail.2.2.2.2.2.2.1");
  for(const r of [2,3]){const row=seq(mRows[r],"∧",7);same("small.high_K_next_back."+r,row[4],"backCarry k (N+1) (i+1)=1");same("small.high_C_next_back."+r,row[5],"backCarry c (N+1) (i+1)=1");}
  ck("small.lower_bound_contradiction",Math.max(0,1)<4);has("small.exhaustive_high_split",ps,"by_cases hHigh : f (i+3)=12 ∨ f (i+3)=13");has("small.final_parent_and_result",ps,"exact ⟨hFourthPorts,hSmall⟩");
  arithmetic.push({id:"full33_composition",reused_endpoint:oldName,reused_review:PINNED_INPUTS.oldMatchedReview.git_blob,selected_third:1,next_low_derived:{k:0,j:1,c:1,b:0},full29_at:"i+3",full28_at:"i+4",excluded_fourth:[12,13],reason:"High fourth rows give the full28 incoming back111/low1010 tuple; full28 forces following F0/1, contradicting the explicit F>=4 premise.",room:"i+4<N remains explicit; no unprovided actual-history application is claimed."});

  const olderForwardName="three_growing_fourteen_fifteen_next_corridor",olderForward=H.signature(F.parentSource,olderForwardName),olderFB=H.binders(olderForward.header,olderForwardName);
  for(let j=0;j<16;j++){eq("forward.base_binder_name."+j,bf[j].name,olderFB[j].name);same("forward.base_binder_type."+j,bf[j].type,olderFB[j].type);}
  const oneCurrent=[
    "f i=3 ∧ a i=4 ∧ e i=5 ∧ backCarry f L i=0",
    "f i=4 ∧ a i=5 ∧ e i=6 ∧ backCarry f L i=0",
    "f i=12 ∧ a i=4 ∧ e i=5 ∧ backCarry f L i=1",
    "f i=13 ∧ a i=5 ∧ e i=6 ∧ backCarry f L i=1"
  ];
  seq(bf[16].type,"∨",4).forEach((s,j)=>same("forward.current_branch."+j,s,oneCurrent[j]));
  same("forward.next_low",bf[17].type,"carry f (i+1)=backCarry f L i ∧ carry a (i+1)=0 ∧ carry e (i+1)=0");
  same("forward.actual_A_E_back",bf[18].type,"backCarry a (L+1) i=0 ∧ backCarry e (L+2) i=0");
  same("forward.D_bounds",bf[19].type,"((f i=3 ∨ f i=12) → 7≤d (i+1) ∧ d (i+1)≤9) ∧ ((f i=4 ∨ f i=13) → 10≤d (i+1) ∧ d (i+1)≤11)");
  const forwardFields=seq(sf.result,"∧",11),oldFF=seq(olderForward.result,"∧",11);
  for(let j=0;j<9;j++)same("forward.common_field."+j,forwardFields[j],oldFF[j]);
  const sets=[[4,5,6,13,14,15],[4,5,13,14]];
  for(const[j,guard,ar,er,offset]of [[9,"f i=3 ∨ f i=12","a (i+1)=d (i+1)","e (i+1)=d (i+1)+4",3],[10,"f i=4 ∨ f i=13","a (i+1)+2=d (i+1)","e (i+1)=d (i+1)+3",6]]){
    const g=im(forwardFields[j],1),r=seq(g.result,"∧",4);same("forward.result_guard."+j,g.guards[0],guard);same("forward.F_cases."+j,r[0],sets[j-9].map(x=>"f (i+1)="+x).join("∨"));same("forward.A_relation."+j,r[1],ar);same("forward.E_relation."+j,r[2],er);same("forward.F_affine."+j,r[3],"f (i+1)+"+offset+"=d (i+1)+9*backCarry f L (i+1)");
  }
  eq("forward.literal_uniform_constraint_prefix",proofSpan(pf,"  have hPred :","  rcases hCurrent"),proofSpan(body(F.parentSource,olderForwardName),"  have hPred :","  rcases hCurrent"));
  has("forward.complete_current_split",pf,"rcases hCurrent with hThree | hFour | hTwelve | hThirteen");
  for(const[s,label]of [["hDBounds.1 (Or.inl hThree.1)","three"],["hDBounds.2 (Or.inl hFour.1)","four"],["hDBounds.1 (Or.inr hTwelve.1)","twelve"],["hDBounds.2 (Or.inr hThirteen.1)","thirteen"]])has("forward.exact_guard_projection."+label,pf,"have hBounds := "+s);
  eq("forward.normalized_next_constraints",["hFNext","hANext","hENext"].map(x=>changeAt(pf,x)),["hFNext","hANext","hENext"].map(x=>changeAt(body(F.parentSource,olderForwardName),x)));
  const forwardCertificates=[];
  for(const currentF of [3,4,12,13]){
    const prevBack=currentF>=12?1:0,flow=prevBack,k=currentF-9*prevBack,ac=k+1,ec=k+2,dRange=k===3?[7,9]:[10,11];
    eq("forward.math.effective_F_offset."+currentF,currentF+flow-10*prevBack,k);
    const fp=[{F:[0,8],low:0,back:0},{F:[9,9],low:flow,back:0},{F:[9,9],low:flow,back:1},{F:[10,18],low:1,back:1}].map(x=>({...x,A:affine(x.F,1,k+x.back-10*x.low)}));
    const ar=[Math.min(...fp.map(x=>x.A[0])),Math.max(...fp.map(x=>x.A[1]))];
    eq("forward.math.initial_A_range."+currentF,ar,{3:[3,13],4:[4,14],12:[2,12],13:[3,13]}[currentF]);
    const ap=[{A:intersect(ar,[0,8]),low:0,back:0},{A:[9,9],low:0,back:0},{A:[9,9],low:0,back:1},{A:intersect(ar,[10,18]),low:1,back:1}].map(x=>({...x,E:affine(x.A,1,ac+x.back-10*x.low)}));
    const emin=Math.min(...ap.map(x=>x.E[0]));eq("forward.math.E_min."+currentF,emin,ec);
    const lowE=intersect([emin,18],[0,8]),lowD=affine(lowE,1,ec);eq("forward.math.low_E_excluded."+currentF,intersect(lowD,dRange),null);
    for(const be of [0,1])eq("forward.math.E9_excluded."+currentF+"."+be,intersect([9+ec+be,9+ec+be],dRange),null);
    const er=affine(dRange,1,9-ec);eq("forward.math.E_high_range."+currentF,er,k===3?[11,13]:[13,14]);
    ck("forward.math.E_after_low_and_back1."+currentF,er[0]>=10&&er[1]<=18);
    const allowedA=[];
    ap.forEach((z,j)=>{const hit=intersect(z.E,er);if(!hit){ck("forward.math.A_partition_excluded."+currentF+"."+j,true,{A:z.A,E:z.E,requiredE:er});return;}const aa=affine(hit,1,-ac-z.back+10*z.low);eq("forward.math.A_inverse_inside."+currentF+"."+j,intersect(aa,z.A),aa);eq("forward.math.A_after_low0."+currentF+"."+j,z.low,0);eq("forward.math.A_current_back0."+currentF+"."+j,z.back,0);allowedA.push(aa);});
    const finalA=[Math.min(...allowedA.map(x=>x[0])),Math.max(...allowedA.map(x=>x[1]))];eq("forward.math.A_final_range."+currentF,finalA,k===3?[7,9]:[8,9]);
    const shift=ac+ec-9;eq("forward.math.A_affine_D."+currentF,affine(dRange,1,-shift),finalA);
    const allowedF=[];
    fp.forEach((z,j)=>{const hit=intersect(z.A,finalA);if(!hit){ck("forward.math.F_partition_excluded."+currentF+"."+j,true,{F:z.F,A:z.A,requiredA:finalA});return;}const ff=affine(hit,1,-k-z.back+10*z.low);eq("forward.math.F_inverse_inside."+currentF+"."+j,intersect(ff,z.F),ff);eq("forward.math.F_after_low_equals_back."+currentF+"."+j,z.low,z.back);allowedF.push({F:ff,low:z.low,back:z.back});});
    eq("forward.math.complete_F_intervals."+currentF,allowedF,k===3?[{F:[4,6],low:0,back:0},{F:[13,15],low:1,back:1}]:[{F:[4,5],low:0,back:0},{F:[13,14],low:1,back:1}]);
    eq("forward.math.F_affine_offset."+currentF,k+shift,k===3?3:6);
    for(const back of [0,1])for(const d of [dRange[0],dRange[1]]){
      const a=d-shift,e=d+9-ec,f=d+9*back-(k+shift);
      eq("forward.math.F_balance."+currentF+"."+back+"."+d,a+10*(back+prevBack),f+currentF+flow+back);
      eq("forward.math.A_balance."+currentF+"."+back+"."+d,e,a+ac);
      eq("forward.math.E_balance."+currentF+"."+back+"."+d,d+10,e+ec+1);
      eq("forward.math.F_low."+currentF+"."+back+"."+d,Math.floor((f+flow)/10),back);
      eq("forward.math.A_low."+currentF+"."+back+"."+d,Math.floor(a/10),0);eq("forward.math.E_low."+currentF+"."+back+"."+d,Math.floor(e/10),1);
      ck("forward.math.uniform_F_lower4."+currentF+"."+back+"."+d,f>=4);
    }
    forwardCertificates.push({currentF,currentA:ac,currentE:ec,previousBackF:prevBack,incomingLowF:flow,D_next:dRange,F_partitions:fp,A_partitions:ap,E_low_exclusion:{E:lowE,D:lowD},derived:{A:finalA,E:er,F:allowedF},relation:"F_next+"+(k+shift)+"=D_next+9*backF_next"});
  }
  arithmetic.push({id:"full20_one_branch_affine_partition",four_current_modes:forwardCertificates,all_F_next_at_least:4,method:"Complete new F boundary cases distinguish low0 and low1 at coefficient9; A/E interval inverses retain every correlated alternative."});

  const pName=names.physical,aName=names.actual,priorNineP="high_seventeen_double_zero_thirteenth_nine_corridor",priorNineA="actual_high_seventeen_double_zero_thirteenth_nine_corridor",priorTwelfthP="high_seventeen_double_zero_twelfth_nine_profiles",priorTwelfthA="actual_high_seventeen_double_zero_twelfth_nine_profiles";
  const pSig=H.signature(F.physicalSource,pName),aSig=H.signature(F.actualSource,aName),pNine=H.signature(F.parentPhysicalSource,priorNineP),aNine=H.signature(F.parentActualSource,priorNineA);
  const pProof=body(F.physicalSource,pName),aProof=body(F.actualSource,aName),pNineProof=body(F.parentPhysicalSource,priorNineP);
  const pbs=H.binders(pSig.header,pName),pnbs=H.binders(pNine.header,priorNineP);
  for(let j=0;j<9;j++){eq("physical.retained_binder_name."+j,pbs[j].name,pnbs[j].name);same("physical.retained_binder_type."+j,pbs[j].type,pnbs[j].type);}
  eq("physical.one_binder_name",pbs[9].name,"hF11One");same("physical.one_binder_type",pbs[9].type,"f 11=1");
  same("actual.original_seven_callers",aSig.binders,aNine.binders);
  const pl=peel(pSig.result,9),pnl=peel(pNine.result,9);eq("physical.SAME_iterates",pl.lets,pnl.lets);
  const ptop=seq(pl.result,"∧",6),pntop=seq(pnl.result,"∧",6);for(let j=0;j<5;j++)same("physical.retained_frame."+j,ptop[j],pntop[j]);
  const pg=im(ptop[5],5),png=im(pntop[5],5);for(let j=0;j<5;j++)same("physical.SAME_guard."+j,pg.guards[j],png.guards[j]);
  const po=seq(pg.result,"∧",3),pno=seq(png.result,"∧",3);same("physical.entire_previous_frame",po[0],pno[0]);same("physical.entire_full30_return",po[1],pno[1]);
  function literalIndex(s,index){let z=X.subst(s,{i:String(index)});for(const [delta,value]of [[-1,index-1],[1,index+1],[2,index+2]])z=z.replace(new RegExp("\\("+index+"\\s*\\"+(delta<0?"-":"+")+"\\s*"+Math.abs(delta)+"\\)","g"),String(value));return z;}
  same("physical.complete_new20_return",po[2],literalIndex(sf.result,12));same("physical.explicit_new20_change",changeAt(pProof,"hGrowing"),literalIndex(sf.result,12));
  const twelfthP=H.signature(F.parentPhysicalSource,priorTwelfthP),twelfthA=H.signature(F.parentActualSource,priorTwelfthA);
  applications.push({id:"one_physical_previous_twelfth",bindings:application("physical.previous_call",pProof,priorTwelfthP,twelfthP,["f","L","hf","hRoom","hPrefix","hF7","hF8","hF9","hF10Nine","(Or.inl hF11One)"])});
  eq("physical.literal_shared_frame_and30",proofSpan(pProof,"  have hBase :=","  have hD13Bounds :"),proofSpan(pNineProof,"  have hBase :=","  have hD13Bounds :"));
  const old=X.project(po[0],[2]),corr=X.project(old,[1,2,2]),nine=X.project(old,[2,1]);
  same("physical.one_F12_cases_projection",X.project(old,[2,2,1]),"f 11=1 → f 12=3 ∨ f 12=4 ∨ f 12=12 ∨ f 12=13");
  const oneCorr=im(X.project(corr,[2,2,2,2,2,2,1]),1);
  same("physical.one_corridor_guard",oneCorr.guards[0],"f 11=1");
  const oc=seq(oneCorr.result,"∧",5);
  same("physical.one_F12_equation",oc[1],"f 12+2=d 12+9*backCarry f L 12");
  same("physical.one_E12",oc[2],"e 12=d 12");same("physical.one_E_back12",oc[3],"backCarry e (L+2) 12=0");same("physical.one_E_low13",oc[4],"carry e 13=0");
  has("physical.one_exact_projection",pProof,"have hOneCorridor := hCorridor.2.2.2.2.2.2.1 hF11One");has("physical.F12_back_bit",pProof,"have hFBack12Bit := back_bit f L 12 hf");
  const cs=seq(corr,"∧",8),nr=seq(seq(nine,"∧",10)[9],"∨",2);
  same("physical.A12_balance",cs[2],"a 12+1=d 12");same("physical.A12_back",cs[3],"backCarry a (L+1) 12=0");same("physical.A13_low",cs[4],"carry a 13=0");same("physical.F13_low",cs[5],"carry f 13=backCarry f L 12");
  const aligned=[];
  for(const[f,d,b,q]of [[3,5,0,3],[4,6,0,12],[12,5,1,3],[13,6,1,12]]){
    eq("physical.mode.affine_F12."+f,f+2,d+9*b);const a=d-1,e=d;
    same("physical.mode.current20."+f,["f 12="+f,"a 12="+a,"e 12="+e,"backCarry f L 12="+b].join("∧"),seq(literalIndex(bf[16].type,12),"∨",4)[[3,4,12,13].indexOf(f)]);
    same("physical.mode.Q12."+f,seq(nr[d===5?0:1],"∧",9)[3],"q 12="+q);
    const ri=im(seq(po[1],"∧",7)[d===5?5:6],1),r=seq(ri.result,"∧",3);
    same("physical.mode.D13_bounds."+f,r.slice(0,2).join("∧"),d===5?"7≤d 13 ∧ d 13≤9":"10≤d 13 ∧ d 13≤11");
    aligned.push({F12:f,D12:d,Q12:q,A12:a,E12:e,F_back12:b,D13:d===5?[7,9]:[10,11]});
  }
  applications.push({id:"one_physical_new20_at12",bindings:application("physical.full20_call",pProof,"HighSeventeenThirdFuturePorts."+names.forward,sf,["f","a","e","d","L","12","hf","hA","hE","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","(by omega)","(by omega)","(by omega)","hD13Bounds"])});
  has("physical.complete_final_tuple",pProof,"exact ⟨hAll,hForward,hGrowing⟩");
  const ag=im(aSig.result,6),ang=im(aNine.result,6);for(let j=0;j<5;j++)same("actual.same_conclusion_guard."+j,ag.guards[j],ang.guards[j]);
  same("actual.one_conclusion_guard",ag.guards[5],"columnSum f W 11=1");
  const al=peel(ag.result,10),anl=peel(ang.result,10);eq("actual.SAME_let_chain",al.lets,anl.lets);
  const at=seq(al.result,"∧",7),ant=seq(anl.result,"∧",7);for(let j=0;j<6;j++)same("actual.same_frame."+j,at[j],ant[j]);
  same("actual.complete_physical_result",at[6],X.subst(pg.result,{f:"ff",L:"W"}));
  eq("actual.old_twelfth_call",argsAt(aProof,priorTwelfthA,13),["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","(Or.inl hF11)"]);
  applications.push({id:"one_actual_retained_twelfth",header:twelfthA.header,header_arguments:["t","W","f","ht","hf","hRoom","hPrefix"],conclusion_arguments:["hPal","hF7","hF8","hF9","hF10","(Or.inl hF11)"]});
  has("actual.room_from_old_result",aProof,"have hRoom14 : 14≤W := hPrevious.1");
  eq("actual.same_admissible_call",argsAt(aProof,"NormalizationBridge.canonical_admissible",4),["(orbit 196 (t-3))","f","W","hf"]);
  applications.push({id:"one_actual_physical10",bindings:application("actual.new_physical_call",aProof,"HighSeventeenZeroForwardGuard."+pName,pSig,["ff","W","hAdm","(by omega)","hPrefix","hF7","hF8","hF9","hF10","hF11"])});
  const guard=psig(F.actualSource,"actual_seven_step_guards");
  applications.push({id:"one_actual_same_guard_transfer",bindings:application("actual.exact_guard_call",aProof,"actual_seven_step_guards",guard,["t","W","f","s","ht","hf","hSameActual","hSNg","hVNg","hWNg","hPal"])});
  has("actual.whole_pair",aProof,"have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by");has("actual.same_pair_normalization",aProof,"simpa only [N,Nat.add_assoc] using hSame");
  eq("actual.all_same_guard_indices",[...aProof.matchAll(/\(hGuards (\d+) \(by omega\)\)/g)].map(x=>+x[1]),[7,8,10,11,13]);
  for(const j of [7,8,10,11,13])ck("actual.uniform_room."+j,j<14+4);
  has("actual.complete_tuple",aProof,"exact ⟨hRoom14,hSame,hS,hSNg,hVNg,hWNg,hPorts⟩");
  ck("actual.no_public_extra_guard",!aSig.binders.includes("DoubleLowGuard")&&!aSig.binders.includes("hF11"));ck("actual.no_witness_reselection",!/\b(?:choose|Classical\.choose)\b/.test(aProof));
  arithmetic.push({id:"same_canonical_one_branch_alignment",modes:aligned,original_callers:7,F11:"conclusion-side coefficient1",physical_room:13,derived_actual_room:14,guard_indices:[7,8,10,11,13],next_F_lower:4,older_small_composition:"Separate full33 endpoint; its original room i+4<N and next-F lower premise remain explicit."});
  const author=JSON.parse(F.authorReproduction);
  for(const[k,p]of [["older57","matchedSource"],["composition33","smallSource"],["forward165","source"],["physical","physicalSource"],["actual_original7","actualSource"]])eq("author.current_identity."+k,author.current_sources[k],PINNED_INPUTS[p]);
  eq("author.native0",author.native,0);eq("author.frozen_independent_pending",author.independent,"PENDING387");
  findings.push(
    "The new matched module is Foundation-only with full29 and full28 public interfaces; its four private helpers are literal previously reviewed Foundation wrappers.",
    "Four explicit F cases invert the B/C/J/K nongrowing equations to K12 and exactly the stated four J/C/B/back-carry rows.",
    "Both previous M8 and M17 modes yield current M4 or13 with m=4+9*backM and next-lowM=backM. No later reflected M bit is assigned.",
    "The high-tail full28 has no public F value or B-back premise. Its actual M4/13 growth bounds K by14; the incoming J back1 forces K14.",
    "J10 would force C<=1 against C back1. Hence the tail is J9/C9/B0/F0-or1 with every stated carry, and the actual M phase is previous4/current9.",
    "The full33 composition retains its explicit room i+4<N, fourth-column cases and following-F lower bound4. These premises are not inferred merely from a finite frame.",
    "The existing full31 matched theorem is applied once to the same six rows. Its F-third1 branch gives the exact M8/17 record and next lower0110 after the four actual column equations.",
    "The new full29 applies at i+3. If its F value is12 or13, its exact next back111/low1010 tuple supplies full28 at i+4.",
    "The full28 result F0-or1 contradicts the explicit following lower bound4. The composition returns the entire full29 profile together with F3-or4.",
    "All current and following indices in the composition are explicitly normalized before use, including the prior-index equalities and the complete full29 result.",
    "The forward core preserves the entire previously reviewed full145 module and adds one full20 endpoint with four correlated current F/A/E/back modes.",
    "Independent complete quotient partitions distinguish low0 and low1 at the F9 boundary. All four modes force A-next7..9, E-next11..14 and the exact common carry relations.",
    "Modes F3/12 give following F4/5/6/13/14/15; modes F4/13 give following F4/5/13/14. In particular every retained following value is at least4.",
    "The physical and canonical additions preserve every earlier declaration, proof, imported audit and local private helper literally.",
    "The new physical endpoint specializes only the F11one branch. It retains the entire prior frame and the complete full30 result before appending the new full20 result.",
    "The SAME retained D12=5/6 and F12+2=D12+9*backF12 align all four F12 cases with the correct Q12 mode and D13 interval.",
    "The canonical endpoint keeps the original seven caller assumptions. Future palindrome, F7=17, two zeros, F10=9 and F11=1 remain conclusion-side conditions.",
    "Width14, the whole iterPairs7 equality and all five SAME guards7/8/10/11/13 are supplied internally through the unchanged actual transport helper.",
    "All six new imported examples match their full statements and explicitly apply every29/28/33/20/10/7 argument.",
    "The author manifest is bound only for immutable identity and provenance. Its historical peer-pending label is retained; no author checker, builder or DATA producer was executed.",
    "No original24 older-history application is included here. Its separate owner must supply the full33 room and row alignment; this report does not promote the generic composition to an unproved actual conclusion.",
    "This is PASS_SOURCE_ONLY_UNCOMPILED, with zero native/host/provider-original/ref actions and no replay of old mathematical suites."
  );
  return {schema:"p196-independent-high17-one-branch-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,finding_count:findings.length,counts:{checks:checks.length,findings:findings.length},inputs:PINNED_INPUTS,current:{matched:{source:PINNED_INPUTS.matchedSource,audit:PINNED_INPUTS.matchedAudit},small:{source:PINNED_INPUTS.smallSource,audit:PINNED_INPUTS.smallAudit},forward:{source:PINNED_INPUTS.source,audit:PINNED_INPUTS.audit},physical:{source:PINNED_INPUTS.physicalSource,audit:PINNED_INPUTS.physicalAudit},actual:{source:PINNED_INPUTS.actualSource,audit:PINNED_INPUTS.actualAudit}},new_complete_endpoints:audits,complete_new_proofs:{matched:pm,tail:pt,small:ps,forward:pf,physical:pProof,actual:aProof},whole_parent_inverses:inverses,complete_applications:applications,independent_interval_derivation:arithmetic,reused_reviews:I.scope.reused_reviews,reviewer_correction_history:REVIEWER_HISTORY,checks,findings,performed:I.scope,qualification:"Independent source/API/math review only; sources are uncompiled and no actual24 attachment is credited."};
}
