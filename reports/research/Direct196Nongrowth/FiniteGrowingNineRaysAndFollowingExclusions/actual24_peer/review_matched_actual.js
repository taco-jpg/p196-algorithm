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
    "bytes": 168345,
    "sha256": "f37c5c152a7aef5fcddd04b1df5d3c1e765d9484e90816e661d684561968f287",
    "git_blob": "b9e26c4b8339bb3f86bdc634e600e07b9970c6a6"
  },
  "audit": {
    "bytes": 186401,
    "sha256": "6990284ab7cbbd7bb69251a4c49bacf83ebf9bee6301a4df7fcbe31f5ac8509f",
    "git_blob": "297d5eab87063bbe007277df4f4e89de873dc6b4"
  },
  "provenance": {
    "bytes": 20893,
    "sha256": "80e1f9564684fc931d5a9416e2f415026ee99e74424373206c095a9dd70af9a1",
    "git_blob": "a592a37d0b1082512d7f03e5de682325aca74133"
  },
  "repro": {
    "bytes": 5079,
    "sha256": "6ca3151169ac70d9e7f7627bcaa8a6c5c3d0fda9b2a4eb2a4ec922b73f418d2e",
    "git_blob": "f16a1e4ed69ae1590bdc387cf2534a8934ba793a"
  },
  "parentSource": {
    "bytes": 146739,
    "sha256": "548aa5ae7482a2d676f6f05d175349f386e6a9c87adee8e121177e29319cae3e",
    "git_blob": "211c40683fad62df3dd2f1fcf4fc14cc3d87bc56"
  },
  "jointSource": {
    "bytes": 7024,
    "sha256": "0ad503a82557941676cb3a4e2d7703b9af9d60021c523c4077d77421389c6423",
    "git_blob": "4c06956de64f2846ccc65edc4650142b3ade93c8"
  },
  "followingOriginal": {
    "bytes": 9626,
    "sha256": "78d23338e39dcc1a8b978235d99a312600dad4273275191f11f54e026f3b7a74",
    "git_blob": "37594231366bd6b6048d5fef2871c85b88f710f6"
  },
  "matchedSource": {
    "bytes": 14725,
    "sha256": "6e8808d3ac1e852352f6777fb44a6ee41ec533067bb643ebb02ab67a94bbbd27",
    "git_blob": "0e41f3f2581a9eed014068b846087b004d6f0330"
  },
  "highSource": {
    "bytes": 3514,
    "sha256": "8cd9704c7649ebc147e3ee648d5048c376f4b8c22c0ff7e172b7a28fffabf80d",
    "git_blob": "d61638c754337cd7a9e15854895d8a2f260d30cb"
  },
  "richSource": {
    "bytes": 25718,
    "sha256": "3f68ac98c47a2a41cf0e9e7cb153cd744a8216dee7e840c4733e2dffc92e4f9e",
    "git_blob": "60a36d598cb38e1036cb4195067e540a844eaff5"
  },
  "phaseSource": {
    "bytes": 6426,
    "sha256": "25b22d750a2db7b77f5dc110cf110616572a49d6c76ed0cea2610b7abe0839db",
    "git_blob": "a6994329454f0f80011e8c0e8ad224d48f7bb483"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "canonicalHelper": {
    "bytes": 520,
    "sha256": "31f67a317a47a7c49d0ab64f63659a5c18fbba6be8cfd1565691c3595eb7d284",
    "git_blob": "98784140b85089a2b369d0194d6050f5b082639d"
  },
  "parentAudit": {
    "bytes": 179929,
    "sha256": "441936636c9c1c817c1c4b3d77fbfd23582a9266a2e573eb55e3c36fc69b8eb8",
    "git_blob": "efbdf3366c9960f386827463fdb281e419b61227"
  },
  "followingAudit": {
    "bytes": 4610,
    "sha256": "c4a23177c66a858965be9127f93e2d3d32da2159eef1a76ab238dbeae0beaef5",
    "git_blob": "51eb4e3545d302144c2132b7197b666e732abd77"
  },
  "prefixObstruction": {
    "bytes": 11637,
    "sha256": "16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da",
    "git_blob": "bddb63494cb05566e4013ecc37bb0ad00c35c7d6"
  },
  "double": {
    "bytes": 1556,
    "sha256": "6b35e076d4b86aba92f48d6e406b5adb70a2c6f8021d1950a679b5cd182477fd",
    "git_blob": "a10df83304707039c299ff7737d31a057e5f1749"
  },
  "parentReview": {
    "bytes": 3060,
    "sha256": "c17f43c4ad817433c51efb5898872f8abb439f5e6e73b2fc2bdfae7f7d98ad40",
    "git_blob": "d3b75e9934b28cecd2c268012ff40067ef32573d"
  },
  "jointReview": {
    "bytes": 4898,
    "sha256": "6d0ecc7eda66376d908cd6e5e745389749f730189de0699c5daaf5021b98fce4",
    "git_blob": "ab06f08c58fc99bbb853bfa983c8c32d19b4ee34"
  },
  "matchedReview": {
    "bytes": 4331,
    "sha256": "601ac623686c10444fc61159af257fc7c15a5fdeb5e76ea021db080f944cd39a",
    "git_blob": "75cbb9284a24434bcc6bc24204351d59a67f4e02"
  },
  "highReview": {
    "bytes": 2699,
    "sha256": "4b97e44e6c5aea5f4b11ba86577e0ce80e2ca7ab7696280f55c1cd871a6b8145",
    "git_blob": "ed0a126006ff82bfdd7763d8aa1cfb42ea76f6da"
  },
  "followingCurrent": {
    "bytes": 9649,
    "sha256": "ad4edf842a0aa43ece2155abbc6cf53f08431e2e9f40ae4b666bd81f5d102e4b",
    "git_blob": "ada2a4b06de947ebe4a58650fac9896612610bc1"
  },
  "followingRepair": {
    "bytes": 2816,
    "sha256": "7bb4d1fd53cb4a73d4681fb200297211984811dce513f84a3285e1bb9f91b566",
    "git_blob": "ec754aff56018e51120b750faab5625f70f2abd9"
  },
  "followingRepro": {
    "bytes": 1994,
    "sha256": "7016ca426039d95d74eaf5a1f27ac874d60d36b76c26343347a288770824e26d",
    "git_blob": "4b347a53a1229e5257f1d741a09425820853f196"
  }
};

function reviewMatchedActual(I) {
  const checks=[], findings=[], contracts=[], facts=[];
  function ck(id,test,detail=""){if(!test)throw Error(id+(detail?": "+detail:"")); checks.push({id,status:"PASS"});}
  function eq(id,a,b){ck(id,a===b,typeof a==="string"&&typeof b==="string"?"exact comparison differs":"value differs");}
  const norm=s=>s.replace(/\s+/g,"").replace(/←/g,"←");
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,norm(s).includes(norm(t)));}
  function count(s,t){return s.split(t).length-1;}
  function seq(t,op,n){const out=[];for(let i=0;i<n-1;i++){const p=X.split(X.strip(t),op);out.push(X.strip(p[0]));t=p[1];}out.push(X.strip(t));return out;}
  function exists(t){t=X.strip(t);if(!t.startsWith("∃"))throw Error("Expected existential");const st=[],close={")":"(","]":"[","}":"{"};for(let i=1;i<t.length;i++){const c=t[i];if(c===","&&!st.length)return{quantifier:t.slice(0,i+1),body:t.slice(i+1).trim()};if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==close[c])throw Error("Existential delimiters");}throw Error("Missing existential comma");}
  function implication(t,n){const guards=[];for(let i=0;i<n;i++){const p=X.split(t,"→");guards.push(X.strip(p[0]));t=p[1];}return{guards,result:X.strip(t)};}
  function parseActual(t){const top=X.split(t,"∧"),g=implication(top[1],3),outer=exists(g.result),of=seq(outer.body,"∧",12),ig=implication(of[11],3),cut=exists(ig.result),cf=seq(cut.body,"∧",8),rf=seq(cf[0],"∧",8);return{old:top[0],guards:g.guards,outer,of,ig,cut,cf,rf};}
  function psig(s,n){let t=H.block(s,n).replace(/^private /,"");if(!/:=\s*by\b/.test(t)){const at=t.lastIndexOf(":=");t=t.slice(0,at)+":= by\nexact "+t.slice(at+2);}return H.signature(t,n);}
  function argsAt(s,n,num,occ=0){
    let at=-1;for(let i=0;i<=occ;i++){at=s.indexOf(n,at+1);if(at<0)throw Error("Missing call "+n);}
    let p=at+n.length,out=[],st=[],start=-1;const close={")":"(","]":"[","}":"{","⟩":"⟨"};
    for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Incomplete external call "+n);}if(st.pop()!==close[c])throw Error("Call grouping "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}
    throw Error("Incomplete call "+n);
  }
  const F={};
  eq("input.schema",I.schema,"p196-independent-actual24-matched-following-input-v1");
  for(const [key,p] of Object.entries(PINNED_INPUTS)){
    ck("input.present."+key,typeof I.files[key]?.raw==="string");
    const q=U.pin(I.files[key].raw);
    for(const k of ["bytes","sha256","git_blob"])eq("input.identity."+key+"."+k,q[k],p[k]);
    F[key]=I.files[key].raw;
  }
  const S=F.source,A=F.audit,FS=F.followingCurrent,FA=F.followingAudit,P=JSON.parse(F.provenance);
  const newName="actual196_older_third_palindrome_matched_following";
  const oldName="actual196_older_third_palindrome_residual_constraints";
  const newMod="ActualElevenOlderThirdMatchedFollowing",oldMod="ActualElevenOlderThirdResidualConstraints";
  const ns=H.signature(S,newName),os=H.signature(F.parentSource,oldName);
  const nb=H.binders(ns.header,newName),ob=H.binders(os.header,oldName);
  eq("domain.actual24.arity",nb.length,24);
  eq("domain.actual24.names",nb.map(x=>x.name).join(" "),"t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent");
  for(let i=0;i<24;i++){eq("domain.actual24.name."+i,nb[i].name,ob[i].name);same("domain.actual24.type."+i,nb[i].type,ob[i].type);}
  eq("source.delta.new.unique",count(ns.header,P.source_type_delta.new),1);
  eq("source.delta.old.unique",count(os.header,P.source_type_delta.old),1);
  eq("source.whole_header_inverse",ns.header.replace(P.source_type_delta.new,P.source_type_delta.old).replace(newName,oldName).trimEnd(),os.header.trimEnd());
  const auditRenamed=F.parentAudit;
  eq("audit.delta.old.unique",count(auditRenamed,P.audit_delta.old),1);
  eq("audit.delta.application.unique",count(auditRenamed,P.audit_delta.old_application),1);
  eq("audit.whole_literal_inverse",auditRenamed.replace(P.audit_delta.old,P.audit_delta.new).replace(P.audit_delta.old_application,P.audit_delta.new_application).replaceAll(oldMod,newMod).replaceAll(oldName,newName),A);
  eq("audit.fresh_guard_expansion",P.source_type_delta.new.replace(P.guard_expansion.old,P.guard_expansion.new),P.audit_delta.new);
  has("audit.guard_definition.authority",F.double,"def DoubleLowGuard");
  has("audit.guard_residue2",F.double,"a % 5 = 2 ∧ s = 0 ∧ t ≤ 1");
  has("audit.guard_residue4",F.double,"a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t))");
  const ap="P196.Direct196Nongrowth."+newMod+"."+newName;
  const names=nb.map(x=>x.name).join(" ");
  has("audit.complete_intro24",A,"intro "+names);
  has("audit.complete_application24",A,"exact "+ap+" "+names);
  has("audit.axiom_command",A,"#print axioms "+ap);
  ck("audit.one_universal_example",(A.match(/^example\s*:/gm)||[]).length===1);
  const old=parseActual(os.result),cur=parseActual(ns.result);
  eq("parent.entire_previous_branch",cur.old,old.old);
  eq("parent.outer_witness_binders",cur.outer.quantifier,old.outer.quantifier);
  eq("parent.same_stop_binder",cur.cut.quantifier,old.cut.quantifier);
  for(let i=0;i<3;i++){eq("parent.outer_guard."+i,cur.guards[i],old.guards[i]);eq("parent.inner_guard."+i,cur.ig.guards[i],old.ig.guards[i]);}
  for(let i=0;i<11;i++)eq("parent.outer_field."+i,cur.of[i],old.of[i]);
  for(let i=0;i<7;i++)eq("parent.stop_field."+i,cur.cf[i],old.cf[i]);
  const oldPal=X.split(old.cf[7],"→"),newPal=X.split(cur.cf[7],"→"),future=seq(newPal[1],"∧",5);
  same("parent.only_original_palindrome_guard",newPal[0],oldPal[0]);
  same("parent.whole_old_palindrome_result",future[0],X.strip(oldPal[1]));
  same("parent.rich_port_projection",X.project(cur.cf[0],[2,2,2,2,2,1]),cur.rf[5]);
  same("parent.rich_phase6_projection",X.project(cur.cf[0],[2,2,2,2,2,2,2]),cur.rf[7]);
  same("parent.minimum_cut_projection",X.project(cur.cf[0],[1,1]),"7≤matchedStop");
  const pubBlock=H.block(S,newName),proof=pubBlock.slice(ns.header.length);
  has("proof.reuse_parent24",proof,"ActualElevenOlderThirdResidualConstraints."+oldName+" "+names);
  has("proof.same_outer_witnesses",proof,"refine ⟨j, k, m, w, J, K, N, Q, hj, hk, hm, hw, hJN, hKN, hCN, hBN, hUN, hLN, hFPrefix, ?_⟩");
  has("proof.same_stop_all_prior_fields",proof,"refine ⟨matchedStop, hRich, hMid, hAdmF, hPrefixSix, hNine, hRoomF, hSelected, ?_⟩");
  ck("proof.palindrome_after_original_guards",proof.indexOf("intro hPal")>proof.indexOf("intro hM11 hGroup hF6"));
  ck("source.no_placeholder",!/\b(sorry|admit|native_decide|axiom)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")));
  ck("following.no_placeholder",!/\b(sorry|admit|native_decide|axiom)\b/.test(FS.replace(/\/-[\s\S]*?-\//g,"")));
  contracts.push({module:newMod,name:newName,explicit_arguments:24,complete_public_header:ns.header,complete_literal_audit:A});


  const canonicalNames=["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"];
  eq("canonical.helper_literal",H.block(S,canonicalNames[0]),F.canonicalHelper.trimEnd());
  const helperText=canonicalNames.map(n=>H.block(S,n)).join("\n");
  has("canonical.width_same_row",helperText,"(DecimalPrefixObstruction.canonical_columns_agree (step n) y e (nextWidth (columnSum d L) L) W hy he).1");
  has("canonical.public_representation_next",F.foundation,"∃ e, Canonical (Lychrel196.step n) e (nextWidth q L)");
  has("canonical.public_representation_columns",F.foundation,"columnSum e (nextWidth q L) i = nextColumns q L i");
  has("canonical.public_columns_agree",F.prefixObstruction,"theorem canonical_columns_agree");
  ck("canonical.columns_agree_is_public",!F.prefixObstruction.includes("private theorem canonical_columns_agree"));
  has("canonical.orbit_add_public",F.foundation,"theorem orbit_add (n a b : Nat)");
  has("canonical.time_helper_qualified",helperText,"LychrelCertificates.orbit_add 196 (t-shift) 1");
  has("canonical.time_subtraction_guard",helperText,"(hPos : 0<shift) (hRoom : shift≤t)");
  has("canonical.time_exact_rewrite",helperText,"have hIndex : (t-shift)+1=t-(shift-1) := by omega");
  has("canonical.carry_zero_equal_width",helperText,"have hNext : nextWidth q L=L+1 := by rw [nextWidth,if_neg hZero]");
  has("canonical.carry_one_bounded",helperText,"have hBit : carry q L≤1 := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)");
  has("canonical.carry_one_zero_contradiction",helperText,"have hNext : nextWidth q L=L := by rw [nextWidth,if_pos hZero]");
  has("canonical.numeric_width_bound",F.foundation,"K+11 ≤ 4*W ∧ 2*W ≤ K+7");
  has("proof.N_minimum",proof,"have hN : 14≤N := by omega");
  has("proof.time_uses_actual_D",proof,"(orbit 196 t) d z L Z hd hz");
  has("proof.time_public_bound",proof,"DecimalWidthGrowth.numeric196_width_bounds t");
  eq("arithmetic.N_minimum_from_stop",2*7,14);
  eq("arithmetic.L_minimum",14+4,18);
  eq("arithmetic.time_lower_from_width",2*18-7,29);
  ck("arithmetic.all_offsets_available",29>=8);
  ck("arithmetic.M_position10_available",10<14);
  const edges=[
    {tag:"MK",shift:8,d:"m",e:"k",L:"N",W:"K",hd:"hm",step:"hKStep",rw:"hKN",clock:"hMGrow",growth:true},
    {tag:"KJ",shift:7,d:"k",e:"j",L:"K",W:"J",hd:"hk",step:"hJStep",rw:"hKN,hJN",clock:"hKNG",growth:false},
    {tag:"JC",shift:6,d:"j",e:"c",L:"J",W:"C",hd:"hj",step:"hCStep",rw:"hJN,hCN",clock:"hJNG",growth:false},
    {tag:"CB",shift:5,d:"c",e:"b",L:"C",W:"B",hd:"hc",step:"hBStep",rw:"hCN,hBN",clock:"hCNG",growth:false},
    {tag:"BF",shift:4,d:"b",e:"f",L:"B",W:"U",hd:"hb",step:"hFStep",rw:"hBN,hUN",clock:"hBNG",growth:false}
  ];
  for(const e of edges){
    const width=e.growth?"N":"(N+1)";
    has("canonical.edge_time."+e.tag,proof,"same_actual_previous_step t "+e.shift+" (by decide) (by omega)");
    has("canonical.edge_source."+e.tag,proof,"same_canonical_next_columns (orbit 196 (t-"+e.shift+")) "+e.d+" "+e.e+" "+e.L+" "+e.W+" "+e.hd+" "+e.step);
    has("canonical.edge_width."+e.tag,proof,"same_canonical_next_width (orbit 196 (t-"+e.shift+")) "+e.d+" "+e.e+" "+e.L+" "+e.W+" "+e.hd+" "+e.step);
    has("canonical.edge_domain."+e.tag,proof,"have h"+e.tag+" : ∀ i, i<N+1 → nextColumns (columnSum "+e.d+" "+e.L+") "+width+" i=(columnSum "+e.e+" "+e.W+") i");
    has("canonical.edge_rewrite."+e.tag,proof,"simpa only ["+e.rw+"] using hMap");
    has("canonical.edge_clock."+e.tag,proof,"have "+e.clock+" : carry (columnSum "+e.d+" "+e.L+") "+width+"="+(e.growth?"1":"0"));
    facts.push({kind:"same_canonical_edge",from_time:"t-"+e.shift,to_time:"t-"+(e.shift-1),rows:e.d+"→"+e.e,widths:e.growth?"N→N+1":"N+1→N+1",clock:e.growth?1:0});
  }
  for(const [r,w,h] of [["m","N","hm"],["k","K","hk"],["j","J","hj"],["c","C","hc"],["b","B","hb"]])
    has("canonical.admissibility_witness."+r,proof,") "+r+" "+w+" "+h);
  const expectedImports=["ActualElevenOlderThirdResidualConstraints","GroupThreeShortStopResidualActual","GroupThreeCutEightFollowingFrame","GroupThreeCutEightMatchedFollowing","GroupThreeHighOlderFollowing"].map(n=>"P196.Direct196Nongrowth."+n);
  eq("source.exact_direct_imports",JSON.stringify([...S.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1])),JSON.stringify(expectedImports));
  eq("following.Foundation_identity",FS.split("\n")[0],"import P196.Foundations.LychrelDigitSums");
  for(const line of [...F.parentSource.matchAll(/^open .+$/gm)].map(x=>x[0]))has("scope.parent_open."+line,S,line);


  const followingNames=["physical_sixth_family_following_bounds","physical_zero_nine_exit_recovers_match","cut_eight_sixth_family_following"];
  const followingArities=[20,10,26];
  eq("following.exact_public_names",JSON.stringify([...FS.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1])),JSON.stringify(followingNames));
  const before="  have hMEquation := hMatch.1",after="  have hMEquation : m 9=k 9+9*carry m 10 := hMatch.1";
  eq("following.normalization.old_occurrence",count(F.followingOriginal,before),1);
  eq("following.normalization.new_occurrence",count(FS,after),1);
  eq("following.normalization.whole_exact_inverse",FS.replace(after,before),F.followingOriginal);
  eq("following.normalization.delta_bytes",U.pin(FS).bytes-U.pin(F.followingOriginal).bytes,23);
  const repair=JSON.parse(F.followingRepair);
  eq("following.repair_selects_current",repair.source.git_blob,PINNED_INPUTS.followingCurrent.git_blob);
  eq("following.repair_preserves_audit",repair.audit.git_blob,PINNED_INPUTS.followingAudit.git_blob);
  eq("following.repair_original_pin",repair.old_source,PINNED_INPUTS.followingOriginal.git_blob);
  for(const n of ["ng_emission","low_bounds","back_bounds","ng_relation","low_bit","back_bit","growth_identity"])
    eq("following.helper_literal."+n,H.block(FS,n),H.block(F.matchedSource,n));
  const examples=FA.split(/\n(?=example\b)/).filter(x=>x.startsWith("example"));
  eq("following.audit_example_count",examples.length,3);
  for(let z=0;z<3;z++){
    const n=followingNames[z],sig=H.signature(FS,n),oldSig=H.signature(F.followingOriginal,n),bs=H.binders(sig.header,n);
    eq("following.public_header_unchanged."+n,sig.header,oldSig.header);
    eq("following.public_arity."+n,bs.length,followingArities[z]);
    const ex=examples[z].slice(0,examples[z].indexOf("\n#check")),at=ex.lastIndexOf(":=");
    ck("following.audit_body_boundary."+n,at>=0);
    const aSig=H.signature(ex.slice(0,at)+":= by\n exact "+ex.slice(at+2),"",true);
    same("following.audit_complete_type."+n,aSig.type,sig.type);
    const path="P196.Direct196Nongrowth.GroupThreeCutEightFollowingFrame."+n;
    same("following.audit_all_arguments."+n,ex.slice(at+2),"@"+path+" "+bs.map(x=>x.name).join(" "));
    has("following.audit_check."+n,FA,"#check @"+path);
    has("following.audit_axioms."+n,FA,"#print axioms "+path);
    contracts.push({module:"GroupThreeCutEightFollowingFrame",name:n,explicit_arguments:bs.length,complete_public_header:sig.header,complete_literal_audit:ex});
  }
  const fn20=H.block(FS,followingNames[0]),fn10=H.block(FS,followingNames[1]),fn26=H.block(FS,followingNames[2]);
  has("following.20.rewrite_low",fn20,"rw [hKL] at lk");
  has("following.20.rewrite_back",fn20,"rw [hKB] at bk");
  has("following.20.K_next_zero",fn20,"have hKNext : carry k (i+1)=0 := by omega");
  has("following.20.J_next_one",fn20,"have hJNext : carry j (i+1)=1 := by omega");
  for(const pair of [["k","hk","hKNG"],["j","hj","hJNG"],["c","hc","hCNG"]])
    has("following.20.actual_equation."+pair[0],fn20,"ng_relation "+pair[0]+" L i "+pair[1]+" hRoom "+pair[2]);
  has("following.20.coupled_three_cases",fn20,"(backCarry c L i=0 ∧ backCarry b L i=0) ∨ (backCarry c L i=0 ∧ backCarry b L i=1) ∨ (backCarry c L i=1 ∧ backCarry b L i=0)");
  const intervals=[
    {bits:[0,0],c:[0,4],b:[0,9],j:[9,11],k:[4,5],why:"C-back=0 gives C≤9 and C-next-low=0; B=2C+μ≤9 then C≤4."},
    {bits:[0,1],c:[4,9],b:[9,18],j:[11,14],k:[5,7],why:"C-back=0 gives C≤9; B-back=1 and B=2C+μ give C≥4."},
    {bits:[1,0],c:[9,14],b:[0,9],j:[14,16],k:[7,8],why:"C-back=1 gives C≥9; B≤9 and C-next-low≤1 give 2C≤29."}
  ];
  eq("interval.00.C_upper_from_B",Math.floor(9/2),4);
  eq("interval.01.C_lower_from_B",Math.ceil((9-1)/2),4);
  eq("interval.10.C_upper_from_B",Math.floor((9+20)/2),14);
  for(const [z,x] of intervals.entries()){
    eq("interval.J_lower."+z,Math.ceil((x.c[0]+19-1)/2),x.j[0]);
    eq("interval.J_upper."+z,Math.floor((x.c[1]+19)/2),x.j[1]);
    eq("interval.K_lower."+z,Math.ceil((x.j[0]-1)/2),x.k[0]);
    eq("interval.K_upper."+z,Math.floor(x.j[1]/2),x.k[1]);
    ck("interval.coupled_allowed."+z,2*x.bits[0]+x.bits[1]<=2);
    facts.push({kind:"following_interval",...x,equations:["J=2K+κ","C=2J-19+λ","B+10(αC+βC)=2C+μ"],free_bits:"κ,λ,μ∈{0,1}; αC≤1"});
  }
  ck("interval.excluded_11_coupled",2*1+1>2);
  has("following.10.explicit_previous_index",fn10,"have hPrev : (i+1)-1=i := by omega");
  has("following.10.explicit_next_index",fn10,"have hNext : i+1+1=i+2 := by omega");
  has("following.10.normalized_three_equations",fn10,"rw [hNext] at col lo ba");
  has("following.10.growth_equation",fn10,"nextColumns m N (i+1)+10*backCarry m N i= output m (i+1)+m i+backCarry m N (i+1)");
  has("following.10.zero_arm_preserved",fn10,"rcases hExit with ⟨hm0,hb0,hl0⟩ | ⟨hm9,hl1,hb1,hbn1⟩");
  ck("following.zero_alpha0_beta1_impossible",8-1+1<10);
  ck("following.zero_alpha1_beta0_impossible",4+10>9);
  ck("following.nine_alpha0_impossible",8-1+1<10);
  facts.push({kind:"match_recovery",zero_equation:"Mnext=Knext+10α−β",zero_mismatch_exclusions:["α=0,β=1 gives Mnext+inner≤8<10","α=1,β=0 gives Mnext≥14>9"],nine_equation:"Mnext=Knext−1+10α",nine_forces:"α=1 from β=1 and Knext≤8",result:"Mnext=Knext+9α and α=β; Mcurrent=9 forces α=1"});
  has("following.26.call_20",fn26,"k j c b (N+1) 9 hk hj hc hb (by omega) hKNG hJNG hCNG hKJ9 hJC9 hCB9 hLow9 hBack9 hCoupled");
  has("following.26.call_10",fn26,"m k N 8 hm (by omega) hMGrow hMK9 hKRange hMExit");
  has("following.26.literal9_10_typed",fn26,after.trim());
  const followingCases=seq(H.signature(FS,followingNames[2]).result,"∧",6)[5];
  const expectedM=[[4,5,13,14],[5,6,7,14,15,16],[7,8,16,17]];
  for(let z=0;z<3;z++){
    const x=intervals[z],vals=[];
    for(let k=x.k[0];k<=x.k[1];k++){vals.push(k,k+9);}
    vals.sort((a,b)=>a-b);
    eq("following.M_choice_arithmetic."+z,JSON.stringify(vals),JSON.stringify(expectedM[z]));
    has("following.F8_case."+z,followingCases,"f 8="+(10+z));
    for(const k of vals)has("following.M_choice_literal."+z+"."+k,followingCases,"m 9="+k);
  }


  function call(id,src,n,path,expected,occ=0){
    const sig=H.signature(src,n),bs=H.binders(sig.header,n),actual=argsAt(proof,path,bs.length,occ);
    eq(id+".arity",bs.length,expected.length);
    for(let i=0;i<expected.length;i++)same(id+".arg"+(i+1)+"."+bs[i].name,actual[i],expected[i]);
    return sig;
  }
  const cm="(columnSum m N)",ckr="(columnSum k K)",cj="(columnSum j J)",cc="(columnSum c C)",cb="(columnSum b B)",cf="(columnSum f U)";
  const jointSig=call("call.joint8",F.jointSource,"actual_seventh_joint_residual_constraints",
    "GroupThreeShortStopResidualActual.actual_seventh_joint_residual_constraints",
    ["t","U","f","(by omega)","hf","hRoom","hPrefixSeven","hPal"]);
  same("return.entire_joint8",future[2],X.subst(jointSig.result,{W:"U"}));
  const highArgs=[cc,cb,cf,"(N+1)","hcA","hbA","(by omega)","hCNG","hBNG","(hCB 8 (by omega))","(hBF 8 (by omega))","hCLow","hBLow","hExit"];
  const highSig=call("call.high14.first",F.highSource,"high_exit_older_following_bounds","GroupThreeHighOlderFollowing.high_exit_older_following_bounds",highArgs);
  call("call.high14.second",F.highSource,"high_exit_older_following_bounds","GroupThreeHighOlderFollowing.high_exit_older_following_bounds",highArgs,1);
  same("return.entire_high14",future[3],X.subst(highSig.result,{c:cc,b:cb,f:cf,N:"(N+1)"}));
  const followingSig=call("call.following26",FS,followingNames[2],
    "GroupThreeCutEightFollowingFrame.cut_eight_sixth_family_following",
    [cm,ckr,cj,cc,cb,cf,"N","hmA","hkA","hjA","hcA","hbA","(by omega)","hMGrow","hKNG","hJNG","hCNG",
      "(hMK 9 (by omega))","(hKJ 9 (by omega))","(hJC 9 (by omega))","(hCB 9 (by omega))",
      "hLow9","⟨hBK9,hBJ9⟩","hF8","hF8Bounds.2","hMExit"]);
  const stopEight=X.split(future[4],"→"),eightFields=seq(stopEight[1],"∧",4);
  same("return.stop8_guard",stopEight[0],"matchedStop=8");
  same("return.entire_following26",eightFields[2],X.subst(followingSig.result,{m:cm,k:ckr,j:cj,c:cc,b:cb,f:cf}));
  const matchedPrefix=[cm,ckr,cj,cc,cb,cf,"N","9","hmA","hkA","hjA","hcA","hbA","(by omega)","hMGrow","hKNG","hJNG","hCNG","hBNG","(hMK 10 (by omega))","hKJ","hJC","hCB","(hBF 9 (by omega))","hLow9","hBack9"];
  call("call.matched29",F.matchedSource,"matched_fourth_following_impossible",
    "GroupThreeCutEightMatchedFollowing.matched_fourth_following_impossible",
    [...matchedPrefix,"hFour","⟨hExcluded.1,hExcluded.2.1,hExcluded.2.2.1⟩","hMatched"]);
  const tightSig=call("call.matched28",F.matchedSource,"matched_fifth_following_tightens_bounds",
    "GroupThreeCutEightMatchedFollowing.matched_fifth_following_tightens_bounds",
    [...matchedPrefix,"hK9Five","hMatched"]);
  const ten=X.split(eightFields[3],"→"),tenFields=seq(ten[1],"∧",7);
  same("return.F8_ten_guard",ten[0],cf+" 8=10");
  const tightActual=X.subst(tightSig.result,{m:cm,k:ckr,j:cj,c:cc,b:cb,f:cf,i:"9"});
  same("return.entire_matched28",tenFields[4],tightActual);
  const tightFields=seq(tightActual,"∧",12);
  const remaining=X.split(tightFields[11],"→");
  same("return.all_remaining_F9",tenFields[5],remaining[1]);
  same("return.F18_only_conditional",tenFields[6],cf+" 9=18 → "+cm+" 8=0");
  same("projection.K9_five",tenFields[0],ckr+" 9=5");
  same("projection.M9_choice",tenFields[1],cm+" 9=5 ∨ "+cm+" 9=14");
  same("projection.M9_actual_bit",tenFields[2],cm+" 9=5+9*backCarry "+cm+" N 9");
  same("projection.M8_nine",tenFields[3],cm+" 8=9 → "+cm+" 9=14");
  const excluded=implication(X.project(jointSig.result,[2,2,2,1]),2);
  same("joint.exclusion_guard1",excluded.guards[0],"columnSum f W 7=9");
  same("joint.exclusion_guard2",excluded.guards[1],"columnSum f W 8=10");
  const excFields=seq(excluded.result,"∧",6);
  for(let z=0;z<6;z++)same("joint.exclusion_projection."+z,excFields[z],"columnSum f W 9≠"+[1,3,4,10,12,13][z]);
  has("proof.exclusion_tuple",proof,"⟨hExcluded.2.2.2.1,hExcluded.2.2.2.2.1,hExcluded.2.2.2.2.2⟩");
  has("proof.remaining_projection",proof,"hTight.2.2.2.2.2.2.2.2.2.2.2 hTenTwelveThirteen");
  has("proof.F18_projection",proof,"(hTight.2.2.2.2.2.2.2.2.2.2.1 hEighteen).1");
  same("projection.parent_stop_choice",X.project(future[0],[1,2,1]),"matchedStop=7 ∨ matchedStop=8");
  same("projection.parent_F8_range",X.project(future[0],[1,2,2]),"matchedStop=8 → 10≤columnSum f U 8 ∧ columnSum f U 8≤12");
  has("proof.F7_interval_inlet",proof,"have h6 : (columnSum f U) 6=9 := hNine 6 (by omega) (by omega)");
  has("proof.F7_prefix",proof,"[18,16,13,5,17,6,9]");
  has("proof.F8_ten_zero_Cback",proof,"have hCBack9 : backCarry (columnSum c C) (N+1) 9=0 := by omega");
  has("proof.F8_ten_zero_Bback",proof,"have hBBack9 : backCarry (columnSum b B) (N+1) 9=0 := by omega");


  const portArms=seq(cur.rf[5],"∨",8);
  const atomNorm=s=>norm(s).replace(/[()]/g,"");
  const bc="backCarry (columnSum c C) (N+1) (matchedStop+1)",bb="backCarry (columnSum b B) (N+1) (matchedStop+1)";
  const forms=["9","9",bb,"2+2*("+bc+")+("+bb+")","6+2*("+bc+")+("+bb+")","10+2*("+bc+")+("+bb+")","14+2*("+bc+")+("+bb+")","9"];
  const ranges=[[9,9],[9,9],[0,1],[2,5],[6,9],[10,13],[14,17],[9,9]];
  for(let z=0;z<8;z++){
    const value=X.project(portArms[z],[2,2,2,2,1]);
    eq("ports.F_value."+z,atomNorm(value),atomNorm(cf+" matchedStop="+forms[z]));
    ck("ports.F_upper."+z,ranges[z][1]<=17);
    ck("ports.high_selects_only_seventh."+z,(ranges[z][1]>=14)===(z===6));
    ck("ports.F8_10_to_12_selects_only_sixth."+z,(ranges[z][1]>=10&&ranges[z][0]<=12)===(z===5));
    facts.push({kind:"retained_exit_port",index:z+1,exact_F_equation:value,interval_from_actual_back_bits:ranges[z]});
  }
  const sixth=seq(portArms[5],"∧",11),seventh=seq(portArms[6],"∧",11);
  eq("ports.sixth.K",atomNorm(sixth[0]),atomNorm(ckr+" matchedStop=6"));
  eq("ports.sixth.J",atomNorm(sixth[1]),atomNorm(cj+" matchedStop=13"));
  eq("ports.sixth.C",atomNorm(sixth[2]),atomNorm(cc+" matchedStop=7"));
  eq("ports.sixth.lowK",atomNorm(sixth[5]),atomNorm("carry "+ckr+" (matchedStop+1)=0"));
  eq("ports.sixth.lowJ",atomNorm(sixth[6]),atomNorm("carry "+cj+" (matchedStop+1)=1"));
  eq("ports.sixth.lowC",atomNorm(sixth[7]),atomNorm("carry "+cc+" (matchedStop+1)=0"));
  eq("ports.sixth.lowB",atomNorm(sixth[8]),atomNorm("carry "+cb+" (matchedStop+1)=1"));
  eq("ports.sixth.backK",atomNorm(sixth[9]),atomNorm("backCarry "+ckr+" (N+1) (matchedStop+1)=0"));
  eq("ports.sixth.backJ",atomNorm(sixth[10]),atomNorm("backCarry "+cj+" (N+1) (matchedStop+1)=1"));
  eq("ports.high.lowC",atomNorm(seventh[7]),atomNorm("carry "+cc+" (matchedStop+1)=0"));
  eq("ports.high.lowB",atomNorm(seventh[8]),atomNorm("carry "+cb+" (matchedStop+1)=1"));
  has("proof.high_retains_symbolic_7plus1",proof,"have hCB : backCarry (columnSum c C) (N+1) (7+1)≤1");
  has("proof.sixth_retains_symbolic_8plus1",proof,"have hCB9 : backCarry (columnSum c C) (N+1) (8+1)≤1");
  has("proof.sixth_definitional_projection",proof,"· exact hp");
  has("phase.definition_zero",F.phaseSource,"| 0 => 3");
  has("phase.definition_successor",F.phaseSource,"| n+1 => 9-phaseBase n");
  eq("phase.stop8",9-3,6);
  has("phase.same_stop_index",proof,"show ResidualThirdMatchedNinePhase.phaseBase (8-7)=6 from rfl");
  has("phase.parent_phase6_same_stop",proof,"hRich.2.2.2.2.2.2.2 hPhase");
  const mExit=eightFields[1],mArms=seq(mExit,"∨",2);
  has("M_exit.zero_preserved",mArms[0],cm+" 8=0");
  has("M_exit.nine_preserved",mArms[1],cm+" 8=9");
  has("M_exit.actual_zero_back",mArms[0],"backCarry "+cm+" N 8=0");
  has("M_exit.actual_nine_back",mArms[1],"backCarry "+cm+" N 8=1");
  has("proof.nine_lowback_rejected_by_K8six",proof,"have hK8Five := hLowBack.2.1");
  has("proof.nine_lowback_contradiction",proof,"have hK8Five := hLowBack.2.1 omega");
  has("proof.nine_highback_kept",proof,"exact Or.inr ⟨hM8,hMLow9,hHighBack.1,hHighBack.2.2⟩");
  has("proof.five_same_actual_matching",proof,"have hMatched : (columnSum m N) 9=(columnSum k K) 9+9*backCarry (columnSum m N) N 9 := by omega");
  has("proof.F18_zero_not_unconditional",proof,"have hEighteenMZero : (columnSum f U) 9=18 → (columnSum m N) 8=0");
  has("proof.F18_contradicts_nine_M9",proof,"have hM9Fourteen := hNineToFourteen hNineM.1");
  eq("arithmetic.match_M9_alternatives",JSON.stringify([5+9*0,5+9*1]),JSON.stringify([5,14]));
  ck("arithmetic.F18_nine_contradiction",5!==14);
  for(const [k,min,sourceKey] of [["parentReview",204,"parentSource"],["jointReview",157,"jointSource"],["matchedReview",226,"matchedSource"],["highReview",103,"highSource"]]){
    const r=JSON.parse(F[k]);
    ck("reuse.bound_"+k,JSON.stringify(r.candidate).includes(PINNED_INPUTS[sourceKey].git_blob));
    eq("reuse.review_count_"+k,r.checks,min);
  }
  findings.push(
    {id:"scope",finding:"One new actual24 composition plus the previously author-only FollowingFrame full20/10/26 dependency were inspected. Prior parent204, joint157, matched226 and high103 mathematical suites were not rerun."},
    {id:"source_identity",finding:"Exact b9e26 source and 297d5 audit remain frozen. The current dependency is the separately selected ada2 normalization successor; historical 37594231 and pending labels are preserved."},
    {id:"caller_domain",finding:"All 24 caller names and complete types are literal parent copies. No new carry, tail, selected-frame or actual-occurrence premise is introduced."},
    {id:"whole_parent",finding:"The complete previous conclusion, eight canonical witnesses, every original guard and the identical matchedStop are retained by exact source inverse after terminal separator whitespace and exact expanded-audit inverse."},
    {id:"canonical_time",finding:"The retained midpoint and widths give N≥14, L≥18 and t≥29 through the actual196 numeric-width API. All five backward time shifts and the needed positions 8,9,10 are justified."},
    {id:"canonical_maps",finding:"M→K grows from N to N+1; K→J→C→B→F has unchanged N+1 width. Each actual nextColumns map and clock is derived from the same canonical rows."},
    {id:"visibility",finding:"The canonical column helper is locally copied literally; the remaining four local helpers use existing public Foundation and PrefixObstruction APIs with the original lexical scopes retained."},
    {id:"actual_joint",finding:"The same F row supplies prefix7 to the reviewed joint8 endpoint. Its complete result is retained, including all six F9 exclusions under F7=9/F8=10."},
    {id:"port_bounds",finding:"The eight retained exit ports bound F at the stop by 17. Only port7 can have F7≥14; only port6 can have F8 in 10..12."},
    {id:"high_port",finding:"The high port supplies actual C-low8=0, B-low8=1 and the exact reflected-bit formula. Both applications of the reviewed full14 older-following endpoint preserve the same rows."},
    {id:"sixth_port",finding:"At matchedStop8 the complete sixth port is retained, including K/J/C8=6/13/7, all four lower9 bits and both required reflected9 bits."},
    {id:"phase",finding:"The unchanged phaseBase recurrence gives phase6 at stop8. The K8=5 arm alone is contradicted by K8=6; both M8=0 and the matched M8=9 arm remain."},
    {id:"following_intervals",finding:"The new dependency's analytic equations yield exactly three current-back-bit families (00,01,10) with K ranges4..5,5..7,7..8 and J ranges9..11,11..14,14..16. No graph or old census was replayed."},
    {id:"following_match",finding:"The actual growing M equation forces equality of the next low and reflected carry in both M0/M9 arms. M9 additionally forces the next low carry to one."},
    {id:"following_normalization",finding:"One explicit type on hMEquation normalizes the inferred 8+1/8+2 application to literal9/10 before omega. Its 23-byte source delta has an exact inverse and changes none of the three public contracts or audits."},
    {id:"F8ten",finding:"F8=10 forces both C/B reflected9 bits to zero and restricts K9 to4/5. The exact full29 supplier excludes K9=4; full28 retains all correlated K9=5 consequences."},
    {id:"M9",finding:"The same M row gives M9=5+9·backM9, hence5 or14; M8=9 forces M9=14. Both initial M8 branches remain unless F9=18 is explicitly assumed."},
    {id:"F18",finding:"Only under F9=18 does the reviewed full28 result force M9=5 and contradict M8=9. This proves the conclusion-side M8=0 implication without a global branch exclusion."},
    {id:"audit",finding:"The actual audit is reconstructed byte-for-byte from the original expanded audit and one fresh DoubleLowGuard expansion. Every one of the three dependency examples explicitly applies all20/10/26 arguments; the actual universal example introduces and applies all24."},
    {id:"status",finding:"This is a source/API/arithmetic review, not Lean elaboration, kernel replay, native evidence or admission. No native, host, provider-original, activation or ref operation was performed."}
  );
  return {
    schema:"p196-independent-actual24-matched-following-review-v1",
    status:"PASS_SOURCE_ONLY_UNCOMPILED",
    candidate:{source:PINNED_INPUTS.source,audit:PINNED_INPUTS.audit,packet:I.candidate_packet},
    current_following_dependency:{source:PINNED_INPUTS.followingCurrent,audit:PINNED_INPUTS.followingAudit,packet:PINNED_INPUTS.followingRepair,original_source:PINNED_INPUTS.followingOriginal,reproduction:PINNED_INPUTS.followingRepro},
    counts:{checks:checks.length,findings:findings.length,public_contracts:contracts.length,explicit_arities:[24,20,10,26]},
    checks,findings,mathematical_records:facts,complete_contracts:contracts,
    inputs:PINNED_INPUTS,
    retained_qualification:I.qualification,
    historical_provenance:{consumer_source_provenance:P.scope,consumer_construction_history:P.construction_history},
    reviewer_history:I.reviewer_history,
    limits:{lean_elaboration:false,kernel_replay:false,native_calls:0,host_calls:0,provider_original_intake:0,ref_actions:0,activation_actions:0,author_builder_runs:0,prior_suite_replays:0,graph_or_model_searches:0}
  };
}
