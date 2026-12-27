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
  "parentSource": {
    "bytes": 161122,
    "sha256": "f7f9e3dc5268873938d537a06a9f3904e106c43f56f53d12ec2677d1a9983672",
    "git_blob": "0a9cbb1aab5221ee2852c1bee49f9a652fc118ae"
  },
  "parentAudit": {
    "bytes": 187662,
    "sha256": "089ee2919836a1f65031899dcfd36ec369b3d4593f16b2ffb072f85494498c3a",
    "git_blob": "02a3d95fc8ec25f2a1140a80c5b44e85b55e53d9"
  },
  "highActualSource": {
    "bytes": 163480,
    "sha256": "b4ec71b265529c844c182c36771c5f5fe11c1a5203d178f4a2d7f3057612c009",
    "git_blob": "f10093326f6dae2b24717dd97d3eabfe2d3169f8"
  },
  "highActualAudit": {
    "bytes": 188839,
    "sha256": "2733b76fa60e33eca26c857d2589dfc52ac15859c4f5668c3204586fce134bd8",
    "git_blob": "daccf966d6ad09be18f92220b45f9ec9149a8495"
  },
  "highActualRepro": {
    "bytes": 6941,
    "sha256": "859a241c5a56949d846a5e51c696db228c59468f6f390b541476265e0f2fe9ee",
    "git_blob": "1524bd64943227d16206b0af35d4ee1607ff2026"
  },
  "olderActualSource": {
    "bytes": 166293,
    "sha256": "acbc4b7c9f9ae44bcdd7086b5b3ae68cb0b02096f5661f42d7c086a0cdd6c68a",
    "git_blob": "954a6ebc98ce9578ba7c92b4f3a84b96d17c3418"
  },
  "olderActualAudit": {
    "bytes": 188949,
    "sha256": "98316bcba2d6c947941e3323603cc77edd81179addd9a8070cff84bc6a3385a8",
    "git_blob": "1aa3eb0dd0d6d32f622ffa4dd442187e7c7c9a1c"
  },
  "olderActualRepro": {
    "bytes": 5115,
    "sha256": "d11075cce233fd129e39dd98a556ffcce547dd15fb448c05cf895fe091ef508a",
    "git_blob": "40e6ed8111c3e5cfcaff4ba4f2b1896132218ec3"
  },
  "highLedger": {
    "bytes": 4356,
    "sha256": "23435d1ad341829f3ec13c566c3452af864db9e74043d27eed08ba5675af9171",
    "git_blob": "8a8c4168da7bfa36b7d599668be3e2ae43d73902"
  },
  "olderProvenance": {
    "bytes": 3883,
    "sha256": "9bd7a223d2a23d17a07899d6546446f46007a43ea297cda5f3bd52bf2982f842",
    "git_blob": "9aff9a781c86a521075e833f297d1115fd1d99fe"
  },
  "highGenericSource": {
    "bytes": 21738,
    "sha256": "4f867481d095c96ca2d80565217e2621beac3114eb6cbb41f4cf38c5e24471e7",
    "git_blob": "7c7ec33e9289c2f3bf18a846eaab0b080711b986"
  },
  "highGenericAudit": {
    "bytes": 5383,
    "sha256": "af60aea0c428bea658028034fdb26707be024f7c40ee57b293befdde21d13539",
    "git_blob": "c0cf25e5b0b730e5408bfcf109d2a9055f652675"
  },
  "highGenericRayReview": {
    "bytes": 53460,
    "sha256": "f28a1fab8138046ae659fea9c0c12dd14f8830d4f8c39cb69590828c59d45dfe",
    "git_blob": "06cc6e25dda987be3d7051172fdfc603ec6d7898"
  },
  "highGenericRepro": {
    "bytes": 6024,
    "sha256": "94bd4f9e031065e58acb5ee10d3ac369fff972bdaf7525fa724c395f228fe0f4",
    "git_blob": "1ef0869738e6e978ac8b78f1f7e07919a15331c4"
  },
  "earlierActualSource": {
    "bytes": 84532,
    "sha256": "2c342e1a571a20f6680c88fe57c462d72697e308eb62411a1268ef96d0ccd663",
    "git_blob": "be4b6539bd66fa7b85a567ff81d5c73243555b45"
  },
  "raySource": {
    "bytes": 4796,
    "sha256": "e1eecb85bb967c14bd5663d33976ce0dfa596190ce4b7188d07092176198fead",
    "git_blob": "1e52b86fcf4ed3fa3b2e5081fe8d3433174dd903"
  },
  "highOldSource": {
    "bytes": 16080,
    "sha256": "d445861ccfe2afb2496d3fc9d93c074c6caeeb0cd9f3e0cbef1ffa208afd93fb",
    "git_blob": "a3064cbc439725be8601bd4925090e40067cc930"
  },
  "highOldAudit": {
    "bytes": 1810,
    "sha256": "05a838d918225d1a10f507784da05090025573b7e32021dc9aa54d2b065e2221",
    "git_blob": "56959c024a3e9ea28725111c0801b70bcda1ad3d"
  },
  "high420Review": {
    "bytes": 3830,
    "sha256": "7b04007ef5cfcf242bb41f58ea9eabade74b54022de54a9e7379359c89c37df6",
    "git_blob": "70ea04b2c04d7a8e2142c0ccb1f1d0bfa28aa809"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "prefixObstruction": {
    "bytes": 11637,
    "sha256": "16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da",
    "git_blob": "bddb63494cb05566e4013ecc37bb0ad00c35c7d6"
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
  "actual589Review": {
    "bytes": 6196,
    "sha256": "466e63a799b532c7f89de24e952f370b0ea615adf70e39d4dd27a6b8e2e70890",
    "git_blob": "6fab0d47f0bcc8f27682bae76c1af89f52d4e789"
  },
  "actual636Review": {
    "bytes": 8503,
    "sha256": "8506ffc76be1824ab9f42448b37c2ea2eafefcd055040e37ac492a700819d497",
    "git_blob": "b3d83cce0b1783621e6077834e3ec3ca851f10f1"
  },
  "olderGenericSource": {
    "bytes": 21642,
    "sha256": "9f4c7f8402eb8b460066738f2c40c76e8038bcd945b80153891ead14b2dbc0ed",
    "git_blob": "e3960ff581ddaeac441f34ad26e56436f3653310"
  },
  "olderGenericAudit": {
    "bytes": 3747,
    "sha256": "fc1f241fc72c3e6bbe86dfd5a6ca614b00401d2604cd5bc41ed420e6eb32d103",
    "git_blob": "8a374c2279d590181e6f55218699984429590fcd"
  },
  "older531Review": {
    "bytes": 5400,
    "sha256": "3e6aa37d85871b4d336453edc64ec1641c7a13caf2fa546e0d54b56375531af6",
    "git_blob": "723d3d328208e825908650d079c67b28cf2690be"
  },
  "root69Source": {
    "bytes": 8444,
    "sha256": "ad62043238a6604ed8aa631027d561ed7f913827830e395e366991dc5b60648c",
    "git_blob": "5ece5e18fa0915dd847742c3da3a0b09e4c48e0a"
  },
  "root513Review": {
    "bytes": 6049,
    "sha256": "62f1c302426896c9a4579709ac9ec004f4fe8c657c22a8c5085943a850cb9cd8",
    "git_blob": "b74c3e60bfe0b95a8ab6c39fdfe1e4f137987e3c"
  }
};

function reviewActualHighOlderDeltas(I){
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
  eq("input.schema",I.schema,"p196-independent-high-older-actual24-deltas-input-v1");
  for(const[k,p]of Object.entries(PINNED_INPUTS)){ck("input.present."+k,typeof I.files[k]?.raw==="string");const q=U.pin(I.files[k].raw);for(const f of ["bytes","sha256","git_blob"])eq("input.identity."+k+"."+f,q[f],p[f]);F[k]=I.files[k].raw;}
  for(const k of["prior_suite_replays","author_builder_runs","old_data_replays"])eq("scope."+k,I.scope[k],0);
  const R636=JSON.parse(F.actual636Review),R589=JSON.parse(F.actual589Review),R420=JSON.parse(F.high420Review),R531=JSON.parse(F.older531Review),R513=JSON.parse(F.root513Review),R72=JSON.parse(F.highGenericRayReview);
  for(const[k,r,n]of[["actual636",R636,636],["actual589",R589,589],["high420",R420,420],["older531",R531,531],["root513",R513,513]])eq("reuse."+k+".checks",r.checks,n);
  eq("reuse.high420.source",R420.candidate.source.git_blob,PINNED_INPUTS.highOldSource.git_blob);
  eq("reuse.older531.source",R531.source.git_blob,PINNED_INPUTS.olderGenericSource.git_blob);
  eq("reuse.ray72.independent_count",R72.counts.ray_independent_source,72);
  eq("reuse.ray72.consumer_author_qualification",R72.counts.consumer_author,43);
  eq("reuse.ray72.source",R72.ray_source.git_blob,PINNED_INPUTS.raySource.git_blob);
  const full24="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" ");
  const names={parent:"actual196_older_third_palindrome_small_following",high:"actual196_older_third_palindrome_high_matched_following",older:"actual196_older_third_high_older_restriction"};
  const mods={parent:"ActualElevenOlderThirdSmallFollowing",high:"ActualElevenOlderThirdHighMatchedFollowing",older:"ActualElevenOlderThirdHighOlderExclusion"};
  const cfgs=[
    {tag:"high",src:"highActualSource",audit:"highActualAudit",old:"parentSource",oldAudit:"parentAudit",oldTag:"parent",imports:["P196.Direct196Nongrowth."+mods.parent,"P196.Direct196Nongrowth.GroupThreeHighMatchedFollowing"]},
    {tag:"older",src:"olderActualSource",audit:"olderActualAudit",old:"highActualSource",oldAudit:"highActualAudit",oldTag:"high",imports:["P196.Direct196Nongrowth."+mods.high,"P196.Direct196Nongrowth.GroupThreeOlderMatchedSeventh","P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeSixExclusion"]}
  ];
  const contracts=[],deltas=[],parsed={},proofs={},newConsequences={};
  for(const cfg of cfgs){
    const tag=cfg.tag,n=names[tag],oldn=names[cfg.oldTag],s=H.signature(F[cfg.src],n),os=H.signature(F[cfg.old],oldn),bs=H.binders(s.header,n),obs=H.binders(os.header,oldn),as=auditSig(F[cfg.audit]),oas=auditSig(F[cfg.oldAudit]),proof=body(F[cfg.src],n);
    eq(tag+".public_count",(F[cfg.src].match(/^theorem /gm)||[]).length,1);eq(tag+".arity",bs.length,24);eq(tag+".names",bs.map(x=>x.name),full24);
    for(let i=0;i<24;i++){eq(tag+".binder."+i,bs[i],obs[i]);eq(tag+".audit_binder."+i,H.binders(as.header,"audited")[i],bs[i]);}
    eq(tag+".imports",imports(F[cfg.src]),cfg.imports);eq(tag+".scope_opens",opens(F[cfg.src]),opens(F.parentSource));eq(tag+".audit_scope",opens(F[cfg.audit]),opens(F.parentAudit));
    for(const x of["set_option autoImplicit false","set_option Elab.async false"])has(tag+".option."+x,F[cfg.src],x);
    eq(tag+".private_helpers",privateNames(F[cfg.src]),tag==="high"?privateNames(F.parentSource):[...privateNames(F.parentSource),"fourth_quadruple","fourth_x_last","back_step"]);
    for(const h of privateNames(F.parentSource))eq(tag+".literal_helper."+h,H.block(F[cfg.src],h),H.block(F.parentSource,h));
    const old=actual(os.result),cur=actual(s.result),oa=actual(oas.result),ca=actual(as.result),op=im(old.cf[7],1),cp=im(cur.cf[7],1),oap=im(oa.cf[7],1),cap=im(ca.cf[7],1),addition=X.split(cp.result,"∧"),auditAddition=X.split(cap.result,"∧");
    eq(tag+".entire_original_output",cur.old,old.old);eq(tag+".audit_original_output",ca.old,oa.old);
    eq(tag+".same8_witnesses",cur.outer.quantifier,old.outer.quantifier);eq(tag+".audit_same8_witnesses",ca.outer.quantifier,oa.outer.quantifier);
    eq(tag+".same_stop",cur.cut.quantifier,old.cut.quantifier);eq(tag+".audit_same_stop",ca.cut.quantifier,oa.cut.quantifier);
    for(let i=0;i<3;i++){eq(tag+".outer_guard."+i,cur.guards[i],old.guards[i]);eq(tag+".inner_guard."+i,cur.ig.guards[i],old.ig.guards[i]);}
    for(let i=0;i<11;i++){eq(tag+".retained_outer_record."+i,cur.of[i],old.of[i]);eq(tag+".retained_audit_outer_record."+i,ca.of[i],oa.of[i]);}
    for(let i=0;i<7;i++){eq(tag+".retained_stop_record."+i,cur.cf[i],old.cf[i]);eq(tag+".retained_audit_stop_record."+i,ca.cf[i],oa.cf[i]);}
    eq(tag+".same_palindrome_guard",cp.guards,op.guards);eq(tag+".audit_palindrome_guard",cap.guards,oap.guards);
    same(tag+".complete_parent_palindrome_result",addition[0],op.result);same(tag+".complete_parent_audit_palindrome_result",auditAddition[0],oap.result);
    same(tag+".audit_new_result",auditAddition[1],addition[1]);
    eq(tag+".new_pal_unique",count(s.header,cur.cf[7]),1);eq(tag+".old_pal_unique",count(os.header,old.cf[7]),1);
    eq(tag+".whole_header_inverse",s.header.replace(cur.cf[7],old.cf[7]).replace(n,oldn).trimEnd(),os.header.trimEnd());
    eq(tag+".whole_expanded_audit_inverse",F[cfg.audit].replace(ca.cf[7],oa.cf[7]).replaceAll(mods[tag],mods[cfg.oldTag]).replaceAll(n,oldn),F[cfg.oldAudit]);
    const fq="P196.Direct196Nongrowth."+mods[tag]+"."+n;
    eq(tag+".audit_application",argsAt(F[cfg.audit],fq,24),full24);
    has(tag+".audit_introduction",F[cfg.audit],"intro "+full24.join(" "));has(tag+".axioms_request",F[cfg.audit],"#print axioms "+fq);
    eq(tag+".one_imported_example",(F[cfg.audit].match(/^example\s*:/gm)||[]).length,1);
    eq(tag+".parent24_application",argsAt(proof,mods[cfg.oldTag]+"."+oldn,24),full24);
    for(const text of["refine ⟨hParent.1,?_⟩","intro hr6 hD5 hThird","hParent.2 hr6 hD5 hThird","refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,","intro hM11 hGroup hF6","hExtra hM11 hGroup hF6","refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,","hNine,hRoomF,hSelected,?_⟩","have hExisting := hCut hPal","refine ⟨hExisting,?_⟩","intro hHigh"])has(tag+".witness_construction."+text,proof,text);
    same(tag+".only_new_conclusion_guard",im(addition[1],1).guards[0],"14≤columnSum f U 7");
    parsed[tag]=cur;proofs[tag]=proof;newConsequences[tag]=addition[1];
    deltas.push({tag,original_source:PINNED_INPUTS[cfg.old],source:PINNED_INPUTS[cfg.src],whole_header_inverse:true,whole_audit_inverse:true,old_palindrome_clause:U.pin(old.cf[7]),new_palindrome_clause:U.pin(cur.cf[7]),new_conclusion:addition[1],old_witnesses:cur.outer.quantifier,stop:cur.cut.quantifier});
    contracts.push({module:"P196.Direct196Nongrowth."+mods[tag],endpoint:n,arity:24,complete_public_header:s.header,complete_literal_audit:F[cfg.audit],complete_new_proof:proof,binders:bs});
  }
  for(const h of["fourth_quadruple","fourth_x_last"])eq("older.literal_earlier_private."+h,H.block(F.olderActualSource,h),H.block(F.earlierActualSource,h));
  eq("older.literal_back_step",H.block(F.olderActualSource,"back_step"),H.block(F.root69Source,"back_step"));
  // Earlier authority is inspected only at the exact projections used by the new wrapper.
  const eName="actual196_older_third_group3_f6_three_twelve",eSig=H.signature(F.earlierActualSource,eName);
  eq("earlier.same24_domain",H.binders(eSig.header,eName),H.binders(H.signature(F.parentSource,names.parent).header,names.parent));
  const eg=im(X.split(eSig.result,"∧")[1],3),eb=seq(eg.result,"∧",3),ej=ex(eb[2]),ejf=seq(ej.body,"∧",2),em=ex(ejf[1]),emf=seq(em.body,"∧",6),es=ex(emf[5]),esf=seq(es.body,"∧",2),ev=ex(esf[1]),evf=seq(ev.body,"∧",2),ew=ex(evf[1]),ewf=seq(ew.body,"∧",2),exg=im(ewf[1],1),exx=ex(exg.result),exf=seq(exx.body,"∧",17);
  const mfields=seq(emf[0],"∧",12);
  const projectionChecks=[
    ["Mcanonical",mfields[0],"Canonical (orbit 196 (t-8)) m N"],
    ["Mgrowth",mfields[6],"carry (columnSum m N) N=1"],
    ["N13",mfields[3],"13≤N"],
    ["Scanonical",X.project(esf[0],[1,1]),"Canonical (orbit 196 (t-9)) s P"],
    ["Smap",X.project(esf[0],[1,2,2,1]),"∀ i, i<N → nextColumns (columnSum s P) P i=columnSum m N i"],
    ["Sgrow_marker",X.project(X.split(X.project(esf[0],[2,2]),"∨")[0],[1]),"columnSum m N 1=2"],
    ["Sng_clock",X.project(X.split(X.project(esf[0],[2,2]),"∨")[1],[2,1]),"carry (columnSum s P) P=0"],
    ["Sng_width",X.project(X.split(X.project(esf[0],[2,2]),"∨")[1],[2,2]),"P=N"],
    ["Vcanonical",X.project(evf[0],[1]),"Canonical (orbit 196 (t-10)) v R"],
    ["Vmap",X.project(evf[0],[2,2,2,1]),"∀ i, i<P → nextColumns (columnSum v R) R i=columnSum s P i"],
    ["Vgrow_marker",X.project(X.split(X.project(evf[0],[2,2,2,2,2,2]),"∨")[0],[1]),"columnSum m N 1=2"],
    ["Vng_clock",X.project(X.split(X.project(evf[0],[2,2,2,2,2,2]),"∨")[1],[2,1]),"carry (columnSum v R) R=0"],
    ["Vng_width",X.project(X.split(X.project(evf[0],[2,2,2,2,2,2]),"∨")[1],[2,2,2]),"N=R"],
    ["Wcanonical",X.project(ewf[0],[1]),"Canonical (orbit 196 (t-11)) w Q"],
    ["Wwidth",X.project(ewf[0],[2,1]),"Q=R"],
    ["Wmap",X.project(ewf[0],[2,2,1]),"∀ i, i<R → nextColumns (columnSum w Q) Q i=columnSum v R i"],
    ["Wng_clock",X.project(ewf[0],[2,2,2,1]),"carry (columnSum w Q) Q=0"],
    ["Xcanonical",exf[0],"Canonical (orbit 196 (t-12)) x T"],
    ["Xroom",exf[1],"12≤T"],
    ["Xmap",exf[2],"∀ i, i<Q → nextColumns (columnSum x T) T i=columnSum w Q i"],
    ["Xgrow",exf[7],"carry (columnSum x T) T=1"],
    ["Xwidth",exf[8],"Q=T+1"],
    ["M6_3_or12",exf[16],"wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14] → columnSum f U 5=6 → columnSum m N 6=3 ∨ columnSum m N 6=12"]
  ];
  for(const [id,a,b]of projectionChecks)same("earlier.projection."+id,a,b);
  has("earlier.quadruple_membership",X.project(ewf[0],[2,2,2,2]),"fiveQuadruples");
  has("earlier.Xpair_membership",exf[13],"survivingPairs");
  const rich=seq(parsed.high.cf[0],"∧",8),rows=seq(rich[5],"∨",8),specialRows=rows.map(r=>X.subst(r,{matchedStop:"7"}).replace(/\(7\+1\)/g,"8"));
  same("same_stop.lower7",X.project(rich[0],[1]),"7≤matchedStop");
  same("same_stop.midpoint",parsed.high.cf[1],"2*matchedStop≤N");
  same("same_stop.nine_interval",parsed.high.cf[4],"∀ i, 6≤i → i<matchedStop → columnSum f U i=9");
  has("same_stop.proof.exclude_after7",proofs.high,"have hSeven := hNine 7 (by decide) hAfter");
  has("same_stop.proof.no_room_assumption",proofs.high,"have hN : 14≤N := by omega");
  const rowFields=specialRows.map(r=>seq(r,"∧",11));
  const rfs=rows.map(r=>seq(r,"∧",11));
  const f8rhs=["9","9","(backCarry (columnSum b B) (N+1) (matchedStop+1))","2+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1))","6+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1))","10+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1))","14+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1))","9"];
  const rowUpper=[9,9,1,5,9,13,17,9];
  for(let i=0;i<8;i++){same("high.row"+(i+1)+".Fformula",X.split(rfs[i][4],"=")[1],f8rhs[i]);if(i!==6)ck("high.row"+(i+1)+".excludes_high",rowUpper[i]<14,{interval_upper:rowUpper[i],premise_lower:14,bits:"actual reflected C/B at8 lie in[0,1]"});}
  const hHighFamily=proofs.high.slice(proofs.high.indexOf("  have hHighFamily :"),proofs.high.indexOf("  obtain ⟨hKSeven"));
  for(const t of["rcases hRowsSeven with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8","· exact h7"])has("high.specific_row_selection."+t,hHighFamily,t);
  eq("high.seven_excluded_rows",(hHighFamily.match(/· omega/g)||[]).length,7);
  const expectedRow7=[
    "((columnSum k K) 7)=6","((columnSum j J) 7)=14","((columnSum c C) 7)=8",
    "((columnSum b B) 7)=17+(backCarry (columnSum c C) (N+1) 8)",
    "((columnSum f U) 7)=14+2*(backCarry (columnSum c C) (N+1) 8)+(backCarry (columnSum b B) (N+1) 8)",
    "(carry (columnSum k K) 8)=0","(carry (columnSum j J) 8)=1","(carry (columnSum c C) 8)=0","(carry (columnSum b B) 8)=1",
    "(backCarry (columnSum k K) (N+1) 8)=1","(backCarry (columnSum j J) (N+1) 8)=0"];
  for(let i=0;i<11;i++)same("high.row7.component"+i,rowFields[6][i],expectedRow7[i]);
  const phase=im(rich[6],1),pr=X.split(phase.result,"∧"),choices=seq(pr[0],"∨",3);
  same("phase3.same_phase_guard",phase.guards[0],"P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase (matchedStop-7)=3");
  same("phase3.K6_choice",X.project(choices[2],[2]),"(columnSum k K) matchedStop=6");
  same("phase3.M3_choice",X.project(choices[2],[1]),"(columnSum m N) matchedStop=3+9*carry (columnSum m N) (matchedStop+1)");
  same("phase3.actual_matching",pr[1],"carry (columnSum m N) (matchedStop+1)=backCarry (columnSum m N) N matchedStop");
  has("phase3.zero_base",F.phaseSource,"def phaseBase");
  for(const tag of["high","older"]){has(tag+".phase_zero",proofs[tag],"ResidualThirdMatchedNinePhase.phaseBase (matchedStop-7)=3");has(tag+".phase_rewrite",proofs[tag],"rw [hAtSeven] at hMChoices hMLink");has(tag+".literal_indices",proofs[tag],"simp only [Nat.reduceAdd] at hMChoices hMLink");has(tag+".matching_rewrite",proofs[tag],"rw [hMLink] at hValue");}
  const highName="high_matched_seventeen_following_zero",olderName="older_high_matched_excludes_twelve";
  const hs=H.signature(F.highGenericSource,highName),oss=H.signature(F.olderGenericSource,olderName);
  const highArgs=["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","hmA","hkA","hjA","hcA","hbA","(by omega)","hMGrow","hKNG","hJNG","hCNG","hBNG","hMKBelow","hKJ","hJC","hCB","hBF","⟨hKLow8,hJLow8,hCLow8,hBLow8⟩","⟨hKBack8,hJBack8⟩","hMatched","hExit"];
  const highMap=application("high.generic27",proofs.high,"GroupThreeHighMatchedFollowing."+highName,hs,highArgs);
  const addedHigh=im(newConsequences.high,1),highPair=X.split(addedHigh.result,"∧");
  same("high.new_result_stop7",highPair[0],"matchedStop=7");
  const hsInst=X.subst(hs.result,{m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)"});
  same("high.complete_generic_result",highPair[1],hsInst);
  const oldproof=body(F.parentSource,names.parent);
  eq("high.literal_five_actual_edges",proofSpan(proofs.high,"  have hKStep :","  have hCBack8Bit :"),proofSpan(oldproof,"  have hKStep :","  have h0 := List.cons.inj hPrefixSix"));
  const edgeRows=[["M","m","N","k","K",8,"hKStep","hm",1],["K","k","K","j","J",7,"hJStep","hk",0],["J","j","J","c","C",6,"hCStep","hj",0],["C","c","C","b","B",5,"hBStep","hc",0],["B","b","B","f","U",4,"hFStep","hb",0]];
  for(const [label,a,A,b,B,age,step,ha,clock]of edgeRows){
    has("high.edge."+label+".time",proofs.high,"same_actual_previous_step t "+age+" (by decide) (by omega)");
    has("high.edge."+label+".canonical_columns",proofs.high,"same_canonical_next_columns (orbit 196 (t-"+age+"))\n    "+a+" "+b+" "+A+" "+B+" "+ha+" "+step);
    has("high.edge."+label+".canonical_width",proofs.high,"same_canonical_next_width (orbit 196 (t-"+age+"))\n      "+a+" "+b+" "+A+" "+B+" "+ha+" "+step);
  }
  same("foundation.canonical_agreement",H.signature(F.prefixObstruction,"canonical_columns_agree").result,"L = W ∧ ∀ i, i<L → columnSum d L i=columnSum e W i");
  same("foundation.canonical_admissible",H.signature(F.foundation,"canonical_admissible").result,"Admissible L (columnSum d L)");
  has("foundation.actual_width_bound",H.signature(F.foundation,"numeric196_width_bounds").result,"2*W ≤ K+7");
  eq("time.arithmetic_minimum_from_N14_LN4",2*(14+4)-7,29);
  ck("time.minimum_suffices_for_both",29>=12&&29>=8,{derived:"N>=14,L=N+4,2L<=t+7 imply t>=29; both stated weaker bounds hold"});
  const oldArgs=["(columnSum x T)","(columnSum w0 Q0)","(columnSum v0 R0)","(columnSum s0 P0)","(columnSum m0 N0)","(columnSum k K)","T","Q0","hxA","hw0A","hv0A","hs0A","hm0A","hk0A","(by omega)","hQT","hXGrow","hWRecord0.2.2.2.1","hVZeroQ","hSZeroQ","hMGrowQ","(fun i hi => hXW i (by omega))","hWV","hVS","hSM","hMK","hGroupOld","hVPrefix","hSPrefix","hM5","hLast","hMatchedOld","hKBackOld"];
  const olderMap=application("older.generic33",proofs.older,"GroupThreeOlderMatchedSeventh."+olderName,oss,oldArgs);
  eq("older.earlier_actual24",argsAt(proofs.older,"ActualElevenOlderThirdGroupThreeSixExclusion."+eName,24),full24);
  eq("older.align_M_same_time",argsAt(proofs.older,"DecimalPrefixObstruction.canonical_columns_agree",7,1),["(orbit 196 (t-8))","m0","m","N0","N","hm0","hm"]);
  eq("older.align_W_same_time",argsAt(proofs.older,"DecimalPrefixObstruction.canonical_columns_agree",7,2),["(orbit 196 (t-11))","w0","w","Q0","Q","hWRecord0.1","hw"]);
  const widths=[
    ["have hP0N0 : P0=N0","hSRecord0.2.2","exact hNongrowing.2.2"],
    ["have hR0N0 : R0=N0","hVRecord0.2.2.2.2.2.2","exact hNongrowing.2.2.2.symm"],
    ["have hQ0N0 : Q0=N0","have hQR := hWRecord0.2.1","omega"]
  ];
  for(let i=0;i<widths.length;i++)for(const t of widths[i])has("older.same_width."+i+"."+t,proofs.older,t);
  for(const t of[
    "(hMColumns 1 (by omega)).trans hM11",
    "hWColumns 0 (by omega),hWColumns 1 (by omega),hWColumns 2 (by omega)",
    "hWColumns 3 (by omega),hWColumns 4 (by omega),hWColumns 5 (by omega)",
    "hEarlierExtra hM11Old","have hM6CasesOld := hSixForward hGroupOld hF6",
    "hWRecord0.2.2.2.2","hLastAt hGroupOld",
    "have hMap := hVRecord0.2.2.2.1 i (by omega)",
    "simpa only [hQ0N0,hR0N0] using hMap",
    "have hMap := hSRecord0.1.2.2.1 i (by omega)",
    "simpa only [hQ0N0,hP0N0] using hMap",
    "m0 k N0 K hm0 hKStep","simpa only [hQ0N0] using hMap",
    "back_step (columnSum m0 N0) Q0 7 hm0A (by omega)",
    "backCarry_bounded (columnSum m0 N0) Q0 8 hm0A.2.2.1",
    "rcases hMSevenOld with hThree | hTwelve <;> omega",
    "rw [hQ0N0,hN0]","exact hKBack8",
    "exact False.elim (hPhysical.1 hTwelve)",
    "(hMColumns 7 (by omega)).trans hSeven",
    "(hMColumns 8 (by omega)).trans hEight",
    "have hBound := hPhysical.2 hM6Old hSevenOld hEightOld",
    "have hAtNineOld := hMColumns 9 (by omega)"
  ])has("older.transport."+t,proofs.older,t);
  for(const i of[1,6,7,8,9])has("older.actual_M_column_transfer."+i,proofs.older,"hMColumns "+i+" (by omega)");
  // Two exact division interval implications, not a state enumeration.
  const matchIntervals=[{coefficient:3,backNext:[0,1],numerator:[3,4],backHere:0},{coefficient:12,backNext:[0,1],numerator:[12,13],backHere:1}];
  for(const q of matchIntervals){eq("older.reconstruct_back."+q.coefficient+".lower",Math.floor(q.numerator[0]/10),q.backHere);eq("older.reconstruct_back."+q.coefficient+".upper",Math.floor(q.numerator[1]/10),q.backHere);eq("older.reconstruct_match."+q.coefficient,3+9*q.backHere,q.coefficient);}
  same("older.complete_new_result",newConsequences.older,"14≤columnSum f U 7 → columnSum m N 6=3 ∧ (columnSum m N 7=3 → columnSum m N 8=9 → columnSum m N 9≤17)");
  same("older.generic_result",oss.result,"m 6≠12 ∧ (m 6=3 → m 7=3 → m 8=9 → m 9≤17)");
  // The two high27 dependency extensions are checked here because their prior record was author-only.
  const baseName="high_matched_adjacent_following_restrictions",portName="high_matched_seventeen_nine_ray_ports";
  eq("high_dependency.old_body_literal",H.block(F.highGenericSource,baseName),H.block(F.highOldSource,baseName));
  for(const h of privateNames(F.highOldSource))eq("high_dependency.old_helper_literal."+h,H.block(F.highGenericSource,h),H.block(F.highOldSource,h));
  const baseSig=H.signature(F.highOldSource,baseName),portSig=H.signature(F.highGenericSource,portName),raySig=H.signature(F.raySource,"growing_matched_nine_ray_impossible");
  eq("high_dependency.ports_domain",H.binders(portSig.header,portName),H.binders(baseSig.header,baseName));
  eq("high_dependency.zero_domain",H.binders(hs.header,highName),H.binders(baseSig.header,baseName));
  same("high_dependency.ports_parent_result",X.split(portSig.result,"∧")[0],baseSig.result);
  same("high_dependency.zero_parent_result",X.split(hs.result,"∧")[0],portSig.result);
  same("high_dependency.zero_new_result",X.split(hs.result,"∧")[1],"f 7=17 → f 8=0");
  const portProof=body(F.highGenericSource,portName),zeroProof=body(F.highGenericSource,highName),genericNames=H.binders(baseSig.header,baseName).map(x=>x.name);
  eq("high_dependency.ports_call27",argsAt(portProof,baseName,27),genericNames);
  eq("high_dependency.zero_call27",argsAt(zeroProof,portName,27),genericNames);
  const rayArgs=["m","k","N","9","hm","hk","hMGrow","hMK","hRoom","hM9","hK9","hLow9","hBackM9","hBackK9"];
  const rayMap=application("high_dependency.ray14",zeroProof,"P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible",raySig,rayArgs);
  for(const t of[
    "change (m 7+carry m 7)/10=0","change (m 8+carry m 8)/10=0",
    "change (m 9+carry m 9)/10=0",
    "change k 9+10*(carry m 10+backCarry m N 8)=\n      m 9+m 8+carry m 9+backCarry m N 9 at hMEq",
    "change (k 8+carry k 8)/10=1","change (k 9+carry k 9)/10=1",
    "change j 9+10*(carry k 10+backCarry k (N+1) 9)=\n      2*k 9+carry k 9+backCarry k (N+1) 10 at hKEq",
    "rw [hK9,hM9,hM8,hMLow9,hMLow10] at hMEq",
    "rw [hJ9,hK9,hKLow9,hKLow10] at hKEq",
    "exact Or.inr ⟨hF8,hM9,hK9,hMLow9,hMBack9,hKBack9⟩"
  ])has("high_dependency.port_arithmetic."+t,portProof,t);
  const carryTrace=[{row:"M",index:8,numerator:[3,4],value:0},{row:"M",index:9,numerator:[9,9],value:0},{row:"M",index:10,numerator:[9,9],value:0},{row:"K",index:9,numerator:[13,13],value:1},{row:"K",index:10,numerator:[10,10],value:1}];
  for(const c of carryTrace){eq("high_dependency.carry."+c.row+c.index+".min",Math.floor(c.numerator[0]/10),c.value);eq("high_dependency.carry."+c.row+c.index+".max",Math.floor(c.numerator[1]/10),c.value);}
  const bitDerivation={M:"9+10*b8=18+b9",K:"10+10*b9=19+b10",range:[0,1],transformed:"10*a=9+b"};
  eq("high_dependency.bit_equation.lower",Math.ceil(9/10),1);eq("high_dependency.bit_equation.upper",Math.floor(10/10),1);eq("high_dependency.bit_equation.other",10*1-9,1);
  const starts=[...F.highGenericAudit.matchAll(/^example\b/gm)].map(x=>x.index);
  eq("high_dependency.audit_example_count",starts.length,3);
  const genericContracts=[];
  for(const [i,n]of[baseName,portName,highName].entries()){
    const a=F.highGenericAudit.slice(starts[i],starts[i+1]||F.highGenericAudit.length),sg=H.signature(F.highGenericSource,n),au=H.signature(a,"",true),fq="P196.Direct196Nongrowth.GroupThreeHighMatchedFollowing."+n;
    same("high_dependency.audit_type."+n,au.type,sg.type);
    eq("high_dependency.audit_args."+n,argsAt(a,fq,27),genericNames);
    has("high_dependency.audit_axioms."+n,a,"#print axioms "+fq);
    genericContracts.push({endpoint:n,arity:27,complete_header:sg.header,complete_audit_example:a});
  }
  for(const k of["highActualSource","olderActualSource","highGenericSource"])ck("safety.source_only_no_bypass."+k,!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(F[k].replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")),{requested_print_axioms_only:true});
  findings.push(
    {id:"domain",detail:"Both complete actual24 domains are literal copies of the preceding domain; all new restrictions are guarded conclusions."},
    {id:"parent",detail:"Every original result, outer witness, matchedStop record, existing selected-frame arm, and palindrome consequence survives. Exact full-header and full expanded-audit inverses are included."},
    {id:"same_stop",detail:"F7>=14 contradicts the existing earlier-F-nine interval if stop>7. The retained lower bound forces the SAME stop7; no stop is reselected."},
    {id:"room_time",detail:"The SAME midpoint yields N>=14. With L=N+4 and accepted numeric width bound2L<=t+7, t>=29; this supplies all required earlier-time and index room."},
    {id:"high_row",detail:"All eight retained first-exit families are considered; only the seventh can have F7>=14. Its complete K/J/C/B carry frame is preserved."},
    {id:"phase",detail:"phaseBase(stop-7)=3 at stop7 and the retained phase record give actual matched M7=3+9backM7."},
    {id:"canonical_chain",detail:"Five adjacent canonical joins produce the SAME M->K->J->C->B->F maps and clocks10000. Their proof span is literal from the already-reviewed parent."},
    {id:"high27",detail:"The full27 application is explicit; its entire result is appended, including F7=17 -> F8=0."},
    {id:"dependency_gap",detail:"Preexisting 7c7 record had author43 for the consumer and independent72 only for Root ray. This review independently checks both small additive consumer proofs and retains the separate old420 authority."},
    {id:"ray_ports",detail:"The exceptional positive F8 arm yields M9=K9=9, lowM9=0 and both reflected carries1 by two literal column equations; the exact full14 finite-ray theorem contradicts it."},
    {id:"earlier_alignment",detail:"Older M0 and current M are aligned at the SAME t-8 using width and pointwise-column equality; older W0/current W are aligned at t-11 before branch selection."},
    {id:"older_clocks",detail:"M1=11 excludes only the retained growing S/V alternatives. Exact projections give Q0=R0=P0=N0=N, and X width T with Q0=T+1."},
    {id:"private_tables",detail:"The two finite projection helpers are literal copies from the earlier actual source; only their membership applications are checked, with no table or census replay."},
    {id:"carry_identity",detail:"The older matched reflected carry is reconstructed from its own back recurrence and coefficient3/12. The proof does not infer equality of carry functions from pointwise-column equality."},
    {id:"older33",detail:"All33 arguments use the SAME X/W0/V0/S0/M0 and current K with internally derived maps, actual clocks, exact prefixes and room."},
    {id:"M6",detail:"Earlier actual M6=3 or12 and reviewed full33 M6!=12 force M6=3, transferred to the current retained witness."},
    {id:"M9",detail:"M9<=17 retains both conditions M7=3 and M8=9. Both hypotheses and the bound are transferred at actual indices7,8,9; no unconditional M9 claim is made."},
    {id:"qualification",detail:"Source/API/composition review only; no author builder, old suite/table/graph, Lean/native/kernel, provider-original, activation or ref operation. Both candidates and all new dependencies remain SOURCE_ONLY_UNCOMPILED."}
  );
  return{schema:"p196-independent-high-older-actual24-deltas-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,check_results:checks,findings_detail:findings,targets:cfgs.map(c=>({source:PINNED_INPUTS[c.src],audit:PINNED_INPUTS[c.audit],arity:24})),complete_contracts:contracts,exact_deltas:deltas,applications:{high27:highMap,older33:olderMap,ray14:rayMap},selected_earlier_records:{M:emf[0],S:esf[0],V:evf[0],W:ewf[0],X:exf.slice(0,14),M6:exf[16]},arithmetic_certificates:{matching:matchIntervals,ray_carries:carryTrace,ray_bits:bitDerivation,first_exit_upper_bounds:rowUpper},dependency_delta_contracts:genericContracts,reused:{actual589:PINNED_INPUTS.actual589Review,actual636:PINNED_INPUTS.actual636Review,high420:PINNED_INPUTS.high420Review,older531:PINNED_INPUTS.older531Review,root513:PINNED_INPUTS.root513Review,ray72:PINNED_INPUTS.highGenericRayReview},reviewer_history:I.reviewer_history,source_changes:0,audit_changes:0,limits:{native_calls:0,host_calls:0,provider_original_intake:0,ref_actions:0,activation_actions:0,author_builder_runs:0,prior_suite_replays:0,old_table_or_census_runs:0,graph_or_model_searches:0}};
}
