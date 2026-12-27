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
  "genericOld": {
    "bytes": 14725,
    "sha256": "6e8808d3ac1e852352f6777fb44a6ee41ec533067bb643ebb02ab67a94bbbd27",
    "git_blob": "0e41f3f2581a9eed014068b846087b004d6f0330"
  },
  "genericAuditOld": {
    "bytes": 3242,
    "sha256": "1deedb2e95b40b0d35f7b7d5ce6d2892a4a794530c2f0f790222008adb7380f5",
    "git_blob": "147f9d2deab8d1b5c77cc058bef50a7fa142dbf5"
  },
  "actualOld": {
    "bytes": 168345,
    "sha256": "f37c5c152a7aef5fcddd04b1df5d3c1e765d9484e90816e661d684561968f287",
    "git_blob": "b9e26c4b8339bb3f86bdc634e600e07b9970c6a6"
  },
  "actualAuditOld": {
    "bytes": 186401,
    "sha256": "6990284ab7cbbd7bb69251a4c49bacf83ebf9bee6301a4df7fcbe31f5ac8509f",
    "git_blob": "297d5eab87063bbe007277df4f4e89de873dc6b4"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "generic18": {
    "bytes": 22711,
    "sha256": "eeefec71801656923adb74e123c6bcfc001c32f0de8f427bb89b1507962cf97d",
    "git_blob": "e79862678baf3410dc8f93272c57805edd6f98f5"
  },
  "genericAudit18": {
    "bytes": 5006,
    "sha256": "7242da9f0521868b03f444c27cf9e9208fc762c036e8bc70cd2d0c6b400c1a7f",
    "git_blob": "b75f2ade5d626b1d3e1d0a61b775e01529e45800"
  },
  "actual18": {
    "bytes": 160517,
    "sha256": "758f869428eb4949bbdf242d0f8d0a0cd829386488aa91c5e644334aa8942426",
    "git_blob": "c875f1df65ef0e265f5b2c7a4229b6269b3849a8"
  },
  "actualAudit18": {
    "bytes": 186751,
    "sha256": "98b40b3a1b59c610451d7b7f8133ef150b22153c3340ff5d518843f9b8866754",
    "git_blob": "a1838057e729edd5d50ef7584168f6e0bfec2856"
  },
  "provenance18": {
    "bytes": 42037,
    "sha256": "3275458852151976784d606970014c62debaad11930be932b0c1c604021536c8",
    "git_blob": "b87636f1a86c2a40f809e05eb621b24c66eebbd0"
  },
  "authorRepro18": {
    "bytes": 4376,
    "sha256": "87f9dcc7ded724680d9aeb2a4f1de4eb6e52b45d34caee5c3c16c54d4b2d5bb7",
    "git_blob": "d266714db88e22cafb184d1ecec640631c4d62d4"
  },
  "genericSmall": {
    "bytes": 31924,
    "sha256": "b172d3df795394bad34535d3a88c0a17e38871d5fb72fff6721fb3297f7f4ffe",
    "git_blob": "5233cd4fb946f8e8f05feed597ecbc4213aff6cb"
  },
  "genericAuditSmall": {
    "bytes": 7294,
    "sha256": "845ade867f43514a2fc833f5a44f4a7e9309a0a579266daa7fb6f7977bebec63",
    "git_blob": "ac93b327b40793362b8d75a406a707a85f2adf9b"
  },
  "actualSmall": {
    "bytes": 161122,
    "sha256": "f7f9e3dc5268873938d537a06a9f3904e106c43f56f53d12ec2677d1a9983672",
    "git_blob": "0a9cbb1aab5221ee2852c1bee49f9a652fc118ae"
  },
  "actualAuditSmall": {
    "bytes": 187662,
    "sha256": "089ee2919836a1f65031899dcfd36ec369b3d4593f16b2ffb072f85494498c3a",
    "git_blob": "02a3d95fc8ec25f2a1140a80c5b44e85b55e53d9"
  },
  "provenanceSmall": {
    "bytes": 45409,
    "sha256": "2c9e227665bcffac1dff74821d316fc4e42507fe882c955cc7b4020f2e15b625",
    "git_blob": "900c26a6270ca97ca80cb8b29023be11f9b8b52d"
  },
  "authorReproSmall": {
    "bytes": 4418,
    "sha256": "0069e7fd5f99c55b48555bce56814d97f40758dba10d30d5089146e835ffec0e",
    "git_blob": "3a2b94ecdf819cd64b957974bd86cf3bc2e40b09"
  },
  "parentReview589": {
    "bytes": 6196,
    "sha256": "466e63a799b532c7f89de24e952f370b0ea615adf70e39d4dd27a6b8e2e70890",
    "git_blob": "6fab0d47f0bcc8f27682bae76c1af89f52d4e789"
  },
  "genericReview226": {
    "bytes": 4331,
    "sha256": "601ac623686c10444fc61159af257fc7c15a5fdeb5e76ea021db080f944cd39a",
    "git_blob": "75cbb9284a24434bcc6bc24204351d59a67f4e02"
  },
  "followingCurrentRepro": {
    "bytes": 1994,
    "sha256": "7016ca426039d95d74eaf5a1f27ac874d60d36b76c26343347a288770824e26d",
    "git_blob": "4b347a53a1229e5257f1d741a09425820853f196"
  }
};

function reviewCutEightSuccessors(I){
  const checks=[],findings=[];
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>400?{actual_pin:U.pin(a),expected_pin:U.pin(b)}:{actual:a,expected:b});}
  function norm(s){return X.strip(s).replace(/\s+/g,"");}
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,s.includes(t),{required:t});}
  function count(s,t){return t?s.split(t).length-1:0;}
  function seq(t,op,n){const out=[];for(let i=0;i<n-1;i++){const p=X.split(X.strip(t),op);out.push(X.strip(p[0]));t=p[1];}out.push(X.strip(t));return out;}
  function exists(t){t=X.strip(t);if(!t.startsWith("∃"))throw Error("Expected existential");const st=[],C={")":"(","]":"[","}":"{"};for(let i=1;i<t.length;i++){const c=t[i];if(c===","&&!st.length)return{quantifier:t.slice(0,i+1),body:t.slice(i+1).trim()};if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Existential delimiter");}throw Error("Missing existential comma");}
  function implication(t,n){const guards=[];for(let i=0;i<n;i++){const p=X.split(t,"→");guards.push(X.strip(p[0]));t=p[1];}return{guards,result:X.strip(t)};}
  function parseActual(t){const top=X.split(t,"∧"),g=implication(top[1],3),outer=exists(g.result),of=seq(outer.body,"∧",12),ig=implication(of[11],3),cut=exists(ig.result),cf=seq(cut.body,"∧",8);return{old:top[0],guards:g.guards,outer,of,ig,cut,cf};}
  function argsAt(s,n,num,occ=0){
    let at=-1;for(let i=0;i<=occ;i++){at=s.indexOf(n,at+1);if(at<0)throw Error("Missing call "+n);}
    let p=at+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};
    for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Incomplete external call "+n);}if(st.pop()!==C[c])throw Error("Call grouping "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}
    throw Error("Incomplete call "+n);
  }
  function psig(s,n){let t=H.block(s,n).replace(/^private /,"");if(!/:=\s*by\b/.test(t)){const at=t.lastIndexOf(":=");t=t.slice(0,at)+":= by\nexact "+t.slice(at+2);}return H.signature(t,n);}
  function privateNames(s){return [...s.matchAll(/^private (?:theorem|def)\s+([A-Za-z_0-9]+)/gm)].map(x=>x[1]);}
  function imports(s){return [...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);}
  function body(s,n){const b=H.block(s,n),h=H.signature(b,n).header;return b.slice(h.length);}
  const F={};
  eq("input.schema",I.schema,"p196-independent-cut8-consecutive-deltas-input-v1");
  for(const [k,p]of Object.entries(PINNED_INPUTS)){ck("input.present."+k,typeof I.files[k]?.raw==="string");const q=U.pin(I.files[k].raw);for(const f of ["bytes","sha256","git_blob"])eq("input.identity."+k+"."+f,q[f],p[f]);F[k]=I.files[k].raw;}
  const PR=JSON.parse(F.parentReview589),GR=JSON.parse(F.genericReview226);
  eq("reuse.actual589.checks",PR.checks,589);eq("reuse.actual589.findings",PR.findings,20);
  eq("reuse.actual589.source",PR.candidate.source.git_blob,PINNED_INPUTS.actualOld.git_blob);
  eq("reuse.actual589.audit",PR.candidate.audit.git_blob,PINNED_INPUTS.actualAuditOld.git_blob);
  eq("reuse.generic226.checks",GR.checks,226);eq("reuse.generic226.findings",GR.findings,16);
  eq("reuse.generic226.source",GR.candidate.source.git_blob,PINNED_INPUTS.genericOld.git_blob);
  eq("reuse.generic226.audit",GR.candidate.audit.git_blob,PINNED_INPUTS.genericAuditOld.git_blob);
  eq("reuse.suites_replayed",I.scope.prior_suite_replays,0);
  eq("reuse.current_following_source",PR.current_following_dependency.source.git_blob,"ada2a4b06de947ebe4a58650fac9896612610bc1");
  const GM="P196.Direct196Nongrowth.GroupThreeCutEightMatchedFollowing";
  const oldNames=["matched_fourth_following_impossible","matched_fifth_following_tightens_bounds"];
  const n18="matched_fifth_following_excludes_eighteen",nSmall="matched_fifth_small_following_boundary";
  const P18=JSON.parse(F.provenance18),PS=JSON.parse(F.provenanceSmall);
  const gOld=H.signature(F.genericOld,oldNames[1]),oldB=H.binders(gOld.header,oldNames[1]);
  eq("generic.old28_arity",oldB.length,28);
  const genericContracts=[];
  for(const cfg of [
    {tag:"18",source:F.generic18,audit:F.genericAudit18,old:F.genericOld,oldAudit:F.genericAuditOld,p:P18,name:n18,arity:30,extra:[["hLaterRoom","i+2<N"],["hMKLater","nextColumns m N (i+2)=k (i+2)"]]},
    {tag:"Small",source:F.genericSmall,audit:F.genericAuditSmall,old:F.generic18,oldAudit:F.genericAudit18,p:PS,name:nSmall,arity:29,extra:[["hBFNext","nextColumns b (N+1) (i+1)=f (i+1)"]]}
  ]){
    const t=cfg.tag,p=cfg.p;
    eq("generic."+t+".unique_source_addition",count(cfg.source,p.generic_addition),1);
    eq("generic."+t+".whole_source_inverse",cfg.source.replace(p.generic_addition,""),cfg.old);
    eq("generic."+t+".unique_audit_addition",count(cfg.audit,p.generic_audit_addition),1);
    eq("generic."+t+".whole_audit_inverse",cfg.audit.replace(p.generic_audit_addition,""),cfg.oldAudit);
    eq("generic."+t+".imports",imports(cfg.source),imports(F.genericOld));
    eq("generic."+t+".private_inventory",privateNames(cfg.source),privateNames(F.genericOld));
    for(const name of privateNames(F.genericOld))eq("generic."+t+".literal_helper."+name,H.block(cfg.source,name),H.block(F.genericOld,name));
    for(const name of oldNames)eq("generic."+t+".literal_old_public."+name,H.block(cfg.source,name),H.block(F.genericOld,name));
    if(t==="Small")eq("generic.Small.literal_full30",H.block(cfg.source,n18),H.block(F.generic18,n18));
    const s=H.signature(cfg.source,cfg.name),b=H.binders(s.header,cfg.name),a=H.signature(p.generic_audit_addition,"",true);
    eq("generic."+t+".arity",b.length,cfg.arity);
    for(let k=0;k<28;k++){eq("generic."+t+".old_binder_name."+k,b[k].name,oldB[k].name);same("generic."+t+".old_binder_type."+k,b[k].type,oldB[k].type);}
    for(let k=0;k<cfg.extra.length;k++){eq("generic."+t+".extra_name."+k,b[28+k].name,cfg.extra[k][0]);same("generic."+t+".extra_type."+k,b[28+k].type,cfg.extra[k][1]);}
    same("generic."+t+".whole_old_result_retained",X.split(s.result,"∧")[0],gOld.result);
    same("generic."+t+".literal_audit_fulltype",s.type,a.type);
    const fq=GM+"."+cfg.name,names=b.map(x=>x.name);
    eq("generic."+t+".complete_audit_application",argsAt(p.generic_audit_addition,fq,cfg.arity),names);
    has("generic."+t+".audit_axioms",p.generic_audit_addition,"#print axioms "+fq);
    eq("generic."+t+".old28_call",argsAt(body(cfg.source,cfg.name),"matched_fifth_following_tightens_bounds",28),oldB.map(x=>x.name));
    ck("generic."+t+".no_bypasses",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(body(cfg.source,cfg.name)));
    for(const x of ["set_option autoImplicit false","set_option Elab.async false","open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"])has("generic."+t+".scope."+x,cfg.source,x);
    genericContracts.push({name:fq,arity:cfg.arity,complete_public_header:s.header,complete_literal_audit:p.generic_audit_addition,source:U.pin(cfg.source),audit:U.pin(cfg.audit)});
  }
  same("generic.18.new_result",X.split(H.signature(F.generic18,n18).result,"∧")[1],"f i≠18");
  const smallTail=seq(X.split(H.signature(F.genericSmall,nSmall).result,"∧")[1],"∧",2);
  same("generic.Small.low_guard",implication(smallTail[0],1).guards[0],"f i≤8");
  same("generic.Small.six_guard",implication(smallTail[1],1).guards[0],"f i=6");
  const smallFields=seq(implication(smallTail[0],1).result,"∧",9);
  const expectedSmall=["k (i+1)=4","m i=14","backCarry m N i=1","m (i+1)=9","carry m (i+1)=1","carry m (i+2)=1","backCarry m N (i+1)=0","backCarry m N (i+2)=0","m (i+1)≠k (i+1)+9*backCarry m N (i+1)"];
  for(let k=0;k<9;k++)same("generic.Small.result_field."+k,smallFields[k],expectedSmall[k]);
  const sixFields=seq(implication(smallTail[1],1).result,"∧",12),expectedSix=["j (i+1)=9","c (i+1)=9","b (i+1)=18","f (i+1)=16+backCarry b (N+1) (i+2)","f (i+1)=16 ∨ f (i+1)=17","carry k (i+2)=0","carry j (i+2)=1","carry c (i+2)=0","carry b (i+2)=1","backCarry k (N+1) (i+2)=1","backCarry j (N+1) (i+2)=0","backCarry c (N+1) (i+2)=0"];
  for(let k=0;k<12;k++)same("generic.Small.six_field."+k,sixFields[k],expectedSix[k]);
  const gs18=body(F.generic18,n18),gsSmall=body(F.genericSmall,nSmall);
  for(const [tag,s]of [["18",gs18],["Small",gsSmall]]){
    has("indices."+tag+".succ",s,"have hSucc : (i+1)+1=i+2 := by omega");
    has("indices."+tag+".explicit_first_growth",s,"change nextColumns m N (i+1)+10*backCarry m N i =");
    has("indices."+tag+".first_growth_map",s,"rw [hMKNext] at");
    ck("indices."+tag+".no_bare_by_contra",!/\bby_contra\b/.test(s));
    const typed=[...s.matchAll(/^\s+have (\w+)\s*:\s*((?:(?!:=)[\s\S])*?) := by\n\s+(simpa only \[(hSucc2?|hSucc)\] using \(([^\n]+)\))/gm)].map(m=>({name:m[1],type:m[2],normalizer:m[4],application:m[5]}));
    ck("indices."+tag+".explicit_shifted_equations",typed.length>=7,{typed_count:typed.length,typed});
  }
  has("indices.18.second_succ",gs18,"have hSucc2 : (i+2)+1=i+3 := by omega");
  has("indices.18.explicit_second_growth",gs18,"change nextColumns m N (i+2)+10*backCarry m N (i+1) =");
  has("indices.18.second_growth_room",gs18,"growth_identity m N (i+2) hm hMGrow (by omega) hLaterRoom");
  has("indices.18.second_growth_map",gs18,"rw [hMKLater] at gm2");
  has("indices.Small.next_B_F_used",gsSmall,"rw [hBFNext] at he");
  has("source.18.contradictory_final_frame",gs18,"have hJZero2 : j (i+2)=0 := by omega");
  has("source.Small.unmatched_next_frame",gsSmall,"m (i+1)≠k (i+1)+9*backCarry m N (i+1)");
  has("foundation.column_equation",F.foundation,"theorem column_equation");
  has("foundation.back_column_equation",F.foundation,"theorem back_column_equation");
  has("foundation.carry_bounded",F.foundation,"theorem carry_bounded");
  has("foundation.output_bounded",F.foundation,"theorem output_bounded");
  const actualContracts=[],actualDeltas=[];
  const actualConfigs=[
    {tag:"18",source:F.actual18,audit:F.actualAudit18,old:F.actualOld,oldAudit:F.actualAuditOld,p:P18,mod:"ActualElevenOlderThirdNoEighteenFollowing",oldMod:"ActualElevenOlderThirdMatchedFollowing",name:"actual196_older_third_palindrome_following_not_eighteen",oldName:"actual196_older_third_palindrome_matched_following",supplier:n18,arity:30},
    {tag:"Small",source:F.actualSmall,audit:F.actualAuditSmall,old:F.actual18,oldAudit:F.actualAudit18,p:PS,mod:"ActualElevenOlderThirdSmallFollowing",oldMod:"ActualElevenOlderThirdNoEighteenFollowing",name:"actual196_older_third_palindrome_small_following",oldName:"actual196_older_third_palindrome_following_not_eighteen",supplier:nSmall,arity:29}
  ];
  const public24="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" ");
  for(const cfg of actualConfigs){
    const t=cfg.tag,p=cfg.p,s=H.signature(cfg.source,cfg.name),os=H.signature(cfg.old,cfg.oldName),b=H.binders(s.header,cfg.name),ob=H.binders(os.header,cfg.oldName),proof=body(cfg.source,cfg.name);
    eq("actual."+t+".arity",b.length,24);eq("actual."+t+".names",b.map(x=>x.name),public24);
    for(let k=0;k<24;k++){eq("actual."+t+".binder_name."+k,b[k].name,ob[k].name);eq("actual."+t+".binder_type."+k,b[k].type,ob[k].type);}
    eq("actual."+t+".new_span_unique",count(s.header,p.actual_type_delta.new),1);
    eq("actual."+t+".old_span_unique",count(os.header,p.actual_type_delta.old),1);
    eq("actual."+t+".whole_header_inverse",s.header.replace(p.actual_type_delta.new,p.actual_type_delta.old).replace(cfg.name,cfg.oldName).trimEnd(),os.header.trimEnd());
    eq("actual."+t+".audit_span_unique",count(cfg.audit,p.actual_audit_delta.new),1);
    eq("actual."+t+".whole_literal_audit_inverse",cfg.audit.replace(p.actual_audit_delta.new,p.actual_audit_delta.old).replaceAll(cfg.mod,cfg.oldMod).replaceAll(cfg.name,cfg.oldName),cfg.oldAudit);
    const fq="P196.Direct196Nongrowth."+cfg.mod+"."+cfg.name;
    has("actual."+t+".audit_intro_all24",cfg.audit,"intro "+public24.join(" "));
    eq("actual."+t+".audit_application_all24",argsAt(cfg.audit,fq,24),public24);
    has("actual."+t+".audit_axioms",cfg.audit,"#print axioms "+fq);
    eq("actual."+t+".one_universal_example",(cfg.audit.match(/^example\s*:/gm)||[]).length,1);
    eq("actual."+t+".imports",imports(cfg.source),["P196.Direct196Nongrowth."+cfg.oldMod,GM]);
    eq("actual."+t+".private_inventory",privateNames(cfg.source),privateNames(F.actualOld));
    for(const name of privateNames(F.actualOld))eq("actual."+t+".literal_helper."+name,H.block(cfg.source,name),H.block(F.actualOld,name));
    const old=parseActual(os.result),cur=parseActual(s.result),oldPal=implication(old.cf[7],1),newPal=implication(cur.cf[7],1),tail=X.split(newPal.result,"∧");
    eq("actual."+t+".entire_original_result",cur.old,old.old);
    eq("actual."+t+".outer_witnesses",cur.outer.quantifier,old.outer.quantifier);
    eq("actual."+t+".same_matchedStop",cur.cut.quantifier,old.cut.quantifier);
    for(let k=0;k<3;k++){eq("actual."+t+".outer_guard."+k,cur.guards[k],old.guards[k]);eq("actual."+t+".inner_guard."+k,cur.ig.guards[k],old.ig.guards[k]);}
    for(let k=0;k<11;k++)eq("actual."+t+".outer_record."+k,cur.of[k],old.of[k]);
    for(let k=0;k<7;k++)eq("actual."+t+".stop_record."+k,cur.cf[k],old.cf[k]);
    eq("actual."+t+".same_palindrome_guard",newPal.guards,oldPal.guards);
    same("actual."+t+".entire_previous_future",tail[0],oldPal.result);
    const guards=implication(tail[1],2);
    same("actual."+t+".stop8_conclusion_guard",guards.guards[0],"matchedStop=8");
    same("actual."+t+".F8_conclusion_guard",guards.guards[1],"columnSum f U 8=10");
    const newAuditPal=implication(p.actual_audit_delta.new,1);
    same("actual."+t+".new_expanded_audit_consequence",X.split(newAuditPal.result,"∧")[1],tail[1]);
    eq("actual."+t+".parent_application24",argsAt(proof,cfg.oldMod+"."+cfg.oldName,24),public24);
    for(const text of ["refine ⟨hParent.1,?_⟩","intro hr6 hD5 hThird","hParent.2 hr6 hD5 hThird","intro hM11 hGroup hF6","hExtra hM11 hGroup hF6","refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,","hNine,hRoomF,hSelected,?_⟩","have hExisting := hCut hPal","refine ⟨hExisting,?_⟩","intro hAtEight hF8Ten","have hN : 16≤N := by omega","have ht : 8≤t := by omega"])has("actual."+t+".construction."+text,proof,text);
    const start=proof.indexOf("  have hKStep :"),end=proof.indexOf("  have hEight :");
    ck("actual."+t+".canonical_edges_bounded_span",start>=0&&end>start);
    const edge=proof.slice(start,end);
    const oldProof=body(F.actualOld,"actual196_older_third_palindrome_matched_following"),oldStart=oldProof.indexOf("  have hKStep :"),oldEnd=oldProof.indexOf("  have h0 := List.cons.inj hPrefixSix");
    eq("actual."+t+".literal_five_canonical_edges",edge,oldProof.slice(oldStart,oldEnd));
    const actualArgs=["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","9","hmA","hkA","hjA","hcA","hbA","(by omega)","hMGrow","hKNG","hJNG","hCNG","hBNG","(hMK 10 (by omega))","hKJ","hJC","hCB","(hBF 9 (by omega))","hLow9","hBack9","hKFive","hMatched",...(t==="18"?["(by omega)","(hMK 11 (by omega))"]:["(hBF 10 (by omega))"])];
    eq("actual."+t+".complete_new_supplier_application",argsAt(proof,"GroupThreeCutEightMatchedFollowing."+cfg.supplier,cfg.arity),actualArgs);
    has("actual."+t+".same_low_frame",proof,"⟨hLK9,hLJ9,hLC9,hLB9⟩");
    has("actual."+t+".same_back_frame",proof,"⟨hBK9,hBJ9,hCBack9,hBBack9⟩");
    has("actual."+t+".matched_equation",proof,"columnSum m N 9=columnSum k K 9+9*backCarry (columnSum m N) N 9 := by omega");
    has("actual."+t+".correct_eight_projection",proof,t==="18"?"have hEight := hExisting.2.2.2.2 hAtEight":"have hEight := hExisting.1.2.2.2.2 hAtEight");
    has("actual."+t+".correct_ten_projection",proof,"have hTen := hEight.2.2.2 hF8Ten");
    ck("actual."+t+".no_bypasses",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(proof));
    if(t==="18"){
      const fields=seq(guards.result,"∧",3);
      same("actual.18.not_eighteen",fields[0],"columnSum f U 9≠18");
      same("actual.18.upper_seventeen",fields[1],"columnSum f U 9≤17");
      eq("actual.18.remaining_values",[...fields[2].matchAll(/9\s*=\s*(\d+)/g)].map(x=>+x[1]),[6,7,8,9,11,14,15,16,17]);
      has("actual.18.old_upper_projection",proof,"have hOldUpper := hOldTight.2.2.2.2.1");
      has("actual.18.all_ten_old_alternatives",proof,"rcases hOldRemaining with h | h | h | h | h | h | h | h | h | h");
    }else{
      const sub={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"9"};
      const genericNew=X.split(H.signature(F.genericSmall,nSmall).result,"∧")[1];
      const instantiated=X.subst(genericNew,sub).replaceAll("(9+1)","10").replaceAll("(9+2)","11");
      same("actual.Small.exact_full_generic_consequence",guards.result,instantiated);
      has("actual.Small.return_both_implications",proof,"exact hNew.2");
    }
    actualContracts.push({name:fq,arity:24,binders:b,complete_public_header_pin:U.pin(s.header),source:U.pin(cfg.source),complete_literal_audit:U.pin(cfg.audit),input_source_file:t==="18"?"actual18":"actualSmall",input_audit_file:t==="18"?"actualAudit18":"actualAuditSmall"});
    actualDeltas.push({tag:t,entire_parent_header_inverse:true,entire_literal_audit_inverse:true,guards:guards.guards,complete_new_consequence:guards.result,canonical_edges_pin:U.pin(edge)});
  }

  const b9=parseActual(H.signature(F.actualOld,"actual196_older_third_palindrome_matched_following").result);
  const b9Future=implication(b9.cf[7],1).result;
  const eight=implication(X.project(b9Future,[2,2,2,2]),1),ten=implication(X.project(eight.result,[2,2,2]),1);
  same("projection.base_eight_guard",eight.guards[0],"matchedStop=8");
  same("projection.base_ten_guard",ten.guards[0],"(columnSum f U) 8=10");
  const port=seq(X.project(eight.result,[1]),"∧",11),tenFields=seq(ten.result,"∧",7);
  const expectedPort=[
    "(columnSum k K) 8=6","(columnSum j J) 8=13","(columnSum c C) 8=7",
    "(columnSum b B) 8=15+backCarry (columnSum c C) (N+1) 9",
    "(columnSum f U) 8=10+2*backCarry (columnSum c C) (N+1) 9+backCarry (columnSum b B) (N+1) 9",
    "carry (columnSum k K) 9=0","carry (columnSum j J) 9=1",
    "carry (columnSum c C) 9=0","carry (columnSum b B) 9=1",
    "backCarry (columnSum k K) (N+1) 9=0","backCarry (columnSum j J) (N+1) 9=1"
  ];
  for(let k=0;k<11;k++)same("projection.eight_port."+k,port[k],expectedPort[k]);
  same("projection.ten_K5",tenFields[0],"(columnSum k K) 9=5");
  same("projection.ten_M_match",tenFields[2],"(columnSum m N) 9=5+9*backCarry (columnSum m N) N 9");
  same("projection.old_upper18",X.project(tenFields[4],[2,2,2,2,1]),"(columnSum f U) 9≤18");
  const subst9={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"9"};
  same("projection.complete_old28_at9",tenFields[4],X.subst(gOld.result,subst9));
  eq("room.stop8_double",2*8,16);
  ck("room.new_M_i_plus_2",11<16,{i:9,new_required_M_index:11,derived_minimum_N:16});
  ck("room.next_B_F",10<16+1,{required_B_index:10,derived_minimum_width:17});
  eq("room.actual_L_minimum",16+4,20);
  eq("room.actual_time_from_width",2*(16+4)-7,33);
  ck("room.time_all_old_shifts",33>=8,{derived_t_lower_bound:33,largest_shift:8});
  same("semantics.low_bounds",psig(F.genericOld,"low_bounds").result,"10 * carry q (i+1) ≤ q i + carry q i ∧ q i + carry q i ≤ 10 * carry q (i+1) + 9");
  same("semantics.back_bounds",psig(F.genericOld,"back_bounds").result,"10 * backCarry q L i ≤ q i + backCarry q L (i+1) ∧ q i + backCarry q L (i+1) ≤ 10 * backCarry q L i + 9");
  same("semantics.ng_relation",psig(F.genericOld,"ng_relation").result,"nextColumns q L i + 10 * (carry q (i+1) + backCarry q L i) = 2 * q i + carry q i + backCarry q L (i+1)");
  same("semantics.growth_identity",psig(F.genericOld,"growth_identity").result,"nextColumns q N i + 10 * carry q (N-(i-1)) = output q i + q (i-1) + carry q (N-i)");
  same("semantics.low_bit",psig(F.genericOld,"low_bit").result,"carry q i ≤ 1");
  same("semantics.back_bit",psig(F.genericOld,"back_bit").result,"backCarry q L i ≤ 1");
  const primitiveContracts=["low_bounds","back_bounds","ng_relation","growth_identity","low_bit","back_bit"].map(n=>({name:n,header:psig(F.genericOld,n).header,literal_body_pin:U.pin(H.block(F.genericOld,n))}));

  function makeBalanceModel(mode){
    const bounds={},constraints=[],equations=[];
    function variable(n,lo,hi,authority){bounds[n]=[lo,hi];}
    function le(id,terms,rhs,authority){constraints.push({id,terms,rhs,authority});}
    function eqn(id,terms,rhs,authority){equations.push({id,terms,rhs,authority});le(id+".le",terms,rhs,authority);le(id+".ge",Object.fromEntries(Object.entries(terms).map(([n,a])=>[n,-a])),-rhs,authority);}
    function fix(n,v,authority){eqn("fixed."+n,{[n]:1},v,authority);}
    for(const r of ["m","k","j","c","b"]){
      for(let z=0;z<=1;z++)variable(r+z,0,18,"Admissible at i or i+1");
      for(let z=0;z<=2;z++){variable("l"+r+z,0,1,"actual low carry bit");variable("b"+r+z,0,1,"actual reflected carry bit");}
    }
    variable("f0",6,18,"entire reused28");
    variable("oM1",0,9,"Foundation.output_bounded");
    const low=(r,z)=>{le("low."+r+"."+z+".lower",{["l"+r+(z+1)]:10,[r+z]:-1,["l"+r+z]:-1},0,"low_bounds");le("low."+r+"."+z+".upper",{[r+z]:1,["l"+r+z]:1,["l"+r+(z+1)]:-10},9,"low_bounds");};
    const back=(r,z)=>{le("back."+r+"."+z+".lower",{["b"+r+z]:10,[r+z]:-1,["b"+r+(z+1)]:-1},0,"back_bounds");le("back."+r+"."+z+".upper",{[r+z]:1,["b"+r+(z+1)]:1,["b"+r+z]:-10},9,"back_bounds");};
    const ng=(r,next,z)=>eqn("NG."+r+"."+z,{[next+z]:1,["l"+r+(z+1)]:10,["b"+r+z]:10,[r+z]:-2,["l"+r+z]:-1,["b"+r+(z+1)]:-1},0,"same NG map plus ng_relation");
    fix("k0",5,"hKFive");
    for(const [r,l,b]of [["k",0,0],["j",1,1],["c",0,0],["b",1,0]]){fix("l"+r+"0",l,"hLow");fix("b"+r+"0",b,"hBack");}
    fix("lb1",0,"old28 sixth field");
    le("old28.B_lower",{b0:-1},-2,"old28");
    le("old28.B_upper",{b0:1},8,"old28");
    le("old28.K_next_lower",{k1:-1},-4,"old28");
    le("old28.K_next_upper",{k1:1},15,"old28");
    eqn("old28.F",{f0:1,b0:-2,bb1:-1},1,"old28 exact F formula");
    eqn("matched.M",{m0:1,bm0:-9},5,"hMatched and hKFive");
    for(const r of ["m","k","j","c","b"]){low(r,0);low(r,1);back(r,1);}
    ng("k","j",0);ng("j","c",0);ng("c","b",0);
    ng("k","j",1);ng("j","c",1);ng("c","b",1);
    eqn("growth.M.1",{k1:1,bm0:10,oM1:-1,m0:-1,bm1:-1},0,"hMKNext and growth_identity at i+1");
    eqn("column.M.1",{oM1:1,lm2:10,m1:-1,lm1:-1},0,"Foundation.column_equation at i+1");
    if(mode==="eighteen"){
      fix("f0",18,"temporary F_i=18");
      fix("m0",5,"old28 F18 conditional");
      fix("bm0",0,"old28 F18 conditional");
      fix("k1",15,"old28 F18 conditional");
      variable("k2",0,18,"Admissible (N+1) at i+2");
      variable("j2",0,18,"Admissible (N+1) at i+2");
      variable("lk3",0,1,"low carry bit at i+3<=N+1");
      variable("bk3",0,1,"reflected carry bit");
      variable("bj3",0,1,"reflected carry bit");
      variable("oM2",0,9,"Foundation.output_bounded");
      eqn("growth.M.2",{k2:1,bm1:10,oM2:-1,m1:-1,bm2:-1},0,"hMKLater; extra hLaterRoom");
      low("k",2);back("k",2);back("j",2);ng("k","j",2);
    }else{
      le("small.F",{f0:1},8,"conclusion-side F_i<=8");
      variable("f1",0,38,"NG next equation with natural terms and B<=18");
      ng("b","f",1);
      if(mode==="six")fix("f0",6,"conclusion-side F_i=6");
    }
    return{mode,notation:"r0/r1/r2 denote coefficients at i/i+1/i+2; lrj and brj denote actual low/reflected carries at i+j",bounds,constraints,equations,search:false,enumeration:false};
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
  const arithmetic=[];
  for(const mode of ["eighteen","small","six"]){
    const model=makeBalanceModel(mode),result=deriveIntervals(model);
    ck("arithmetic."+mode+".trace_replay",replayIntervals(model,result));
    ck("arithmetic."+mode+".safe_integer_data",model.constraints.every(c=>Number.isSafeInteger(c.rhs)&&Object.values(c.terms).every(Number.isSafeInteger))&&result.trace.every(t=>Number.isSafeInteger(t.minimum_other)&&Number.isSafeInteger(t.numerator)));
    if(mode==="eighteen"){
      ck("arithmetic.eighteen.contradiction",!!result.contradiction,result.contradiction);
    }else{
      eq("arithmetic."+mode+".consistent_necessary_intervals",result.contradiction,null);
      const expected={k1:4,m0:14,bm0:1,m1:9,lm1:1,lm2:1,bm1:0,bm2:0,...(mode==="six"?{j1:9,c1:9,b1:18,lk2:0,lj2:1,lc2:0,lb2:1,bk2:1,bj2:0,bc2:0}:{})};
      for(const[n,v]of Object.entries(expected))eq("arithmetic."+mode+".forced."+n,result.bounds[n],[v,v]);
      eq("arithmetic."+mode+".unmatched_values",[result.bounds.m1[0],result.bounds.k1[0]+9*result.bounds.bm1[0]],[9,4]);
      if(mode==="six"){
        eq("arithmetic.six.F_next_interval",result.bounds.f1,[16,17]);
        const e=model.equations.find(x=>x.id==="NG.b.1"),terms={},fixed=[];
        let rhs=e.rhs;
        for(const[n,a]of Object.entries(e.terms)){if(n==="f1"||n==="bb2")terms[n]=a;else{eq("arithmetic.six.reduced_fixed."+n,result.bounds[n][0],result.bounds[n][1]);rhs-=a*result.bounds[n][0];fixed.push({variable:n,coefficient:a,value:result.bounds[n][0]});}}
        eq("arithmetic.six.exact_F_next_terms",terms,{f1:1,bb2:-1});
        eq("arithmetic.six.exact_F_next_constant",rhs,16);
        result.exact_remaining_equation={terms,rhs,fixed,meaning:"F_(i+1)=16+actual backB_(i+2)"};
      }
    }
    arithmetic.push({model,result,method:"Monotone integer interval implications only; every recorded update is replayed from one affine inequality. No assignments, carry census, graph expansion or candidate search."});
  }
  const semanticFindings=[
    ["reuse","Exact589 actual24 and226 generic authorities are bound by complete reproduction records; their mathematical suites and author builders are not executed."],
    ["whole_generic_parent","Both new generic declarations preserve the complete old28 result, while every old public declaration and private helper is byte-identical."],
    ["extra_room","The F18 exclusion has two explicit additional generic premises: i+2<N and the same M-to-K transition at i+2. Neither premise is silently inferred at generic scope."],
    ["F18_current","The inherited F18 arm and current NG balances give M_i5/backM_i0, K_(i+1)15 and next low0100/back1101."],
    ["F18_next","The K/J/C/B next balances force J11,C4,B9 with next reflected K/J bits one."],
    ["F18_growth","Two supplied transitions of the same growing M row force M_(i+1)9 and then K_(i+2)9; the latter NG step forces J_(i+2)0 despite its reflected carry one."],
    ["indexed_primitives","All shifted low/back/column equations are explicitly typed at i+2/i+3 and normalized through hSucc/hSucc2. Growing predecessor indices use explicit hPrev rewrites."],
    ["small_generic_domain","The small-following endpoint adds only the same B-to-F map at i+1 to the old28 callers."],
    ["small_forcing","F_i<=8 forces K_(i+1)4, M_i14/backM_i1, M_(i+1)9, M low-next bits11 and reflected-next bits00."],
    ["not_a_recurrence","The returned next frame is explicitly unmatched: M_(i+1)=9 while K_(i+1)+9*backM_(i+1)=4. No renewed matched invariant or contradiction is claimed."],
    ["six_correlations","F_i6 fixes J/C/B next coefficients9/9/18, F_next=16+backB_nextnext, low-nextnext0101 and reflected K/J/C bits100."],
    ["no_extra_F_assumption","The finite F_next set follows from the actual next B-to-F equality and its remaining reflected carry bit. There is no independent future F prefix premise."],
    ["domain24","Both actual wrappers retain all24 callers byte-for-byte, the same eight canonical witnesses and the same matchedStop."],
    ["conclusion_guards","The new actual consequences occur only after the existing palindrome guard, same stop8 and F8=10. Small F9 and F9=6 remain conclusion-side implications."],
    ["canonical_edges","All five canonical edge/width/clock derivations are exact copies of the reviewed589 proof span; no alternative canonical row is chosen."],
    ["actual_room","Same-cut midpoint gives N>=16, so the new M11 and B10 calls are interior. L=N+4 and the retained numeric width bound provide t>=33 and hence all shifts through t-8."],
    ["actual_current_frame","The old F8 formula and F8=10 force the two missing reflected bits zero. Exact hEight/hTen projections supply the complete current low0101/back0100 and matched K5 frame."],
    ["actual18_result","Only F9=18 is removed from the retained ten-value list, yielding F9<=17 and the remaining nine alternatives."],
    ["full_audits","Every new generic example states the full public type and supplies every argument. Both universal actual24 audits invert byte-exactly to their respective parent audits and explicitly apply all24 arguments."],
    ["scope_limit","All results remain SOURCE_ONLY_UNCOMPILED. This review supplies reproducible source/API and independent arithmetic evidence; it is not a Lean elaboration, kernel replay or native admission."]
  ];
  for(const[id,detail]of semanticFindings)findings.push({id,detail});
  return{
    schema:"p196-independent-cut8-consecutive-deltas-review-v1",
    status:"PASS_SOURCE_ONLY_UNCOMPILED",
    checks:checks.length,findings:findings.length,
    checked_inputs:Object.fromEntries(Object.entries(PINNED_INPUTS)),
    candidate_packets:I.candidate_packets,
    reused:{actual589:PINNED_INPUTS.parentReview589,generic226:PINNED_INPUTS.genericReview226,prior_suite_replays:0},
    complete_new_generic_contracts:genericContracts,
    actual_contract_bindings:actualContracts,
    complete_actual_new_consequences:actualDeltas,
    private_primitive_contracts:primitiveContracts,
    independent_arithmetic:arithmetic,
    check_results:checks,semantic_findings:findings,
    reviewer_history:I.reviewer_history,
    limits:{lean_elaboration:false,kernel_replay:false,native_calls:0,host_calls:0,provider_original_intake:0,ref_actions:0,activation_actions:0,author_builder_runs:0,prior_suite_replays:0,graph_or_model_searches:0}
  };
}
