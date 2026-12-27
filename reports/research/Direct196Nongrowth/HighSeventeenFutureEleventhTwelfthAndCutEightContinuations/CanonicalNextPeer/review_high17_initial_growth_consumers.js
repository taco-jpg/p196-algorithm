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
    "bytes": 73351,
    "sha256": "a6b4df0d2da07b8f1b515450f23e3edf3d691b99cb04e99827aa950b9d7d27ea",
    "git_blob": "ae6b40d398d7d7fbf883e22915e3076b3c878ff9"
  },
  "audit": {
    "bytes": 3794,
    "sha256": "543c274efb61b22b25e74eff249bdba19350e550180ed8b3fa147c704e088f2f",
    "git_blob": "1f2557ad84607a808894ac2e7b8876538617a44c"
  },
  "actualSource": {
    "bytes": 16161,
    "sha256": "1b83aeb8dfe3168d19229bd5db2f618767d3aea4888e15e534d655ed62d8ac7c",
    "git_blob": "a66aa88c753ce6ac12021db177dbdcd8eb2d97fb"
  },
  "actualAudit": {
    "bytes": 5170,
    "sha256": "09fa6064c11492d43329fe4bdcac51d8a50f283dd59a63708044d73d6ccdf742",
    "git_blob": "7656f2b941ed57154cea823b8df8952a251dc979"
  },
  "parentSource": {
    "bytes": 69410,
    "sha256": "c7a44666d1871ff79918f1564ea551f555b2d5e0dbe295d7c530e6642bc42de0",
    "git_blob": "a06b131348fceaaf1a9555f0e6ec8cf193e56522"
  },
  "parentAudit": {
    "bytes": 3024,
    "sha256": "cccfde01f18ac6b285fcba8e685c2b3e0830d239f292aed9727d911589d148ca",
    "git_blob": "d785c897f0f492b2de38a0a412ca0b846e3b5f60"
  },
  "parentActualSource": {
    "bytes": 10012,
    "sha256": "80d7d132cd13d394a60550fa944a0b9b9b3c8e6b0aad884bd47a1bbebd2e3d45",
    "git_blob": "ca0e5c1389b8a5fcabc25967eba013bf04ed916a"
  },
  "parentActualAudit": {
    "bytes": 2809,
    "sha256": "8a698edf884c115910bc338d871fc7ac392b25a22be4f8bf13fb91541a088a50",
    "git_blob": "dcb426727c5119c8b658ff1e71a3e24c7b2f44c5"
  },
  "leafSource": {
    "bytes": 7029,
    "sha256": "6f831d018a8c6b90b281371d20e1b2d28cb23ee56653090cc35a332c4a612c93",
    "git_blob": "feaef353b09b07877711520d4b27d54a990f86fe"
  },
  "leafAudit": {
    "bytes": 1675,
    "sha256": "5300de57c12b386cc0af277a64682d4b45a74859aaea6a01bf6ed2473c299139",
    "git_blob": "eae7201cd7ddd54f5493890387b9ec1b7471dda1"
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
  "parentReview": {
    "bytes": 6450,
    "sha256": "9504e98589a796ff0cc3021483ced748fab526b1b6d2a7f74b3a6579eab54696",
    "git_blob": "a071c9ec5930cd224fcc68ddb77d470ce1579923"
  },
  "leafReview": {
    "bytes": 4329,
    "sha256": "8421c73df4402210145609a5b58bf1dfa9fd85b20ee9f4e474a0bb239b84ed5a",
    "git_blob": "2901f7f82e3ca30426a0f3dcf5351865b6fcc17a"
  },
  "buildFailure": {
    "bytes": 515,
    "sha256": "d4259bc95f795b8c0a2ce7115b43712562da8963a4eb34834f9d4ed344190032",
    "git_blob": "a4e8f6fd1c6499dc067de011df607d70665f98d4"
  },
  "correctedGenerator": {
    "bytes": 1821,
    "sha256": "4b87ae07d0f091f825ae0c8c2b3f0013e3ff547734620329a8a6eb547a10c9c9",
    "git_blob": "e6733f726aaa38f086fa1245d9daeb02287a2a1d"
  }
};
function reviewHighSeventeenInitialGrowthConsumers(I){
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

  const modules={physical:"P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard",canonical:"P196.Direct196Nongrowth.HighSeventeenZeroActualGuard"};
  const newNames={physical:"high_seventeen_double_zero_initial_growth",initial:"actual_high_seventeen_double_zero_initial_growth",next:"actual_high_seventeen_double_zero_next_profiles"};
  const signatures={},proofs={},auditRecords=[],applications=[],inverses=[],arithmetic=[],roomCertificates=[];
  for(const [key,pin] of Object.entries(PINNED_INPUTS)){
    ck("input.present."+key,!!I.files[key]&&typeof I.files[key].raw==="string");
    eq("input.pin."+key,U.pin(I.files[key].raw),pin);
    for(const field of ["bytes","sha256","git_blob"])eq("input.record."+key+"."+field,I.files[key][field],pin[field]);
    F[key]=I.files[key].raw;
  }
  eq("scope.new_arities",I.scope.new_arities,[8,7,7]);
  for(const key of ["author_builder","old_reviews","census","word_search","native","host","provider_original","refs"])eq("scope."+key,I.scope[key],0);
  const parentReceipt=JSON.parse(F.parentReview),leafReceipt=JSON.parse(F.leafReview);
  eq("reuse.parent.status",parentReceipt.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  eq("reuse.parent.counts",[parentReceipt.checks,parentReceipt.findings],[637,20]);
  eq("reuse.leaf.status",leafReceipt.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  eq("reuse.leaf.counts",[leafReceipt.checks,leafReceipt.findings],[258,15]);
  const parentTargets=parentReceipt.targets;
  eq("reuse.physical.source",parentTargets[0].source.git_blob,PINNED_INPUTS.parentSource.git_blob);
  eq("reuse.physical.audit",parentTargets[0].audit.git_blob,PINNED_INPUTS.parentAudit.git_blob);
  eq("reuse.actual.source",parentTargets[1].source.git_blob,PINNED_INPUTS.parentActualSource.git_blob);
  eq("reuse.actual.audit",parentTargets[1].audit.git_blob,PINNED_INPUTS.parentActualAudit.git_blob);
  ck("reuse.leaf.source_binding",F.leafReview.includes(PINNED_INPUTS.leafSource.git_blob));
  ck("reuse.leaf.audit_binding",F.leafReview.includes(PINNED_INPUTS.leafAudit.git_blob));
  function publics(s){return [...s.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]);}
  function peelLets(s,n){
    const out=[];
    for(let i=0;i<n;i++){
      const m=/^let\s+(\w+)\s*:=\s*([^\n]+)\n/.exec(s.trim());
      if(!m)throw Error("Missing let "+i);
      out.push({name:m[1],value:m[2].trim()});s=s.trim().slice(m[0].length).trim();
    }
    return{lets:out,result:s};
  }
  function additionInverse(id,current,parent,module,newDecls,extraImport=""){
    const end="\nend "+module+"\n";
    ck(id+".parent_end",parent.endsWith(end));ck(id+".current_end",current.endsWith(end));
    let reduced=current;
    if(extraImport){ck(id+".extra_import",current.startsWith(extraImport));reduced=current.slice(extraImport.length);}
    const prefix=parent.slice(0,-end.length);
    ck(id+".whole_parent_prefix",reduced.startsWith(prefix));
    const inserted=reduced.slice(prefix.length,-end.length);
    let residue=inserted;
    for(const n of newDecls){
      const b=H.block(current,n);eq(id+".declaration_once."+n,count(inserted,b),1);
      residue=residue.replace(b,"");
      const printed="#print axioms "+n;
      eq(id+".print_once."+n,count(residue,printed),1);residue=residue.replace(printed,"");
    }
    eq(id+".only_decl_and_print",residue.trim(),"");
    eq(id+".exact_whole_inverse",prefix+end,parent);
    inverses.push({id,parent:U.pin(parent),current:U.pin(current),complete_addition:inserted,removed_import:extraImport,whole_inverse_exact:true});
  }
  additionInverse("physical_addition",F.source,F.parentSource,modules.physical,[newNames.physical]);
  additionInverse("canonical_additions",F.actualSource,F.parentActualSource,modules.canonical,[newNames.initial,newNames.next],
    "import P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing\n");
  const pOld=publics(F.parentSource),aOld=publics(F.parentActualSource);
  eq("public.physical_order",publics(F.source),pOld.concat(newNames.physical));
  eq("public.canonical_order",publics(F.actualSource),aOld.concat(newNames.initial,newNames.next));
  for(const [label,current,parent,oldNames] of [["physical",F.source,F.parentSource,pOld],["canonical",F.actualSource,F.parentActualSource,aOld]]){
    for(const n of oldNames)eq("retained."+label+"."+n,H.block(current,n),H.block(parent,n));
    eq("private_inventory."+label,privateNames(current),privateNames(parent));
    for(const n of privateNames(parent))eq("private_literal."+label+"."+n,H.block(current,n),H.block(parent,n));
    eq("opens."+label,opens(current),opens(parent));
    eq("options."+label,current.match(/^set_option .+$/gm),parent.match(/^set_option .+$/gm));
  }
  eq("imports.physical",imports(F.source),imports(F.parentSource));
  eq("imports.canonical",imports(F.actualSource),["P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing",...imports(F.parentActualSource)]);
  eq("imports.leaf",imports(F.leafSource),["P196.Foundations.LychrelDigitSums"]);
  has("lexical.physical_decimal_zero_gap",F.source,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
  has("lexical.canonical_decimal_zero_gap",F.actualSource,"DecimalZeroGap");
  for(const [key,src]of [["source",F.source],["actual",F.actualSource],["audit",F.audit],["actualAudit",F.actualAudit]]){
    ck("source_integrity."+key,!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(src));
    ck("no_new_axioms."+key,!/^\s*(?:axiom|unsafe)\b/m.test(src));
  }
  for(const [key,n,src,arity]of [["physical",newNames.physical,F.source,8],["initial",newNames.initial,F.actualSource,7],["next",newNames.next,F.actualSource,7]]){
    signatures[key]=H.signature(src,n);proofs[key]=body(src,n);
    eq("arity."+key,H.binders(signatures[key].header,n).length,arity);
    ck("complete_header."+key,signatures[key].header.includes(" :")&&signatures[key].header.includes("∧"));
    ck("no_bare_by_contra."+key,!/\bby_contra\b/.test(proofs[key]));
    ck("no_local_private_redefinition."+key,!/\bprivate\b/.test(proofs[key]));
  }
  const physicalBinders=H.binders(signatures.physical.header,newNames.physical);
  const physicalExpected=[
    ["f","Nat → Nat"],["L","Nat"],["hf","Admissible L f"],["hRoom","12≤L"],
    ["hPrefix","[f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9]"],
    ["hF7","f 7=17"],["hF8","f 8=0"],["hF9","f 9=0"]
  ];
  physicalBinders.forEach((b,i)=>{eq("physical.binder."+i+".name",b.name,physicalExpected[i][0]);same("physical.binder."+i+".type",b.type,physicalExpected[i][1]);});
  const oldCanonical=H.signature(F.parentActualSource,aOld[1]);
  for(const key of ["initial","next"])same("canonical.same_original_seven."+key,signatures[key].binders,oldCanonical.binders);
  const expectedGuardInitial=["columnSum f W 7=17","columnSum f W 8=0","columnSum f W 9=0"];
  const expectedGuardNext=["Palindrome (orbit 196 (t+7))",...expectedGuardInitial,"columnSum f W 10=9"];
  const initParts=im(signatures.initial.result,3),nextParts=im(signatures.next.result,5);
  initParts.guards.forEach((g,i)=>same("initial.guard."+i,g,expectedGuardInitial[i]));
  nextParts.guards.forEach((g,i)=>same("next.guard."+i,g,expectedGuardNext[i]));
  const physicalResult=peelLets(signatures.physical.result,3),initialResult=peelLets(initParts.result,4),nextResult=peelLets(nextParts.result,4);
  eq("physical.same_adjacent_lets",physicalResult.lets,[{name:"a",value:"nextColumns f L"},{name:"e",value:"nextColumns a (L+1)"},{name:"d",value:"nextColumns e (L+2)"}]);
  const canonicalLets=[{name:"ff",value:"columnSum f W"},{name:"a",value:"nextColumns ff W"},{name:"e",value:"nextColumns a (W+1)"},{name:"d",value:"nextColumns e (W+2)"}];
  eq("initial.same_adjacent_lets",initialResult.lets,canonicalLets);eq("next.same_adjacent_lets",nextResult.lets,canonicalLets);
  const expectedPhysicalFields=[
    "carry f L=1","carry a (L+1)=1","carry e (L+2)=1",
    "Admissible (L+1) a","Admissible (L+2) e","Admissible (L+3) d",
    "a 8=8","e 8=15","a 9=0","e 9=8",
    "carry f 10=0","carry a 10=0","carry e 10=0"
  ];
  const physicalFields=seq(physicalResult.result,"∧",13);
  physicalFields.forEach((g,i)=>same("physical.field."+i,g,expectedPhysicalFields[i]));
  const initFields=seq(initialResult.result,"∧",14);
  same("initial.width",initFields[0],"12≤W");
  for(let i=0;i<13;i++)same("initial.same_physical_field."+i,initFields[i+1],X.subst(expectedPhysicalFields[i],{f:"ff",L:"W"}));
  const nextSplit=X.split(nextResult.result,"∧");same("next.width",nextSplit[0],"13≤W");
  const leafName="three_growing_nine_small_following",leafSig=H.signature(F.leafSource,leafName);
  function specializeTen(s){return X.subst(s,{f:"ff",L:"W",i:"10"}).replace(/\(10\s*\+\s*1\)/g,"11").replace(/\(10\s*\+\s*2\)/g,"12").replace(/\(10\s*-\s*1\)/g,"9").replace(/\b10\s*\+\s*1\b/g,"11").replace(/\b10\s*\+\s*2\b/g,"12").replace(/\b10\s*-\s*1\b/g,"9");}
  same("next.complete_leaf_result",nextSplit[1],specializeTen(leafSig.result));
  const nextFields=seq(nextSplit[1],"∧",4);
  same("next.complete_disjunction",nextFields[0],"ff 11=0 ∨ ff 11=1 ∨ ff 11=9");
  const branchRows=[
    [0,["a 10=9","e 10=10","a 11=9","e 11=9","d 11=backCarry e (W+2) 11","backCarry ff W 10=0","backCarry a (W+1) 10=1","backCarry a (W+1) 11=1"]],
    [1,["a 10=9","e 10=10","a 11=10","e 11=0","d 11=1","backCarry ff W 10=0","backCarry a (W+1) 10=1","backCarry a (W+1) 11=1"]],
    [9,["a 10=10","e 10=1","a 11=9","e 11=0","d 11=1","backCarry ff W 10=1","backCarry a (W+1) 10=1","backCarry a (W+1) 11=0"]]
  ];
  branchRows.forEach(([value,fields],i)=>{const branch=im(nextFields[i+1],1);same("next.branch."+value+".guard",branch.guards[0],"ff 11="+value);seq(branch.result,"∧",8).forEach((g,j)=>same("next.branch."+value+".field."+j,g,fields[j]));});
  function examples(s){const at=[...s.matchAll(/^example\b/gm)].map(m=>m.index);return at.map((a,i)=>s.slice(a,i+1<at.length?at[i+1]:s.length));}
  for(const [key,src,audit,parentAudit,module]of [["physical",F.source,F.audit,F.parentAudit,modules.physical],["canonical",F.actualSource,F.actualAudit,F.parentActualAudit,modules.canonical]]){
    ck("audit.literal_parent."+key,audit.startsWith(parentAudit));
    const ns=publics(src),as=examples(audit);eq("audit.full_count."+key,as.length,ns.length);
    for(let i=0;i<ns.length;i++){
      const n=ns[i],s=H.signature(src,n),q=H.signature(as[i],"",true),bs=H.binders(s.header,n);
      same("audit.complete_binders."+n,s.binders,q.binders);same("audit.complete_result."+n,s.result,q.result);
      const exactLine=as[i].slice(q.header.length).match(/^\s*exact (.+)$/m);
      ck("audit.exact_application."+n,!!exactLine);
      eq("audit.complete_application."+n,H.words(exactLine[1]),[module+"."+n,...bs.map(b=>b.name)]);
      eq("audit.axiom_suffix."+n,count(as[i],"#print axioms "+module+"."+n),1);
      auditRecords.push({module,name:n,arity:bs.length,retained:i<ns.length-(key==="physical"?1:2),complete_public_header:s.header,complete_imported_header:q.header,complete_application:exactLine[1]});
    }
  }

  const frameSpecs=[
    {name:"frame_F_seventeen_zero",row:"f",width:"L",adm:"hf",prefix:"hFPrefix9",inValues:[18,16,13,5,17,6,9,17,0],outValues:[9,16,11,9,13,14,16,7,8]},
    {name:"frame_A_seven_eight",row:"a",width:"(L+1)",adm:"hA",prefix:"hAPrefix9",inValues:[9,16,11,9,13,14,16,7,8],outValues:[10,6,9,2,4,9,12,14,15]},
    {name:"frame_E_fourteen_fifteen",row:"e",width:"(L+2)",adm:"hE",prefix:"hEPrefix9",inValues:[10,6,9,2,4,9,12,14,15],outValues:[1,7,15,11,6,14,2,8,11]}
  ];
  const helperContracts={};
  for(const spec of frameSpecs){
    const h=psig(F.source,spec.name),bs=H.binders(h.header,spec.name);
    eq("frame."+spec.name+".arity",bs.length,5);
    same("frame."+spec.name+".room",bs[3].type,"9≤L");
    same("frame."+spec.name+".input",bs[4].type,"["+spec.inValues.map((_,i)=>"q "+i).join(",")+"]=["+spec.inValues.join(",")+"]");
    const fields=seq(h.result,"∧",4);
    same("frame."+spec.name+".clock",fields[0],"carry q L=1");
    same("frame."+spec.name+".width",fields[1],"nextWidth q L=L+1");
    same("frame."+spec.name+".admissible",fields[2],"Admissible (L+1) (nextColumns q L)");
    same("frame."+spec.name+".output",fields[3],"["+spec.outValues.map((_,i)=>"nextColumns q L "+i).join(",")+"]=["+spec.outValues.join(",")+"]");
    applications.push({name:spec.name,arguments:application("frame.call."+spec.name,proofs.physical,spec.name,h,[spec.row,spec.width,spec.adm,"(by omega)",spec.prefix])});
    helperContracts[spec.name]=h.header;
  }
  has("frame.projection.A8",proofs.physical,"congrArg (fun xs : List Nat => xs[8]?.getD 0) hAPrefix9");
  has("frame.projection.E8",proofs.physical,"congrArg (fun xs : List Nat => xs[8]?.getD 0) hEPrefix9");
  for(let i=0;i<7;i++)has("prefix.extraction."+i,proofs.physical,"congrArg (fun xs : List Nat => xs["+i+"]?.getD 0) hPrefix");
  has("prefix.nine_reconstruction",proofs.physical,"rw [hF0Value,hF1Value,hF2Value,hF3Value,hF4Value,hF5Value,hF6Value,hF7,hF8]");
  const backSmall=psig(F.source,"back_small"),growOutput=psig(F.source,"zero_forward_growth_output");
  same("helper.back_small.result",backSmall.result,"backCarry q L i=0");
  same("helper.back_small.small_input",H.binders(backSmall.header,"back_small")[5].type,"q i≤8");
  same("helper.growing_output",growOutput.result,"nextColumns q L i+10*backCarry q L (i-1)=output q i+q (i-1)+backCarry q L i");
  helperContracts.back_small=backSmall.header;helperContracts.zero_forward_growth_output=growOutput.header;
  for(const [row,width,adm]of [["f","L","hf"],["a","(L+1)","hA"]]){
    for(const i of [8,9]){
      const call="back_small "+row+" "+width+" "+i+" "+adm+" (by omega) (by omega)";
      has("back_small.actual."+row+i,proofs.physical,call);
      ck("back_small.interior."+row+i,12+(row==="a"?1:0)>i);
    }
    const name=row==="f"?"hA9Eq":"hE9Eq",lhs=row==="f"?"a":"e";
    has("growth.actual_call."+row,proofs.physical,"zero_forward_growth_output "+row+" "+width+" 9 "+adm+" (by omega) (by omega) "+(row==="f"?"hFG":"hAG"));
    has("growth.literal_change."+row,proofs.physical,"change "+lhs+" 9+10*backCarry "+row+" "+width+" 8=output "+row+" 9+"+row+" 8+backCarry "+row+" "+width+" 9 at "+name);
  }
  const lowFacts=[
    ["hFLow9","(f 8+carry f 8)/10=0",["hF8"]],
    ["hFLow10","(f 9+carry f 9)/10=0",["hF9","hFLow9"]],
    ["hALow9","(a 8+carry a 8)/10=0",["hA8"]],
    ["hALow10","(a 9+carry a 9)/10=0",["hA9","hALow9"]],
    ["hELow9","(e 8+carry e 8)/10=1",["hE8"]],
    ["hELow10","(e 9+carry e 9)/10=0",["hE9","hELow9"]]
  ];
  for(const [name,expr,rw]of lowFacts){
    const at=proofs.physical.indexOf("have "+name+" :");
    ck("carry.fact_present."+name,at>=0);
    const remainder=proofs.physical.slice(at),next=remainder.indexOf("\n  have ",1);
    const span=remainder.slice(0,next<0?remainder.length:next);
    has("carry.explicit."+name,span,"change "+expr);
    has("carry.rewrite."+name,span,"rw ["+rw.join(",")+"]");
    ck("carry.no_post_closed_decide."+name,!/\bdecide\b/.test(span));
  }
  for(const [row,adm]of [["f","hf"],["a","hA"],["e","hE"]]){
    const width=row==="f"?"L":row==="a"?"(L+1)":"(L+2)";
    has("carry.actual_bit."+row,proofs.physical,"carry_bounded "+row+" "+width+" "+adm+".2.2.1 8 (by omega)");
  }
  for(const row of ["f","a"]){
    const upper=row==="f"?"F":"A";
    has("output.literal_change."+row,proofs.physical,"change output "+row+" 9+10*carry "+row+" 10="+row+" 9+carry "+row+" 9 at h"+upper+"Out9");
  }
  const physicalTuple=["hFG","hAG","hEG","hA","hE","hD","hA8","hE8","hA9","hE9","hFLow10","hALow10","hELow10"];
  has("physical.complete_return_order",proofs.physical,"exact ⟨"+physicalTuple.join(",")+"⟩");
  const canonicalAPI=H.signature(F.foundation,"canonical_admissible");
  same("foundation.canonical_admissible_result",canonicalAPI.result,"Admissible L (columnSum d L)");
  const admDefinition=H.block(F.foundation,"Admissible");
  has("foundation.actual_symmetry_field",admDefinition,"(∀ i, i < L → q i = q (L - 1 - i))");
  has("foundation.actual_carry_recursion",H.block(F.foundation,"carry"),"| i + 1 => (q i + carry q i) / 10");
  for(const key of ["initial","next"]){
    applications.push({name:"NormalizationBridge.canonical_admissible",context:key,
      arguments:application("canonical_api."+key,proofs[key],"NormalizationBridge.canonical_admissible",canonicalAPI,["(orbit 196 (t-3))","f","W","hf"])});
    eq("canonical.no_witness_rechoice."+key,count(proofs[key],"choose "),0);
    ck("canonical.no_existential_rechoice."+key,!/\b(?:Classical\.choose|obtain)\b/.test(proofs[key]));
  }
  applications.push({name:modules.physical+"."+newNames.physical,
    arguments:application("physical_into_initial",proofs.initial,"HighSeventeenZeroForwardGuard."+newNames.physical,signatures.physical,
      ["(columnSum f W)","W","hAdm","hRoom12","hPrefix","hF7","hF8","hF9"])});
  has("initial.retained_time",proofs.initial,"have _hOriginalTime : 3≤t := ht");
  has("initial.width_finite_cases",proofs.initial,"have hCases : W=9 ∨ W=10 ∨ W=11 := by omega");
  const reflectionCases=[
    {W:9,index:0,value:18,mirror:8,mirrorValue:0},
    {W:10,index:0,value:18,mirror:9,mirrorValue:0},
    {W:11,index:1,value:16,mirror:9,mirrorValue:0}
  ];
  for(const r of reflectionCases){
    eq("reflection.index."+r.W,r.W-1-r.index,r.mirror);
    ck("reflection.interior."+r.W,r.index<r.W&&r.mirror<r.W);
    ck("reflection.contradiction."+r.W,r.value!==r.mirrorValue);
    has("reflection.explicit_mirror."+r.W,proofs.initial,"have hMirror : W-1-"+r.index+"="+r.mirror+" := by omega");
  }
  eq("reflection.all_widths",reflectionCases.map(r=>r.W),[9,10,11]);
  eq("reflection.symmetry_projection_count",count(proofs.initial,"hAdm.2.2.2.1"),3);
  has("initial.result_assembly",proofs.initial,"exact ⟨hRoom12,hPhysical⟩");
  const seedArgs=["t","W","f","ht","hf","hRoom","hPrefix","hF7","hF8","hF9"];
  eq("next.seed_call",argsAt(proofs.next,newNames.initial,10),seedArgs);
  eq("next.seed_header_arity",H.binders(signatures.initial.header,newNames.initial).length,7);
  eq("next.seed_guard_count",initParts.guards.length,3);
  const seedNames=["hRoom12","hFG","hAG","hEG","hA","hE","_hD","_hA8","_hE8","hA9","hE9","hFLow10","hALow10","hELow10"];
  has("next.seed_complete_unpack",proofs.next,"⟨"+seedNames.join(",")+"⟩");
  eq("next.seed_fields",seedNames.length,initFields.length);
  applications.push({name:newNames.initial,explicit_header_arguments:7,conclusion_guards:3,arguments:seedArgs,
    returned_fields:seedNames.map((name,i)=>({name,type:initFields[i]}))});
  const zeroName="actual_high_seventeen_double_zero_restrictions";
  const zeroSig=H.signature(F.actualSource,zeroName),zeroParts=im(zeroSig.result,4),zeroResult=peelLets(zeroParts.result,10);
  const zeroFields=seq(zeroResult.result,"∧",10);
  const zeroArgs=["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9"];
  eq("next.zero_call",argsAt(proofs.next,zeroName,11),zeroArgs);
  same("next.actual_D10_projection",zeroFields[6],"d 10=9");
  same("next.actual_D11_projection",zeroFields[7],"d 11≤1");
  const zeroNames=["_hSame","_hS","_hSNg","_hVNg","_hWNg","_hEither","hD10","hD11","_hS9","_hS10"];
  has("next.zero_complete_unpack",proofs.next,"⟨"+zeroNames.join(",")+"⟩");
  applications.push({name:zeroName,explicit_header_arguments:7,conclusion_guards:4,arguments:zeroArgs,
    returned_fields:zeroNames.map((name,i)=>({name,type:zeroFields[i]}))});
  const leafExpected=["ff","a","e","d","W","10","hAdm","hA","hE","(by omega)","(by omega)",
    "hFG","hAG","hEG","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)",
    "hF9","hA9","hE9","hFLow10","hALow10","hELow10","hF10","hD10","hD11"];
  applications.push({name:"ThreeGrowingNineSmallFollowing."+leafName,
    arguments:application("next.complete_leaf26",proofs.next,"ThreeGrowingNineSmallFollowing."+leafName,leafSig,leafExpected)});
  const leafBs=H.binders(leafSig.header,leafName);
  same("leaf.room_before_reflection",specializeTen(leafBs[10].type),"11<W");
  ck("leaf.room_non_circular",proofs.next.indexOf("have hProfiles")<proofs.next.indexOf("have hRoom13"));
  eq("leaf.definitional_same_maps",leafExpected.filter(x=>x==="(fun _ _ => rfl)").length,3);
  has("next.literal_following_index",proofs.next,"(ff 11=0 ∨ ff 11=1 ∨ ff 11=9)");
  has("next.width12_equality",proofs.next,"have hTwelve : W=12 := by omega");
  has("next.actual_width12_symmetry",proofs.next,"change ff 0=ff (W-1-0) at hSym");
  has("next.literal_reflected_index11",proofs.next,"have hMirror : W-1-0=11 := by omega");
  has("next.all_three_boundary_contradictions",proofs.next,"rcases hProfiles.1 with hZero | hOne | hNine <;> omega");
  has("next.complete_assembly",proofs.next,"exact ⟨hRoom13,hProfiles⟩");
  for(const f11 of [0,1,9])ck("next.width12_contradiction."+f11,12-1===11&&18!==f11,{width:12,outer:18,reflected_index:11,candidate:f11});

  const quotientSteps=[
    {id:"F8_to_low9",coefficient:[0,0],incoming:[0,1],outgoing:0},
    {id:"F9_to_low10",coefficient:[0,0],incoming:[0,0],outgoing:0},
    {id:"A8_to_low9",coefficient:[8,8],incoming:[0,1],outgoing:0},
    {id:"A9_to_low10",coefficient:[0,0],incoming:[0,0],outgoing:0},
    {id:"E8_to_low9",coefficient:[15,15],incoming:[0,1],outgoing:1},
    {id:"E9_to_low10",coefficient:[8,8],incoming:[1,1],outgoing:0}
  ];
  for(const q of quotientSteps){
    const sum=[q.coefficient[0]+q.incoming[0],q.coefficient[1]+q.incoming[1]];
    eq("quotient."+q.id+".minimum",Math.floor(sum[0]/10),q.outgoing);
    eq("quotient."+q.id+".maximum",Math.floor(sum[1]/10),q.outgoing);
    ck("quotient."+q.id+".nonnegative",sum[0]>=0&&sum[1]>=sum[0]);
    arithmetic.push({kind:"monotone_integer_quotient",...q,sum_interval:sum,proof:"The quotient is monotone on the complete closed integer interval; its endpoint values are equal."});
  }
  const reflectedZeros=[
    {row:"F",index:8,coefficient:0},{row:"F",index:9,coefficient:0},
    {row:"A",index:8,coefficient:8},{row:"A",index:9,coefficient:0}
  ];
  for(const z of reflectedZeros){
    eq("reflected."+z.row+z.index+".minimum",Math.floor(z.coefficient/10),0);
    eq("reflected."+z.row+z.index+".maximum",Math.floor((z.coefficient+1)/10),0);
  }
  arithmetic.push({kind:"actual_reflected_zero",facts:reflectedZeros,
    equation:"backCarry(q,width,i)=floor((q_i+backCarry(q,width,i+1))/10)",actual_bit_interval:[0,1],source:helperContracts.back_small});
  const localRows=[
    {from:"F",to:"A",previous:0,current:0,lowCurrent:0,lowNext:0,backPrevious:0,backCurrent:0,expectedOutput:0,expectedNext:0},
    {from:"A",to:"E",previous:8,current:0,lowCurrent:0,lowNext:0,backPrevious:0,backCurrent:0,expectedOutput:0,expectedNext:8}
  ];
  for(const r of localRows){
    const output=r.current+r.lowCurrent-10*r.lowNext;
    const next=output+r.previous+r.backCurrent-10*r.backPrevious;
    eq("linear.output."+r.from,output,r.expectedOutput);
    eq("linear.next."+r.from,next,r.expectedNext);
    ck("linear.nonnegative."+r.from,output>=0&&next>=0);
    arithmetic.push({kind:"actual_growing_output_balance",...r,output,next,equation:helperContracts.zero_forward_growth_output});
  }
  const widthOffsets={F:0,A:1,E:2,D:3};
  for(const row of ["F","A","E"]){
    for(const index of [8,9]){
      const minimalDistance=12+widthOffsets[row]-index;
      ck("room.coefficient."+row+index,minimalDistance>0);
      roomCertificates.push({row,width:"L+"+widthOffsets[row],position:index,assumption:"L=12+r, r>=0",difference:[minimalDistance,1],strict:true});
    }
    const difference=12+widthOffsets[row]-10;
    ck("room.carry."+row+"10",difference>=0);
    roomCertificates.push({row,width:"L+"+widthOffsets[row],position:10,assumption:"L=12+r, r>=0",difference:[difference,1],strict:false});
  }
  ck("room.initial_frame_F",12>=9);ck("room.initial_frame_A",13>=9);ck("room.initial_frame_E",14>=9);
  ck("room.leaf_i_positive",10>0);ck("room.leaf_following_before_width13",11<12);
  arithmetic.push({kind:"noncircular_width_proofs",initial_width_rejected:reflectionCases,
    next_width_rejected:{W:12,outerIndex:0,mirror:11,outerCoefficient:18,complete_leafAlternatives:[0,1,9]},
    final_bounds:{initial:12,next:13},qualification:"The original caller assumes only width>=9. The leaf26 is applied using width>=12; width>=13 follows afterwards."});
  const failure=JSON.parse(F.buildFailure);
  eq("history.failure_phase",failure.phase,"author source construction validation");
  eq("history.failure_error",failure.error,"extra import newline");
  eq("history.no_candidate_output",failure.candidate_outputs_created,false);
  eq("history.no_native_failure",failure.native_failure,false);
  has("history.generator_newline_source",F.correctedGenerator,'map(x=>"import "+x+"\\n").join("")');
  has("history.generator_parent_inverse",F.correctedGenerator,'throw Error("complete source inverse")');
  const newProofText=Object.values(proofs).join("\n");
  ck("delta.no_unavailable_private_name",!/\bsame_actual_adjacent_columns\b/.test(newProofText));
  ck("delta.no_provider_acquisition",!/\b(?:lake|leanchecker|curl|wget|fetch)\b/.test(newProofText));
  const negativeChecks=[
    ["all_forward_maps_same",canonicalLets[1].value==="nextColumns ff W"&&canonicalLets[2].value==="nextColumns a (W+1)"&&canonicalLets[3].value==="nextColumns e (W+2)"],
    ["F10_guard_retained",expectedGuardNext[4]==="columnSum f W 10=9"],
    ["initial_no_palindrome_premise",!signatures.initial.result.startsWith("Palindrome")],
    ["next_zero_branch_free_E_bit",norm(branchRows[0][1][4])===norm("d 11=backCarry e (W+2) 11")],
    ["no_occurrence_claim",!/\b(?:∃|Exists\.intro)\b/.test(signatures.physical.result)]
  ];
  for(const [id,ok]of negativeChecks)ck("boundary."+id,ok);
  function fact(id,text){findings.push({id,text});}
  fact("scope","Three additive endpoint proofs are reviewed: physical8, canonical initial-growth7 and canonical next-profiles7. The unchanged637/20 and258/15 source reviews are reused without execution.");
  fact("whole_parent","The complete old physical and canonical module bodies are preserved. The only canonical import addition is the exact ThreeGrowingNineSmallFollowing module; all old audit examples remain literal prefixes.");
  fact("original_callers","Both new canonical endpoints retain all seven original callers, including canonical F at time t-3,3<=t,width>=9 and the exact seven-column prefix. No new width, carry, history or selected-frame caller is added.");
  fact("conditional_scope","The initial canonical result requires only conclusion-side F7=17,F8=F9=0. The next-profile result additionally retains the conclusion-side future palindrome and F10=9 guards; it does not infer F10=9 from palindrome alone.");
  fact("same_rows","Every A/E/D value is the exact adjacent nextColumns function on the same F row and correct widths. No existential witness or canonical digit row is reselected.");
  fact("private_visibility","All called frame and arithmetic private helpers are local literal definitions from the reviewed physical parent. Canonical calls are public; no unavailable imported private declaration is used.");
  fact("frame_contracts","The three unchanged frame contracts provide successive growing clocks, exact widths, admissibility and nine-column prefixes. Their five arguments and complete returned tuple types are matched.");
  fact("initial_local_math","The actual zero F8/F9 coefficients force lower9/10 and reflected8/9 carries0. The growing output equation gives A9=0; the analogous A equation gives E9=8.");
  fact("initial_carries","A8=8 forces lowerA9=0, while E8=15 forces lowerE9=1. Consequently all three lower carries at10 are0. The independent check uses full integer-interval quotient bounds, not sampled words.");
  fact("width_twelve","The original width>=9 is strengthened internally: widths9 and10 reflect F0=18 to zero F8/F9, while width11 reflects F1=16 to zero F9.");
  fact("tuple_alignment","The fourteen initial-growth fields and ten palindrome-double-zero fields are unpacked in their exact order. D10=9 and D11<=1 are taken from positions7 and8 of the latter, on the same D definition.");
  fact("leaf_application","The complete public26 application uses i=10, original same maps, previous F/A/E=0/0/8, current lower carries0, F10=D10=9 and D11<=1. Its entire conclusion is retained.");
  fact("room_order","The leaf call needs only11<W, supplied by12<=W. The later13<=W proof is therefore not circular: width12 would reflect F0=18 to F11, contradicting all three leaf alternatives0/1/9.");
  fact("correlations","All three conditional profiles and their eight fields remain exact. In the F11=0 branch D11 remains the actual reflected E11 bit, with no forced choice between0 and1.");
  fact("full_audits","Every imported example includes the complete public binders, every conclusion field and all explicit header arguments. Retained arrow guards remain universally in the example result; they are not silently dropped.");
  fact("history","The author import-newline validation failure is retained as construction history with no candidate outputs and no native failure. The corrected generator is only inspected, never executed.");
  fact("limits","This is a source, API, contract and mathematical review only. No elaboration, kernel/native acceptance, old suite, producer or candidate search was performed.");
  return {schema:"p196-independent-high17-initial-growth-consumers-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    check_count:checks.length,finding_count:findings.length,counts:{checks:checks.length,findings:findings.length},
    inputs:PINNED_INPUTS,current:{physical_source:PINNED_INPUTS.source,physical_audit:PINNED_INPUTS.audit,canonical_source:PINNED_INPUTS.actualSource,canonical_audit:PINNED_INPUTS.actualAudit},
    full_endpoint_table:auditRecords,new_complete_proofs:proofs,whole_parent_inverses:inverses,
    complete_applications:applications,local_helper_contracts:helperContracts,
    independent_arithmetic:arithmetic,uniform_room_certificates:roomCertificates,
    construction_failure:failure,reviewer_correction_history:[{"old_checker":{"bytes":46425,"sha256":"3314e45d9228371e6a66995582dbe3357409698cc4aec5dbd5008fd89dd6b264","git_blob":"f7ea915ae97874faae9d0f9a7c0e67b3636fec52","created":true,"whole_readback":true},"failure":{"bytes":1095,"sha256":"ce78f782c6dc6e71ed2795f026ee3a2187a2c1b8b3c4893acd583e5e30b200af","git_blob":"b2aacb7c57eebc089bda616fe4c370dd482fa696","created":true,"whole_readback":true},"cause":"Reviewer-only literal arithmetic normalizer handled parenthesized10+1 but missed the unparenthesized room inequality10+1<W.","correction":"Normalize both literal forms in the independent specialization checker.","candidate_source_changes":0,"audit_changes":0,"native_failure":false}],reused_reviews:I.scope.reused_reviews,checks,findings,performed:I.scope,
    qualification:"SOURCE_ONLY_UNCOMPILED. Exact parent reuse and new source/API/math review; no native, host, activation, provider-original or reference mutation."};
}
