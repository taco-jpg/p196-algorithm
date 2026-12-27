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
    "bytes": 69378,
    "sha256": "67583d061c24c4e097c3fbbba2f043f573772d351076c2ab4ed3e636935d762e",
    "git_blob": "17f3863fa354466cd46b1d649a495719db164e86"
  },
  "audit": {
    "bytes": 3024,
    "sha256": "cccfde01f18ac6b285fcba8e685c2b3e0830d239f292aed9727d911589d148ca",
    "git_blob": "d785c897f0f492b2de38a0a412ca0b846e3b5f60"
  },
  "metadata": {
    "bytes": 6156,
    "sha256": "16171041638e46e1972da97ae0435b08f1bdf3809a71a41c64dbcaecfb41a4bf",
    "git_blob": "4e480f56400a02f0be4c3dfe37e2c13accb5e815"
  },
  "actualSource": {
    "bytes": 9980,
    "sha256": "7bb0007ef42992921c373f180420c852ad4805709de4c3f623c18fa2568aa6d4",
    "git_blob": "ca0a8fe5486eaec2c0a355a24ecce2a4d960dd3a"
  },
  "actualAudit": {
    "bytes": 2809,
    "sha256": "8a698edf884c115910bc338d871fc7ac392b25a22be4f8bf13fb91541a088a50",
    "git_blob": "dcb426727c5119c8b658ff1e71a3e24c7b2f44c5"
  },
  "actualMetadata": {
    "bytes": 5576,
    "sha256": "b48f2c1f799183f57d7c36bdb1414050940553320062f8655e184c5a55c9519b",
    "git_blob": "c0e1df147b640fddab03389426aaa1ec2237802b"
  },
  "authorInput": {
    "bytes": 81843,
    "sha256": "291c47fa21ee735977b619f7663498057b9ecfd45129ced3506d6b963647e21d",
    "git_blob": "fecceafa53611bd0d2858757126d01e74b1ccdaa"
  },
  "authorBuilder": {
    "bytes": 1778,
    "sha256": "02830c5e718d4e6bc713fbbd9fcba72838e7a7ffb1dcb1ddd823f98f76579837",
    "git_blob": "e8fb7eed5c1a251eb7eb4f6729d7707dcf2cb067"
  },
  "actualAuthorInput": {
    "bytes": 92242,
    "sha256": "b9188efed4fd52bdd6d9ee54622ec4f21528a0633dcebb5493ec46e933759535",
    "git_blob": "f97a1d3e10c88f217eb024d907d787b371040585"
  },
  "actualAuthorBuilder": {
    "bytes": 1851,
    "sha256": "a4212ebd0a2b55f0a035f896aa81508edfbbd50507359239155475e1747e6911",
    "git_blob": "383a682a490dcc8782dc74fa9f91032fcef1ad4c"
  },
  "sourceR1": {
    "bytes": 69410,
    "sha256": "c7a44666d1871ff79918f1564ea551f555b2d5e0dbe295d7c530e6642bc42de0",
    "git_blob": "a06b131348fceaaf1a9555f0e6ec8cf193e56522"
  },
  "actualSourceR1": {
    "bytes": 10012,
    "sha256": "80d7d132cd13d394a60550fa944a0b9b9b3c8e6b0aad884bd47a1bbebd2e3d45",
    "git_blob": "ca0e5c1389b8a5fcabc25967eba013bf04ed916a"
  },
  "repair": {
    "bytes": 3875,
    "sha256": "11da921adb105f73cdbbe58ec71c4f1a9143e4bdd4dcb77569c758c8ffb2ea22",
    "git_blob": "3e1e8ac6082a7a108055e9ba5f820ffa8eb85d2e"
  },
  "authorInputR1": {
    "bytes": 81876,
    "sha256": "a72ca8cadc5a5eb25b37434cf20ad777a034db2c4f9f55e325c637a50dba2843",
    "git_blob": "307ef35b8755ea065a3cc9f5741b6f9eb52add6c"
  },
  "actualAuthorInputR1": {
    "bytes": 92308,
    "sha256": "1873f3165b2cef8f5935e7b49afe5f04638b5ee80cba0ed284ba3c675a2b1961",
    "git_blob": "5cf1d9a83920de896103c834b143761e99b04b99"
  },
  "parentSource": {
    "bytes": 50977,
    "sha256": "096b96448eb28a18124880aa42043029bc37c789d8fcd83598edb0bdbbf35fa5",
    "git_blob": "e4adf77069d2f73ff13227ba21a9a0bd18ada834"
  },
  "parentAudit": {
    "bytes": 1695,
    "sha256": "a56267dc9816f8646b5e7d48ba54a406872d0d12dfed3ae978e3360c7c9f6be3",
    "git_blob": "84ac4ea187ca3a01bf9cfaaab6e188d4258b80ef"
  },
  "parentActualSource": {
    "bytes": 7058,
    "sha256": "419d64ccfe75c8c08a8a5361016422a4221e64dd9fa6bc1764a9aa168923689c",
    "git_blob": "7fab7b3427d1dcdc2f2745839b657c336feba3d9"
  },
  "parentActualAudit": {
    "bytes": 1660,
    "sha256": "55684a4d9c651b0b86f52239d7a781ae3f905910354e23a63c23e7bf37207b5c",
    "git_blob": "0cc738cb2f2dc6cb2ebb97b8aeeffd58b05b0786"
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
    "bytes": 4148,
    "sha256": "36d84ce573f0a864682d1859bbd90770a9f52a34283533e595ade1234e719d34",
    "git_blob": "d3a2beb0f6c36ff89069f1bf8d9e0ba2e62e3aca"
  }
};
function reviewHighSeventeenDoubleZero(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){const aa=JSON.stringify(a),bb=JSON.stringify(b);ck(id,aa===bb,aa.length+bb.length>1200?{actual:U.pin(typeof a==="string"?a:aa),expected:U.pin(typeof b==="string"?b:bb)}:{actual:a,expected:b});}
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

  const endpointTable=[],arithmetic=[],applications=[],specializations=[];
  function localBlock(s,n){return H.block(s,n).replace(/\s*\/-[\s\S]*$/,"").trim();}
  function pubNames(s){return [...s.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]);}
  function req(id,s,xs){xs.forEach((v,i)=>has(id+"."+i,s,v));}
  function fact(id,text){findings.push({id,text});}
  for(const[k,pin]of Object.entries(PINNED_INPUTS)){
    ck("input."+k+".raw",!!I.files[k]&&typeof I.files[k].raw==="string");F[k]=I.files[k].raw;
    const got=U.pin(F[k]);for(const field of ["bytes","sha256","git_blob"]){eq("input."+k+"."+field,got[field],pin[field]);eq("envelope."+k+"."+field,I.files[k][field],pin[field]);}
  }
  eq("input.files",Object.keys(I.files).sort(),Object.keys(PINNED_INPUTS).sort());
  for(const k of ["author_replay","old_suites","census","native","host","provider_original","refs"])eq("scope."+k,I.scope[k],0);
  const R=JSON.parse(F.parentReview);
  eq("parent.status",R.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  eq("parent.counts",R.counts,{checks:579,findings:20});
  for(const[k,n]of[["generic_source","parentSource"],["generic_audit","parentAudit"],["canonical_source","parentActualSource"],["canonical_audit","parentActualAudit"]])eq("parent.binding."+n,R.candidate[k],PINNED_INPUTS[n]);
  const repair=JSON.parse(F.repair);
  eq("repair.changes",repair.changes,[
    {module:"generic",before:"    by_contra hNotZero\n",after:"    apply Classical.byContradiction\n    intro hNotZero\n"},
    {module:"actual",before:"    by_contra hSmall\n",after:"    apply Classical.byContradiction\n    intro hSmall\n"}
  ]);
  eq("repair.generic_exact_inverse",F.sourceR1.replace(repair.changes[0].after,repair.changes[0].before),F.source);
  eq("repair.canonical_exact_inverse",F.actualSourceR1.replace(repair.changes[1].after,repair.changes[1].before),F.actualSource);
  eq("repair.generic_pin",repair.new_generic,PINNED_INPUTS.sourceR1);
  eq("repair.canonical_pin",repair.new_actual,PINNED_INPUTS.actualSourceR1);
  eq("repair.native",repair.native,0);eq("repair.mathematical_changes",repair.mathematical_changes,0);
  ck("repair.current_no_bare_tactic",!/\bby_contra\b/.test(F.sourceR1+F.actualSourceR1));
  const mods=[
    {id:"physical",src:"sourceR1",old:"source",parent:"parentSource",audit:"audit",parentAudit:"parentAudit",meta:"metadata",input:"authorInputR1",oldInput:"authorInput",module:"P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard",oldName:"high_seventeen_zero_forward_guard_profiles",name:"high_seventeen_double_zero_following_restrictions",arities:[7,8]},
    {id:"canonical",src:"actualSourceR1",old:"actualSource",parent:"parentActualSource",audit:"actualAudit",parentAudit:"parentActualAudit",meta:"actualMetadata",input:"actualAuthorInputR1",oldInput:"actualAuthorInput",module:"P196.Direct196Nongrowth.HighSeventeenZeroActualGuard",oldName:"actual_high_seventeen_zero_guard_profiles",name:"actual_high_seventeen_double_zero_restrictions",arities:[7,7]}
  ],S={};
  for(const m of mods){
    const src=F[m.src],meta=JSON.parse(F[m.meta]),b=JSON.parse(F[m.input]),oldb=JSON.parse(F[m.oldInput]);
    eq(m.id+".imports",imports(src),imports(F[m.parent]));
    eq(m.id+".scopes",opens(src),opens(F[m.parent]));
    eq(m.id+".publics",pubNames(src),[m.oldName,m.name]);
    eq(m.id+".old_complete_declaration",localBlock(src,m.oldName),localBlock(F[m.parent],m.oldName));
    eq(m.id+".old_complete_audit_prefix",F[m.audit].slice(0,F[m.parentAudit].length),F[m.parentAudit]);
    const insertion="\n"+b.helpers+"\n"+b.declaration+"\n\n#print axioms "+m.name+"\n";
    eq(m.id+".source_whole_parent_inverse",src.replace(insertion,""),F[m.parent]);
    eq(m.id+".construction_saved_parent_source",b.parentSource.raw,F[m.parent]);
    eq(m.id+".construction_saved_parent_audit",b.parentAudit.raw,F[m.parentAudit]);
    eq(m.id+".construction_same_helpers",b.helpers,oldb.helpers);
    eq(m.id+".construction_repair_only",b.declaration.replace(repair.changes[m.id==="physical"?0:1].after,repair.changes[m.id==="physical"?0:1].before),oldb.declaration);
    eq(m.id+".historical_metadata_old_source",meta.source,PINNED_INPUTS[m.old]);
    eq(m.id+".audit_metadata",meta.audit,PINNED_INPUTS[m.audit]);
    eq(m.id+".metadata_parent_source",meta.parent_source,PINNED_INPUTS[m.parent]);
    eq(m.id+".metadata_parent_audit",meta.parent_audit,PINNED_INPUTS[m.parentAudit]);
    const examples=F[m.audit].split(/(?=^example\b)/m).slice(1);
    eq(m.id+".two_examples",examples.length,2);
    const entries=[];
    [m.oldName,m.name].forEach((n,i)=>{
      const sig=H.signature(src,n),args=H.binders(sig.header,n),as=H.signature(examples[i],"",true),ep=meta.endpoints[i];
      eq(m.id+".arity."+i,args.length,m.arities[i]);
      eq(m.id+".metadata_name."+i,ep.name,n);eq(m.id+".metadata_arity."+i,ep.arity,m.arities[i]);eq(m.id+".metadata_arguments."+i,ep.arguments,args.map(x=>x.name));
      eq(m.id+".header_metadata."+i,ep.header,sig.header);eq(m.id+".return_metadata."+i,ep.return_type,sig.result);
      same(m.id+".complete_audit_type."+i,as.type,sig.type);
      eq(m.id+".complete_audit_application."+i,argsAt(examples[i],m.module+"."+n,args.length),args.map(x=>x.name));
      has(m.id+".qualified_axiom_query."+i,examples[i],"#print axioms "+m.module+"."+n);
      entries.push({name:n,sig,args,audit:examples[i],proof:body(src,n)});
      endpointTable.push({module:m.module,name:n,arity:args.length,review:i===0?"LITERAL_PARENT_REUSED_579_20":"NEW_SOURCE_ONLY_REVIEW",source:PINNED_INPUTS[m.src],audit:PINNED_INPUTS[m.audit],complete_public_header:sig.header,complete_imported_example:examples[i],arguments:args});
    });
    S[m.id]={...m,meta,old:entries[0],fresh:entries[1],construction:b};
    eq(m.id+".source_R0_header_preserved",entries[1].sig.header,H.signature(F[m.old],m.name).header);
    ck(m.id+".no_trust_escape",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe|opaque)\s/m.test(src));
    ck(m.id+".balanced_source",H.words(src).length>0);ck(m.id+".balanced_audit",H.words(F[m.audit]).length>0);
  }


  const G=S.physical.fresh,C=S.canonical.fresh,gp=G.proof,cp=C.proof;
  const newHelpers=["zero_forward_growth_output","zero_forward_low_bounds","zero_forward_back_bounds"];
  eq("physical.new_private_helpers",privateNames(F.sourceR1).filter(n=>!privateNames(F.parentSource).includes(n)),newHelpers);
  for(const n of privateNames(F.parentSource))eq("physical.parent_private_literal."+n,localBlock(F.sourceR1,n),localBlock(F.parentSource,n));
  eq("canonical.private_closure",privateNames(F.actualSourceR1),privateNames(F.parentActualSource));
  for(const n of privateNames(F.parentActualSource))eq("canonical.private_literal."+n,localBlock(F.actualSourceR1,n),localBlock(F.parentActualSource,n));
  const helperTypes=[
    ["zero_forward_growth_output","(q : Nat → Nat) (L i : Nat) (ha : Admissible L q) (hi0 : 0<i) (hi : i<L) (hGrow : carry q L=1)",
     "nextColumns q L i+10*backCarry q L (i-1)=output q i+q (i-1)+backCarry q L i"],
    ["zero_forward_low_bounds","(q : Nat → Nat) (i : Nat)",
     "10*carry q (i+1)≤q i+carry q i ∧ q i+carry q i≤10*carry q (i+1)+9"],
    ["zero_forward_back_bounds","(q : Nat → Nat) (L i : Nat) (ha : Admissible L q) (hi : i<L)",
     "10*backCarry q L i≤q i+backCarry q L (i+1) ∧ q i+backCarry q L (i+1)≤10*backCarry q L i+9"]
  ];
  for(const[n,b,r]of helperTypes){const s=psig(F.sourceR1,n);same("new_helper."+n+".domain",s.binders,b);same("new_helper."+n+".result",s.result,r);}
  req("new_growth_output",localBlock(F.sourceR1,newHelpers[0]),["have hg := growing_balance q L i ha hi0 hi hGrow","have hl := column_equation q i","omega"]);
  req("new_low_bounds",localBlock(F.sourceR1,newHelpers[1]),["have he := column_equation q i","have ho := output_bounded q i","omega"]);
  req("new_back_bounds",localBlock(F.sourceR1,newHelpers[2]),["have he := back_column_equation q L i ha.2.2.2.1 hi","have ho : backOutput q L i≤9 := output_bounded q (L-1-i)","omega"]);
  applications.push(application("physical.parent7",gp,"high_seventeen_zero_forward_guard_profiles",S.physical.old.sig,
    ["f","L","hf","(by omega)","hPrefix","hF7","hF8"]));
  const frames=[
    ["frame_F_seventeen_zero",["f","L","hf","(by omega)","hFPrefix9"]],
    ["frame_A_seven_eight",["a","(L+1)","hA","(by omega)","hAPrefix9"]],
    ["frame_E_fourteen_fifteen",["e","(L+2)","hE","(by omega)","hEPrefix9"]],
    ["frame_D_high",["d","N","hD","(by dsimp [N]; omega)","hDPrefix","(by omega)"]],
    ["frame_U_five",["u","N","hU","(by dsimp [N]; omega)","hUPrefix"]],
    ["frame_R_ten_eleven",["r","N","hR","(by dsimp [N]; omega)","hRPrefix","(by omega)"]],
    ["frame_Q_one_four",["q","N","hQ","(by dsimp [N]; omega)","hQPrefix","(by omega)"]]
  ];
  for(const[n,args]of frames)applications.push(application("physical.reused_frame."+n,gp,n,psig(F.sourceR1,n),args));
  req("physical.exact_parent_fields",gp,[
    "⟨hSame,hS,hSNg,hVNg,hWNg,hD7,hD8,hU7,hR7,hQ7,hS7,hSLow7,hSLow8,hS8,hRestrict⟩",
    "refine ⟨hSame,hS,hSNg,hVNg,hWNg,?_⟩","intro hGuard7 hGuard8 hGuard10",
    "have hPorts := hRestrict hGuard7 hGuard8"
  ]);
  const aliases=["let N := L+3","let a := nextColumns f L","let e := nextColumns a (L+1)","let d := nextColumns e (L+2)","let u := nextColumns d N","let r := nextColumns u N","let q := nextColumns r N","let s := nextColumns q N","let v := nextColumns s (N+1)"];
  req("physical.same_aliases",G.sig.result,aliases);eq("physical.alias_count",(G.sig.result.match(/\blet\s+/g)||[]).length,9);
  const gFields=seq(G.sig.result.slice(G.sig.result.indexOf("iterPairs")),"∧",6);
  const oldFields=seq(S.physical.old.sig.result.slice(S.physical.old.sig.result.indexOf("iterPairs")),"∧",15);
  gFields.slice(0,5).forEach((v,i)=>same("physical.retained_whole_pair_and_clocks."+i,v,oldFields[i]));
  const gGuard=im(gFields[5],3);
  [7,8,10].forEach((i,z)=>same("physical.only_guard."+i,gGuard.guards[z],
    "_root_.Direct196Nongrowth.DoubleLowGuard (s "+i+") (carry s "+i+"+carry s (N+1-1-"+i+")) (carry v "+i+"+carry v (N+1-1-"+i+"))"));
  const resultFields=seq(gGuard.result,"∧",5);
  ["f 10=9 ∨ f 10=18","d 10=9","d 11≤1","s 9=15","s 10=16"].forEach((v,i)=>same("physical.new_result."+i,resultFields[i],v));
  eq("physical.new_bound",G.args.find(b=>b.name==="hRoom").type,"12≤L");
  same("physical.added_same_F9",G.args.find(b=>b.name==="hF9").type,"f 9=0");
  const changes=[
    ["hFOut9","col","f","L",9],["hA9Eq","growout","f","L",9],["hAOut9","col","a","(L+1)",9],["hE9Eq","growout","a","(L+1)",9],
    ["hEOut9","col","e","(L+2)",9],["hD9Eq","growout","e","(L+2)",9],
    ["hU9Eq","ng","d","N",9],["hU9BackBounds","back","u","N",9],
    ["hD10Eq","growout","e","(L+2)",10],["hD10BackBounds","back","d","N",10],["hD10LowBounds","low","d","N",10],
    ["hU10Eq","ng","d","N",10],["hU10BackBounds","back","u","N",10],["hU8Eq","ng","d","N",8],
    ["hR8Eq","ng","u","N",8],["hR9Eq","ng","u","N",9],["hR10Eq","ng","u","N",10],
    ["hQ8Eq","ng","r","N",8],["hQ9Eq","ng","r","N",9],["hQ10Eq","ng","r","N",10],
    ["hS9Eq","grow","q","N",9],["hS10Eq","grow","q","N",10],
    ["hR11BackBounds","back","r","N",11],["hU11BackBounds","back","u","N",11],["hR11Eq","ng","u","N",11],
    ["hD11BackBounds","back","d","N",11],["hD11LowBounds","low","d","N",11],["hU11Eq","ng","d","N",11],
    ["hA10Eq","growout","f","L",10],["hE10Eq","growout","a","(L+1)",10],
    ["hFOut10","col","f","L",10],["hAOut10","col","a","(L+1)",10],["hEOut10","col","e","(L+2)",10],
    ["hF10BackBounds","back","f","L",10],["hA10BackBounds","back","a","(L+1)",10],["hE10BackBounds","back","e","(L+2)",10],
    ["hE11Eq","growout","a","(L+1)",11],["hD11Eq","growout","e","(L+2)",11],["hE11BackBounds","back","e","(L+2)",11],["hEOut11","col","e","(L+2)",11]
  ];
  const next={f:"a",a:"e",e:"d",d:"u",u:"r",r:"q",q:"s"},adm={f:"hf",a:"hA",e:"hE",d:"hD",u:"hU",r:"hR",q:"hQ"},ng={d:"hDNg",u:"hUNg",r:"hRNg"},gr={f:"hFG",a:"hAG",e:"hEG",q:"hQG"};
  function haveSpan(n){const start=gp.indexOf("have "+n+" :=");if(start<0)throw Error("Missing have "+n);const end=gp.indexOf(" at "+n,start);if(end<0)throw Error("Missing typed change "+n);return{start,end,raw:gp.slice(start,end+n.length+4)};}
  for(const[n,kind,q,W,i]of changes){
    const span=haveSpan(n),at=gp.lastIndexOf("change ",span.end),actualType=gp.slice(at+7,span.end).trim(),qv=q+" "+i,lo="carry "+q+" "+i,ln="carry "+q+" "+(i+1),back="backCarry "+q+" "+W+" "+i,bn="backCarry "+q+" "+W+" "+(i+1),bp="backCarry "+q+" "+W+" "+(i-1);
    let helper,args,expected;
    const hi=W==="N"?"(by dsimp [N]; omega)":"(by omega)";
    if(kind==="col"){helper="column_equation";args=[q,String(i)];expected="output "+q+" "+i+"+10*"+ln+"="+qv+"+"+lo;}
    if(kind==="low"){helper="zero_forward_low_bounds";args=[q,String(i)];expected="10*"+ln+"≤"+qv+"+"+lo+" ∧ "+qv+"+"+lo+"≤10*"+ln+"+9";}
    if(kind==="back"){helper="zero_forward_back_bounds";args=[q,W,String(i),adm[q],hi];expected="10*"+back+"≤"+qv+"+"+bn+" ∧ "+qv+"+"+bn+"≤10*"+back+"+9";}
    if(kind==="ng"){helper="nongrowing_balance";args=[q,W,String(i),adm[q],hi,ng[q]];expected=next[q]+" "+i+"+10*("+ln+"+"+back+")=2*"+qv+"+"+lo+"+"+bn;}
    if(kind==="grow"){helper="growing_balance";args=[q,W,String(i),adm[q],"(by omega)",hi,gr[q]];expected=next[q]+" "+i+"+10*("+ln+"+"+bp+")="+qv+"+"+q+" "+(i-1)+"+"+lo+"+"+back;}
    if(kind==="growout"){helper="zero_forward_growth_output";args=[q,W,String(i),adm[q],"(by omega)",hi,gr[q]];expected=next[q]+" "+i+"+10*"+bp+"=output "+q+" "+i+"+"+q+" "+(i-1)+"+"+back;}
    eq("specialization."+n+".actual_arguments",argsAt(span.raw,helper,args.length),args);
    same("specialization."+n+".explicit_literal_type",actualType,expected);
    specializations.push({name:n,provider:helper,arguments:args,explicit_type:actualType,verified_index:i,next_index:i+1});
  }
  eq("specialization.count",specializations.length,40);


  function model(bounds){return{bounds:JSON.parse(JSON.stringify(bounds)),constraints:[]};}
  function le(m,id,terms,rhs){m.constraints.push({id,terms,rhs});return m;}
  function equal(m,id,terms,rhs){le(m,id+".le",terms,rhs);le(m,id+".ge",Object.fromEntries(Object.entries(terms).map(([k,v])=>[k,-v])),-rhs);return m;}
  function clone(m){return JSON.parse(JSON.stringify(m));}
  function solve(id,m,expected={},contradiction=false){
    const r=deriveIntervals(m);
    ck(id+".independent_trace",replayIntervals(m,r),{trace_steps:r.trace.length});
    eq(id+".contradiction",!!r.contradiction,contradiction);
    if(!contradiction)for(const[k,v]of Object.entries(expected))eq(id+".bound."+k,r.bounds[k],v);
    arithmetic.push({id,model:m,derived:r,expected,proved_impossible:contradiction});
    return r;
  }
  const quotientCases=[
    ["F_low9",0,[0,1],0],["A_low9",8,[0,1],0],["E_low9",15,[0,1],1],
    ["F_low10",0,[0,0],0],["A_low10",0,[0,0],0],["E_low10",8,[1,1],0],
    ["D_low9",11,[0,0],1],["D_low10",14,[1,1],1],
    ["U_low8",17,[0,0],1],["U_low9",3,[1,1],0],["U_low10",9,[0,0],0],["U_low11",9,[0,0],0],
    ["R_low8",14,[1,1],1],["R_low9",7,[1,1],0],["R_low10",18,[0,0],1],["R_low11",18,[1,1],1],
    ["Q_low8",9,[0,0],0],["Q_low9",16,[0,0],1],["Q_low10",17,[1,1],1],
    ["S_low9",6,[1,1],0],["S_low10",15,[0,0],1]
  ];
  for(const[id,q,[lo,hi],expected]of quotientCases){
    eq("recurrence."+id+".lower",Math.floor((q+lo)/10),expected);
    eq("recurrence."+id+".upper",Math.floor((q+hi)/10),expected);
  }
  eq("recurrence.Q_low11.lower",Math.floor((17+1)/10),1);
  eq("recurrence.Q_low11.upper",Math.floor((18+1)/10),1);
  const fixedGrowth=[
    {id:"A9",output:0,previous:0,back_current:0,back_previous:0,value:0},
    {id:"E9",output:0,previous:8,back_current:0,back_previous:0,value:8},
    {id:"D9",output:9,previous:15,back_current:0,back_previous:1,value:14}
  ];
  for(const x of fixedGrowth)eq("growth_fixed."+x.id,x.output+x.previous+x.back_current-10*x.back_previous,x.value);
  arithmetic.push({id:"initial_finite_window",uniform_width:"L>=12",quotient_cases:quotientCases,fixed_growth_outputs:fixedGrowth,
    proof_basis:"Every recurrence is the actual Foundation carry definition and every growing value uses the normalized output balance. No local model or graph was generated."});
  const ports=seq(im(oldFields[14],2).result,"∨",3);
  const expectedPorts=[[0,1,1,4],[1,0,0,5],[1,0,1,6]];
  ports.forEach((p,i)=>{const fields=seq(p,"∧",4);["d","u","r"].forEach((row,j)=>same("parent.port."+i+"."+row,fields[j],"backCarry "+row+" N 9="+expectedPorts[i][j]));same("parent.port."+i+".S8",fields[3],"s 8="+expectedPorts[i][3]);});
  ck("ports.D9four_branch_excluded",expectedPorts[0][0]!==1);
  eq("ports.D9_remaining_Uback9",expectedPorts.slice(1).map(p=>p[1]),[0,0]);
  req("source.actual_ports_use",gp,[
    "have hD9 : d 9=14 := by omega",
    "have hDBack9 : backCarry d N 9=1 := back_high d N 9 hD (by dsimp [N]; omega) (by omega)",
    "have hUBack9 : backCarry u N 9=0 := by\n    rcases hPorts with hFour | hFive | hSix",
    "· exact hFive.2.1","· exact hSix.2.1"
  ]);
  const m10=model({u9:[0,18],db10:[0,1],ub10:[0,1],d10:[8,18],db11:[0,1],dl11:[0,1],u10:[0,18],ub11:[0,1]});
  equal(m10,"D9_to_U9",{u9:1,db10:-1},9);
  le(m10,"U9_back_zero",{u9:1,ub10:1},9);
  le(m10,"D10_back_zero",{d10:1,db11:1},9);
  le(m10,"D10_low_lower",{dl11:10,d10:-1},1);
  le(m10,"D10_low_upper",{d10:1,dl11:-10},8);
  equal(m10,"D10_to_U10",{u10:1,dl11:10,d10:-2,db11:-1},1);
  le(m10,"U10_back_zero",{u10:1,ub11:1},9);
  const m10eight=clone(m10);le(m10eight,"negated_D10_nine",{d10:1},8);
  solve("D10_eight_impossible",m10eight,{},true);
  const m10fixed=clone(m10);m10fixed.bounds.d10=[9,9];
  solve("D10_U10_exact",m10fixed,{u9:[9,9],db10:[0,0],ub10:[0,0],d10:[9,9],db11:[0,0],dl11:[1,1],u10:[9,9],ub11:[0,0]});
  const affine=[
    {id:"U8",kind:"NG",q:11,low:0,backNext:1,lowNext:1,back:1,value:3},
    {id:"R8",kind:"NG",q:3,low:1,backNext:0,lowNext:0,back:0,value:7},
    {id:"R9",kind:"NG",q:9,low:0,backNext:0,lowNext:0,back:0,value:18},
    {id:"R10",kind:"NG",q:9,low:0,backNext:0,lowNext:0,back:0,value:18},
    {id:"Q8",kind:"NG",q:7,low:1,backNext:1,lowNext:0,back:0,value:16},
    {id:"Q9",kind:"NG",q:18,low:0,backNext:1,lowNext:1,back:1,value:17}
  ];
  for(const x of affine)eq("affine."+x.id,2*x.q+x.low+x.backNext-10*(x.lowNext+x.back),x.value);
  eq("affine.Q10.constant",2*18+1-10*(1+1),17);
  eq("affine.S9",17+16+1+1-10*(1+1),15);
  eq("affine.S10.constant",17+17+1+1-10*(1+1),16);
  arithmetic.push({id:"R_Q_S_affine_transport",rows:affine,Q10:{constant:17,coefficient_Rback11:1},S9:15,S10:{constant:16,coefficient_Rback11:1}});
  has("guard.exact_residue_two",F.double,"(a % 5 = 2 ∧ s = 0 ∧ t ≤ 1)");
  eq("guard.S10_seventeen_residue",17%5,2);
  const guardModel=model({lowSum:[1,2]});equal(guardModel,"residue_two_requires_zero",{lowSum:1},0);
  solve("S10_seventeen_guard_contradiction",guardModel,{},true);
  req("source.guard10_only",gp,[
    "have hSLow10 : carry s 10=1 := by",
    "have hRBack11 : backCarry r N 11=0 := by\n    apply Classical.byContradiction\n    intro hNotZero",
    "have hOne : backCarry r N 11=1 := by omega",
    "have hSeventeen : s 10=17 := by omega",
    "rw [hSeventeen] at hGuard10",
    "simp only [_root_.Direct196Nongrowth.DoubleLowGuard] at hGuard10"
  ]);
  const m11=model({r11:[0,18],rb12:[0,1],u11:[0,18],ub12:[0,1],ul12:[0,1],d11:[0,18],db12:[0,1],dl12:[0,1]});
  le(m11,"R11_back_zero",{r11:1,rb12:1},9);
  le(m11,"U11_back_zero",{u11:1,ub12:1},9);
  le(m11,"U11_low_lower",{ul12:10,u11:-1},0);
  le(m11,"U11_low_upper",{u11:1,ul12:-10},9);
  equal(m11,"U11_to_R11",{r11:1,ul12:10,u11:-2,ub12:-1},0);
  le(m11,"D11_back_zero",{d11:1,db12:1},9);
  le(m11,"D11_low_lower",{dl12:10,d11:-1},1);
  le(m11,"D11_low_upper",{d11:1,dl12:-10},8);
  equal(m11,"D11_to_U11",{u11:1,dl12:10,d11:-2,db12:-1},1);
  const r11=solve("D11_small_uniform",m11,{ul12:[0,0],dl12:[0,0]});
  ck("D11_small_uniform.U11",r11.bounds.u11[1]<=4,r11.bounds.u11);
  ck("D11_small_uniform.D11",r11.bounds.d11[1]<=1,r11.bounds.d11);


  const mf=model({
    f10:[0,18],fl11:[0,1],fo10:[0,9],fb10:[0,1],fb11:[0,1],
    a10:[0,10],al11:[0,1],ao10:[0,9],ab10:[0,1],ab11:[0,1],
    e10:[0,10],el11:[0,1],eo10:[0,9],eb10:[0,1],eb11:[0,1]
  });
  equal(mf,"F10_low",{fo10:1,fl11:10,f10:-1},0);
  equal(mf,"F_to_A10",{a10:1,fo10:-1,fb10:-1},0);
  le(mf,"F10_back_lower",{fb10:10,f10:-1,fb11:-1},0);
  le(mf,"F10_back_upper",{f10:1,fb11:1,fb10:-10},9);
  equal(mf,"A10_low",{ao10:1,al11:10,a10:-1},0);
  equal(mf,"A_to_E10",{e10:1,ao10:-1,ab10:-1},0);
  le(mf,"A10_back_lower",{ab10:10,a10:-1,ab11:-1},0);
  le(mf,"A10_back_upper",{a10:1,ab11:1,ab10:-10},9);
  equal(mf,"E10_low",{eo10:1,el11:10,e10:-1},0);
  equal(mf,"E_to_D10",{eo10:1,eb10:1},1);
  le(mf,"E10_back_lower",{eb10:10,e10:-1,eb11:-1},0);
  le(mf,"E10_back_upper",{e10:1,eb11:1,eb10:-10},9);
  for(const [id,lo,hi]of[["zero",0,0],["two_to_eight",2,8],["eleven_to_seventeen",11,17]]){
    const m=clone(mf);m.bounds.f10=[lo,hi];solve("F10_coarse_excluded_"+id,m,{},true);
  }
  const ma=clone(mf);
  ma.bounds.a10=[1,1];
  Object.assign(ma.bounds,{e11:[0,18],ao11:[0,9],d11:[0,1],eo11:[0,9],eb12:[0,1],el12:[0,1]});
  equal(ma,"A_to_E11",{e11:1,ab10:10,ao11:-1,a10:-1,ab11:-1},0);
  equal(ma,"E_to_D11",{d11:1,eb10:10,eo11:-1,e10:-1,eb11:-1},0);
  le(ma,"E11_back_lower",{eb11:10,e11:-1,eb12:-1},0);
  le(ma,"E11_back_upper",{e11:1,eb12:1,eb11:-10},9);
  equal(ma,"E11_low",{eo11:1,el12:10,e11:-1,el11:-1},0);
  solve("A10_one_contradicts_D11_bound",ma,{},true);
  for(const value of [1,10]){const m=clone(mf);m.bounds.f10=[value,value];solve("F10_"+value+"_forces_excluded_A10_one",m,{a10:[1,1]});}
  const intervals=[[0,0,"contradiction"],[1,1,"A10_one"],[2,8,"contradiction"],[9,9,"retained"],[10,10,"A10_one"],[11,17,"contradiction"],[18,18,"retained"]];
  eq("F10.partition_starts_at_zero",intervals[0][0],0);
  intervals.slice(1).forEach((x,i)=>eq("F10.partition_contiguous."+i,x[0],intervals[i][1]+1));
  eq("F10.partition_ends_at_Adm_bound",intervals.at(-1)[1],18);
  eq("F10.only_retained_values",intervals.filter(x=>x[2]==="retained").map(x=>x[0]),[9,18]);
  arithmetic.push({id:"F10_interval_cover",domain:[0,18],partition:intervals,conclusion:"f10=9 or18",scope:"Seven disjoint integer intervals exhaust only this proof's single bounded coefficient. No word/ancestry search, census or original author program is replayed."});
  req("source.F10_domain_and_ports",gp,[
    "have hF10Bound := hf.2.2.1 10 (by omega)",
    "have hA10Small : a 10≤10 := by omega","have hE10Small : e 10≤10 := by omega",
    "have hE10Cases : e 10=1 ∨ e 10=10 := by omega",
    "have hA10Cases : a 10=1 ∨ a 10=9 ∨ a 10=10 := by omega",
    "have hF10Cases : f 10=1 ∨ f 10=9 ∨ f 10=10 ∨ f 10=18 := by omega",
    "have hA10NotOne : a 10≠1 := by","intro hA10One",
    "have hE11Positive : 1≤e 11 := by omega",
    "have hEOut11Zero : output e 11=0 := by omega",
    "have hEBack11Zero : backCarry e (L+2) 11=0 := by omega",
    "have hF10Final : f 10=9 ∨ f 10=18 := by omega",
    "exact ⟨hF10Final,hD10,hD11Small,hS9,hS10⟩"
  ]);
  const recurrenceNames=[
    ["hFLow9","f",9,0],["hFLow10","f",10,0],["hALow9","a",9,0],["hALow10","a",10,0],
    ["hELow9","e",9,1],["hELow10","e",10,0],["hDLow9","d",9,1],["hDLow10","d",10,1],
    ["hULow8","u",8,1],["hULow9","u",9,0],["hULow10","u",10,0],["hULow11","u",11,0],
    ["hRLow8","r",8,1],["hRLow9","r",9,0],["hRLow10","r",10,1],["hRLow11","r",11,1],
    ["hQLow8","q",8,0],["hQLow9","q",9,1],["hQLow10","q",10,1],["hQLow11","q",11,1],
    ["hSLow9","s",9,0],["hSLow10","s",10,1],["hULow12","u",12,0]
  ];
  for(const[n,q,i,v]of recurrenceNames){
    has("recurrence.literal_target."+n,gp,"have "+n+" : carry "+q+" "+i+"="+v+" := by");
    has("recurrence.literal_definition."+n,gp,"change ("+q+" "+(i-1)+"+carry "+q+" "+(i-1)+")/10="+v);
  }


  const oldCanonical=S.canonical.old.sig;
  eq("canonical.all_original_seven_binders_literal",C.sig.binders,oldCanonical.binders);
  const cImp=im(C.sig.result,4);
  eq("canonical.only_conclusion_guards",cImp.guards,[
    "Palindrome (orbit 196 (t+7))","columnSum f W 7=17","columnSum f W 8=0","columnSum f W 9=0"]);
  const cFields=seq(cImp.result.slice(cImp.result.indexOf("iterPairs")),"∧",10);
  gFields.slice(0,5).forEach((v,i)=>same("canonical.same_whole_pair_and_clocks."+i,cFields[i],X.subst(v,{f:"ff",L:"W"})));
  resultFields.forEach((v,i)=>same("canonical.same_restriction."+i,cFields[i+5],X.subst(v,{f:"ff",L:"W"})));
  eq("canonical.caller_room_still_nine",C.args.find(b=>b.name==="hRoom").type,"9≤W");
  req("canonical.room_proof",cp,[
    "have hRoom12 : 12≤W := by\n    apply Classical.byContradiction\n    intro hSmall",
    "have hCases : W=9 ∨ W=10 ∨ W=11 := by omega",
    "rcases hCases with hNine | hTen | hEleven",
    "have hMirror : W-1-0=8 := by omega","have hMirror : W-1-0=9 := by omega","have hMirror : W-1-1=9 := by omega"
  ]);
  const reflections=[{width:9,index:0,mirror:8,left:18,right:0},{width:10,index:0,mirror:9,left:18,right:0},{width:11,index:1,mirror:9,left:16,right:0}];
  for(const r of reflections){eq("canonical.reflection."+r.width+".index",r.width-1-r.index,r.mirror);ck("canonical.reflection."+r.width+".contradiction",r.left!==r.right,r);}
  applications.push(application("canonical.physical8",cp,"HighSeventeenZeroForwardGuard.high_seventeen_double_zero_following_restrictions",G.sig,
    ["(columnSum f W)","W","hAdm","hRoom12","hPrefix","hF7","hF8","hF9"]));
  applications.push(application("canonical.same_guard_helper",cp,"actual_seven_step_guards",psig(F.actualSourceR1,"actual_seven_step_guards"),
    ["t","W","f","s","ht","hf","hSameActual","hSNg","hVNg","hWNg","hPal"]));
  req("canonical.same_pair_and_guard_calls",cp,[
    "have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by\n    simpa only [N,Nat.add_assoc] using hSame",
    "have hPorts := hRestrict\n    (hGuards 7 (by omega)) (hGuards 8 (by omega)) (hGuards 10 (by omega))",
    "exact ⟨hSame,hS,hSNg,hVNg,hWNg,hPorts⟩"
  ]);
  for(const i of [7,8,10])ck("canonical.guard_room."+i,i<12+4,{index:i,derived_minimum_width:16});
  const guardHeader=psig(F.actualSourceR1,"actual_seven_step_guards");
  same("canonical.universal_guard_contract",guardHeader.result,
    "∀ i, i<W+4 → _root_.Direct196Nongrowth.DoubleLowGuard (v i) (carry v i+carry v (W+4-1-i)) (carry (nextColumns v (W+4)) i+carry (nextColumns v (W+4)) (W+4-1-i))");
  arithmetic.push({id:"canonical_width12",original_caller_lower_bound:9,excluded_reflections:reflections,conclusion:"12<=W",same_guard_positions:[7,8,10],no_extra_caller:true});
  fact("scope","Only the new full8 physical theorem, full7 canonical theorem and exact preventive R1 delta are independently reviewed. The complete old full7/full7 bodies and imported examples remain literal and reuse579/20.");
  fact("status","Both current modules remain SOURCE_ONLY_UNCOMPILED. No author builder, old review, census, native/host process, provider-original intake or reference mutation is performed.");
  fact("repair","Two unbound bare by_contra uses were replaced by explicit Classical.byContradiction and intro, one in each module. The complete original R0 sources and metadata are retained; public types and both full applied audits are unchanged.");
  fact("private_helpers","Three new local helpers follow directly from the exact growing balance and actual low/reflected column equations. All older private helpers and actual seven-step transport bodies remain literal.");
  fact("domain","The physical endpoint requires the same F prefix,F7=17,F8=0 plus F9=0 and width>=12. The canonical endpoint keeps its original seven callers and width>=9; palindrome and all three F equalities are conclusion-side.");
  fact("same_iterates","Both endpoints retain the whole SAME iterPairs7 pair equality, S admissibility and all three nongrowing clocks. No alternate row, future prefix or independently selected carry is substituted.");
  fact("literal_indices","All40 new specialized low/reflected/transition equations explicitly use the intended adjacent numeric indices. Their argument maps and full change types are independently checked before downstream arithmetic.");
  fact("initial_growth","The two F zeros force A9=0,E9=8,D9=14 using actual growing output balances. The reused prefix fixes A8=8,E8=15 and all needed initial carries.");
  fact("actual_ports","D9=14 gives reflected D9=1. The previously reviewed S8 port table then removes its first branch and forces reflected U9=0; the other branch is retained until R9 is derived.");
  fact("D10_U10","The exact D-to-U nongrowing balances and reflected bounds force U9=9, reflected D/U10=0, then D10=U10=9 and reflected D/U11=0. The D10=8 alternative has an independent interval contradiction certificate.");
  fact("affine_future","Actual carry recurrences give R8=7,R9=R10=18,Q8=16,Q9=17,Q10=17+backR11, S9=15 and S10=16+backR11. These are uniform affine identities, not sampled widths.");
  fact("guard10","Only the existing SAME guards7,8,10 are used. S10=17 would have residue2 while its actual low carry is1, contradicting the guard's required inlet sum0; therefore reflected R11=0 and S10=16.");
  fact("D11_bound","Reflected R11=0 first yields U11<=4. The same D-to-U balance and reflected D11=0 then give D11<=1, with a complete independent linear-interval proof.");
  fact("F10_candidates","The three consecutive actual growing balances at column10, output bounds and reflected bounds allow only F10=1,9,10,18. Independent disjoint coefficient-interval proofs rule out every other value in the admissible0..18 range.");
  fact("A10_one","A10=1 would force E10=1 and E11>=1, whereas D11<=1 forces Eoutput11=0 and reflected E11=0. The latter bound and low equation give E11=0, a contradiction.");
  fact("F10_final","F10=1 or10 each forces the excluded A10=1 branch. Both F10=9 and18 remain; the proof asserts no actual occurrence of either value.");
  fact("width_derivation","The canonical caller's width9/10/11 alternatives are excluded using SAME folded symmetry:0 mirrors8,0 mirrors9,or1 mirrors9, conflicting with retained18/16 versus F8/F9 zero. Width>=12 is derived internally.");
  fact("canonical_guards","The unchanged literal actual_seven_step_guards helper transports the supplied palindrome on the SAME iterPairs7 state. Width>=12 supplies room for positions7,8,10, and the exact physical8 result is returned in full.");
  fact("audits","All four public declarations are documented with complete literal contracts and fully applied imported examples. No pending source is promoted to kernel/native acceptance.");
  fact("limits","This is a bounded forward continuation of the high17 double-zero branch. It does not assume that older column8 profiles repeat at9, does not use an older M8/F10 coupling, and does not make a new global impossibility claim.");
  return {schema:"p196-independent-high17-double-zero-r1-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    check_count:checks.length,finding_count:findings.length,counts:{checks:checks.length,findings:findings.length},
    inputs:PINNED_INPUTS,full_endpoint_table:endpointTable,complete_new_proofs:{physical:gp,canonical:cp},
    new_helper_contracts:helperTypes,complete_applications:applications,explicit_index_specializations:specializations,
    independent_interval_and_affine_proofs:arithmetic,checks,findings,
    current:{generic:PINNED_INPUTS.sourceR1,canonical:PINNED_INPUTS.actualSourceR1,generic_audit:PINNED_INPUTS.audit,canonical_audit:PINNED_INPUTS.actualAudit},
    exact_parent_source_and_audit_inverses:true,history:repair,performed:I.scope,
    qualification:"Independent source/API/full-type review plus new bounded analytic interval checks. No Lean elaboration, kernel, original/native evidence or actual occurrence claim."};
}
