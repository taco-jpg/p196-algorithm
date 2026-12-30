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

const PINNED_INPUTS={"source":{"bytes":11203,"sha256":"981eba89efd8512de07f47913c496771eab17d36dd3a57f95f4cd96a8e063e11","git_blob":"ad660cffd8cbd129deb34f073992b3bd8445cfa7"},"audit":{"bytes":4213,"sha256":"2cf003f78427ef6b244c895180d10676afbde54ca20befc64df24f26c393ea27","git_blob":"9f88e6848b5ffa42fdb1ecb535073f37c707a64f"},"physicalSource":{"bytes":103226,"sha256":"4aa870681a38f2c1223581a06444d176c94ae7228137717eccadfd60df08b077","git_blob":"ccd8d4c9035f1479ee8e72249b2cbc0a68461a00"},"physicalAudit":{"bytes":8236,"sha256":"303d717a095ab259ceb66716c9bd64d11c5fd681a46175fcf4c5114115af8ecf","git_blob":"c4c8d922b2a9f19a3529fe30fb3c4d8db0e7c564"},"actualSource":{"bytes":23937,"sha256":"60e95e315a6cc3a4d079234cecea1c119ff91915797f6fca1949edce1c7288f7","git_blob":"d1bdc120def274cb92934a6186f73d8ea8459e9b"},"actualAudit":{"bytes":9046,"sha256":"9ca86d10f71e1e5a365c0a9fd346446672eb89592aeac7858db819e29acba061","git_blob":"c2d3dbb68d7cdda7612f064c0fa3bf99efe75171"},"parentSource":{"bytes":6096,"sha256":"3f781c16d56bc80bde4eeb8cd7f994b098d3d041e7d53de6f87e50b941e423fd","git_blob":"504fd37cd69e1085253c72d050a18f2aa2677e4d"},"parentAudit":{"bytes":1872,"sha256":"fb815b86d6da0b16b96a96b9c2b99d79ef34701ca60e57c5b3ce2c1c63488c8f","git_blob":"2bc7cc3f5f3c554eb394a54ccbaffd9ed15218f0"},"parentPhysicalSource":{"bytes":92386,"sha256":"4dacf914f8e40d2d1224ab343324b47809d954be7b6c59ef97b13c2adca1dc1a","git_blob":"b03c44e5c7cff8bb1fb3a114ebfb0a9685d653f5"},"parentPhysicalAudit":{"bytes":5664,"sha256":"7eb5c915c27f111a5f32d2bfdf5e0b3bf63ce5b2a144bcb9cd2b94a207b72118","git_blob":"c52a14fa4015ecf9af20380e5cdd2654033223aa"},"parentActualSource":{"bytes":19333,"sha256":"3c245f6754e2cf9760d6a80c9f32ee245ad4dff0edc89a9e82a632c69b8bfe90","git_blob":"11766c4b6fa649088dd416b0500804bb8e309a89"},"parentActualAudit":{"bytes":6751,"sha256":"9b0267c3b2fd9db5f20854b4d00bbec884f516c77f03f8d127f1b4f8b328d802","git_blob":"bbca28a8669a33b7abed3ebdefcd9e9858df01d0"},"pointReview":{"bytes":6504,"sha256":"24c5ee0f85dc7a183ef7319772fe885d53ac44c9c5b226206c9e5dadad4ca6f3","git_blob":"c55b0a92b920dafec3ada8f33323dd5e850353c5"},"consumerReview":{"bytes":9200,"sha256":"7e7bae572bb3d29dc38ac8269fe34a87fab822e8288fcdf529e74e86c78b286e","git_blob":"02be8b4cbaafdbf908d9c4eb7c2acb2858c731c1"},"leafSource":{"bytes":7029,"sha256":"6f831d018a8c6b90b281371d20e1b2d28cb23ee56653090cc35a332c4a612c93","git_blob":"feaef353b09b07877711520d4b27d54a990f86fe"},"leafAudit":{"bytes":1675,"sha256":"5300de57c12b386cc0af277a64682d4b45a74859aaea6a01bf6ed2473c299139","git_blob":"eae7201cd7ddd54f5493890387b9ec1b7471dda1"},"leafReview":{"bytes":4329,"sha256":"8421c73df4402210145609a5b58bf1dfa9fd85b20ee9f4e474a0bb239b84ed5a","git_blob":"2901f7f82e3ca30426a0f3dcf5351865b6fcc17a"},"foundation":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"},"double":{"bytes":1556,"sha256":"6b35e076d4b86aba92f48d6e406b5adb70a2c6f8021d1950a679b5cd182477fd","git_blob":"a10df83304707039c299ff7737d31a057e5f1749"},"actualAPI":{"bytes":5790,"sha256":"2beb5e41c1cad12aeeb2b430c6db7c41b186a68c5d15960b22f22d79c2857d69","git_blob":"f22fe956ff1c49f4722807ddcdb9cbf693225bbd"}};
const REVIEWER_HISTORY=[];
function reviewHighSeventeenTwelfthCorridor(I){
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

  const modules={core:"P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts",physical:"P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard",actual:"P196.Direct196Nongrowth.HighSeventeenZeroActualGuard"};
  const names={bounds:"two_nongrowing_zero_high_zero_bounds",corridor:"three_growing_one_nine_next_corridor",physical:"high_seventeen_double_zero_twelfth_corridor",actual:"actual_high_seventeen_double_zero_twelfth_corridor"};
  const signatures={},proofs={},audits=[],inverses=[],calls=[],arithmetic=[],room=[];
  for(const [k,pin]of Object.entries(PINNED_INPUTS)){
    ck("input.present."+k,!!I.files[k]&&typeof I.files[k].raw==="string");eq("input.pin."+k,U.pin(I.files[k].raw),pin);
    for(const z of ["bytes","sha256","git_blob"])eq("input.record."+k+"."+z,I.files[k][z],pin[z]);F[k]=I.files[k].raw;
  }
  eq("scope.arities",I.scope.new_arities,[15,19,10,7]);
  for(const k of ["author_builder","author_checker","old_reviews","census_producer","word_search","native","host","provider_original","refs"])eq("scope."+k,I.scope[k],0);
  for(const [k,n,m,ts]of [["pointReview",341,17,["parentSource","parentAudit"]],["consumerReview",463,18,["parentPhysicalSource","parentPhysicalAudit","parentActualSource","parentActualAudit"]],["leafReview",258,15,["leafSource","leafAudit"]]]){
    const r=JSON.parse(F[k]);eq("reuse.status."+k,r.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("reuse.count."+k,[r.checks,r.findings],[n,m]);for(const t of ts)has("reuse.binding."+k+"."+t,F[k],PINNED_INPUTS[t].git_blob);
  }
  function publics(s){return [...s.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]);}
  function peel(s,n){const a=[];for(let i=0;i<n;i++){s=s.trim();const m=/^let\s+(\w+)\s*:=\s*([^\n]+)\n/.exec(s);if(!m)throw Error("Missing let "+i);a.push({name:m[1],value:m[2].trim()});s=s.slice(m[0].length);}return{lets:a,result:s.trim()};}
  function added(id,current,parent,module,newNames){
    const end="\nend "+module+"\n";ck(id+".parent_end",parent.endsWith(end));ck(id+".current_end",current.endsWith(end));const pref=parent.slice(0,-end.length);
    ck(id+".whole_parent_prefix",current.startsWith(pref));const ins=current.slice(pref.length,-end.length);let rest=ins;
    for(const n of newNames){const b=H.block(current,n),pr="#print axioms "+n;eq(id+".one_decl."+n,count(rest,b),1);rest=rest.replace(b,"");eq(id+".one_print."+n,count(rest,pr),1);rest=rest.replace(pr,"");}
    eq(id+".only_additions",rest.trim(),"");eq(id+".whole_inverse",pref+end,parent);inverses.push({id,parent:U.pin(parent),current:U.pin(current),complete_addition:ins,whole_inverse_exact:true});
  }
  added("core",F.source,F.parentSource,modules.core,[names.bounds,names.corridor]);
  added("physical",F.physicalSource,F.parentPhysicalSource,modules.physical,[names.physical]);
  added("actual",F.actualSource,F.parentActualSource,modules.actual,[names.actual]);
  const sets=[["core",F.source,F.parentSource,F.audit,F.parentAudit,[names.bounds,names.corridor],[32,15,19]],["physical",F.physicalSource,F.parentPhysicalSource,F.physicalAudit,F.parentPhysicalAudit,[names.physical],[7,8,8,10,10]],["actual",F.actualSource,F.parentActualSource,F.actualAudit,F.parentActualAudit,[names.actual],[7,7,7,7,7,7]]];
  for(const [label,src,old,aud,oldAud,newNames,arities]of sets){
    const oldNames=publics(old),all=publics(src);eq("public.order."+label,all,oldNames.concat(newNames));
    for(const n of oldNames)eq("retained.public."+label+"."+n,H.block(src,n),H.block(old,n));
    eq("private.inventory."+label,privateNames(src),privateNames(old));for(const n of privateNames(old))eq("private.body."+label+"."+n,H.block(src,n),H.block(old,n));
    eq("imports."+label,imports(src),imports(old));eq("opens."+label,opens(src),opens(old));eq("options."+label,src.match(/^set_option .+$/gm),old.match(/^set_option .+$/gm));
    ck("audit.literal_parent."+label,aud.startsWith(oldAud));const examples=aud.split(/(?=^example\b)/m).slice(1).map(x=>x.split(/^#print\b/m)[0].trim());eq("audit.count."+label,examples.length,arities.length);
    examples.forEach((x,i)=>{const a=H.signature(x,"",true),s=H.signature(src,all[i]),bs=H.binders(s.header,all[i]);eq("audit.arity."+label+"."+i,bs.length,arities[i]);same("audit.binders."+label+"."+i,a.binders,s.binders);same("audit.result."+label+"."+i,a.result,s.result);eq("audit.application."+label+"."+i,H.words(x.slice(a.header.length).replace(/^:=\s*by\s*/,"").trim()),["exact",modules[label]+"."+all[i],...bs.map(b=>b.name)]);has("audit.axiom_print."+label+"."+i,aud,"#print axioms "+modules[label]+"."+all[i]);audits.push({module:modules[label],endpoint:all[i],arity:arities[i],full_header:s.header,full_imported_example:x,retained:oldNames.includes(all[i])});});
    for(const [type,s]of [["source",src],["audit",aud]]){ck("ordinary_proof."+label+"."+type,!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(s));ck("no_axiom."+label+"."+type,!/^\s*(?:axiom|unsafe)\b/m.test(s));}
  }
  eq("core.Foundation_only",imports(F.source),["P196.Foundations.LychrelDigitSums"]);
  for(const [key,src,arity]of [["bounds",F.source,15],["corridor",F.source,19],["physical",F.physicalSource,10],["actual",F.actualSource,7]]){
    signatures[key]=H.signature(src,names[key]);proofs[key]=body(src,names[key]);eq("new.arity."+key,H.binders(signatures[key].header,names[key]).length,arity);ck("new.no_bare_by_contra."+key,!/\bby_contra\b/.test(proofs[key]));
  }
  const b15=[["d","Nat → Nat"],["u","Nat → Nat"],["r","Nat → Nat"],["N","Nat"],["i","Nat"],["hd","Admissible N d"],["hu","Admissible N u"],["hr","Admissible N r"],["hi","i<N"],["hDNG","carry d N=0"],["hUNG","carry u N=0"],["hDU","nextColumns d N i=u i"],["hUR","nextColumns u N i=r i"],["hLow","carry d i=0 ∧ carry u i=0"],["hBack","backCarry d N i=0 ∧ backCarry u N i=1 ∧ backCarry r N i=0"]];
  H.binders(signatures.bounds.header,names.bounds).forEach((b,i)=>{eq("bounds.binder."+i+".name",b.name,b15[i][0]);same("bounds.binder."+i+".type",b.type,b15[i][1]);});
  const b19=[["f","Nat → Nat"],["a","Nat → Nat"],["e","Nat → Nat"],["d","Nat → Nat"],["L","Nat"],["i","Nat"],["hf","Admissible L f"],["ha","Admissible (L+1) a"],["he","Admissible (L+2) e"],["hRoom","i+1<L"],["hFG","carry f L=1"],["hAG","carry a (L+1)=1"],["hEG","carry e (L+2)=1"],["hFA","nextColumns f L (i+1)=a (i+1)"],["hAE","nextColumns a (L+1) (i+1)=e (i+1)"],["hED","nextColumns e (L+2) (i+1)=d (i+1)"],["hCurrent","(f i=1 ∧ a i=10 ∧ e i=0 ∧ backCarry f L i=0 ∧ backCarry a (L+1) i=1) ∨ (f i=9 ∧ a i=9 ∧ e i=0 ∧ backCarry f L i=1 ∧ backCarry a (L+1) i=0)"],["hNextLow","carry f (i+1)=0 ∧ carry a (i+1)=1 ∧ carry e (i+1)=0"],["hDBounds","4≤d (i+1) ∧ d (i+1)≤7"]];
  H.binders(signatures.corridor.header,names.corridor).forEach((b,i)=>{eq("corridor.binder."+i+".name",b.name,b19[i][0]);same("corridor.binder."+i+".type",b.type,b19[i][1]);});
  const boundFields=seq(signatures.bounds.result,"∧",6),boundExpected=["4≤d i","d i≤7","9≤u i","u i≤14","d i=4 → u i=9 ∧ r i=9 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0","d i=7 → u i=14 ∧ backCarry d N (i+1)=0"];
  boundFields.forEach((f,i)=>same("bounds.full_result."+i,f,boundExpected[i]));
  const corridorFields=seq(signatures.corridor.result,"∧",8);
  const corridorExpected=["3≤a (i+1)","a (i+1)≤6","a (i+1)+1=d (i+1)","backCarry a (L+1) (i+1)=0","carry a (i+2)=0","carry f (i+2)=backCarry f L (i+1)","f i=1 → ((2≤f (i+1) ∧ f (i+1)≤5) ∨ (11≤f (i+1) ∧ f (i+1)≤14)) ∧ f (i+1)+2=d (i+1)+9*backCarry f L (i+1) ∧ e (i+1)=d (i+1) ∧ backCarry e (L+2) (i+1)=0 ∧ carry e (i+2)=0","f i=9 → 13≤f (i+1) ∧ f (i+1)≤16 ∧ f (i+1)=d (i+1)+9 ∧ e (i+1)=d (i+1)+9 ∧ backCarry f L (i+1)=1 ∧ backCarry e (L+2) (i+1)=1 ∧ carry e (i+2)=1"];
  corridorFields.forEach((f,i)=>same("corridor.full_result."+i,f,corridorExpected[i]));
  const cc=psig(F.source,"column_constraints"),ng=psig(F.source,"nongrowing_balance"),gg=psig(F.source,"growing_balance");
  for(const [label,src,rows,widths,hyp,indices]of [["bounds",proofs.bounds,["d","u","r"],["N","N","N"],["hd","hu","hr"],["i","i","i"]],["corridor_current",proofs.corridor,["f","a","e"],["L","(L+1)","(L+2)"],["hf","ha","he"],["i","i","i"]]]){
    rows.forEach((row,j)=>{const expected=[row,widths[j],indices[j],hyp[j],label==="bounds"?"hi":"(by omega)"];const got=argsAt(src,"column_constraints "+row+" "+widths[j]+" "+indices[j],2);eq("constraints.current."+label+"."+row,got,expected.slice(3));});
  }
  eq("bounds.D_NG_call",argsAt(proofs.bounds,"nongrowing_balance d",5),["N","i","hd","hi","hDNG"]);
  eq("bounds.U_NG_call",argsAt(proofs.bounds,"nongrowing_balance u",5),["N","i","hu","hi","hUNG"]);
  has("bounds.D_map_rewrite",proofs.bounds,"rw [hDU] at hDMap");has("bounds.U_map_rewrite",proofs.bounds,"rw [hUR] at hUMap");
  const boundStages=["have hDSmall : d i≤9 := by omega","have hDLowAfter : carry d (i+1)=0 := by omega","have hUHigh : 9≤u i := by omega","have hRSmall : r i≤9 := by omega","have hUBound : u i≤14 := by omega","have hDBounds : 4≤d i ∧ d i≤7 := by omega"];
  boundStages.forEach((s,i)=>has("bounds.proof_stage."+i,proofs.bounds,s));
  function changeAt(s,n){const a=[...s.matchAll(/\n  change ([\s\S]*?) at (\w+)\n/g)].filter(x=>x[2]===n);if(a.length!==1)throw Error("Unique change "+n);return a[0][1];}
  function substituteRow(s,row,width,index){return X.subst(s,{q:row,L:width,i:index});}
  function normNext(s){return s.replace(/\(\(i\+1\)\s*\+\s*1\)/g,"(i+2)").replace(/\(i\+1\)\s*\+\s*1/g,"i+2");}
  const ccResult=cc.result;
  for(const [row,width,ha,n]of [["f","L","hf","hFNext"],["a","(L+1)","ha","hANext"],["e","(L+2)","he","hENext"]]){
    eq("corridor.next_constraints_call."+row,argsAt(proofs.corridor,"column_constraints "+row+" "+width+" (i+1)",2),[ha,"(by omega)"]);
    same("corridor.next_explicit_i2."+row,changeAt(proofs.corridor,n),normNext(substituteRow(ccResult,row,width,"(i+1)")));
  }
  has("corridor.predecessor_identity",proofs.corridor,"have hPred : (i+1)-1=i := by omega");
  for(const [row,width,ha,growth,map,eqn]of [["f","L","hf","hFG","hFA","a (i+1)+10*(carry f (i+2)+backCarry f L i)=f (i+1)+f i+carry f (i+1)+backCarry f L (i+1)"],["a","(L+1)","ha","hAG","hAE","e (i+1)+10*(carry a (i+2)+backCarry a (L+1) i)=a (i+1)+a i+carry a (i+1)+backCarry a (L+1) (i+1)"],["e","(L+2)","he","hEG","hED","d (i+1)+10*(carry e (i+2)+backCarry e (L+2) i)=e (i+1)+e i+carry e (i+1)+backCarry e (L+2) (i+1)"]]){
    const key={f:"hFMap",a:"hAMap",e:"hEMap"}[row];
    eq("corridor.growing_call."+row,argsAt(proofs.corridor,"growing_balance "+row,6),[width,"(i+1)",ha,"(by omega)","(by omega)",growth]);
    has("corridor.actual_map_rewrite."+row,proofs.corridor,"rw ["+map+",hPred] at "+key);same("corridor.exact_growing_equation."+row,changeAt(proofs.corridor,key),eqn);
  }
  for(const s of ["have hEZero : e i=0 := by omega","have hEBack : backCarry e (L+2) i=0 := by omega","have hABounds : 3≤a (i+1) ∧ a (i+1)≤6 := by","have hAAfterLow : carry a (i+2)=0 := by omega","have hABack : backCarry a (L+1) (i+1)=0 := by omega","have hAD : a (i+1)+1=d (i+1) := by","rcases hCurrent with hOne | hNine <;> omega"])has("corridor.proof_stage."+s,proofs.corridor,s);
  function intervalEq(id,actual,expected){eq(id,actual,expected);return actual;}
  function affineRange([lo,hi],c,k){return c>=0?[c*lo+k,c*hi+k]:[c*hi+k,c*lo+k];}
  function intersect(a,b){const lo=Math.max(a[0],b[0]),hi=Math.min(a[1],b[1]);return lo>hi?null:[lo,hi];}
  intervalEq("math15.D_reflected_upper",[0,9],[0,9]);eq("math15.D_low_after_bounds",[Math.floor(0/10),Math.floor(9/10)],[0,0]);
  eq("math15.U_back_lower",10-1,9);eq("math15.R_back_upper",9,9);
  const Ucases=[{U:[9,9],low:0},{U:[10,18],low:1}];
  eq("math15.complete_U_partition",Ucases.map(x=>x.U),[[9,9],[10,18]]);
  const highU=intersect([10,18],[0,Math.floor((9+20)/2)]);eq("math15.high_U_upper",highU,[10,14]);
  eq("math15.D_bounds_from_U",[Math.ceil((9-1)/2),Math.floor(14/2)],[4,7]);
  eq("math15.D4_U",intersect([8,9],[9,14]),[9,9]);
  eq("math15.D4_backD",9-2*4,1);eq("math15.U9_backU",10-9,1);
  eq("math15.D4_R",2*9+1-10,9);eq("math15.R9_afterbackR_max",9-9,0);
  eq("math15.D7_U",intersect([14,15],[9,14]),[14,14]);eq("math15.D7_afterbackD",14-2*7,0);
  arithmetic.push({id:"two_nongrowing_bounds",actual_equations:["U=2D+backD_after","R+10*(lowU_after+1)=2U+backU_after"],actual_low_D_U:[0,0],actual_back_D_U_R:[0,1,0],complete_U_low_partition:Ucases,derived_D_interval:[4,7],derived_U_interval:[9,14],D4:{U:9,R:9,after_backs:[1,1,0]},D7:{U:14,after_backD:0},method:"Integer affine intervals and actual low/reflected digit bounds, not a word census."});
  const Eregimes=[{E:[0,8],lowAfter:0,back:0,D:[0,8],offset:0},{E:[9,9],lowAfter:0,back:0,D:[9,9],offset:0},{E:[9,9],lowAfter:0,back:1,D:[10,10],offset:1},{E:[10,18],lowAfter:1,back:1,D:[1,9],offset:-9}];
  eq("math19.E_partition_values",Eregimes.map(x=>x.E),[[0,8],[9,9],[9,9],[10,18]]);
  const allowedE=[];
  for(let i=0;i<Eregimes.length;i++){const c=Eregimes[i];eq("math19.E_to_D_affine."+i,affineRange(c.E,1,c.offset),c.D);const di=intersect(c.D,[4,7]);if(di)allowedE.push(affineRange(di,1,-c.offset));else ck("math19.E_case_excluded."+i,true,{E:c.E,D:c.D,required_D:[4,7]});}
  eq("math19.complete_E_intervals",allowedE,[[4,7],[13,16]]);
  eq("math19.E_previous0_back0",Math.floor((0+1)/10),0);
  const fRegimes=[{F:[0,8],low:0,back:0},{F:[9,9],low:0,back:0},{F:[9,9],low:0,back:1},{F:[10,18],low:1,back:1}];
  eq("math19.complete_F_quotient_partition",fRegimes.map(x=>[x.F,x.low,x.back]),[[[0,8],0,0],[[9,9],0,0],[[9,9],0,1],[[10,18],1,1]]);
  const Fone=fRegimes.map(x=>({...x,A:affineRange(x.F,1,1+x.back-10*x.low)}));
  eq("math19.one_A_ranges",Fone.map(x=>x.A),[[1,9],[10,10],[11,11],[2,10]]);
  const Fnine=fRegimes.filter(x=>x.back===1).map(x=>({...x,A:affineRange(x.F,1,-1+x.back-10*x.low)}));
  eq("math19.nine_current_back_forces_next_back",10-9,1);eq("math19.nine_A_ranges",Fnine.map(x=>x.A),[[9,9],[0,8]]);
  const oneABad=[{A:[9,9],low:1,back:0},{A:[9,9],low:1,back:1},{A:[10,11],low:1,back:1}];
  for(let i=0;i<oneABad.length;i++){const c=oneABad[i],ei=affineRange(c.A,1,1+c.back-10*c.low);ck("math19.one_A_high_excluded."+i,allowedE.every(x=>intersect(ei,x)===null),{A:c.A,E:ei,allowedE});}
  eq("math19.nine_previous_A9_back0_forces_next0",9+0,9);
  const nineA9E=9+10+0-10;eq("math19.nine_A9_E",nineA9E,9);ck("math19.nine_A9_excluded",allowedE.every(x=>intersect([nineA9E,nineA9E],x)===null));
  const oneE=intersect(affineRange([0,8],1,1),allowedE[0]),nineE=intersect(affineRange([0,8],1,10),allowedE[1]);
  eq("math19.one_E",oneE,[4,7]);eq("math19.nine_E",nineE,[13,16]);
  eq("math19.one_A",affineRange(oneE,1,-1),[3,6]);eq("math19.nine_A",affineRange(nineE,1,-10),[3,6]);
  eq("math19.A_next_lower_after",[Math.floor((3+1)/10),Math.floor((6+1)/10)],[0,0]);eq("math19.A_next_back",[Math.floor(3/10),Math.floor((6+1)/10)],[0,0]);
  const admittedFone=[],admittedFnine=[];
  for(const [label,rows,out]of [["one",Fone,admittedFone],["nine",Fnine,admittedFnine]])for(let i=0;i<rows.length;i++){const c=rows[i],ai=intersect(c.A,[3,6]);if(!ai){ck("math19.F_case_excluded."+label+"."+i,true,{F:c.F,A:c.A,requiredA:[3,6]});continue;}const off=label==="one"?1+c.back-10*c.low:-1+c.back-10*c.low;const fi=affineRange(ai,1,-off);eq("math19.F_low_matches_back."+label+"."+i,c.low,c.back);out.push({F:fi,lowAfter:c.low,back:c.back,A:ai});}
  eq("math19.one_complete_F_ranges",admittedFone.map(x=>x.F),[[2,5],[11,14]]);eq("math19.nine_complete_F_ranges",admittedFnine.map(x=>x.F),[[13,16]]);
  for(const [i,c]of admittedFone.entries()){eq("math19.one_F_D_equation."+i,affineRange(c.F,1,2-9*c.back),[4,7]);}
  eq("math19.nine_F_D_equation",affineRange(admittedFnine[0].F,1,-9),[4,7]);
  eq("math19.one_E_back_low",[[Math.floor(4/10),Math.floor(8/10)],[Math.floor(4/10),Math.floor(7/10)]],[[0,0],[0,0]]);
  eq("math19.nine_E_back_low",[[Math.floor(13/10),Math.floor(17/10)],[Math.floor(13/10),Math.floor(16/10)]],[[1,1],[1,1]]);
  arithmetic.push({id:"three_growing_corridor",actual_equations:["A+10*(lowF_after+backF_current)=F+currentF+backF_next","E+10*(lowA_after+backA_current)=A+currentA+1+backA_next","D+10*lowE_after=E+backE_next"],current_cases:[{F:1,A:10,E:0,backF:0,backA:1},{F:9,A:9,E:0,backF:1,backA:0}],Eregimes,allowedE,Fone,Fnine,A_interval:[3,6],A_plus1_equals_D:true,complete_F_one:admittedFone,complete_F_nine:admittedFnine,free_carry_retained:"One-case backF_next remains0 or1; no unassigned next reflected carry is fixed."});
  const oldP=H.signature(F.parentPhysicalSource,"high_seventeen_double_zero_third_future_profiles"),oldA=H.signature(F.parentActualSource,"actual_high_seventeen_double_zero_third_future_profiles");
  eq("physical.same_ten",H.binders(signatures.physical.header,names.physical),H.binders(oldP.header,"high_seventeen_double_zero_third_future_profiles"));
  eq("actual.same_seven",H.binders(signatures.actual.header,names.actual),H.binders(oldA.header,"actual_high_seventeen_double_zero_third_future_profiles"));
  const p=peel(signatures.physical.result,9),po=peel(oldP.result,9);eq("physical.same_lets",p.lets,po.lets);
  const pt=seq(p.result,"∧",6),pot=seq(po.result,"∧",6);for(let i=0;i<5;i++)same("physical.retained_clock_pair."+i,pt[i],pot[i]);
  const pg=im(pt[5],4),pog=im(pot[5],4);pg.guards.forEach((g,i)=>same("physical.retained_guard."+i,g,pog.guards[i]));
  const pr=seq(pg.result,"∧",3);same("physical.entire_prior_fields",pr[0],pog.result);
  function literal(s,i){return X.subst(s,{i:String(i)}).replace(new RegExp("\\("+i+"\\s*\\+\\s*1\\)","g"),String(i+1)).replace(new RegExp("\\("+i+"\\s*\\+\\s*2\\)","g"),String(i+2)).replace(new RegExp("\\("+i+"\\s*-\\s*1\\)","g"),String(i-1)).replace(new RegExp("\\b"+i+"\\s*\\+\\s*1\\b","g"),String(i+1)).replace(new RegExp("\\b"+i+"\\s*\\+\\s*2\\b","g"),String(i+2));}
  same("physical.entire_bound15_return",pr[1],literal(signatures.bounds.result,12));same("physical.entire_corridor19_return",pr[2],literal(signatures.corridor.result,11));
  const ag=im(signatures.actual.result,6),aog=im(oldA.result,6);ag.guards.forEach((g,i)=>same("actual.retained_guard."+i,g,aog.guards[i]));
  const ap=peel(ag.result,10),aop=peel(aog.result,10);eq("actual.same_lets",ap.lets,aop.lets);
  const at=seq(ap.result,"∧",9),aot=seq(aop.result,"∧",7);
  for(let i=0;i<6;i++)same("actual.retained_initial."+i,at[i],aot[i]);
  same("actual.entire_old22",at[6],aot[6]);same("actual.entire_bound15",at[7],X.subst(pr[1],{f:"ff",L:"W"}));same("actual.entire_corridor19",at[8],X.subst(pr[2],{f:"ff",L:"W"}));
  calls.push({id:"physical_parent10",bindings:application("physical.call.parent10",proofs.physical,"high_seventeen_double_zero_third_future_profiles",oldP,["f","L","hf","hRoom","hPrefix","hF7","hF8","hF9","hF10Nine","hF11Cases"])});
  eq("physical.same_prior_guards",argsAt(proofs.physical,"hRestrict",4,1),["hGuard7","hGuard8","hGuard10","hGuard11"]);
  has("physical.keep_prior_tuple",proofs.physical,"exact ⟨hPrior,hBounds,hCorridor⟩");
  const oldPhysicalBody=body(F.parentPhysicalSource,"high_seventeen_double_zero_third_future_profiles");
  const framePrefix=proofSpan(oldPhysicalBody,"  have hF0Value","  have hFBit8");
  const currentFramePrefix=proofSpan(proofs.physical,"  have hF0Value","  have hBounds");
  eq("physical.literal_frame_reuse",currentFramePrefix,framePrefix);
  const bArgs=["d","u","r","N","12","hD","hU","hR","(by dsimp [N]; omega)","hDNg","hUNg","rfl","rfl","(by omega)","(by omega)"];
  calls.push({id:"physical_bounds15",bindings:application("physical.call.bounds15",proofs.physical,"HighSeventeenThirdFuturePorts."+names.bounds,signatures.bounds,bArgs)});
  same("physical.bounds15_literal_change",changeAt(proofs.physical,"hBounds"),literal(signatures.bounds.result,12));
  const pOldFields=seq(pog.result,"∧",22);
  for(const [j,want]of [[9,"backCarry d N 12=0"],[10,"backCarry u N 12=1"],[11,"backCarry r N 12=0"],[16,"carry d 12=0"],[17,"carry u 12=0"]])same("bounds15.prior_actual_port."+j,pOldFields[j],want);
  calls.push({id:"seed8",bindings:application("physical.call.seed8",proofs.physical,"high_seventeen_double_zero_initial_growth",H.signature(F.parentPhysicalSource,"high_seventeen_double_zero_initial_growth"),["f","L","hf","(by omega)","hPrefix","hF7","hF8","hF9"])});
  const leaf=H.signature(F.leafSource,"three_growing_nine_small_following");
  calls.push({id:"leaf26",bindings:application("physical.call.leaf26",proofs.physical,"ThreeGrowingNineSmallFollowing.three_growing_nine_small_following",leaf,["f","a","e","d","L","10","hf","hA","hE","(by omega)","(by omega)","hFG","hAG","hEG","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","hF9","hA9","hE9","hFLow10","hALow10","hELow10","hF10Nine","hD10","(by omega)"])});
  same("physical.leaf26_literal_change",changeAt(proofs.physical,"hProfiles"),literal(leaf.result,10));
  const backNine=psig(F.physicalSource,"back_nine_step");
  calls.push({id:"back_nine_step",bindings:application("physical.call.actual_back_nine",proofs.physical,"back_nine_step",backNine,["f","L","10","hf","(by omega)","hF10Nine"])});
  same("physical.back_nine_explicit_index",changeAt(proofs.physical,"hFBackStep"),"backCarry f L 10=backCarry f L 11");
  const currentExpected=literal(H.binders(signatures.corridor.header,names.corridor)[16].type,11);
  const curStart=proofs.physical.indexOf("  have hCurrent :"),curEnd=proofs.physical.indexOf(" := by",curStart);same("physical.current_case_type",proofs.physical.slice(curStart+"  have hCurrent :".length,curEnd),currentExpected);
  for(const s of ["have hp := hProfiles.2.2.1 hOne","have hp := hProfiles.2.2.2 hNine","have hb := back_small f L 11 hf (by omega) (by omega)","have hFLow11 : carry f 11=0 := by","have hFLow12 : carry f 12=0 := by","have hALow11Eq : carry a 11=(a 10+carry a 10)/10 := rfl","have hALow12Eq : carry a 12=(a 11+carry a 11)/10 := rfl","have hALow12 : carry a 12=1 := by","have hELow12 : carry e 12=0 := by"])has("physical.actual_current_low."+s,proofs.physical,s);
  eq("physical.one_lowA12",Math.floor((10+Math.floor((9+0)/10))/10),1);eq("physical.nine_lowA12",Math.floor((9+Math.floor((10+0)/10))/10),1);
  eq("physical.lowF11",Math.floor((9+0)/10),0);eq("physical.both_lowF12",[Math.floor(1/10),Math.floor(9/10)],[0,0]);eq("physical.lowE12_bit_bound",[Math.floor(0/10),Math.floor(1/10)],[0,0]);
  calls.push({id:"physical_corridor19",bindings:application("physical.call.corridor19",proofs.physical,"HighSeventeenThirdFuturePorts."+names.corridor,signatures.corridor,["f","a","e","d","L","11","hf","hA","hE","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","hCurrent","⟨hFLow12,hALow12,hELow12⟩","⟨hBounds.1,hBounds.2.1⟩"])});
  same("physical.corridor19_literal_change",changeAt(proofs.physical,"hCorridor"),literal(signatures.corridor.result,11));
  const oldActualBody=body(F.parentActualSource,"actual_high_seventeen_double_zero_third_future_profiles");
  const tailStart="  have hNextProfiles := actual_high_seventeen_double_zero_next_profiles";
  eq("actual.exact_proof_tail_reuse",proofs.actual.slice(proofs.actual.indexOf(tailStart)).replace(names.physical,"high_seventeen_double_zero_third_future_profiles"),oldActualBody.slice(oldActualBody.indexOf(tailStart)));
  calls.push({id:"actual_physical10",bindings:application("actual.call.physical10",proofs.actual,"HighSeventeenZeroForwardGuard."+names.physical,signatures.physical,["ff","W","hAdm","hRoom13","hPrefix","hF7","hF8","hF9","hF10","hF11"])});
  eq("actual.same_four_guards",argsAt(proofs.actual,"hRestrict",4,1),["(hGuards 7 (by omega))","(hGuards 8 (by omega))","(hGuards 10 (by omega))","(hGuards 11 (by omega))"]);
  has("actual.same_pair",proofs.actual,"have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by");
  has("actual.complete_output",proofs.actual,"exact ⟨hRoom13,hSame,hS,hSNg,hVNg,hWNg,hPorts⟩");
  const rooms={core15:"i<N only; i=0 need not be excluded by an extra premise.",core19:"i+1<L implies i<L and i+1<L+1,L+2.",physical:"L=13+r, r>=0; N=16+r;12<N and12<L. Carries at13 may meet the F width.",actual:"Width13 from retained next-profile theorem; guards7/8/10/11 all lie belowW+4."};
  ck("room.physical_core15",12<16);ck("room.physical_core19",12<13);eq("room.boundary_carry13_allowed",13<=13,true);room.push(rooms);
  ck("actual.no_added_caller_guard",H.binders(signatures.actual.header,names.actual).every(b=>!b.type.includes("DoubleLowGuard")));
  ck("actual.no_witness_rechoice",!/\b(?:Classical\.choose|Exists\.choose)\b/.test(proofs.actual));
  findings.push(
    "All three modules preserve their entire current parent source and audit prefixes. No inherited proof, helper, option or import changes.",
    "The Foundation-only addition consists of exactly the full15 nongrowing bound and full19 growing corridor; the corrected point32 remains literal.",
    "The full15 theorem uses the actual D/U lower carries and D/U/R reflected carries. Its public room is onlyi<N.",
    "Actual reflected D0 gives D<=9; the D map gives U=2D+nextBackD. U's reflected1 gives U>=9.",
    "The complete U9 versus U>=10 quotient split and actual R reflected0 give U<=14, hence4<=D<=7.",
    "The D4 endpoint preserves U=R=9 and all three after-back bits1/1/0; the D7 endpoint preserves U14 and after-backD0.",
    "The full19 caller provides only the exact three current growing profiles, next low carries and D-next interval; no future row or selected-width premise is added.",
    "The independent interval derivation covers every actual F/E quotient regime, including the ambiguous nine reflected carry.",
    "The E-to-D equation restricts E-next to4..7 or13..16. Combining the F and A equations gives A-next3..6 and A-next+1=D-next.",
    "Both one-branch F ranges2..5 and11..14 remain, with their free actual backF-next bit and exact affine equality.",
    "The nine branch forces F-next=E-next=D-next+9 in13..16 and the retained exact reflected/low carries.",
    "All three next-column constraint records and growing equations use explicit i+2 indices before omega; the predecessor identity is exact.",
    "The physical full10 endpoint preserves the complete earlier S11 result as a conjunct, then appends the full15 and full19 results without dropping endpoints.",
    "Its actual D/U/R boundary carries come from the retained22-field tuple; its F/A/E current profiles come from the previously reviewed full26 supplier.",
    "The current F9 branch's reflected carry is transported with the exact local back_nine_step helper, while both F11 cases give the required low carries at12.",
    "The canonical full7 endpoint is a literal proof-tail reuse with only the physical supplier name replaced. The original callers, future palindrome condition, F11 alternatives and SAME pair are unchanged.",
    "Every current public endpoint has a fully applied imported audit and exact complete result. The F-width boundary13 remains allowed.",
    "No author builder, old review, census producer, model search, host, native, provider-original, activation or reference action occurred."
  );
  return {schema:"p196-independent-high17-twelfth-corridor-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,finding_count:findings.length,counts:{checks:checks.length,findings:findings.length},inputs:PINNED_INPUTS,current:{core_source:PINNED_INPUTS.source,core_audit:PINNED_INPUTS.audit,physical_source:PINNED_INPUTS.physicalSource,physical_audit:PINNED_INPUTS.physicalAudit,canonical_source:PINNED_INPUTS.actualSource,canonical_audit:PINNED_INPUTS.actualAudit},full_endpoint_table:audits,whole_parent_inverses:inverses,new_complete_proofs:proofs,complete_applications:calls,independent_interval_derivations:arithmetic,room_certificates:room,reused_reviews:I.scope.reused_reviews,reviewer_correction_history:REVIEWER_HISTORY,checks,findings,performed:I.scope,qualification:"Source/API/math review only; SOURCE_ONLY_UNCOMPILED. No elaboration or native acceptance is claimed."};
}
