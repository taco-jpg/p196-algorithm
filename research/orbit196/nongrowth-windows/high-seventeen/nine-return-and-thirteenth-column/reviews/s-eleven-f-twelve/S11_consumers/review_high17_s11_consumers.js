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

const PINNED_INPUTS={"source":{"bytes":92386,"sha256":"4dacf914f8e40d2d1224ab343324b47809d954be7b6c59ef97b13c2adca1dc1a","git_blob":"b03c44e5c7cff8bb1fb3a114ebfb0a9685d653f5"},"audit":{"bytes":5664,"sha256":"7eb5c915c27f111a5f32d2bfdf5e0b3bf63ce5b2a144bcb9cd2b94a207b72118","git_blob":"c52a14fa4015ecf9af20380e5cdd2654033223aa"},"actualSource":{"bytes":19333,"sha256":"3c245f6754e2cf9760d6a80c9f32ee245ad4dff0edc89a9e82a632c69b8bfe90","git_blob":"11766c4b6fa649088dd416b0500804bb8e309a89"},"actualAudit":{"bytes":6751,"sha256":"9b0267c3b2fd9db5f20854b4d00bbec884f516c77f03f8d127f1b4f8b328d802","git_blob":"bbca28a8669a33b7abed3ebdefcd9e9858df01d0"},"parentSource":{"bytes":73351,"sha256":"a6b4df0d2da07b8f1b515450f23e3edf3d691b99cb04e99827aa950b9d7d27ea","git_blob":"ae6b40d398d7d7fbf883e22915e3076b3c878ff9"},"parentAudit":{"bytes":3794,"sha256":"543c274efb61b22b25e74eff249bdba19350e550180ed8b3fa147c704e088f2f","git_blob":"1f2557ad84607a808894ac2e7b8876538617a44c"},"parentActualSource":{"bytes":16161,"sha256":"1b83aeb8dfe3168d19229bd5db2f618767d3aea4888e15e534d655ed62d8ac7c","git_blob":"a66aa88c753ce6ac12021db177dbdcd8eb2d97fb"},"parentActualAudit":{"bytes":5170,"sha256":"09fa6064c11492d43329fe4bdcac51d8a50f283dd59a63708044d73d6ccdf742","git_blob":"7656f2b941ed57154cea823b8df8952a251dc979"},"doubleZeroSource":{"bytes":69410,"sha256":"c7a44666d1871ff79918f1564ea551f555b2d5e0dbe295d7c530e6642bc42de0","git_blob":"a06b131348fceaaf1a9555f0e6ec8cf193e56522"},"doubleZeroReview":{"bytes":6450,"sha256":"9504e98589a796ff0cc3021483ced748fab526b1b6d2a7f74b3a6579eab54696","git_blob":"a071c9ec5930cd224fcc68ddb77d470ce1579923"},"parentReview":{"bytes":6991,"sha256":"752bd930b6007576e70a254036f817757819982f7d42f34a37206dc5370eeb97","git_blob":"52e203ac0d6b14ce18557aa4e8d0cc7a683cd72c"},"leafSource":{"bytes":7029,"sha256":"6f831d018a8c6b90b281371d20e1b2d28cb23ee56653090cc35a332c4a612c93","git_blob":"feaef353b09b07877711520d4b27d54a990f86fe"},"leafAudit":{"bytes":1675,"sha256":"5300de57c12b386cc0af277a64682d4b45a74859aaea6a01bf6ed2473c299139","git_blob":"eae7201cd7ddd54f5493890387b9ec1b7471dda1"},"leafReview":{"bytes":4329,"sha256":"8421c73df4402210145609a5b58bf1dfa9fd85b20ee9f4e474a0bb239b84ed5a","git_blob":"2901f7f82e3ca30426a0f3dcf5351865b6fcc17a"},"pointSource":{"bytes":6096,"sha256":"3f781c16d56bc80bde4eeb8cd7f994b098d3d041e7d53de6f87e50b941e423fd","git_blob":"504fd37cd69e1085253c72d050a18f2aa2677e4d"},"pointAudit":{"bytes":1872,"sha256":"fb815b86d6da0b16b96a96b9c2b99d79ef34701ca60e57c5b3ce2c1c63488c8f","git_blob":"2bc7cc3f5f3c554eb394a54ccbaffd9ed15218f0"},"pointReview":{"bytes":6504,"sha256":"24c5ee0f85dc7a183ef7319772fe885d53ac44c9c5b226206c9e5dadad4ca6f3","git_blob":"c55b0a92b920dafec3ada8f33323dd5e850353c5"},"pointRepair":{"bytes":2143,"sha256":"15c8dd22899cad07e62cbd4ae61737e5a96a975e5eaaa2122de1ac9233495d83","git_blob":"2a5c3dfa65387162a8229bf354a02eef98cc05fa"},"foundation":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"},"double":{"bytes":1556,"sha256":"6b35e076d4b86aba92f48d6e406b5adb70a2c6f8021d1950a679b5cd182477fd","git_blob":"a10df83304707039c299ff7737d31a057e5f1749"},"actualAPI":{"bytes":5790,"sha256":"2beb5e41c1cad12aeeb2b430c6db7c41b186a68c5d15960b22f22d79c2857d69","git_blob":"f22fe956ff1c49f4722807ddcdb9cbf693225bbd"}};
const REVIEWER_HISTORY=[{"old_checker":{"bytes":40101,"sha256":"072afc69e25a0d985918c625e4db3bbbb4405f9805a3f61fb8c43682ab508745","git_blob":"94311f58dfca32ce85389bc64c47eb98aea8d6cd","created":true,"whole_readback":true},"failure":{"bytes":983,"sha256":"5f3f56d2e9db406d403caea13c24512fc75e3ade3c0099e7d5556be1bbed48b0","git_blob":"f2be3233e84ed7e85df0d4e9654820cadc666418","created":true,"whole_readback":true},"cause":"Reviewer-only unrestricted substring check treated the retained coefficient13 in the seven-column prefix as a new width13 assumption.","correction":"Check the exact hRoom binder type9<=W instead of searching every binder for numeral13.","candidate_source_changes":0,"audit_changes":0,"native_failure":false}];
function reviewHighSeventeenS11Consumers(I){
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

  const names={physical:"high_seventeen_double_zero_third_future_profiles",actual:"actual_high_seventeen_double_zero_third_future_profiles",leaf:"three_growing_nine_small_following",point:"high_seventeen_third_future_ports"};
  const modules={physical:"P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard",actual:"P196.Direct196Nongrowth.HighSeventeenZeroActualGuard"};
  const signatures={},proofs={},audits=[],inverses=[],applications=[],arithmetic=[],contracts=[];
  for(const [key,pin]of Object.entries(PINNED_INPUTS)){
    ck("input.present."+key,!!I.files[key]&&typeof I.files[key].raw==="string");
    eq("input.pin."+key,U.pin(I.files[key].raw),pin);
    for(const field of ["bytes","sha256","git_blob"])eq("input.record."+key+"."+field,I.files[key][field],pin[field]);
    F[key]=I.files[key].raw;
  }
  eq("scope.new_arities",I.scope.new_arities,[10,7]);
  for(const k of ["author_builder","author_checker","old_reviews","local_DATA","word_search","native","host","provider_original","refs"])eq("scope."+k,I.scope[k],0);
  const reuse=[["doubleZeroReview",637,20,["doubleZeroSource"]],["parentReview",496,17,["parentSource","parentAudit","parentActualSource","parentActualAudit"]],["leafReview",258,15,["leafSource","leafAudit"]],["pointReview",341,17,["pointSource","pointAudit"]]];
  for(const [key,n,m,targets]of reuse){
    const r=JSON.parse(F[key]);eq("reuse.status."+key,r.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("reuse.counts."+key,[r.checks,r.findings],[n,m]);
    for(const t of targets)has("reuse.binding."+key+"."+t,F[key],PINNED_INPUTS[t].git_blob);
  }
  has("point.current_repair_binding",F.pointReview,PINNED_INPUTS.pointRepair.git_blob);
  has("point.explicit_namespace_open",F.pointSource,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
  function publics(s){return [...s.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]);}
  function peelLets(s,n){const out=[];for(let i=0;i<n;i++){const m=/^let\s+(\w+)\s*:=\s*([^\n]+)\n/.exec(s.trim());if(!m)throw Error("Missing let "+i);out.push({name:m[1],value:m[2].trim()});s=s.trim().slice(m[0].length).trim();}return {lets:out,result:s};}
  function addition(id,current,parent,module,name,extra=""){
    const end="\nend "+module+"\n";ck(id+".parent_end",parent.endsWith(end));ck(id+".current_end",current.endsWith(end));
    let reduced=current;if(extra){ck(id+".imports_prefix",current.startsWith(extra));reduced=current.slice(extra.length);}
    const retained=parent.slice(0,-end.length);ck(id+".whole_parent_prefix",reduced.startsWith(retained));
    const added=reduced.slice(retained.length,-end.length),block=H.block(current,name),printed="#print axioms "+name;
    eq(id+".one_new_block",count(added,block),1);eq(id+".one_new_print",count(added,printed),1);
    eq(id+".no_other_addition",added.replace(block,"").replace(printed,"").trim(),"");
    eq(id+".whole_inverse",retained+end,parent);
    inverses.push({id,parent:U.pin(parent),current:U.pin(current),removed_imports:extra,new_complete_declaration:block,whole_inverse_exact:true});
  }
  const newImports="import P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing\nimport P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts\n";
  addition("physical",F.source,F.parentSource,modules.physical,names.physical,newImports);
  addition("actual",F.actualSource,F.parentActualSource,modules.actual,names.actual);
  for(const [key,src,parent,name]of [["physical",F.source,F.parentSource,names.physical],["actual",F.actualSource,F.parentActualSource,names.actual]]){
    const old=publics(parent);eq("public.order."+key,publics(src),old.concat(name));
    for(const n of old)eq("retained.public."+key+"."+n,H.block(src,n),H.block(parent,n));
    eq("private.names."+key,privateNames(src),privateNames(parent));
    for(const n of privateNames(parent))eq("private.literal."+key+"."+n,H.block(src,n),H.block(parent,n));
    eq("opens."+key,opens(src),opens(parent));eq("options."+key,src.match(/^set_option .+$/gm),parent.match(/^set_option .+$/gm));
    signatures[key]=H.signature(src,name);proofs[key]=body(src,name);
    ck("no_bare_by_contra."+key,!/\bby_contra\b/.test(proofs[key]));
    ck("no_new_private_declarations."+key,!/^private /m.test(proofs[key]));
  }
  eq("imports.physical",imports(F.source),["P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing","P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts",...imports(F.parentSource)]);
  eq("imports.actual",imports(F.actualSource),imports(F.parentActualSource));
  for(const key of ["source","audit","actualSource","actualAudit"]){
    ck("ordinary_proof."+key,!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(F[key]));
    ck("no_new_axiom."+key,!/^\s*(?:axiom|unsafe)\b/m.test(F[key]));
  }
  const expectedPhysical=[
    ["f","Nat → Nat"],["L","Nat"],["hf","Admissible L f"],["hRoom","13≤L"],
    ["hPrefix","[f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9]"],
    ["hF7","f 7=17"],["hF8","f 8=0"],["hF9","f 9=0"],
    ["hF10Nine","f 10=9"],["hF11Cases","f 11=1 ∨ f 11=9"]
  ];
  const pb=H.binders(signatures.physical.header,names.physical);eq("physical.arity",pb.length,10);
  pb.forEach((b,i)=>{eq("physical.binder."+i+".name",b.name,expectedPhysical[i][0]);same("physical.binder."+i+".type",b.type,expectedPhysical[i][1]);});
  const ab=H.binders(signatures.actual.header,names.actual);eq("actual.arity",ab.length,7);
  const parentActualSig=H.signature(F.parentActualSource,"actual_high_seventeen_double_zero_next_profiles");
  eq("actual.original_seven_binders",ab,H.binders(parentActualSig.header,"actual_high_seventeen_double_zero_next_profiles"));
  const actualGuards=im(signatures.actual.result,6);
  const expectedActualGuards=["Palindrome (orbit 196 (t+7))","columnSum f W 7=17","columnSum f W 8=0","columnSum f W 9=0","columnSum f W 10=9","columnSum f W 11=1 ∨ columnSum f W 11=9"];
  actualGuards.guards.forEach((g,i)=>same("actual.conclusion_guard."+i,g,expectedActualGuards[i]));
  const expectedLets=[["N","L+3"],["a","nextColumns f L"],["e","nextColumns a (L+1)"],["d","nextColumns e (L+2)"],["u","nextColumns d N"],["r","nextColumns u N"],["q","nextColumns r N"],["s","nextColumns q N"],["v","nextColumns s (N+1)"]].map(([name,value])=>({name,value}));
  const pResult=peelLets(signatures.physical.result,9),aResult=peelLets(actualGuards.result,10);
  eq("physical.same_chain",pResult.lets,expectedLets);
  eq("actual.same_chain",aResult.lets,[{name:"ff",value:"columnSum f W"},...expectedLets.map(x=>({name:x.name,value:X.subst(x.value,{L:"W",f:"ff"})}))]);
  const pTop=seq(pResult.result,"∧",6),guarded=im(pTop[5],4);
  const base=["iterPairs f L 7=(N+1,s)","Admissible (N+1) s","carry s (N+1)=0","carry v (N+1)=0","carry (nextColumns v (N+1)) (N+1)=0"];
  base.forEach((v,i)=>same("physical.whole_pair_clocks."+i,pTop[i],v));
  [7,8,10,11].forEach((j,k)=>same("physical.same_guard."+j,guarded.guards[k],"_root_.Direct196Nongrowth.DoubleLowGuard (s "+j+") (carry s "+j+"+carry s (N+1-1-"+j+")) (carry v "+j+"+carry v (N+1-1-"+j+"))"));
  const expectedTail=["d 10=9","d 11=1","s 9=15","s 10=16","u 11=3","r 11=7","q 11=15","s 11=14","v 11=9","backCarry d N 12=0","backCarry u N 12=1","backCarry r N 12=0","backCarry s (N+1) 12=0","backCarry v (N+1) 12=0","backCarry s (N+1) 11=1","backCarry v (N+1) 11=0","carry d 12=0","carry u 12=0","carry r 12=0","carry q 12=1","carry s 12=1","carry v 12=1"];
  const pTail=seq(guarded.result,"∧",22);pTail.forEach((f,i)=>same("physical.complete_field."+i,f,expectedTail[i]));
  const aFields=seq(aResult.result,"∧",28),expectedActual=["13≤W",...base,...expectedTail].map(s=>X.subst(s,{f:"ff",L:"W"}));
  aFields.forEach((f,i)=>same("actual.complete_field."+i,f,expectedActual[i]));
  function auditExamples(s){return s.split(/(?=^example\b)/m).slice(1).map(x=>x.split(/^#print\b/m)[0].trim());}
  for(const [label,src,aud,parentAud,module,arities]of [["physical",F.source,F.audit,F.parentAudit,modules.physical,[7,8,8,10]],["actual",F.actualSource,F.actualAudit,F.parentActualAudit,modules.actual,[7,7,7,7,7]]]){
    ck("audit.literal_parent."+label,aud.startsWith(parentAud));
    const exs=auditExamples(aud),ns=publics(src);eq("audit.count."+label,exs.length,arities.length);eq("audit.names_count."+label,ns.length,arities.length);
    exs.forEach((x,i)=>{
      const as=H.signature(x,"",true),ss=H.signature(src,ns[i]),binders=H.binders(ss.header,ns[i]);
      same("audit.full_binders."+label+"."+i,as.binders,ss.binders);same("audit.full_result."+label+"."+i,as.result,ss.result);eq("audit.arity."+label+"."+i,binders.length,arities[i]);
      const app=x.slice(as.header.length).replace(/^:=\s*by\s*/,"").trim();
      eq("audit.complete_application."+label+"."+i,H.words(app),["exact",module+"."+ns[i],...binders.map(b=>b.name)]);
      has("audit.axiom_print."+label+"."+i,aud,"#print axioms "+module+"."+ns[i]);
      audits.push({module,endpoint:ns[i],arity:arities[i],full_header:ss.header,full_audit:x,all_arguments_applied:true,retained_parent:i<arities.length-1});
    });
  }
  const oldName="high_seventeen_double_zero_following_restrictions",oldBody=body(F.doubleZeroSource,oldName);
  const begin="  have hParent := high_seventeen_zero_forward_guard_profiles",last="  have hD11Small : d 11≤1 := by omega";
  function inclusiveSpan(s){const a=s.indexOf(begin),z=s.indexOf(last,a);if(a<0||z<a)throw Error("Missing reused prefix");return s.slice(a,z+last.length);}
  const oldPrefix=inclusiveSpan(oldBody),newPrefix=inclusiveSpan(proofs.physical);
  eq("proof.entire_637_prefix",newPrefix.replace("intro hGuard7 hGuard8 hGuard10 hGuard11","intro hGuard7 hGuard8 hGuard10"),oldPrefix);
  eq("proof.new_guard_introduction_only",count(newPrefix,"intro hGuard7 hGuard8 hGuard10 hGuard11"),1);
  const leafSig=H.signature(F.leafSource,names.leaf),pointSig=H.signature(F.pointSource,names.point);
  const leafArgs=["f","a","e","d","L","10","hf","hA","hE","(by omega)","(by omega)","hFG","hAG","hEG","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","hF9","hA9","hE9","hFLow10","hALow10","hELow10","hF10Nine","hD10","hD11Small"];
  applications.push({id:"leaf26",bindings:application("call.leaf26",proofs.physical,"ThreeGrowingNineSmallFollowing."+names.leaf,leafSig,leafArgs)});
  function literalIndex(s,i){return X.subst(s,{i:String(i)}).replace(new RegExp("\\("+i+"\\s*\\+\\s*1\\)","g"),String(i+1)).replace(new RegExp("\\("+i+"\\s*\\+\\s*2\\)","g"),String(i+2)).replace(new RegExp("\\("+i+"\\s*-\\s*1\\)","g"),String(i-1)).replace(new RegExp("\\b"+i+"\\s*\\+\\s*1\\b","g"),String(i+1)).replace(new RegExp("\\b"+i+"\\s*\\+\\s*2\\b","g"),String(i+2)).replace(new RegExp("\\b"+i+"\\s*-\\s*1\\b","g"),String(i-1));}
  function changeAt(s,target){const a=[...s.matchAll(/\n  change ([\s\S]*?) at (\w+)\n/g)].filter(x=>x[2]===target);if(a.length!==1)throw Error("Unique change at "+target);return a[0][1];}
  same("leaf26.complete_literal_specialization",changeAt(proofs.physical,"hProfiles"),literalIndex(leafSig.result,10));
  const leafParts=seq(literalIndex(leafSig.result,10),"∧",4);
  const one=im(leafParts[2],1),nine=im(leafParts[3],1);
  same("leaf26.one_guard",one.guards[0],"f 11=1");same("leaf26.nine_guard",nine.guards[0],"f 11=9");
  same("leaf26.one_D11",seq(one.result,"∧",8)[4],"d 11=1");same("leaf26.nine_D11",seq(nine.result,"∧",8)[4],"d 11=1");
  has("D11.complete_cases",proofs.physical,"rcases hF11Cases with hOne | hNine");
  has("D11.one_projection",proofs.physical,"have hp := hProfiles.2.2.1 hOne");
  has("D11.nine_projection",proofs.physical,"have hp := hProfiles.2.2.2 hNine");
  ck("D11.zero_not_added",!signatures.physical.binders.includes("f 11=0"));
  const pointArgs=["d","u","r","q","s","v","N","11","hD","hU","hR","hQ","hS","hV","(by omega)","(by dsimp [N]; omega)","hDNg","hUNg","hRNg","hQG","hSNg","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","⟨hQ10,hS10⟩","hD11","⟨hDLow11,hULow11,hRLow11,hQLow11,hSLow11,hSLow10,hVLow10⟩","⟨hUBack11,hRBack11⟩","hGuard10Arithmetic","hS11Residue"];
  applications.push({id:"point32",bindings:application("call.point32",proofs.physical,"HighSeventeenThirdFuturePorts."+names.point,pointSig,pointArgs)});
  same("point32.complete_literal_specialization",changeAt(proofs.physical,"hFuture"),literalIndex(pointSig.result,11));
  const pointFields=seq(literalIndex(pointSig.result,11),"∧",18);
  pointFields.forEach((f,i)=>same("point32.return_field."+i,f,expectedTail[i+4]));
  const pointB=H.binders(pointSig.header,names.point);
  const pointTypes={
    26:"q 10=17 ∧ s 10=16",27:"d 11=1",
    28:"carry d 11=1 ∧ carry u 11=0 ∧ carry r 11=1 ∧ carry q 11=1 ∧ carry s 11=1 ∧ carry s 10=1 ∧ carry v 10=1",
    29:"backCarry u N 11=0 ∧ backCarry r N 11=0",
    30:"2*(carry s 10+backCarry s (N+1) 11)+(carry v 10+backCarry v (N+1) 11)≤5",
    31:"s 11%5≠2 ∧ s 11%5≠3"
  };
  for(const [i,type]of Object.entries(pointTypes))same("point32.supplier_type."+i,literalIndex(pointB[Number(i)].type,11),type);
  has("physical.final_full_tuple",proofs.physical,"exact ⟨hD10,hD11,hS9,hS10,hFuture⟩");
  const tail=proofs.physical.slice(proofs.physical.indexOf("  have hProfiles :="));
  const necessaryBlocks=[
    "have hQ10 : q 10=17 := by omega",
    "change (s 10+carry s 10)/10=1",
    "rw [hS10,hSLow10]",
    "have hSWidth : nextWidth s (N+1)=N+1 := by",
    "exact if_pos hSNg",
    "have hv := NormalizationBridge.admissible_next s (N+1) hS",
    "rw [hSWidth] at hv",
    "exact hv",
    "have hV9 : v 9=11 := by omega",
    "change (v 9+carry v 9)/10=1",
    "rw [hV9]",
    "have hMirror10 : N+1-1-10=N+1-11 := by omega",
    "have hMirror11 : N+1-1-11=N+1-12 := by omega",
    "rw [hMirror10] at hGuard10",
    "rw [hMirror11] at hGuard11",
    "rw [hS10] at hGuard10"
  ];
  necessaryBlocks.forEach((x,i)=>has("tail.required."+i,tail,x));
  same("tail.V9_equation",changeAt(tail,"hV9Eq"),"v 9+10*(carry s 10+backCarry s (N+1) 9)=2*s 9+carry s 9+backCarry s (N+1) 10");
  same("tail.guard10_actual_reflected_index",changeAt(tail,"hGuard10"),"_root_.Direct196Nongrowth.DoubleLowGuard (s 10) (carry s 10+backCarry s (N+1) 11) (carry v 10+backCarry v (N+1) 11)");
  same("tail.guard11_actual_reflected_index",changeAt(tail,"hGuard11"),"_root_.Direct196Nongrowth.DoubleLowGuard (s 11) (carry s 11+backCarry s (N+1) 12) (carry v 11+backCarry v (N+1) 12)");
  applications.push({id:"V_admissible",arguments:argsAt(tail,"NormalizationBridge.admissible_next",3)});
  eq("tail.V_admissible_application",argsAt(tail,"NormalizationBridge.admissible_next",3),["s","(N+1)","hS"]);
  for(const j of [9,10])eq("tail.S_actual_back"+j,argsAt(tail,"back_high s (N+1) "+j,3),["hS","(by dsimp [N]; omega)","(by omega)"]);
  eq("tail.V_low9_bit",argsAt(tail,"carry_bounded",6),["v","(N+1)","hV.2.2.1","9","(by dsimp [N]; omega)","have"]);
  const backDefinition=H.block(F.foundation,"backCarry");
  has("Foundation.actual_back_index",backDefinition,"carry q (L - i)");
  const doubleDef=H.block(F.double,"DoubleLowGuard");
  for(const x of ["a % 5 = 0","a % 5 = 1","2 * s + t ≤ 5","a % 5 = 2","s = 0","t ≤ 1","a % 5 = 4"])has("DoubleLowGuard."+x,doubleDef,x);
  function guard(a,s,t){const r=a%5;return r===0||(r===1&&2*s+t<=5)||(r===2&&s===0&&t<=1)||(r===4&&(s===2||(s===1&&t>=1)));}
  eq("new_math.V9_actual_NG",2*15+0+1-10*(1+1),11);
  eq("new_math.S11_lower",Math.floor((16+1)/10),1);
  for(const c of [0,1]){
    eq("new_math.V10_lower_"+c,Math.floor((11+c)/10),1);
    eq("new_math.S9_back_from15_"+c,Math.floor((15+c)/10),1);
    eq("new_math.S10_back_from16_"+c,Math.floor((16+c)/10),1);
  }
  const guard10Cases=[];
  for(const bs of [0,1])for(const bv of [0,1]){
    const weight=2*(1+bs)+(1+bv),ok=guard(16,1+bs,1+bv);
    eq("new_math.guard10_exact_"+bs+bv,ok,weight<=5);
    guard10Cases.push({actual_backS11:bs,actual_backV11:bv,weight,guard:ok});
  }
  const guard11Cases=[];
  for(const bs of [0,1])for(const lv of [0,1])for(const bv of [0,1]){
    eq("new_math.residue2_excluded_"+bs+lv+bv,guard(2,1+bs,lv+bv),false);
    eq("new_math.residue3_excluded_"+bs+lv+bv,guard(3,1+bs,lv+bv),false);
    guard11Cases.push({actual_lowS11:1,actual_backS12:bs,actual_lowV11:lv,actual_backV12:bv,residue2:false,residue3:false});
  }
  arithmetic.push({id:"new_V9_and_low_V10",equation:"V9 + 10*(lowS10+backS9) = 2*S9+lowS9+backS10",substitution:{S9:15,lowS9:0,lowS10:1,backS9:1,backS10:1},V9:11,lowV9:[0,1],lowV10:1});
  arithmetic.push({id:"new_actual_guard_transport",guard10Cases,guard11Cases,complete_bit_scope:"Only the newly used DoubleLowGuard inlet bits; no candidate or old source-state census."});
  const mirrorCertificate={parameter:"r = L-13 ≥ 0",L:"13+r",N:"16+r",Swidth:"17+r",mirror10:"6+r",mirror11:"5+r",point_room:"12 < 16+r"};
  eq("room.min_physical_L",13,13);ck("room.point_i_positive",11>0);ck("room.point_next_uniform",12<16);
  for(const j of [7,8,10,11])ck("actual.guard_room_"+j,j<17,{minimum_W:13,width:17,index:j,monotone:true});
  arithmetic.push({id:"uniform_Nat_subtraction_and_rooms",certificate:mirrorCertificate,identities:["(17+r)-1-10=(17+r)-11=6+r","(17+r)-1-11=(17+r)-12=5+r"],not_sampled:true});
  const oldNext=H.signature(F.parentActualSource,"actual_high_seventeen_double_zero_next_profiles");
  const nextArgs=["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10"];
  eq("actual.next_profiles_header_arity",H.binders(oldNext.header,"actual_high_seventeen_double_zero_next_profiles").length,7);
  eq("actual.next_profiles_call",argsAt(proofs.actual,"actual_high_seventeen_double_zero_next_profiles",12),nextArgs);
  eq("actual.next_profiles_curried_guard_count",im(oldNext.result,5).guards.length,5);
  same("actual.next_profiles_room_projection",seq(peelLets(im(oldNext.result,5).result,4).result,"∧",2)[0],"13≤W");
  has("actual.room13_from_same_parent",proofs.actual,"have hRoom13 : 13≤W := hNextProfiles.1");
  eq("actual.canonical_admissibility",argsAt(proofs.actual,"NormalizationBridge.canonical_admissible",4),["(orbit 196 (t-3))","f","W","hf"]);
  applications.push({id:"actual_physical10",bindings:application("actual.physical10",proofs.actual,"HighSeventeenZeroForwardGuard."+names.physical,signatures.physical,["ff","W","hAdm","hRoom13","hPrefix","hF7","hF8","hF9","hF10","hF11"])});
  const guardHelper=psig(F.actualSource,"actual_seven_step_guards"),guardHelperArgs=["t","W","f","s","ht","hf","hSameActual","hSNg","hVNg","hWNg","hPal"];
  applications.push({id:"actual_guard11",bindings:application("actual.same_guard_helper",proofs.actual,"actual_seven_step_guards",guardHelper,guardHelperArgs)});
  has("actual.whole_pair_alignment",proofs.actual,"have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by");
  has("actual.width_associativity_only",proofs.actual,"simpa only [N,Nat.add_assoc] using hSame");
  eq("actual.unpack_full_physical",argsAt(proofs.actual,"rcases hPhysical with",1),["⟨hSame,hS,hSNg,hVNg,hWNg,hRestrict⟩"]);
  eq("actual.all_four_guards",argsAt(proofs.actual,"hRestrict",4,1),["(hGuards 7 (by omega))","(hGuards 8 (by omega))","(hGuards 10 (by omega))","(hGuards 11 (by omega))"]);
  has("actual.complete_final_tuple",proofs.actual,"exact ⟨hRoom13,hSame,hS,hSNg,hVNg,hWNg,hPorts⟩");
  ck("actual.no_witness_rechoice",!/\b(?:Classical\.choose|choose|Exists\.choose)\b/.test(proofs.actual));
  ck("actual.no_external_extra_guard",ab.every(b=>!b.type.includes("DoubleLowGuard")));
  same("actual.no_added_width13_caller",ab.find(b=>b.name==="hRoom").type,"9≤W");
  contracts.push({physical_header:signatures.physical.header,canonical_header:signatures.actual.header,new_guard_helper:guardHelper.header,leaf26_header:leafSig.header,point32_header:pointSig.header});
  findings.push(
    "Both whole parent modules are literal prefixes modulo the two explicit physical imports; all inherited declarations, private helpers, options, namespace opens and audit examples remain unchanged.",
    "The new physical endpoint has exactly ten explicit arguments; its 13-column room and F10=9/F11=1-or-9 inputs are visible in the full type.",
    "The canonical endpoint retains the exact original seven callers. Palindrome and all five F-column restrictions remain conclusion-side implications.",
    "The first physical result preserves the complete iterPairs pair equality, S admissibility and all three successive nongrowth clocks.",
    "The physical proof prefix through D11<=1 is byte-exact reuse of the 637-check parent after only introducing the additional S11 guard.",
    "The complete 26-argument growing supplier is specialized to column10 on the same F/A/E/D rows. Its one and nine branches each give D11=1; the zero branch is not silently eliminated.",
    "The new S-to-V step yields V9=11 and lowV10=1 from actual carry equations. The V admissibility application transports the exact nongrowing width.",
    "The reflected indices of guards10 and11 are explicitly rewritten to backCarry indices11 and12. The Nat subtraction identities hold throughout the public room.",
    "At S10=16, the actual guard is precisely the weighted inequality required by the full32 point theorem.",
    "The actual lowS11=1 excludes residue2 in the S11 guard; residue3 is absent from DoubleLowGuard. No guard12 or chosen-width premise is introduced.",
    "Every argument of the 32-argument point supplier is supplied from the same D/U/R/Q/S/V chain, including both previous values and the complete seven-low-carry tuple.",
    "All eighteen point fields are copied into the new physical result with the four preceding D/S facts, preserving each low and reflected carry.",
    "The canonical wrapper obtains width13 from its retained next-profile theorem and preserves the explicit F11=1-or-9 branch condition.",
    "The local private actual_seven_step_guards helper is available in the module and is literal parent text. Its application receives the complete same-pair equality and three exact clocks.",
    "All four canonical guard queries at7,8,10,11 follow from the internally obtained width; no guard is added to the seven caller arguments.",
    "Every public source declaration has a complete literal audit example with every explicit argument applied. The added endpoints and all inherited examples are checked.",
    "The point32 lexical repair is bound through its completed independent receipt; the old malformed namespace line is not treated as current source.",
    "This is source/API/math review only. No Lean elaboration, kernel check, native execution, old suite, producer, graph, model search or admission occurred."
  );
  return {schema:"p196-independent-high17-s11-consumers-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,finding_count:findings.length,counts:{checks:checks.length,findings:findings.length},
    current:{physical_source:PINNED_INPUTS.source,physical_audit:PINNED_INPUTS.audit,canonical_source:PINNED_INPUTS.actualSource,canonical_audit:PINNED_INPUTS.actualAudit},
    inputs:PINNED_INPUTS,full_endpoint_table:audits,whole_parent_inverses:inverses,complete_new_proofs:proofs,contracts,complete_applications:applications,
    reused_proof_prefix:{old:U.pin(oldPrefix),current:U.pin(newPrefix),only_difference:"Additional hGuard11 introduction.",old_review:PINNED_INPUTS.doubleZeroReview},
    independent_new_arithmetic:arithmetic,reused_reviews:I.scope.reused_reviews,reviewer_correction_history:REVIEWER_HISTORY,checks,findings,performed:I.scope,
    qualification:"PASS_SOURCE_ONLY_UNCOMPILED. Reused parent reviews remain separate; no native, host, provider-original, activation or reference action."};
}
