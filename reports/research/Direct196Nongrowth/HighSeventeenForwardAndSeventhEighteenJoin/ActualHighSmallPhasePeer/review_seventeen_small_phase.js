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
    "bytes": 168748,
    "sha256": "3bfd839f5fc7c99d0d243f11764c00571118d249404e44799526b603e48a9a53",
    "git_blob": "541ff8b259861e267e991b67bf0b48a7d062d746"
  },
  "audit": {
    "bytes": 189687,
    "sha256": "6bc2ebd90587d79d78909b7f72298f2f3bddaa3e74170ba73a5c2579343905d4",
    "git_blob": "ace99b5ae4fa6a5c84264e6c367d99dac8a90d7a"
  },
  "authorRepro": {
    "bytes": 5192,
    "sha256": "86e92189efc16c91c782789066cd0f49f54adb1404d0010508e5e1e0f1449090",
    "git_blob": "14578e288a189448a0eaff1fc69fb798afe75154"
  },
  "ledger": {
    "bytes": 3491,
    "sha256": "d339dad3bee7230bd0f3e04389c8be027bf5ce9c6223fb0868d52f6c8f0d7220",
    "git_blob": "9471b3022058a813f430924b46964e7febf69d18"
  },
  "parentSource": {
    "bytes": 164801,
    "sha256": "460e06cb25054a6a5b17d37c0189bb7338c3c123c96bd2d09cd3d712bbb3f247",
    "git_blob": "847a7e9da58ecf48216cd1b7e92e7135b2c5e03f"
  },
  "parentAudit": {
    "bytes": 189640,
    "sha256": "2fa6bfeeb8bf58f70793316a635e78b12dc3748c6693d7ec151f8f45eea00809",
    "git_blob": "012d9571e9b800d35897a9260a5d3be72f8a6920"
  },
  "parent846Review": {
    "bytes": 7706,
    "sha256": "f81c987b8d530ae1b136b10593dab94700db900d4165adf8368d14efe1109db8",
    "git_blob": "325d37e6f7871112d9a30104f913e91819eebb98"
  },
  "highDonor": {
    "bytes": 171909,
    "sha256": "c1ea60421e25ecf2a81f615ed1746b7d249cd87e120afe2ddf0c9265c85bbde4",
    "git_blob": "0f0bcb7d293dcfe5fb094bc2c81a4d3eff500567"
  },
  "earlierSource": {
    "bytes": 84532,
    "sha256": "2c342e1a571a20f6680c88fe57c462d72697e308eb62411a1268ef96d0ccd663",
    "git_blob": "be4b6539bd66fa7b85a567ff81d5c73243555b45"
  },
  "olderProfileSource": {
    "bytes": 21642,
    "sha256": "9f4c7f8402eb8b460066738f2c40c76e8038bcd945b80153891ead14b2dbc0ed",
    "git_blob": "e3960ff581ddaeac441f34ad26e56436f3653310"
  },
  "root36Source": {
    "bytes": 19479,
    "sha256": "4a4ed01a40cc2c9838ae8fe1f76c9810b0db212c3c419cc2d5dd404ee6bdef58",
    "git_blob": "6e05e027adaac4c7b04689a4927d94a72fb12a28"
  },
  "root36Audit": {
    "bytes": 2982,
    "sha256": "9110379765e6d02b5f3af73f12cd9df9e90b8a742bda6fbb0ae69e790c6eb435",
    "git_blob": "e75ba16ad11a3626257a6cb20fdf2cb15624f5a5"
  },
  "root36Review": {
    "bytes": 2135,
    "sha256": "e74881f863806fbc86960356205a95fe1ce1ec14055bdf4f012d6aae3992eefc",
    "git_blob": "04d86d70b085cad7c1cbc8831361f6911559fc80"
  },
  "root36Report": {
    "bytes": 57940,
    "sha256": "fa6a76633e926c16a1779fd3f49d00efc8d9d8cf59bf138678c6297eb326196f",
    "git_blob": "7114b53cc5bb2fc7daa58af20a3924acebc3900d"
  }
};
function reviewSeventeenSmallPhase(I){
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

  eq("input.schema",I.schema,"p196-independent-seventeen-small-phase-actual24-input-v1");
  for(const[k,p]of Object.entries(PINNED_INPUTS)){const raw=I.files[k]?.raw;ck("input.present."+k,typeof raw==="string");const q=U.pin(raw);for(const f of ["bytes","sha256","git_blob"])eq("input.identity."+k+"."+f,q[f],p[f]);F[k]=raw;}
  for(const[k,v]of Object.entries(I.scope))if(k!=="arity")eq("scope."+k,v,0);
  eq("reuse.parent846",JSON.parse(F.parent846Review).checks,846);
  eq("reuse.root460",JSON.parse(F.root36Review).counts.checks,460);
  eq("reuse.root460_report",JSON.parse(F.root36Report).counts.checks,460);
  eq("reuse.root36_source",JSON.parse(F.root36Review).target_source.git_blob,PINNED_INPUTS.root36Source.git_blob);
  eq("reuse.root36_audit",JSON.parse(F.root36Review).target_audit.git_blob,PINNED_INPUTS.root36Audit.git_blob);
  const name="actual196_older_third_seventeen_small_phase",oldName="actual196_older_third_small_ninth_restrictions",mod="ActualElevenOlderThirdSeventeenSmallPhase",oldMod="ActualElevenOlderThirdSmallNinthExclusion";
  const full24="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" ");
  const sig=H.signature(F.source,name),oldSig=H.signature(F.parentSource,oldName),au=auditSig(F.audit),oau=auditSig(F.parentAudit),bs=H.binders(sig.header,name),oldbs=H.binders(oldSig.header,oldName),ab=H.binders(au.header,"audited");
  const p=body(F.source,name),donor=body(F.highDonor,"actual196_older_third_seventeen_nine_following"),cur=actual(sig.result),old=actual(oldSig.result),acur=actual(au.result),aold=actual(oau.result);
  const cp=im(cur.cf[7],1),op=im(old.cf[7],1),cap=im(acur.cf[7],1),oap=im(aold.cf[7],1),addition=X.split(cp.result,"∧"),auditAddition=X.split(cap.result,"∧");
  eq("public_count",(F.source.match(/^theorem /gm)||[]).length,1);eq("arity",bs.length,24);eq("caller_names",bs.map(x=>x.name),full24);
  for(let i=0;i<24;i++){eq("original_binder."+i,bs[i],oldbs[i]);eq("audit_binder."+i,ab[i],bs[i]);}
  eq("original_output",cur.old,old.old);eq("audit_original_output",acur.old,aold.old);
  eq("same_eight_witnesses",cur.outer.quantifier,old.outer.quantifier);eq("audit_same_eight",acur.outer.quantifier,aold.outer.quantifier);
  eq("same_stop",cur.cut.quantifier,old.cut.quantifier);eq("audit_same_stop",acur.cut.quantifier,aold.cut.quantifier);
  for(let i=0;i<3;i++){eq("outer_guard."+i,cur.guards[i],old.guards[i]);eq("inner_guard."+i,cur.ig.guards[i],old.ig.guards[i]);}
  for(let i=0;i<11;i++){eq("whole_outer_record."+i,cur.of[i],old.of[i]);eq("audit_outer_record."+i,acur.of[i],aold.of[i]);}
  for(let i=0;i<7;i++){eq("whole_stop_record."+i,cur.cf[i],old.cf[i]);eq("audit_stop_record."+i,acur.cf[i],aold.cf[i]);}
  eq("same_pal_guard",cp.guards,op.guards);eq("audit_same_pal_guard",cap.guards,oap.guards);
  same("retained_pal_conclusion",addition[0],op.result);same("audit_retained_pal_conclusion",auditAddition[0],oap.result);
  same("exact_new_conclusion",addition[1],"columnSum f U 7=17 → columnSum m N 7=3");
  same("audit_new_conclusion",auditAddition[1],addition[1]);
  eq("whole_header_inverse",sig.header.replace(cur.cf[7],old.cf[7]).replace(name,oldName),oldSig.header);
  eq("whole_expanded_audit_inverse",F.audit.replace(acur.cf[7],aold.cf[7]).replaceAll(mod,oldMod).replaceAll(name,oldName),F.parentAudit);
  const fq="P196.Direct196Nongrowth."+mod+"."+name;
  eq("audit_full_application",argsAt(F.audit,fq,24),full24);has("audit_intro",F.audit,"intro "+full24.join(" "));has("audit_axioms",F.audit,"#print axioms "+fq);
  eq("imports",imports(F.source),["P196.Direct196Nongrowth."+oldMod,"P196.Direct196Nongrowth.OlderSmallMatchedEighth","P196.Direct196Nongrowth.GroupThreeOlderMatchedSeventh","P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeSixExclusion"]);
  eq("scope_openings",opens(F.source),opens(F.parentSource));eq("audit_scope_openings",opens(F.audit),opens(F.parentAudit));
  const canonicalHelpers=privateNames(F.parentSource);
  eq("private_helpers",privateNames(F.source),[...canonicalHelpers,"fourth_quadruple","fourth_x_last"]);
  for(const h of canonicalHelpers)eq("literal_private."+h,H.block(F.source,h),H.block(F.parentSource,h));
  for(const h of ["fourth_quadruple","fourth_x_last"])eq("literal_old_table_helper."+h,H.block(F.source,h),H.block(F.earlierSource,h));
  for(const x of ["set_option autoImplicit false","set_option Elab.async false"])has("option."+x,F.source,x);
  ck("no_proof_bypass",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(p));
  eq("parent24_call",argsAt(p,oldMod+"."+oldName,24),full24);
  for(const t of ["refine ⟨hParent.1,?_⟩","intro hr6 hD5 hThird","hParent.2 hr6 hD5 hThird","refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,","intro hM11 hGroup hF6","hExtra hM11 hGroup hF6","refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,","hNine,hRoomF,hSelected,?_⟩","have hExisting := hCut hPal","refine ⟨hExisting,?_⟩","intro hSeventeen"])has("same_witness_construction."+t,p,t);
  const parentPal=op.result,olderImp=X.project(parentPal,[1,1,2]),stopImp=X.project(parentPal,[1,1,1,2]),nineImp=X.project(parentPal,[1,2]);
  same("older_high_guard",im(olderImp,1).guards[0],"14≤columnSum f U 7");
  same("older_M6_projection",X.project(im(olderImp,1).result,[1]),"columnSum m N 6=3");
  same("stop7_projection",X.project(im(stopImp,1).result,[1]),"matchedStop=7");
  same("nine_frame_guard",im(nineImp,1).guards[0],"columnSum f U 7=17");
  const nf=seq(im(nineImp,1).result,"∧",14);
  same("retained_both_M8",nf[5],"columnSum m N 8=6 ∨ columnSum m N 8=15");
  same("retained_Klow9",nf[6],"carry (columnSum k K) 9=0");
  same("retained_Kback9",nf[10],"backCarry (columnSum k K) (N+1) 9=1");
  same("retained_Jback9",nf[11],"backCarry (columnSum j J) (N+1) 9=0");
  for(const t of ["have hOlder := hExisting.1.1.2 hHigh","have hAtSeven : matchedStop=7 := (hExisting.1.1.1.2 hHigh).1","have hNineFrame := hExisting.1.2 hSeventeen","have hN : 14≤N := by omega","have ht : 12≤t := by omega"])has("exact_parent_projection."+t,p,t);
  same("midpoint_available",cur.cf[1],"2*matchedStop≤N");
  eq("literal_canonical_M_K_edges",proofSpan(p,"  have hKStep :","  have hCBack8Bit :"),proofSpan(donor,"  have hKStep :","  have hCStep :"));
  eq("literal_high_row_selection",proofSpan(p,"  have hCBack8Bit :","  obtain ⟨hKSeven"),proofSpan(donor,"  have hCBack8Bit :","  obtain ⟨hKSeven"));
  eq("literal_same_phase_matching",proofSpan(p,"  have hPhaseZero :","  have hEarlier :="),proofSpan(donor,"  have hPhaseZero :","  have hMKBelow :"));
  const eName="actual196_older_third_group3_f6_three_twelve";
  eq("earlier24_call",argsAt(p,"ActualElevenOlderThirdGroupThreeSixExclusion."+eName,24),full24);
  const commonEarlier=proofSpan(p,"  obtain ⟨_hA14","  rcases hPorts with hSmall | hLarge");
  const oldEarlier=proofSpan(donor,"    obtain ⟨_hA14","    rcases hPorts with hSmall | hLarge").replace(/^  /gm,"");
  eq("literal_earlier_same_rows_maps_profiles",commonEarlier,oldEarlier);
  for(const t of ["(orbit 196 (t-8)) m0 m N0 N hm0 hm","(orbit 196 (t-11)) w0 w Q0 Q hWRecord0.1 hw","(hMColumns 6 (by omega)).trans hOlder.1","(hMColumns 1 (by omega)).trans hM11"])has("same_ancestry_alignment."+t,p,t);
  const profileName="older_matched_seventh_profiles",profileSig=H.signature(F.olderProfileSource,profileName);
  const profileArgs=["(columnSum x T)","(columnSum w0 Q0)","(columnSum v0 R0)","(columnSum s0 P0)","(columnSum m0 N0)","T","Q0","hxA","hw0A","hv0A","hs0A","(by omega)","hQT","hXGrow","hWRecord0.2.2.2.1","hVZeroQ","hSZeroQ","(fun i hi => hXW i (by omega))","hWV","hVS","hSM","hGroupOld","hVPrefix","hSPrefix","hM5","hLast","hMSevenOld"];
  const profileApp=application("profile27",p,"GroupThreeOlderMatchedSeventh."+profileName,profileSig,profileArgs);
  const profileM3=im(X.split(profileSig.result,"∧")[0],1),profileTail=seq(profileM3.result,"∧",5),profileCases=seq(profileTail[4],"∨",2);
  same("older_profile_M6guard",profileM3.guards[0],"m 6=3");same("small_profile_M7",X.project(profileCases[0],[1]),"m 7=3");same("large_profile_M7",X.project(profileCases[1],[1]),"m 7=12");
  const largeFields=seq(profileCases[1],"∧",12);
  const expectedLarge=["m 7=12","w 7=6","v 7=12","s 7=5","carry w 8=0","carry v 8=1","carry s 8=0","backCarry w Q 8=0","backCarry v Q 8=1","backCarry s Q 8=1","x 7=3+9*backCarry x P 7","carry x 8=backCarry x P 7"];
  largeFields.forEach((v,i)=>same("full36_large_frame."+i,v,expectedLarge[i]));
  has("small_branch_actual_direction",p,"exact (hMColumns 7 (by omega)).symm.trans hSmall.1");
  has("large_only_branch_contradiction",p,"· apply False.elim");
  const rootName="older_large_matched_nine_frame_impossible",rootSig=H.signature(F.root36Source,rootName);
  const rootArgs=["(columnSum x T)","(columnSum w0 Q0)","(columnSum v0 R0)","(columnSum s0 P0)","(columnSum m N)","(columnSum k K)","(columnSum j J)","T","Q0","hxA","hw0A","hv0A","hs0A","hmQ","hkQ","hjQ","(by omega)","hQT","hXGrow","hWRecord0.2.2.2.1","hVZeroQ","hSZeroQ","hMGrowQ","hKNGQ","(fun i hi => hXW i (by omega))","hWV","hVS","hSMCurrent","hMK9Q","hKJ9Q","⟨hWLow8,hVLow8,hSLow8⟩","⟨hWBack8,hVBack8,hSBack8⟩","hX7","hXLow8","hM8Cases","hNinthQ"];
  const rootApp=application("root36_exact",p,"OlderSmallMatchedEighth."+rootName,rootSig,rootArgs);same("root36_False",rootSig.result,"False");
  for(const t of ["have hQ0N : Q0=N := hQ0N0.trans hN0","have hmQ : Admissible Q0 (columnSum m N)","have hkQ : Admissible (Q0+1) (columnSum k K)","have hjQ : Admissible (Q0+1) (columnSum j J)","have hMGrowQ : carry (columnSum m N) Q0=1","have hKNGQ : carry (columnSum k K) (Q0+1)=0","exact (hSM i hi).trans (hMColumns i (by omega))","exact hMK 9 (by omega)","exact hKJ 9 (by omega)","exact ⟨hKLow9,hKBack9,hJBack9⟩"])has("exact_width_and_map_transport."+t,p,t);
  const newBlock=proofSpan(p,"    have hQ0N :","    exact OlderSmallMatchedEighth.");
  eq("same_Q_to_N_rewrites",(newBlock.match(/rw \[hQ0N\]/g)||[]).length,8);
  ck("room_from_existing_X",12>9,{oldT_lower:12,required:"9<T"});
  ck("ninth_from_same_room",9<14+1,{N_lower:14,KJ_width:"N+1"});
  eq("no_new_witness_selection",(p.match(/Classical\.choose|choose_spec/g)||[]).length,0);
  findings.push(
    {id:"scope",text:"Only the new actual24 composition is independently checked. The846 parent and460 generic36 source reviews are reused without execution; all candidates remain uncompiled."},
    {id:"domain_inverse",text:"All24 original binders and all original output fields are literal. The new public header and complete universal imported audit invert exactly to847a."},
    {id:"same_witnesses",text:"The eight existential witnesses and same matchedStop remain. Outer r6/currentD5/third-prefix and inner M1/W/F5 guards are unchanged."},
    {id:"guard_scope",text:"The new M7=3 consequence is only under the existing future palindrome and F7=17 implication. No extra public time, room, carry, selected-frame or tail premise is introduced."},
    {id:"projections",text:"The exact nested parent projections supply same stop7, M6=3, both M8=6/15, lower K9=0 and reflected K/J9=1/0."},
    {id:"canonical_edges",text:"The M-to-K and K-to-J adjacent constructions are literal reviewed spans. Existing width/time bounds derive all truncated-time identities and growth bits internally."},
    {id:"phase",text:"The literal high-row/phase3 proof yields the same matched M7=3+9*backM7, preserving the current candidate before the new branch exclusion."},
    {id:"earlier_rows",text:"The earlier canonical M0/W0 alignment, nongrowing S/V/W records, width rewrites, prefix projections and full27 application are literal reviewed spans apart from indentation."},
    {id:"small_branch",text:"The older small branch yields M0_7=3; canonical column equality is used in the correct reverse direction to obtain current M7=3."},
    {id:"large_branch",text:"The older large M7=12 branch supplies lower WVS8=010, reflected8=011, X7=3+9*backX7 and the matched X low carry. These are the exact reviewed full36 hypotheses."},
    {id:"same_actual_join",text:"Q0=N0=N is derived. The old S-to-M0 map composes pointwise with canonical M0-to-current-M equality; the current M/K/J admissibility, clocks and ninth maps are transported by this width equality."},
    {id:"full36",text:"All36 arguments are applied explicitly. Existing T>=12 supplies9<T, both current M8 alternatives are retained, and the same ninth carry triple contradicts only the older large branch."},
    {id:"audit_visibility",text:"All seven private helper copies are local and exact; public imports are explicit. The imported audit applies all24 arguments and requests the qualified endpoint's axioms."},
    {id:"preservation",text:"No candidate source or audit changes, native/host calls, provider-original intake, ref mutation, author producer or old graph/census replay occurred."}
  );
  return {schema:"p196-independent-seventeen-small-phase-actual24-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",counts:{checks:checks.length,findings:findings.length},inputs:PINNED_INPUTS,complete_public_header:sig.header,complete_literal_audit:F.audit,complete_new_proof:p,binders:bs,new_conclusion:addition[1],whole_parent_header_inverse:true,whole_parent_audit_inverse:true,applications:{older27:profileApp,reviewed36:rootApp},same_parent_projections:{older:olderImp,stop:stopImp,nine:nineImp},large_frame:largeFields,checks,findings,reviewer_history:I.reviewer_history,performed:I.scope,qualification:I.qualification};
}
