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
    "bytes": 145608,
    "sha256": "21a0a75338f03d03e10121b36be60fe7bbfc8adcb087bd772fa740d45dd274e7",
    "git_blob": "39062c45fe80b33bf19a0ea041d6a789c28f6406"
  },
  "audit": {
    "bytes": 179484,
    "sha256": "9c3cd5eff70cf7e41d49bc6ba0b387c0ce6c4384f62739cca7635dcf4d02d338",
    "git_blob": "037d5824cb3e40133390365430e6143b7cdb58b0"
  },
  "endpoints": {
    "bytes": 327068,
    "sha256": "29127420b3cc173d18a7114adc6e7a2881117dda6e2083147fcd37471b923180",
    "git_blob": "400f2d43623c15acf4a21983d47c40658a2f659d"
  },
  "delta": {
    "bytes": 23463,
    "sha256": "e8fc6a935342a718b9d4dc6372fec8090916a3da39452a1600951e2f3776142a",
    "git_blob": "79dd95861f1c2e62620bf6aceffabe99d4f55d95"
  },
  "note": {
    "bytes": 980,
    "sha256": "bb5c9a076eed383930079e6a03350750e5b0d77f2d6b277400c5fb0efb879ca7",
    "git_blob": "49bf2b36a031c1790c2792ffa12f578363caf030"
  },
  "history": {
    "bytes": 2570,
    "sha256": "ac76ded37e0cba2a1c4ba20d3343072c62a4745011a3102ccd5ccb93fabb580b",
    "git_blob": "65b105b5a172c316a5cb55dd0ba0400b84f3af2e"
  },
  "packet": {
    "bytes": 8741,
    "sha256": "50522af5a1651b285dd44fab2455d92403ab63c49186ed8d88c48a58a5f45948",
    "git_blob": "f5919353f6c3595e1929322d6cc195dd81e1d70c"
  },
  "authorReproduction": {
    "bytes": 6964,
    "sha256": "70011e89f3ba766a13ea484d4122db7354d56f638a2f0c61c0563bd2795fb320",
    "git_blob": "da340d2fdc078802d7f8bdb88fd4d5bd2c00a978"
  },
  "parentSource": {
    "bytes": 152047,
    "sha256": "e9bed1ea4d9de1371606696f42ffe4873b70c1a5afdf8dc8ad60b01c153eed2d",
    "git_blob": "81866591d0246be80f07cb75f779c91c39e1ab3e"
  },
  "parentAudit": {
    "bytes": 179387,
    "sha256": "63dfb7a2d7d6e82dcb23243354f477d494526384bc17d2c6d0af062ed7c2255b",
    "git_blob": "91cd2066698eae8f93a6aee6c3f9c4e3fc00a2cf"
  },
  "parentPacket": {
    "bytes": 7567,
    "sha256": "93cfbdcbec65d24a759cf3dfe463a30be93fe03ed34427887e706a0b89d6c13b",
    "git_blob": "7576e122f2c2b81e25c9bc671f548a7335588ff1"
  },
  "coreSource": {
    "bytes": 10089,
    "sha256": "f074d591f73cd720050a0c44e67655441e9011b97a4738cead7149116cac7e73",
    "git_blob": "4c5f00e2ece5bd95b7417cf237489211bb7ebcff"
  },
  "coreAudit": {
    "bytes": 2294,
    "sha256": "c6537a4a5f9e29b3a1d4a6fc50d1ddfa6a22feaa1926d4401d2f4d25332d36c2",
    "git_blob": "572085e39c64295d666eb4b8df7c03f68a69bea2"
  },
  "coreMetadata": {
    "bytes": 6216,
    "sha256": "a76927aeef005956c6221828765cfd9b80b4f56e59df3f881590bbb8847f6e51",
    "git_blob": "06d10db8d23dc4ae0648978f82b11c9d5ea0b9a9"
  },
  "foundationSource": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "prefixSource": {
    "bytes": 11637,
    "sha256": "16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da",
    "git_blob": "bddb63494cb05566e4013ecc37bb0ad00c35c7d6"
  },
  "parentReview": {
    "bytes": 377010,
    "sha256": "610d363f9ff272a15a713a887e2028030f8a7c4ff63f8aa68f740cfc0efbf712",
    "git_blob": "6251187c8b8aefa783f14057809c011ada904fb9"
  },
  "parentReviewReproduction": {
    "bytes": 3168,
    "sha256": "3e3dc18c86345251d4d5b08c14c83eba59f68289999f4aae670ba6c85bc68930",
    "git_blob": "c6c119e19d6f9ad2db47e8f90087f9fed0970074"
  },
  "coreReview": {
    "bytes": 44748,
    "sha256": "2c82e26b5c2a6a21955ea7384eb029e9b6e85c0583495a7f75c691b8863e76bf",
    "git_blob": "1106e48bf33355678b49a6c2cf3101ce728547ef"
  },
  "coreReviewReproduction": {
    "bytes": 3411,
    "sha256": "eb815167384c2840a5f83d1ff1fb85cf2854454303c7ee54940c2e8a9c487a7f",
    "git_blob": "f86d2e884dcc60e93d7a597ed8077f7cda32a39c"
  },
  "middleAuditFinding": {
    "bytes": 4956,
    "sha256": "7ddaa9b6b4ca24dffe216bebe7d0e9eff56c6378198cb3cc70adb01eb59e9f49",
    "git_blob": "fbeacf3c412bdad95c8573d7192c0a60aebacc83"
  }
};

function reviewShortMatchedStop(I) {
  const checks=[],findings=[];
  const norm=s=>s.replace(/\s+/g,"");
  const evidence=v=>typeof v==="string"&&v.length>400?{pin:U.pin(v)}:v;
  function check(name,pass,detail={}){checks.push({name,pass:!!pass,detail});if(!pass)throw Error(JSON.stringify({name,detail}));}
  function eq(name,a,b){check(name,JSON.stringify(a)===JSON.stringify(b),{actual:evidence(a),expected:evidence(b)});}
  function same(name,a,b){check(name,norm(a)===norm(b),{actual:U.pin(a),expected:U.pin(b),comparison:"whitespace-only"});}
  function exactPin(name,raw,pin){eq(name,U.pin(raw),pin);}
  function splitFields(s,count){const a=[];for(let i=0;i<count-1;i++){const p=X.split(s,"∧");a.push(X.strip(p[0]));s=p[1];}a.push(X.strip(s));return a;}
  function peelArrows(s,count){const guards=[];for(let i=0;i<count;i++){const p=X.split(s,"→");guards.push(X.strip(p[0]));s=p[1];}return {guards,body:X.strip(s)};}
  function exists(s){s=X.strip(s);if(!s.startsWith("∃"))throw Error("Expected existential");const p=X.split(s.slice(1),",");return{binders:p[0],body:p[1]};}
  function audit(a,name){
    const marker="example : ∀",p=a.indexOf(marker),e=a.lastIndexOf(" := @");
    if(p<0||e<p)throw Error("Universal term-style audit missing");
    const q=X.split(a.slice(p+marker.length,e),",");
    const sig=H.signature("theorem "+name+" "+q[0]+" : "+q[1]+" := by\n",name);
    return {...sig,universalType:a.slice(p+"example : ".length,e).trim(),proof:a.slice(e+4).split("\n")[0].trim(),universal:true};
  }
  const F=I.files;
  eq("input schema",I.schema,"p196-independent-short-matched-stop-inputs-v1");
  eq("source-only input status",I.status,"SOURCE_ONLY_UNCOMPILED");
  eq("complete input file inventory",Object.keys(F).sort(),Object.keys(EXPECTED).sort());
  for(const k of Object.keys(EXPECTED).sort()){exactPin("immutable "+k,F[k].raw,EXPECTED[k]);eq("declared pin "+k,F[k].pin,EXPECTED[k]);}
  const src=F.source.raw,au=F.audit.raw,ps=F.parentSource.raw,pa=F.parentAudit.raw;
  const meta=JSON.parse(F.endpoints.raw),delta=JSON.parse(F.delta.raw),packet=JSON.parse(F.packet.raw);
  const name="actual196_older_third_palindrome_matched_stop_lt_thirteen";
  const parentName="actual196_older_third_selected_exit_ports";
  const module="P196.Direct196Nongrowth.ActualElevenOlderThirdShortMatchedStop";
  const fullName=module+"."+name;
  const sig=H.signature(src,name),old=H.signature(ps,parentName),asig=audit(au,name),aold=audit(pa,parentName);
  const sb=H.binders(sig.header,name),ob=H.binders(old.header,parentName),ab=H.binders(asig.header,name);
  eq("exact original caller binder text",sig.binders,old.binders);
  eq("all 24 original named binder types",sb,ob);
  eq("literal audit caller binder types",ab,sb);
  eq("original complete arity",sb.length,24);
  eq("fixed original binder inventory",sb.map(x=>x.name),["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"]);
  eq("public theorem inventory",[...src.matchAll(/^theorem ([A-Za-z0-9_']+)/gm)].map(x=>x[1]),[name]);
  check("no new private helper reliance",!/^private /m.test(src));
  eq("direct imports",[...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.ActualElevenOlderThirdSelectedExitPorts","P196.Direct196Nongrowth.GroupThreeLongNineExclusion"]);
  eq("audit imports only candidate",[...au.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[module]);
  for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]){check("source option "+option,src.includes(option));check("audit option "+option,au.includes(option));}
  const opens=s=>[...s.matchAll(/^open (.+)$/gm)].map(x=>x[1]);
  eq("source inherited lexical opens",opens(src),opens(ps));
  eq("audit complete lexical opens",opens(au),opens(src));
  check("backCarry lexical namespace present",opens(src).some(x=>x.split(/\s+/).includes("DecimalZeroGap")));
  check("no admitted or native-decision proof",!/\b(sorry|admit|native_decide|unsafe)\b/.test(src));
  eq("single complete audit example",(au.match(/^example\b/gm)||[]).length,1);
  eq("universal audit proof is whole function",asig.proof,"@"+fullName);
  check("audit has no already-bound example parameters",au.includes("example : ∀"));
  eq("source axiom request",[...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[name]);
  eq("audit axiom request",[...au.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[fullName]);
  eq("metadata module",meta.module,module);
  eq("metadata full endpoints",meta.full_endpoints,1);
  eq("metadata arities",meta.arguments,[24]);
  eq("metadata endpoint name",meta.endpoints[0].name,name);
  eq("metadata endpoint full name",meta.endpoints[0].fully_qualified_name,fullName);
  eq("metadata binder names",meta.endpoints[0].argument_names,sb.map(x=>x.name));
  same("complete source type recorded",meta.endpoints[0].complete_type,"∀ "+sig.binders.trim()+",\n"+sig.result);
  same("complete imported audit type recorded",meta.endpoints[0].complete_imported_audit_type,"∀ "+asig.binders.trim()+",\n"+asig.result);
  eq("metadata source pin",meta.source,F.source.pin);
  eq("metadata audit pin",meta.audit,F.audit.pin);
  eq("metadata parent source pin",meta.retained_parent_source,F.parentSource.pin);
  eq("metadata parent audit pin",meta.retained_parent_audit,F.parentAudit.pin);
  eq("metadata full15 source pin",meta.supplier_full15,F.coreSource.pin);
  for(const k of ["source","audit","endpoints","delta","note","history"]){const f=packet.files.find(x=>x.key===k);check("packet member "+k,!!f);eq("packet exact pin "+k,f.pin,F[k].pin);check("packet publication qualification "+k,f.genuine_created===true&&f.whole_readback===true);}
  function inverse(label,beforeResult,afterResult,edit){
    eq(label+" old span",beforeResult.slice(edit.start,edit.end),edit.before);
    eq(label+" unique old occurrence",beforeResult.split(edit.before).length-1,1);
    eq(label+" exact forward",beforeResult.slice(0,edit.start)+edit.after+beforeResult.slice(edit.end),afterResult);
    eq(label+" exact inverse",afterResult.slice(0,edit.start)+edit.before+afterResult.slice(edit.start+edit.after.length),beforeResult);
    eq(label+" added conjunction",edit.after,"("+edit.before+" ∧\n          (Palindrome (orbit 196 (t+7)) → matchedStop < 13))");
  }
  inverse("source full parent",old.result,sig.result,delta.source_type_edit);
  inverse("literal expanded audit full parent",aold.universalType,asig.universalType,delta.audit_type_edit);
  eq("source and audit selected implication",delta.source_type_edit.before,delta.audit_type_edit.before);
  eq("source and audit addition",delta.source_type_edit.after,delta.audit_type_edit.after);
  eq("full old source-result pin",U.pin(old.result),delta.original_source_result);
  eq("full new source-result pin",U.pin(sig.result),delta.new_source_result);
  eq("additional public premise list",delta.premise_additions,[]);
  eq("exact result growth bytes",U.pin(sig.result).bytes-U.pin(old.result).bytes,68);
  const first=X.split(sig.result,"∧"),priorFirst=X.split(old.result,"∧");
  eq("entire prior first conjunct literal",first[0],priorFirst[0]);
  const outer=peelArrows(first[1],3),priorOuter=peelArrows(priorFirst[1],3);
  eq("all old outer guards literal",outer.guards,priorOuter.guards);
  same("r6 remains conclusion-side",outer.guards[0],"r = 6");
  same("D5 remains conclusion-side",outer.guards[1],"columnSum d L 5 = 14");
  same("third-prefix remains conclusion-side",outer.guards[2],"wordPrefix (columnSum c C) 5 = [4,14,2,16,8]");
  const ex=exists(outer.body),oldex=exists(priorOuter.body);
  eq("SAME existential row binders",ex.binders,oldex.binders);
  same("exact existential rows and widths",ex.binders,"(j k m w : Nat → Nat) (J K N Q : Nat)");
  const rows=splitFields(ex.body,12),oldrows=splitFields(oldex.body,12);
  for(let i=0;i<11;i++)eq("retained row/frame field "+(i+1),rows[i],oldrows[i]);
  const expectedRows=["Canonical (orbit 196 (t-6)) j J","Canonical (orbit 196 (t-7)) k K","Canonical (orbit 196 (t-8)) m N","Canonical (orbit 196 (t-11)) w Q","J=N+1","K=N+1","C=N+1","B=N+1","U=N+1","L=N+4","wordPrefix (columnSum f U) 5 = [18,16,13,5,17]"];
  for(let i=0;i<11;i++)same("exact row field meaning "+(i+1),rows[i],expectedRows[i]);
  const inner=peelArrows(rows[11],3),oldinner=peelArrows(oldrows[11],3);
  eq("all old inner guards literal",inner.guards,oldinner.guards);
  same("M nongrowing group remains",inner.guards[0],"columnSum m N 1 = 11");
  same("same group3 W row remains",inner.guards[1],"wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14]");
  same("F6 coefficient guard remains",inner.guards[2],"columnSum f U 5 = 6");
  const stop=exists(inner.body),oldstop=exists(oldinner.body);
  eq("SAME matched-stop binder",stop.binders,oldstop.binders);
  same("matchedStop is the only new-bound stop",stop.binders,"matchedStop");
  const fields=splitFields(stop.body,7),oldfields=splitFields(oldstop.body,7);
  for(let i=0;i<6;i++)eq("unchanged existing stop field "+(i+1),fields[i],oldfields[i]);
  same("retained midpoint bound",fields[1],"2 * matchedStop ≤ N");
  same("retained F admissibility",fields[2],"Admissible U (columnSum f U)");
  same("retained actual six coefficients",fields[3],"[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5]=[18,16,13,5,17,6]");
  same("retained earlier-nine interval",fields[4],"∀ i, 6 ≤ i → i < matchedStop → columnSum f U i = 9");
  same("retained strict F room",fields[5],"2 * matchedStop < U");
  const last=X.split(fields[6],"∧");
  eq("whole prior selected-run implication retained",X.strip(last[0]),X.strip(oldfields[6]));
  same("new implication independent of selected-run antecedent",X.strip(last[1]),"Palindrome (orbit 196 (t+7)) → matchedStop < 13");
  const selected=peelArrows(last[0],1);
  same("old high-cut guard remains only on old implication",selected.guards[0],"13 ≤ matchedStop");
  check("selected-run requirement is not in new implication",!/\b(FullProfiledRun|runWidth|terminal|start)\b/.test(last[1]));
  const allBody=H.block(src,name),proof=allBody.slice(sig.header.length).replace(/^:=\s*by\s*/,"");
  const parentArgs="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent";
  same("exact full24 parent application",/ActualElevenOlderThirdSelectedExitPorts\.actual196_older_third_selected_exit_ports([\s\S]*?)\n  refine/.exec(proof)[1],parentArgs);
  check("old top-level first record passed directly",proof.includes("refine ⟨hParent.1, ?_⟩"));
  check("original rows obtained from original three guards",/hParent\.2 hr6 hD5 hThird/.test(proof));
  const rowProofNames="j,k,m,w,J,K,N,Q,hj,hk,hm,hw,hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix";
  const obtains=[...proof.matchAll(/obtain ⟨([\s\S]*?)⟩/g)].map(x=>x[1].split(",").map(z=>z.trim()));
  eq("parent canonical tuple unpacking",obtains[0],(rowProofNames+",hExtra").split(","));
  const refines=[...proof.matchAll(/refine ⟨([\s\S]*?)⟩/g)].map(x=>x[1].split(",").map(z=>z.trim()));
  eq("SAME canonical tuple repacked",refines[1],(rowProofNames+",?_").split(","));
  eq("SAME stop unpacking",obtains[1],["matchedStop","hRich","hMid","hAdmF","hPrefixSix","hNine","hRoomF","hSelected"]);
  eq("SAME stop repacked with one appended field",refines[2],["matchedStop","hRich","hMid","hAdmF","hPrefixSix","hNine","hRoomF","hSelected","?_"]);
  check("same inner guards applied",proof.includes("hExtra hM11 hGroup hF6"));
  check("new palindrome premise introduced locally",proof.includes("  intro hPal"));
  const coreName="actual_precenter_six_palindrome_cut_lt_thirteen",coreSig=H.signature(F.coreSource.raw,coreName);
  const coreBinders=H.binders(coreSig.header,coreName);
  eq("exact supplier arity",coreBinders.length,15);
  const finalMatch=/exact GroupThreeLongNineExclusion\.actual_precenter_six_palindrome_cut_lt_thirteen\s+([\s\S]*)$/.exec(proof);
  check("full15 public supplier application exists",!!finalMatch);
  const args=H.words(finalMatch[1]);
  eq("all 15 arguments explicitly applied",args,["t","U","matchedStop","f","ht","hf","hRoomF","h0.1","h1.1","h2.1","h3.1","h4.1","h5.1","hNine","hPal"]);
  const replacements=Object.fromEntries(coreBinders.map((x,i)=>[x.name,args[i]]));
  const typedArguments=coreBinders.map((b,i)=>({parameter:b.name,argument:args[i],expected_type:X.subst(b.type,replacements)}));
  const knownTypes=["Nat","Nat","Nat","Nat → Nat","3 ≤ t","Canonical (orbit 196 (t-3)) f U","2 * matchedStop < U",
    "columnSum f U 0 = 18","columnSum f U 1 = 16","columnSum f U 2 = 13","columnSum f U 3 = 5","columnSum f U 4 = 17","columnSum f U 5 = 6",
    "∀ i, 6 ≤ i → i < matchedStop → columnSum f U i = 9","Palindrome (orbit 196 (t+7))"];
  for(let i=0;i<15;i++)same("supplier argument type "+(i+1),typedArguments[i].expected_type,knownTypes[i]);
  same("supplier conclusion is the identical stop bound",X.subst(coreSig.result,replacements),"matchedStop < 13");
  check("supplier declaration is public",/^theorem actual_precenter_six_palindrome_cut_lt_thirteen\b/m.test(F.coreSource.raw));
  check("no selected-frame prerequisite in full15 domain",!/\b(FullProfiledRun|SelectedFrame|terminal|start)\b/.test(coreSig.binders));
  for(let i=0;i<6;i++)check("List.cons.inj scalar coefficient "+i,proof.includes("have h"+i+" := List.cons.inj "+(i===0?"hPrefixSix":"h"+(i-1)+".2")));
  const widthSig=H.signature(F.foundationSource.raw,"numeric196_width_bounds");
  same("accepted width upper theorem type",widthSig.result,"∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧ K+11 ≤ 4*W ∧ 2*W ≤ K+7");
  const agreeSig=H.signature(F.prefixSource.raw,"canonical_columns_agree");
  same("accepted canonical agreement full type",agreeSig.result,"L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i");
  check("width theorem public",/^theorem numeric196_width_bounds\b/m.test(F.foundationSource.raw));
  check("agreement theorem public",/^theorem canonical_columns_agree\b/m.test(F.prefixSource.raw));
  check("no replacement canonical F witness",!/\bobtain[^\n]*⟨[^⟩]*f[, ]/.test(proof));
  check("width theorem called at SAME actual current time",proof.includes("DecimalWidthGrowth.numeric196_width_bounds t"));
  check("current canonical row compared at SAME time",norm(proof).includes(norm("(DecimalPrefixObstruction.canonical_columns_agree (orbit 196 t) d z L Z hd hz).1")));
  eq("canonical width bound tuple",obtains[2],["z","Z","hz","_hLower","hUpper"]);
  check("exact local width equality",proof.includes("have hLZ : L = Z :="));
  check("local time obligation and omega use",proof.includes("have ht : 3 ≤ t := by omega"));
  const timeCertificate={given_current_width_lower:6,given_upper_factor:2,given_upper_constant:7,derived_time_lower:2*6-7,required_time_lower:3};
  eq("analytic time consequence",timeCertificate.derived_time_lower,5);
  check("derived time implies required bound",timeCertificate.derived_time_lower>=timeCertificate.required_time_lower);
  const peer=JSON.parse(F.parentReview.raw),corePeer=JSON.parse(F.coreReview.raw);
  eq("parent review reused without execution",peer.checks_passed,132);eq("parent findings",peer.findings_count,18);
  eq("parent review source identity",peer.candidate.source,F.parentSource.pin);eq("parent review audit identity",peer.candidate.audit,F.parentAudit.pin);
  eq("core review reused without execution",corePeer.checks_passed,176);eq("core findings",corePeer.findings_count,19);
  eq("core review source identity",corePeer.candidate.source,F.coreSource.pin);eq("core review audit identity",corePeer.candidate.audit,F.coreAudit.pin);
  const depFinding=JSON.parse(F.middleAuditFinding.raw);
  eq("late supplier audit defect is preserved",depFinding.audit.git_blob,"92c8ab1356b6df69f62d01e7393f611baca74b0b");
  eq("late defect leaves supplier source unchanged",depFinding.source.git_blob,"46997f0f7052991432dcf40dd6ef9d88623c2eb7");
  check("dependency admission not inferred",I.scope.dependency_qualification.includes("No native readiness"));
  findings.push(
    {topic:"Original interface",result:"All 24 public binder texts and types are unchanged; no late-time, selected-frame, cut, shape, carry or room hypothesis is added."},
    {topic:"Whole parent preservation",result:"Both full source result and fully expanded imported-audit result have exact forward and inverse edits. The former selected-run implication is retained literally."},
    {topic:"Guard placement",result:"The new palindrome implication is a sibling of the old high-cut/FullProfiledRun implication. It remains under the original r=6, D5=14, third-family, M1=11, group3 and F5=6 conclusion guards."},
    {topic:"Canonical rows",result:"The original j/k/m/w and J/K/N/Q existential tuple is unpacked and repacked without rechoice. All four canonical times and six width equalities remain exact."},
    {topic:"SAME stop",result:"The original matchedStop, rich record, midpoint bound, F admissibility, prefix, earlier-nine interval, strict room and selected-run record are retained. Only the final palindrome bound is added."},
    {topic:"Full15 application",result:"The public supplier receives all 15 explicit arguments, with U and matchedStop substituted for its W and cut. Every premise comes from original caller or retained stop data, except the locally proved time bound and locally introduced palindrome."},
    {topic:"Coefficient projections",result:"Six successive List.cons.inj projections expose exactly [18,16,13,5,17,6] on the SAME original f/U."},
    {topic:"Internal time",result:"Canonical width agreement yields L=Z. The accepted numeric upper bound 2*Z≤t+7 and original L≥6 imply t≥5, hence the supplier requirement t≥3."},
    {topic:"Visibility",result:"Only public parent, public full15 supplier, public numeric width theorem, public canonical agreement and standard List.cons.inj are called. No imported private helper is referenced."},
    {topic:"Audit invocation",result:"The candidate audit states the full ∀-quantified 24-input type and its proof term is the unapplied full theorem constant. This is the correct function-level form; the separately recorded explicit-binder middle-audit defect is not repeated here."},
    {topic:"Literal audit",result:"The complete imported audit preserves all existing parent expansions and applies precisely the same 68-byte result strengthening as the source."},
    {topic:"Reused authority",result:"Parent132+18 and core176+19 are hash-bound without executing their checkers, author builders, retained tables or scalar classifications."},
    {topic:"Dependency qualification",result:"The later finding fbeacf3c records missing eight explicit arguments in historical middle audit92c8. Source46997 is unchanged. Earlier302 audit-application coverage is insufficient; no corrected audit or native readiness is asserted by this review."},
    {topic:"Scope",result:"This is a conditional source/API composition review. It neither proves an unconditional actual196 obstruction nor establishes compiled/native acceptance."},
    {topic:"Operations",result:"Pure DATA inspection only; no native, host, graph/census, author-builder, old-suite, provider-original, activation or ref operation."}
  );
  const result={
    schema:"p196-independent-actual-short-matched-stop-review-v1",status:"PASS_SOURCE_API_COMPOSITION_ONLY",
    checks_passed:checks.length,findings_count:findings.length,
    candidate:{source:F.source.pin,audit:F.audit.pin,endpoints:F.endpoints.pin,packet:F.packet.pin},
    checks,findings,complete_public_header:sig.header,complete_literal_audit:au,
    original24_domain:sb,source_result_delta:{old:U.pin(old.result),current:U.pin(sig.result),exact_added_bytes:68,edit:delta.source_type_edit},
    audit_result_delta:{offset_basis:"complete universal type",old:U.pin(aold.universalType),current:U.pin(asig.universalType),edit:delta.audit_type_edit},
    canonical_tuple:{binders:ex.binders,fields:rows.slice(0,11),outer_guards:outer.guards,inner_guards:inner.guards},
    same_stop:{binder:stop.binders,old_selected_implication_pin:U.pin(oldfields[6]),new_implication:X.strip(last[1]),retained_fields:oldfields.slice(1,6)},
    full15_application:{supplier_header:coreSig.header,arguments:typedArguments,conclusion:X.subst(coreSig.result,replacements)},
    time_certificate:timeCertificate,reused_reviews:{parent:F.parentReview.pin,core:F.coreReview.pin,replayed:false},
    middle_audit_qualification:{finding:F.middleAuditFinding.pin,current_status:"Historical audit defective; exact successor remains separate; supplier source unchanged."},
    reviewer_history:I.reviewer_history,actions:{native:0,host:0,provider_original:0,ref_mutations:0,author_builders:0,old_review_suites:0,census:0}
  };
  return JSON.stringify(result,null,2)+"\n";
}
