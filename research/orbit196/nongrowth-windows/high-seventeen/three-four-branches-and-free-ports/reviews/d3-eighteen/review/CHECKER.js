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



function e3Parser() {
 const prec={"→":1,"∨":2,"∧":3,"=":4,"≤":4,"<":4,"≥":4,">":4,"≠":4,"+":5,"-":5,"*":6,"/":6,"%":6};
 function parse(text){
  const ts=text.match(/[A-Za-z_][A-Za-z0-9_'.]*|\d+|[()→∨∧=≤<≥>≠+*/%\-]/g)||[];
  const rest=text.replace(/[A-Za-z_][A-Za-z0-9_'.]*|\d+|[()→∨∧=≤<≥>≠+*/%\-]|\s/g,"");
  if(rest)throw Error("Unsupported formula characters "+rest+" in "+text);
  let p=0;
  const starts=x=>x==="("||/^[A-Za-z_0-9]/.test(x||"");
  function atom(){const t=ts[p++];if(t==="("){const a=expr(0);if(ts[p++]!==")")throw Error("Term closing parenthesis "+text);return a;}if(!t||!starts(t))throw Error("Term atom "+String(t)+" in "+text);return /^\d+$/.test(t)?{n:+t}:{v:t};}
  function application(){let a=atom();while(starts(ts[p])){const b=atom();a=a.app?{app:[...a.app,b]}:{app:[a,b]};}return a;}
  function expr(min){let a=application();while(prec[ts[p]]!==undefined&&prec[ts[p]]>=min){const op=ts[p++],level=prec[op];const b=expr(level+(["→","∧","∨"].includes(op)?0:1));a={op,a,b};}return a;}
  const out=expr(0);if(p!==ts.length)throw Error("Unparsed tokens "+ts.slice(p).join(" "));return out;
 }
 function norm(t){
  if(t.app)return{app:t.app.map(norm)};
  if(!t.op)return t;
  const a=norm(t.a),b=norm(t.b),op=t.op;
  if(a.n!==undefined&&b.n!==undefined&&["+","-","*","/","%"].includes(op)){
   if((op==="/"||op==="%")&&!b.n)throw Error("Zero denominator");
   return{n:op==="+"?a.n+b.n:op==="-"?Math.max(0,a.n-b.n):op==="*"?a.n*b.n:op==="/"?Math.floor(a.n/b.n):a.n%b.n};
  }
  if(op==="+"&&b.n===0)return a;
  if(op==="+"&&a.n===0)return b;
  if(op==="*"&&(a.n===0||b.n===0))return{n:0};
  if(op==="*"&&a.n===1)return b;
  if(op==="*"&&b.n===1)return a;
  if(op==="+"&&b.n!==undefined&&a.op==="+"&&a.b.n!==undefined)return norm({op:"+",a:a.a,b:{n:a.b.n+b.n}});
  return{op,a,b};
 }
 function key(t){return JSON.stringify(norm(t));}
 function sub(t,map){if(t.v&&map[t.v])return map[t.v];if(t.app)return norm({app:t.app.map(x=>sub(x,map))});if(t.op)return norm({op:t.op,a:sub(t.a,map),b:sub(t.b,map)});return t;}
 function show(t){if(t.n!==undefined)return String(t.n);if(t.v)return t.v;if(t.app)return "("+t.app.map(show).join(" ")+")";return "("+show(t.a)+" "+t.op+" "+show(t.b)+")";}
 function rewrite(t,from,to){let hits=0;function go(x){if(key(x)===key(from)){hits++;return to;}if(x.app)return norm({app:x.app.map(go)});if(x.op)return norm({op:x.op,a:go(x.a),b:go(x.b)});return x;}return{term:go(t),hits};}
 function project(t,path){for(const i of path){if(t.op!=="∧")throw Error("Nonconjunction projection "+show(t));t=i===1?t.a:t.b;}return t;}
 function chain(t){const a=[];while(t.op==="∧"){a.push(t.a);t=t.b;}a.push(t);return a;}
 return{parse,norm,key,sub,show,rewrite,project,chain};
}


function e3Linear(P) {
 const clean=v=>Object.fromEntries(Object.entries(v).filter(([k,a])=>a!==0).sort(([a],[b])=>a.localeCompare(b)));
 const add=(a,b,m=1)=>{const z={...a};for(const[k,v]of Object.entries(b))z[k]=(z[k]||0)+m*v;return clean(z);};
 const scale=(v,m)=>clean(Object.fromEntries(Object.entries(v).map(([k,a])=>[k,a*m])));
 function lin(t,indexMode){
  t=P.norm(t);
  if(t.n!==undefined)return t.n?{"$constant":t.n}:{};
  if(t.v){
   if(indexMode&&t.v==="i")return{"$index":1,"$constant":indexMode==="room1"?1:2};
   if(indexMode&&t.v==="L")return{"$index":1,"$slack":1,"$constant":3};
   return{[P.key(t)]:1};
  }
  if(t.app)return{[P.key(t)]:1};
  if(t.op==="+")return add(lin(t.a,indexMode),lin(t.b,indexMode));
  if(t.op==="*"){
   if(t.a.n!==undefined)return scale(lin(t.b,indexMode),t.a.n);
   if(t.b.n!==undefined)return scale(lin(t.a,indexMode),t.b.n);
   throw Error("Nonlinear term "+P.show(t));
  }
  if(t.op==="-"){
   if(!indexMode)throw Error("Truncated subtraction outside index proof "+P.show(t));
   const v=add(lin(t.a,indexMode),lin(t.b,indexMode),-1);
   if(Object.values(v).some(x=>x<0))throw Error("Unproved subtraction nonnegativity "+P.show(t));
   return v;
  }
  throw Error("Unsupported affine expression "+P.show(t));
 }
 function relation(t,indexMode){
  if(t.op==="=")return{kind:"eq",vector:add(lin(t.a,indexMode),lin(t.b,indexMode),-1)};
  if(t.op==="≤")return{kind:"ge",vector:add(lin(t.b,indexMode),lin(t.a,indexMode),-1)};
  if(t.op==="≥")return{kind:"ge",vector:add(lin(t.a,indexMode),lin(t.b,indexMode),-1)};
  if(t.op==="<")return{kind:"ge",vector:add(add(lin(t.b,indexMode),lin(t.a,indexMode),-1),{"$constant":-1})};
  if(t.op===">")return{kind:"ge",vector:add(add(lin(t.a,indexMode),lin(t.b,indexMode),-1),{"$constant":-1})};
  throw Error("Not an atomic affine relation "+P.show(t));
 }
 function certificate(goal,terms,resolve){
  const target=relation(goal),used=[];let sum={};
  for(const term of terms){
   const mult=term.mult??1;let r,origin;
   if(term.fact){const f=resolve(term.fact);r=relation(f);origin={fact:term.fact,type:P.show(f)};}
   else if(term.nat){const f=P.parse(term.nat);r={kind:"ge",vector:lin(f)};origin={nat:P.show(f)};}
   else if(term.constant!==undefined){r={kind:"ge",vector:{"$constant":term.constant}};if(term.constant<0)throw Error("Negative constant premise");origin={constant:term.constant};}
   else throw Error("Missing certificate term");
   if(r.kind==="ge"&&mult<0)throw Error("Negative inequality multiplier");
   if(target.kind==="eq"&&r.kind!=="eq"&&mult!==0)throw Error("Inequality used for equality");
   sum=add(sum,r.vector,mult);used.push({...origin,mult,kind:r.kind,vector:r.vector});
  }
  return{ok:JSON.stringify(clean(sum))===JSON.stringify(clean(target.vector)),target,terms:used,sum:clean(sum)};
 }
 function indexCertificate(goal,mode){
  const r=relation(goal,mode),values=Object.values(r.vector);
  return{ok:r.kind==="eq"?values.every(v=>v===0):values.every(v=>v>=0),goal:P.show(goal),mode,
   substitution:mode==="room1"?"i=z+1,L=z+3+w; z,w are arbitrary Nat":"i=z+2,L=z+3+w; z,w are arbitrary Nat",normalized:r};
 }
 return{lin,relation,certificate,indexCertificate};
}


function reviewE3(I) {
 const P=e3Parser(),A=e3Linear(P),E=I.expectations,F=I.files;
 const checks=[],calls=[],projections=[],rewrites=[],certificates=[],proofEvents=[];
 let error=null;
 const compact=x=>typeof x==="string"&&x.length>1200?{pin:U.pin(x),excerpt:x.slice(0,70)+" ... "+x.slice(-70)}:x;
 const sorted=x=>Array.isArray(x)?x.map(sorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x;
 const equal=(a,b)=>JSON.stringify(sorted(a))===JSON.stringify(sorted(b));
 function ck(group,label,actual,expected){const ok=equal(actual,expected);checks.push({group,label,ok,actual:compact(actual),expected:compact(expected)});return ok;}
 function need(group,label,actual,expected){if(!ck(group,label,actual,expected))throw Error(group+": "+label);}
 const same=(a,b)=>P.key(a)===P.key(b);
 function typed(label,actual,expected){need("types",label,P.key(actual),P.key(expected));}
 function termSignature(src,name){
  const marker="theorem "+name,start=src.indexOf(marker),after=start+marker.length,stack=[],C={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
  if(start<0)throw Error("Missing theorem "+name);
  for(let p=after;p<src.length;p++){const c=src[p];if(!stack.length&&src.slice(p,p+2)===":="){end=p;break;}if(!stack.length&&colon<0&&c===":")colon=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Header delimiter "+name);}
  if(colon<0||end<0)throw Error("Incomplete theorem "+name);
  return{header:src.slice(start,end),binders:src.slice(after,colon),result:src.slice(colon+1,end).trim(),type:src.slice(after,end).trim()};
 }
 function publicSig(raw,name,privateName=false){const t=privateName?H.block(raw,name).replace(/^private\s+/,""):H.block(raw,name);const s=termSignature(t,name);return{...s,all:t,params:H.binders(s.header,name),body:t.slice(s.header.length+2).trim().replace(/^by\s*\n/,"")};}
 function parseCall(s){return H.words(s);}
 const helpers={};
 try {
  for(const [name,v] of Object.entries(F)){
   const p=U.pin(v.raw);need("custody",name+" whole bytes",p.bytes,v.pin.bytes);need("custody",name+" SHA256",p.sha256,v.pin.sha256);need("custody",name+" Git",p.git_blob,v.pin.git_blob);
   need("custody",name+" was wholly read",v.custody.whole_read===true,true);
  }
  const S=F.source.raw,T=F.audit.raw;
  need("scope","exact source pin",F.source.pin.git_blob,"52f54155eab80600f899ab4eab71dfd7ed5d0ae8");
  need("scope","exact audit pin",F.audit.pin.git_blob,"6070f257f0a4ae127a7cdd8aae6a1345c1bfbe36");
  need("imports","source imports only Foundation",[...S.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]);
  need("imports","audit imports exact candidate",[...T.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]),[E.module]);
  need("namespace","source opens all three required namespaces",S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap\n"),true);
  need("namespace","audit opens all three required namespaces",T.includes("open DecimalDigits FoldedDecimal DecimalZeroGap\n"),true);
  for(const n of ["DecimalDigits","FoldedDecimal","DecimalZeroGap"])need("namespace","Foundation declares "+n,new RegExp("^namespace "+n+"\\b","m").test(F.foundation.raw),true);
  need("scope","no holes or new axioms",/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(S+"\n"+T),false);
  need("scope","exact two public declarations",[...S.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),E.publics.map(p=>p.name));
  need("scope","exact six private helpers",[...S.matchAll(/^private theorem\s+(\w+)/gm)].map(m=>m[1]),E.helpers);
  need("scope","no numeric-orbit or guard result",/\b(DoubleLowGuard|Palindrome|orbit|False)\b/.test(E.publics.map(e=>publicSig(S,e.name).type).join("\n")),false);
  const peer=JSON.parse(F.donorPeer.raw),priorReport=JSON.parse(F.donorReport.raw),meta=JSON.parse(F.metadata.raw),author=JSON.parse(F.authorReport.raw),authorRepro=JSON.parse(F.authorRepro.raw);
  need("prior","donor source named by independent receipt",peer.sources.future.git_blob,F.donorSource.pin.git_blob);
  need("prior","independent receipt counts",[peer.checks,peer.findings],[616,18]);
  need("prior","independent report matches receipt",[priorReport.checks,priorReport.findings],[616,18]);
  need("prior","saved prior report exact member",peer.files.some(x=>x.git_blob===F.donorReport.pin.git_blob),true);
  need("prior","selected donor is exact namespace-only amendment",F.donorSource.raw.replace("open FoldedDecimal\n","open DecimalDigits FoldedDecimal DecimalZeroGap\n"),F.selectedDonor.raw);
  need("prior","author selected donor pin",meta.helperDonor.git_blob,F.selectedDonor.pin.git_blob);
  need("author-binding","author source/audit unchanged",[author.source.git_blob,author.audit.git_blob],[F.source.pin.git_blob,F.audit.pin.git_blob]);
  need("author-binding","author127/12 retained separately",[author.checks,author.findings],[127,12]);
  need("author-binding","author reproduction names exact report",authorRepro.author.report.git_blob,F.authorReport.pin.git_blob);
  for(const name of E.helpers){
   const current=H.block(S,name),old=H.block(F.donorSource.raw,name),selected=H.block(F.selectedDonor.raw,name);
   need("literal-helper-reuse",name+" equals independently reviewed donor",current,old);
   need("literal-helper-reuse",name+" equals selected corrected donor",current,selected);
   helpers[name]=publicSig(S,name,true);
   need("literal-helper-reuse",name+" entire type matches donor",helpers[name].type,publicSig(F.donorSource.raw,name,true).type);
  }
  const examples=[...T.matchAll(/^example\b/gm)].map(m=>m.index).map((p,i,arr)=>T.slice(p,arr[i+1]??T.length));
  need("audit","complete example count",examples.length,2);
  need("audit","fully qualified axiom queries",[...T.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]),E.publics.map(p=>E.module+"."+p.name));
  need("audit","source axiom queries",[...S.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]),E.publics.map(p=>p.name));
  let totalArguments=0,totalAuditArguments=0;
  for(const [endpointIndex,ep] of E.publics.entries()){
   const sig=publicSig(S,ep.name),bs=sig.params,goal=P.parse(sig.result);
   need("public-api",ep.name+" full arity",bs.length,ep.arity);
   need("public-api",ep.name+" ordered names",bs.map(x=>x.name),ep.binders.map(x=>x[0]));
   for(let j=0;j<bs.length;j++)typed(ep.name+" binder "+bs[j].name,P.parse(bs[j].type),P.parse(ep.binders[j][1]));
   typed(ep.name+" complete result",goal,P.parse(ep.result));
   need("metadata",ep.name+" ordered arguments",meta.endpoints[endpointIndex].arguments,bs.map(x=>x.name));
   need("metadata",ep.name+" arity",meta.endpoints[endpointIndex].arity,ep.arity);
   const auditSig=X.signature(examples[endpointIndex],"",true),auditBs=H.binders(auditSig.header,"example");
   need("audit",ep.name+" same binder names",auditBs.map(x=>x.name),bs.map(x=>x.name));
   for(let j=0;j<bs.length;j++)typed(ep.name+" audit binder "+bs[j].name,P.parse(auditBs[j].type),P.parse(bs[j].type));
   typed(ep.name+" audit full result",P.parse(auditSig.result),goal);
   const application=new RegExp("^  exact "+E.module.replace(/\./g,"\\.")+"\\."+ep.name+" (.+)$","m").exec(examples[endpointIndex]);
   need("audit",ep.name+" explicit imported call",!!application,true);
   const auditArgs=parseCall(application[1]);need("audit",ep.name+" all ordered arguments",auditArgs,bs.map(x=>x.name));totalAuditArguments+=auditArgs.length;
   const env=Object.fromEntries(bs.map(b=>[b.name,P.parse(b.type)])),callNames=[],usedCertificates=new Set();
   function ref(text){
    const m=/^([A-Za-z_][A-Za-z0-9_']*)((?:\.[12])*)$/.exec(text);
    if(!m||!env[m[1]])throw Error("Unknown typed fact "+text+" in "+ep.name);
    const path=m[2]?m[2].slice(1).split(".").map(Number):[],result=P.project(env[m[1]],path);
    if(path.length)projections.push({endpoint:ep.name,reference:text,whole_type:P.show(env[m[1]]),path,type:P.show(result)});
    return result;
   }
   function natTerm(t){
    t=P.norm(t);
    if(t.n!==undefined)return true;
    if(t.v)return !!env[t.v]&&same(env[t.v],P.parse("Nat"));
    if(t.op&&["+","-","*","/","%"].includes(t.op))return natTerm(t.a)&&natTerm(t.b);
    if(t.app){
     const f=t.app[0],args=t.app.slice(1);
     if(f.v&&env[f.v]&&same(env[f.v],P.parse("Nat → Nat")))return args.length===1&&natTerm(args[0]);
     if(f.v&&["carry","backCarry","nextColumns","output"].includes(f.v)){
      const count=["backCarry","nextColumns"].includes(f.v)?3:2;
      return args.length===count&&args[0].v&&env[args[0].v]&&same(env[args[0].v],P.parse("Nat → Nat"))&&args.slice(1).every(natTerm);
     }
    }
    return false;
   }
   function certify(label,target){
    const proof=ep.certificates[label];if(proof===undefined)throw Error("Missing new affine certificate "+ep.name+"/"+label);
    usedCertificates.add(label);
    let c;
    if(proof==="index"){
     typed(ep.name+" index certificate domain "+label,env.hRoom,P.parse(ep.room==="room1"?"0<i ∧ i+1<L":"2≤i ∧ i<L"));
     c=A.indexCertificate(target,ep.room);
    }else{
     for(const t of proof)if(t.nat)need("affine-domain",ep.name+"/"+label+" Nat premise "+t.nat,natTerm(P.parse(t.nat)),true);
     c=A.certificate(target,proof,ref);
    }
    certificates.push({endpoint:ep.name,label,type:P.show(target),...c});
    need("new-universal-certificate",ep.name+"/"+label,c.ok,true);
   }
   function addFact(name,type){if(env[name])throw Error("Local name collision "+name);env[name]=P.norm(type);}
   function runCall(name,lemma,argText){
    if(!helpers[lemma])throw Error("Unreviewed helper "+lemma);
    const h=helpers[lemma],args=parseCall(argText),expect=ep.calls[callNames.length];
    need("calls",ep.name+"/"+name+" ordered exact helper call",[name,lemma,args],expect);
    need("calls",ep.name+"/"+name+" complete arity",args.length,h.params.length);
    const map={},records=[];callNames.push(name);
    for(let j=0;j<args.length;j++){
     const binder=h.params[j],a=args[j],expected=P.sub(P.parse(binder.type),map);let actual,kind;
     if(a==="(by omega)"){certify(name+":"+(j+1),expected);actual=expected;kind="new affine certificate";}
     else if(same(expected,P.parse("Nat"))){need("types",ep.name+"/"+name+" argument "+(j+1)+" Nat",natTerm(P.parse(a)),true);actual=P.parse("Nat");kind="Nat term";}
     else {actual=ref(a);typed(ep.name+"/"+name+" argument "+(j+1),actual,expected);kind="typed existing fact";}
     records.push({index:j+1,parameter:binder.name,argument:a,type:P.show(expected),kind});
     if(same(expected,P.parse("Nat"))||same(expected,P.parse("Nat → Nat")))map[binder.name]=P.parse(a);
    }
    const result=P.sub(P.parse(h.result),map);addFact(name,result);totalArguments+=args.length;
    calls.push({endpoint:ep.name,local:name,helper:lemma,arity:args.length,arguments:records,result:P.show(result)});
   }
   const lines=sig.body.split("\n").map(x=>x.trim()).filter(Boolean);
   let resultClosed=false;
   for(const [lineIndex,line] of lines.entries()){
    let m,kind;
    if((m=/^obtain ⟨([^⟩]+)⟩ := (\w+)$/.exec(line))){
     const names=m[1].split(",").map(x=>x.trim()),parts=P.chain(ref(m[2]));
     need("destructure",ep.name+"/"+m[2]+" complete field count",names.length,parts.length);
     names.forEach((n,j)=>addFact(n,parts[j]));kind="conjunction destructure";
    }else if((m=/^have (\w+) : (.+) := by omega$/.exec(line))){
     const target=P.parse(m[2]);certify(m[1],target);addFact(m[1],target);kind="new universal arithmetic";
    }else if((m=/^have (\w+) : (.+) := by simpa only \[([^\]]+)\] using ([A-Za-z0-9_.']+)$/.exec(line))){
     const target=P.parse(m[2]);let value=ref(m[4]);const facts=m[3].split(",").map(x=>x.trim()),steps=[];
     for(const fact of facts){const eq=ref(fact);need("simpa",ep.name+"/"+m[1]+" equality "+fact,eq.op,"=");const r=P.rewrite(value,eq.a,eq.b);need("simpa",ep.name+"/"+m[1]+" actual rewrite "+fact,r.hits>0,true);steps.push({fact,hits:r.hits});value=r.term;}
     typed(ep.name+"/"+m[1]+" exact rewritten projection",value,target);
     rewrites.push({endpoint:ep.name,kind:"simpa only",name:m[1],using:m[4],steps,result:P.show(value)});addFact(m[1],target);kind="exact projected index normalization";
    }else if((m=/^have (\w+) := (\w+) (.+)$/.exec(line))){
     runCall(m[1],m[2],m[3]);kind="typed helper call";
    }else if((m=/^rw \[([^\]]+)\] at (\w+)$/.exec(line))){
     if(!env[m[2]])throw Error("Unknown rewrite target "+m[2]);
     let value=env[m[2]];const before=P.show(value),steps=[];
     for(const fact of m[1].split(",").map(x=>x.trim())){
      const eq=ref(fact);need("rewrite",ep.name+"/"+m[2]+" equality "+fact,eq.op,"=");
      const r=P.rewrite(value,eq.a,eq.b);need("rewrite",ep.name+"/"+m[2]+" actual occurrence "+fact,r.hits>0,true);
      steps.push({fact,equality:P.show(eq),hits:r.hits});value=r.term;
     }
     env[m[2]]=value;rewrites.push({endpoint:ep.name,kind:"rw",name:m[2],before,steps,result:P.show(value)});kind="checked exact substitutions";
    }else if((m=/^exact ⟨([^⟩]+)⟩$/.exec(line))){
     const args=m[1].split(",").map(x=>x.trim()),parts=P.chain(goal);
     need("result",ep.name+" exact field assembly",args.length,parts.length);
     args.forEach((name,j)=>typed(ep.name+" output field "+(j+1),ref(name),parts[j]));
     need("result",ep.name+" terminal tuple",lineIndex,lines.length-1);resultClosed=true;kind="complete public result assembly";
    }else if(line==="omega"){
     certify("$result",goal);need("result",ep.name+" terminal arithmetic",lineIndex,lines.length-1);resultClosed=true;kind="new previous-output lower bound";
    }else throw Error("Uncovered public proof line "+ep.name+":"+line);
    proofEvents.push({endpoint:ep.name,line:lineIndex+1,source:line,kind});
   }
   need("coverage",ep.name+" every public proof line covered",proofEvents.filter(x=>x.endpoint===ep.name).length,lines.length);
   need("coverage",ep.name+" final result checked",resultClosed,true);
   need("coverage",ep.name+" every expected helper call",callNames,ep.calls.map(x=>x[0]));
   need("coverage",ep.name+" every fresh certificate used",[...usedCertificates].sort(),Object.keys(ep.certificates).sort());
  }
  need("aggregate","new helper calls",calls.length,25);
  need("aggregate","typed helper arguments",totalArguments,148);
  need("aggregate","imported audit arguments",totalAuditArguments,37);
  need("aggregate","no extra guard premise",E.publics.flatMap(x=>x.binders).some(([n,t])=>/guard|DoubleLowGuard/i.test(n+" "+t)),false);
 }catch(e){error={name:e.name,message:e.message};}
 const findings=[
 {id:"exact-scope",detail:"Two generic public declarations retain exactly 27 and10 explicit arguments. All source/audit binder types and complete conclusions are matched."},
 {id:"literal-helpers",detail:"All six private helper declarations are literal copies of the previously reviewed five27 engine; the previous mathematical review is reused, not rerun."},
 {id:"namespaces",detail:"Source and imported audit explicitly open DecimalDigits, FoldedDecimal and DecimalZeroGap; Foundation is the sole source dependency."},
 {id:"room27",detail:"The full27 domain is 0<i and i+1<L, covering previous/current/next nongrowing maps and the current growing map."},
 {id:"typed-applications",detail:"All25 new helper applications are checked at every argument, including every anonymous arithmetic obligation and all148 typed argument positions."},
 {id:"D-transition",detail:"D previous/current/next11/3/18 gives U previous2/current8 and U next=16+the actual after-D reflected bit. The bit remains free in0..1."},
 {id:"U-transition",detail:"U previous2/current8/next16..17 gives R previous4/current17 and R next12..15, preserving the actual free after-U reflected bit."},
 {id:"R-transition",detail:"The explicitly supplied previous lowerR=1 is retained; it gives Qprevious10, while Rcurrent17 gives Qcurrent15."},
 {id:"S-current",detail:"The SAME current Q-growing map with Qprevious10 and Qcurrent15 yields Scurrent7. No impossibility follows from7 in this supplier."},
 {id:"previous-domain",detail:"The full10 domain explicitly requires2≤i and i<L. Its antecedents are Q(i-1)=10 and17≤Q(i-2), with the growing map at(i-1)."},
 {id:"index-correctness",detail:"All truncated-subtraction identities are certified under the exact room premise by arbitrary nonnegative slack variables. There is no numeric index substitution or off-by-one shift."},
 {id:"S-previous",detail:"The previous growing equation becomes S(i-1)+20=Q(i-2)+12. Combined withQ(i-2)≥17 it yieldsS(i-1)≥9, not a claim aboutScurrent."},
 {id:"fresh-affine-only",detail:"Every new public arithmetic obligation has an exact universal affine or index certificate; no enumeration, search, author checker, or old suite runs."},
 {id:"rewrites",detail:"Every rw fact, projected carry port and simpa-only index conversion is type-checked against the current symbolic environment; all public proof lines are covered."},
 {id:"audit",detail:"Both complete imported examples apply every argument in order and include both fully qualified axiom queries. No native axiom output is asserted."},
 {id:"qualification",detail:"This is source/API/mathematical review only; Lean compilation and actual24 guard joins remain separate. Historical d72c470/20 and its pending D4 proof repair are not promoted."}
 ];
 return{
 schema:"p196-e3-independent-source-review-report-v1",reviewer:"Verification387",
 status:error||checks.some(x=>!x.ok)?"FAIL_SOURCE_REVIEW":"PASS_SOURCE_ONLY_UNCOMPILED",
 source:F.source.pin,audit:F.audit.pin,public_arities:[27,10],full_audit_arguments:37,
 checks:checks.length,findings:findings.length,typed_calls:calls.length,typed_arguments:calls.reduce((n,c)=>n+c.arity,0),
 projection_uses:projections.length,new_certificates:certificates.length,
 affine_certificates:certificates.filter(c=>c.terms).length,index_certificates:certificates.filter(c=>c.mode).length,
 check_results:checks,findings_detail:findings,calls,projections,rewrites,certificates,proof_events:proofEvents,error,
 reused:{helper_source:F.donorSource.pin,selected_namespace_successor:F.selectedDonor.pin,independent_peer:F.donorPeer.pin,independent_report:F.donorReport.pin},
 source_corrections:0,audit_corrections:0,
 activity:{native:0,host:0,old_suite_replay:0,author_builder:0,author_checker:0,enumeration:0,solver_search:0,activation:0},
 qualification:"No compiler or actual-orbit admission. Full27 yields currentS7 only; full10 needs its exact previous-map and Q(i-2) lower-bound premises. D4 dependency repair remains separately pending."
 };
}

