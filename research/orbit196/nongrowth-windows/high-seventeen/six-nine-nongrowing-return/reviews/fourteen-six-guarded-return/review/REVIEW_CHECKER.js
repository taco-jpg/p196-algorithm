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

function reviewG17(I) {
 const P=e3Parser(), L=e3Linear(P), E=I.expectations;
 const checks=[], calls=[], symbolic=[], projections=[], branchEvidence=[], facts={};
 const compact=s=>s.replace(/\s+/g,"");
 const check=(label,ok,evidence={})=>{const r={id:checks.length+1,label,pass:!!ok,evidence};checks.push(r);if(!ok)throw Error(label);return r;};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const astEq=(a,b)=>P.key(typeof a==="string"?P.parse(a):a)===P.key(typeof b==="string"?P.parse(b):b);
 const astCheck=(label,a,b)=>check(label,astEq(a,b),{actual:typeof a==="string"?a:P.show(a),expected:typeof b==="string"?b:P.show(b)});
 const splitOr=t=>t.op==="∨"?[t.a,...splitOr(t.b)]:[t];
 const chain=(t,n)=>{const out=[];for(let j=0;j<n;j++){if(t.op!=="∧")throw Error("Missing conjunction field "+j);out.push(t.a);t=t.b;}return{fields:out,tail:t};};
 function resolve(name,env) {const p=name.split("."),base=p.shift();if(!env[base])throw Error("Unbound proof term "+name);return P.project(env[base],p.map(x=>+x));}
 function formulaBool(t) {
   if(t.app)return{app:t.app.map(formulaBool)};
   if(!t.op)return t;
   const a=formulaBool(t.a),b=formulaBool(t.b);
   if(t.op==="∧"||t.op==="∨"){
     if(a.bool!==undefined&&b.bool!==undefined)return{bool:t.op==="∧"?(a.bool&&b.bool):(a.bool||b.bool)};
     if(a.bool!==undefined)return t.op==="∧"?(a.bool?b:{bool:false}):(a.bool?{bool:true}:b);
     if(b.bool!==undefined)return t.op==="∧"?(b.bool?a:{bool:false}):(b.bool?{bool:true}:a);
     return{op:t.op,a,b};
   }
   const n=P.norm({op:t.op,a,b});
   if(n.op&&n.a.n!==undefined&&n.b.n!==undefined){
     const x=n.a.n,y=n.b.n;
     const z={"=":x===y,"≠":x!==y,"≤":x<=y,"≥":x>=y,"<":x<y,">":x>y};
     if(Object.prototype.hasOwnProperty.call(z,n.op))return{bool:z[n.op]};
   }
   return n;
 }
 function rewrites(term,rules) {let t=term;const steps=[];for(const [from,to] of rules){const r=P.rewrite(t,P.parse(from),P.parse(to));steps.push({from,to,hits:r.hits});t=r.term;}return{term:t,steps};}
 function namesObtain(body,target) {
   const re=new RegExp("obtain\\s*⟨([^⟩]+)⟩\\s*:=\\s*"+target+"\\b");
   const m=re.exec(body);if(!m)throw Error("Missing obtain "+target);
   return m[1].replace(/\s+/g,"").split(",");
 }
 function addTuple(label,env,names,type) {
   const items=P.chain(type);
   check(label+" arity",items.length===names.length,{names,actual:items.length});
   names.forEach((n,j)=>{env[n]=items[j];projections.push({scope:label,name:n,index:j+1,type:P.show(items[j])});});
   return items;
 }
 function publicRows(sig) {const c=chain(P.parse(sig.result),6),rs=splitOr(c.tail);return{common:c.fields,rows:rs.map(P.chain)};}
 let report;
 try {
  check("input scope",I.schema==="p196-independent-fourteen-six-guard17-input-v1");
  for(const [id,entry] of Object.entries(I.files)){
    check("whole input bytes "+id,typeof entry.raw==="string");
    const p=U.pin(entry.raw);
    check("content identity "+id,same(p,{bytes:entry.pin.bytes,sha256:entry.pin.sha256,git_blob:entry.pin.git_blob}),{pin:p});
    check("prior complete readback "+id,entry.custody.whole_read===true);
    if(E.pins[id])check("selected immutable pin "+id,p.git_blob===E.pins[id]);
  }
  const src=I.files.source.raw,aud=I.files.audit.raw,supplier=I.files.supplierSource.raw;
  const sig=H.signature(src,E.endpoint), asig=H.signature(aud,E.auditEndpoint), psig=H.signature(supplier,E.supplierEndpoint);
  const bind=H.binders(sig.header,E.endpoint),abind=H.binders(asig.header,E.auditEndpoint),pbind=H.binders(psig.header,E.supplierEndpoint);
  check("one new public declaration",same(Object.keys(U.declarations(src)),[E.endpoint]));
  check("one imported audit declaration",same(Object.keys(U.declarations(aud)),[E.auditEndpoint]));
  check("full17 binder order",same(bind.map(x=>x.name),E.arguments),{arguments:bind});
  check("full17 audit binder order",same(abind.map(x=>x.name),E.arguments));
  check("public17 exact count",bind.length===17);
  check("retained supplier13 exact count",pbind.length===13);
  for(let j=0;j<bind.length;j++){
    astCheck("public binder type "+bind[j].name,bind[j].type,E.binderTypes[j]);
    astCheck("audit binder type "+abind[j].name,abind[j].type,bind[j].type);
    if(j<13) {
      check("retained binder name "+j,bind[j].name===pbind[j].name);
      astCheck("retained binder type "+bind[j].name,bind[j].type,pbind[j].type);
    }
  }
  astCheck("fully applied audit complete result",asig.result,sig.result);
  const mod=src.match(/^namespace ([^\s]+)$/m)?.[1];
  check("selected module namespace",mod===E.module,{module:mod});
  check("only intended source imports",same([...src.matchAll(/^import ([^\s]+)$/gm)].map(m=>m[1]),E.imports));
  check("audit imports exact current module",same([...aud.matchAll(/^import ([^\s]+)$/gm)].map(m=>m[1]),[E.module]));
  for(const [id,raw] of [["source",src],["audit",aud]]){
    check(id+" explicit namespaces",raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"));
    check(id+" autoImplicit false",raw.includes("set_option autoImplicit false"));
    check(id+" async false",raw.includes("set_option Elab.async false"));
    check(id+" no holes or replacement axioms",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(raw));
    const qs=[...raw.matchAll(/^#print axioms ([^\s]+)$/gm)].map(m=>m[1]);
    check(id+" complete public axiom query",same(qs,[E.module+"."+E.endpoint]),{queries:qs});
  }
  const results=publicRows(sig);
  check("six shared fields plus exactly three alternatives",results.common.length===6&&results.rows.length===3,{fieldCounts:results.rows.map(x=>x.length)});
  results.common.forEach((f,j)=>astCheck("public common field "+(j+1),f,E.common[j]));
  results.rows.forEach((row,r)=>{
    check("row "+r+" field count",row.length===E.rows[r].length);
    row.forEach((f,j)=>astCheck("row "+r+" field "+(j+1),f,E.rows[r][j]));
  });
  const metadata=JSON.parse(I.files.metadata.raw),apr=JSON.parse(I.files.authorRepro.raw),ar=JSON.parse(I.files.authorReport.raw),ae=JSON.parse(I.files.authorExecution.raw);
  check("metadata arity and arguments",metadata.full_arity===17&&same(metadata.arguments,E.arguments));
  check("metadata complete type",compact(metadata.complete_type)===compact(sig.type));
  check("metadata source and audit identities",metadata.source.git_blob===E.pins.source&&metadata.audit.git_blob===E.pins.audit);
  check("metadata call counts",same(metadata.calls,{supplier:13,double_exclusions:[4,4],carry_bound:5}));
  check("author126/11 bound only",ar.check_count===126&&ar.finding_count===11,{report:I.files.authorReport.pin,checks:ar.check_count,findings:ar.finding_count,replayed:false});
  check("author current source identity",ar.source.git_blob===E.pins.source&&ar.audit.git_blob===E.pins.audit);
  check("author no candidate corrections",ar.source_corrections===0&&ar.audit_corrections===0);
  check("author source-only status",apr.status==="SOURCE_ONLY_UNCOMPILED");
  const sp=JSON.parse(I.files.supplierPeer.raw),sr=JSON.parse(I.files.supplierReport.raw);
  check("supplier closed426/18",sp.checks===426&&sp.findings===18&&sr.check_count===426&&sr.finding_count===18);
  check("supplier exact source/audit",sp.source.git_blob===E.pins.supplierSource&&sp.audit.git_blob===E.pins.supplierAudit);
  check("supplier report exact source",sr.source.git_blob===E.pins.supplierSource&&sr.audit.git_blob===E.pins.supplierAudit);
  check("supplier source-only qualification",sp.decision==="PASS_SOURCE_REVIEW_ONLY_UNCOMPILED"&&sr.decision==="PASS_SOURCE_REVIEW_ONLY_UNCOMPILED");
  const context=JSON.parse(I.files.doubleContext.raw);
  check("Double context binds exact source",context.source.git_blob===E.pins.double);
  check("Double current compatibility not promoted",/runtime\/Std compatibility[\s\S]*remain/.test(context.conclusion),{conclusion:context.conclusion});
  const double=I.files.double.raw,foundation=I.files.foundation.raw;
  const gd=U.declarations(double).DoubleLowGuard;
  check("exact Double guard definition exists",gd?.kind==="def"&&!gd.private);
  const guardRHS=gd.body.split(/\n\s*\/--/)[0].trim();
  astCheck("exact original guard RHS",guardRHS,E.guardDefinition);
  const dsig=H.signature(double,"double_guard_excludes_three"),dbind=H.binders(dsig.header,"double_guard_excludes_three");
  check("guard exclusion public full4",same(dbind.map(x=>x.name),["a","s","t","hg"]));
  ["Nat","Nat","Nat","DoubleLowGuard a s t"].forEach((t,j)=>astCheck("guard exclusion parameter "+j,dbind[j].type,t));
  astCheck("guard exclusion result",dsig.result,"a%5≠3");
  const cb=H.signature(foundation,"carry_bounded"),cbb=H.binders(cb.header,"carry_bounded");
  check("Foundation carry bound explicit head",same(cbb.map(x=>x.name),["q","L","hq"]));
  check("Foundation carry bound scoped value premise",compact(cbb[2].type)==="∀i,i<L→qi≤18");
  check("Foundation carry bound remaining arguments",compact(cb.result)==="∀i,i≤L→carryqi≤1");
  const admissible=U.declarations(H.block(foundation,"Admissible")).Admissible.body.split(/\n\s*\/--/)[0].trim();
  check("Admissible hs.2.2.1 projection",compact(X.project(admissible,[2,2,1]))==="∀i,i<L→qi≤18");
  const back=U.declarations(H.block(foundation,"backCarry")).backCarry.body.split(/\n\s*\/--/)[0].trim();
  check("Foundation exact reflected definition",compact(back)==="carryq(L-i)",{definition:back});
  const proof=src.slice(src.indexOf(sig.header)+sig.header.length+2,src.indexOf("\n#print axioms")).trim();
  const typed={};
  for(const m of proof.matchAll(/\bhave (\w+)\s*:(?!=)([\s\S]*?)\s*:=/g))typed[m[1]]=m[2].trim();
  check("all eight explicitly typed facts",same(Object.keys(typed).sort(),Object.keys(E.localTypes).sort()),{types:typed});
  for(const [name,type] of Object.entries(E.localTypes))astCheck("typed fact "+name,typed[name],type);
  for(const c of E.calls){
    const st=proof.indexOf(c.start),en=proof.indexOf(c.end,st+1);
    check("caller span "+c.id,st>=0&&en>st);
    const text=proof.slice(st,en),rhs=text.slice(text.indexOf(":=")+2).trim(),ws=H.words(rhs);
    check("caller name "+c.id,ws[0]===c.name,{name:ws[0]});
    const args=ws.slice(1);check("caller full arity "+c.id,args.length===c.args.length,{args});
    args.forEach((arg,j)=>check("caller operand "+c.id+" "+(j+1),compact(arg)===compact(c.args[j]),{actual:arg,expected:c.args[j]}));
    calls.push({id:c.id,name:c.name,args,arity:args.length});
  }
  check("all26 source application operands",calls.reduce((n,c)=>n+c.arity,0)===26);
  const auditProof=aud.slice(aud.indexOf(asig.header)+asig.header.length+2,aud.indexOf("\n#print axioms")).trim();
  const aw=H.words(auditProof);
  check("audit exact qualified application",aw[0]==="by"&&aw[1]==="exact"&&aw[2]===E.module+"."+E.endpoint);
  check("audit application full17",same(aw.slice(3),E.arguments),{arguments:aw.slice(3)});
  const bmap=Object.fromEntries(bind.map(b=>[b.name,P.parse(b.type)]));
  calls[0].args.forEach((a,j)=>{
    if(j>=4)astCheck("supplier argument proof type "+a,bmap[a],pbind[j].type);
  });
  for(const c of [calls[1],calls[2]]){
    const map={a:P.parse(c.args[0]),s:P.parse(c.args[1]),t:P.parse(c.args[2])};
    const premise=P.sub(P.parse(dbind[3].type),map);
    const actual=bind.find(b=>b.name===c.args[3]).type.replaceAll("_root_.Direct196Nongrowth.","");
    astCheck(c.id+" exact guard proof type",premise,actual);
    const result=P.sub(P.parse(dsig.result),map);
    facts[c.id]=result;symbolic.push({id:c.id,type:P.show(result),dependency:"existing full4 interface; no proof replay"});
  }
  const convertedBound="backCarry s (N+1) i≤1";
  astCheck("reflected bound target",typed.hSBackBound,convertedBound);
  check("reflected bound proof uses own hs",calls[3].args[2]==="hs.2.2.1");
  check("Nat.sub_le needs no extra room",calls[3].args[3]==="((N+1)-i)"&&calls[3].args[4]==="(Nat.sub_le _ _)",{goal:"(N+1)-i≤N+1",basis:"Nat.sub_le for arbitrary Nat"});
  check("exact core case split",proof.includes("rcases hCases with hSmall | hLarge | hNine"));
  check("small split preserves q1/q2",proof.includes("rcases hQN with hOne | hTwo"));
  check("nine split preserves both original reflected branches",proof.includes("rcases hSubcases with hZero | hOne"));
  check("exactly nine new arithmetic tactic leaves",(proof.match(/\bomega\b/g)||[]).length===9);
  check("exactly four local guard expansions",(proof.match(/unfold _root_\.Direct196Nongrowth\.DoubleLowGuard/g)||[]).length===4);
  const common=chain(P.parse(psig.result),5),oldCases=splitOr(common.tail),base={};
  check("supplier three alternatives",oldCases.length===3);
  check("supplier initial destructuring",same(namesObtain(proof,"hProfile"),[...E.commonNames,"hCases"]));
  E.commonNames.forEach((name,j)=>{base[name]=common.fields[j];astCheck("retained common proof field "+name,common.fields[j],results.common[j]);projections.push({scope:"common",name,index:j+1,type:P.show(common.fields[j])});});
  check("literal common tuple assembly",compact(proof).includes("refine⟨"+E.commonNames.join(",")+",?_⟩"));
  const small={...base},large={...base},nine={...base};
  check("small obtain names",same(namesObtain(proof,"hSmall"),E.branchNames));
  check("large obtain names",same(namesObtain(proof,"hLarge"),E.branchNames));
  check("nine obtain names",same(namesObtain(proof,"hNine"),E.nineNames));
  addTuple("small",small,E.branchNames,oldCases[0]);
  addTuple("large",large,E.branchNames,oldCases[1]);
  addTuple("nine",nine,E.nineNames,oldCases[2]);
  const qChoices=splitOr(small.hQN),subcases=splitOr(nine.hSubcases);
  check("small exact two q choices",qChoices.length===2);
  astCheck("small first choice",qChoices[0],"q i=1");astCheck("small second choice",qChoices[1],"q i=2");
  check("nine original two subcases",subcases.length===2);
  const zfields=P.chain(subcases[0]),one={...nine};
  check("nine zero subcase five fields",zfields.length===5);
  check("nine one obtain names",same(namesObtain(proof,"hOne"),E.oneNames));
  addTuple("nine-one",one,E.oneNames,subcases[1]);
  const typedAST=Object.fromEntries(Object.entries(typed).map(([n,t])=>[n,P.parse(t)]));
  const newCerts=[];
  for(const c of E.certificates){
    const r=L.certificate(P.parse(c.goal),c.terms,n=>P.parse(c.facts[n]));
    check("new exact affine implication "+c.id,r.ok,{certificate:r});
    newCerts.push({id:c.id,facts:c.facts,goal:c.goal,proof:r});
  }
  astCheck("certificate s11 local target",E.certificates[0].goal,typed.hSN11);
  astCheck("certificate s12 local target",E.certificates[1].goal,typed.hSN12);
  astCheck("certificate next reflected local target",E.certificates[3].goal,typed.hSBNextOne);
  astCheck("small supplier s equation",small.hSN,E.certificates[0].facts.hSN);
  astCheck("small choice one certificate inlet",qChoices[0],E.certificates[0].facts.hOne);
  astCheck("small choice two certificate inlet",qChoices[1],E.certificates[1].facts.hTwo);
  astCheck("back-two contradiction bound inlet",typed.hSBackBound,E.certificates[2].facts.bound);
  astCheck("one reflected equality certificate inlet",one.hSBEqual,E.certificates[3].facts.equal);
  const guardSteps=[];
  for(const g of E.guardCases){
    const expanded=P.sub(P.parse(guardRHS),{a:P.parse(g.a),s:P.parse(g.s),t:P.parse(g.t)}),normalized=formulaBool(expanded);
    if(g.expectFalse)check("exact guard specialization "+g.id,normalized.bool===false,{expanded:P.show(expanded),normalized});
    else astCheck("exact guard specialization "+g.id,normalized,g.expect);
    guardSteps.push({id:g.id,arguments:[g.a,g.s,g.t],expanded:P.show(expanded),normalized:g.expectFalse?"False":P.show(normalized)});
  }
  for(const [n,res] of [[4,4],[11,1],[12,2],[13,3],[14,4],[8,3]])check("constant residue "+n,P.norm(P.parse(n+"%5")).n===res,{residue:res});
  const gp=bmap.hGuardPrevious,gc=bmap.hGuardCurrent;
  const previousApp=gp.app,currentApp=gc.app;
  check("previous guard has exactly three Nat arguments",previousApp?.length===4);
  check("current guard has exactly three Nat arguments",currentApp?.length===4);
  astCheck("previous guard index",previousApp[1],"s (i-1)");
  astCheck("previous guard reflected incoming index",previousApp[2],"carry s (i-1)+backCarry s (N+1) i");
  astCheck("current guard index",currentApp[1],"s i");
  astCheck("current guard reflected incoming index",currentApp[2],"carry s i+backCarry s (N+1) (i+1)");
  const expansions=[
    {name:"hPreviousAux",guard:"hGuardPrevious",rules:["hSP","hSLPrevious","hSBN"]},
    {name:"hCurrentBound",guard:"hGuardCurrent",rules:["hSN11","hSL"]},
    {name:"hCurrentBounds",guard:"hGuardCurrent",rules:["hSN12","hSL"]},
    {name:"hPreviousBounds",guard:"hGuardPrevious",rules:["hSP","hSLPrevious"]}
  ];
  for(const e of expansions)check("source guard rewrite "+e.name,compact(proof).includes("rw["+e.rules.join(",")+"]at"+e.guard));
  function specializeApplication(app,env,ruleNames) {
    let result=app,trace=[];
    for(const n of ruleNames) {
      const eq=env[n];if(!eq||eq.op!=="=")throw Error("Guard rewrite not equality "+n);
      const r=P.rewrite(result,eq.a,eq.b);
      check("guard rewrite actual equality "+n,r.hits>0,{rule:P.show(eq),hits:r.hits});
      result=r.term;trace.push({name:n,equality:P.show(eq),hits:r.hits});
    }
    return{result,trace};
  }
  const environments=[
    {env:small,app:gp,id:"small-previous",rules:expansions[0].rules},
    {env:{...small,hSN11:typedAST.hSN11},app:gc,id:"small-one-current",rules:expansions[1].rules},
    {env:{...small,hSN12:typedAST.hSN12},app:gc,id:"small-two-current",rules:expansions[2].rules},
    {env:one,app:gp,id:"nine-one-previous",rules:expansions[3].rules}
  ];
  for(const x of environments){
    const spc=specializeApplication(x.app,x.env,x.rules),g=E.guardCases.find(z=>z.id===x.id);
    const aa=spc.result.app;
    [g.a,g.s,g.t].forEach((v,j)=>astCheck("rewritten guard operand "+x.id+" "+j,aa[j+1],v));
    branchEvidence.push({id:x.id,rewrites:spc.trace,guardAfter:P.show(spc.result)});
  }
  const pContradiction=P.rewrite(facts.previousResidue,large.hSP.a,large.hSP.b);
  check("large branch previous residue rewritten",pContradiction.hits===1);
  check("large branch excluded by existing previous guard",formulaBool(pContradiction.term).bool===false,{premise:P.show(facts.previousResidue),value:P.show(large.hSP)});
  const cContradiction=P.rewrite(facts.currentResidue,zfields[2].a,zfields[2].b);
  check("nine-zero current residue rewritten",cContradiction.hits===1);
  check("nine-zero excluded by existing current guard",formulaBool(cContradiction.term).bool===false,{premise:P.show(facts.currentResidue),value:P.show(zfields[2])});
  const prevAlt=splitOr(P.parse(E.guardCases[5].expect));
  check("previous14 guard exactly two sum alternatives",prevAlt.length===2);
  astCheck("excluded sum2 uses bounded reflected bit",prevAlt[0],E.certificates[2].facts.two);
  astCheck("remaining previous14 tuple is local result",prevAlt[1],typed.hPreviousBounds);
  astCheck("remaining reflected1 used by next-bit certificate",P.project(typedAST.hPreviousBounds,[1]),E.certificates[3].facts.one);
  astCheck("small previous auxiliary target",E.guardCases[0].expect,typed.hPreviousAux);
  astCheck("small current bound target",E.guardCases[1].expect,typed.hCurrentBound);
  astCheck("small current two bounds target",E.guardCases[2].expect,typed.hCurrentBounds);
  const rowEnvs=[
    {...small,hOne:qChoices[0],...typedAST},
    {...small,hTwo:qChoices[1],...typedAST},
    {...one,...typedAST}
  ];
  for(let r=0;r<3;r++){
    const terms=E.rowTerms[r],env=rowEnvs[r];
    terms.forEach((t,j)=>astCheck("final tuple row "+r+" operand "+(j+1)+" "+t,resolve(t,env),results.rows[r][j]));
    const token="⟨"+terms.join(",")+"⟩";
    check("source contains complete final tuple row "+r,compact(proof).includes(token));
  }
  check("small-one Or placement",compact(proof).includes("exactOr.inl⟨"+E.rowTerms[0].join(",")+"⟩"));
  check("small-two Or placement",compact(proof).includes("exactOr.inr(Or.inl⟨"+E.rowTerms[1].join(",")+"⟩)"));
  check("nine-one Or placement",compact(proof).includes("exact⟨hPreviousBounds.2,Or.inr(Or.inr⟨"+E.rowTerms[2].join(",")+"⟩)⟩"));
  astCheck("small auxiliary assembly",typed.hPreviousAux,results.common[5]);
  astCheck("nine auxiliary assembly",P.project(typedAST.hPreviousBounds,[2]),results.common[5]);
  for(let r=0;r<2;r++)check("small row "+r+" following q reflected bit stays unassigned",!compact(E.rows[r].join(" ")).includes("backCarryqN(i+1)"));
  check("last row current auxiliary remains unconstrained",!E.rows[2].join(" ").includes("currentAux"));
  check("no S endpoint growth added",!bind.some(b=>/^carry s .*=[01]$/.test(b.type)));
  check("no stronger room added",bind.filter(b=>/hRoom/.test(b.name)).length===1&&astEq(bind[6].type,"1<i ∧ i<N"));
  check("source performs no actual-orbit operation",!/\borbit\b|\bCanonical\b|\bPalindrome\b/.test(proof));
  check("review does not execute imported proof or old suite",I.scope.old_program_replay===0&&I.scope.native===0&&I.scope.host===0);
  const findings=[
    "Exact immutable full17 source and imported audit are reviewed as source-only; no compiler or imported-object execution occurred.",
    "All original thirteen supplier parameters, SAME maps and room 1<i and i<N remain literal. Only two Nat auxiliary sums and their two guards are added.",
    "The independently closed full13 supplier426/18 is bound by exact source, audit, complete peer reproduction and report; its proof and prior helper suites were not replayed.",
    "Every operand of the four source applications13+4+4+5 is checked, together with all seventeen imported audit operands and the complete result type.",
    "The previous guard is at s(i-1), with reflected index i; the current guard is at s(i), with reflected index i+1. No next-column guard is assumed.",
    "The reflected bound uses hs.2.2.1 and Nat.sub_le at (N+1)-i, exactly matching backCarry; it introduces no stronger room premise.",
    "The five shared supplier facts survive unchanged, and previousAux>=1 is derived in every surviving case.",
    "The qprev9/q1 branch returns sPrevious4/sCurrent11 and exactly the affine current-guard bound2*nextSBack+currentAux<=5.",
    "The qprev9/q2 branch returns sCurrent12, forcing nextSBack0 and currentAux<=1 through the exact residue-two guard clause.",
    "The qprev17/q18 branch is excluded by sPrevious13 and the existing previous residue-three exclusion.",
    "The qprev18/q9 zero reflected subcase is excluded by sCurrent8 and the existing current residue-three exclusion.",
    "The qprev18/q9 one reflected subcase uses sPrevious14 and currentSBack<=1 to force currentSBack1/previousAux>=1, then transfers the same value to nextSBack through the supplier equality.",
    "All three final tuples, every conjunction projection and every disjunction placement match the complete source and audit statements.",
    "Four new exact affine certificates and six symbolic specializations of the original guard definition validate only the newly added arithmetic; no bounded census or imported generic scalar proof was rerun.",
    "The two small rows leave the following q reflected bit unassigned, and the last row places no new currentAux restriction. No S growth hypothesis is introduced.",
    "The full13 and new full17 remain uncompiled. Double historical source/object custody is positive, while current runtime/Std compatibility and admission remain pending with460/365.",
    "The completed author126/11 record is reused as provenance only. Candidate source/audit correction counts are zero; this review does not replace native admission.",
    "No actual196 realization, whole-branch closure or existence result is inferred from this generic source interface."
  ];
  report={schema:"p196-independent-fourteen-six-guard17-review-v1",decision:"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",reviewer:"verification_route/387",module:E.module,endpoint:E.endpoint,source:I.files.source.pin,audit:I.files.audit.pin,full_arity:17,checks,check_count:checks.length,findings,finding_count:findings.length,counts:{source_calls:4,source_arguments:26,audit_arguments:17,common_fields:6,final_rows:3,row_fields:E.rows.map(r=>r.length),local_typed_facts:Object.keys(typed).length,affine_certificates:newCerts.length,guard_specializations:guardSteps.length,arithmetic_tactic_leaves:9},complete_type:sig.type,source_calls:calls,typed_source_facts:typed,tuple_projections:projections,exact_affine_certificates:newCerts,guard_definition:guardRHS,guard_specializations:guardSteps,branch_rewrites:branchEvidence,guard_exclusion_results:symbolic,reused:{supplier:{source:I.files.supplierSource.pin,audit:I.files.supplierAudit.pin,peer:I.files.supplierPeer.pin,report:I.files.supplierReport.pin,checks:426,findings:18,proof_replayed:false},Double:{source:I.files.double.pin,context:I.files.doubleContext.pin,current_join:"PENDING460/365",proof_replayed:false},Foundation:{source:I.files.foundation.pin,proof_replayed:false},author:{reproduction:I.files.authorRepro.pin,report:I.files.authorReport.pin,execution:I.files.authorExecution.pin,checks:126,findings:11,replayed:false}},source_corrections:0,audit_corrections:0,reviewer_corrections:I.reviewer_history.corrections,failed_review_invocations:I.reviewer_history.failed_invocations,qualification:"Source/API and new symbolic arithmetic review only. No native compilation. Generic13 and17 remain uncompiled; historical Double custody is not a current-runtime admission.",actions:{native:0,host:0,actual_source_edits:0,old_program_replays:0,orbit_enumerations:0,solver_runs:0,registry_mutations:0}};
 } catch(e) {
  report={schema:"p196-independent-fourteen-six-guard17-review-v1",decision:"FAIL_INDEPENDENT_SOURCE_REVIEW",reviewer:"verification_route/387",source:I.files?.source?.pin,audit:I.files?.audit?.pin,error:String(e?.stack||e),checks,check_count:checks.length,calls,projections,symbolic,actions:{native:0,host:0,old_program_replays:0}};
 }
 return report;
}
