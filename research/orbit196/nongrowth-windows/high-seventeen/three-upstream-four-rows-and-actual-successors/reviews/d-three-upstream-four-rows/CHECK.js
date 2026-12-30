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


function reviewThreeFiveSixOlder(I){
 const F=I.files,E=I.expectations,P=e3Parser(),L=e3Linear(P);
 const checks=[],calls=[],arguments=[],projections=[],certificates=[],roundings=[],cases=[],contexts=[],findings=[];
 let error=null;
 const compact=v=>typeof v==="string"&&v.length>1800?{pin:U.pin(v),preview:v.slice(0,80)+" ... "+v.slice(-80)}:v;
 function ck(g,n,a,b){const ok=JSON.stringify(a)===JSON.stringify(b);checks.push({group:g,label:n,ok,actual:compact(a),expected:compact(b)});if(!ok)throw Error(g+": "+n);}
 function type(n,a,b){let x,y;try{x=P.key(P.parse(a));y=P.key(P.parse(b));}catch(_){x=a.replace(/\s/g,"");y=b.replace(/\s/g,"");}ck("type",n,x,y);}
 function chain(s,op="∧"){const a=[];for(;;){let z;try{z=X.split(s,op);}catch(e){if(!e.message.startsWith("Missing top-level"))throw e;a.push(X.strip(s));return a;}a.push(X.strip(z[0]));s=z[1];}}
 const fact=(f,m)=>m===undefined?{fact:f}:{fact:f,mult:m},nat=(x,m)=>m===undefined?{nat:x}:{nat:x,mult:m};
 function Ctx(name,target){this.name=name;this.target=target;this.facts={};this.physicalTypes={};this.derivations=[];contexts.push(this);}
 Ctx.prototype.abstract=function(t){let a=P.parse(t);for(const[v,x]of Object.entries(this.target.physical).sort((a,b)=>b[1].length-a[1].length))a=P.rewrite(a,P.parse(x),{v}).term;return P.show(a);};
 Ctx.prototype.add=function(n,t,origin){this.facts[n]=t;this.derivations.push({name:n,type:t,origin});};
 Ctx.prototype.child=function(name){const c=new Ctx(this.name+"/"+name,this.target);c.facts={...this.facts};c.physicalTypes=this.physicalTypes;c.proof=this.proof;c.sig=this.sig;c.parent=this.name;return c;};
 Ctx.prototype.lin=function(n,t,terms){const r=L.certificate(P.parse(t),terms,k=>{if(!this.facts[k])throw Error("Missing fact "+this.name+" "+k);return P.parse(this.facts[k]);});ck("new-affine",this.name+" "+n,r.ok,true);certificates.push({context:this.name,name:n,goal:t,...r});this.add(n,t,"exact signed affine certificate");};
 Ctx.prototype.unique=function(n,x,a,lo,hi,lt,ut){
  this.lin(n+" lower",lo+"≤"+a+"*"+x,lt);this.lin(n+" upper",a+"*"+x+"≤"+hi,ut);
  ck("integer-rounding",this.name+" "+n+" positive scale",Number.isInteger(a)&&a>0,true);
  const low=Math.max(0,Math.ceil(lo/a)),high=Math.floor(hi/a);
  ck("integer-rounding",this.name+" "+n+" exact unique value",low,high);
  roundings.push({context:this.name,name:n,variable:x,scale:a,proven_scaled_interval:[lo,hi],integer_interval:[low,high],universal:true});
  this.add(n,x+"="+low,"universal Nat rounding of exact proven scaled interval");
 };
 Ctx.prototype.quot=function(n,q,sum,lo,hi,cl,ch,lt,ut){
  type(n+" column lower",this.facts[cl],"10*"+q+"≤"+sum);type(n+" column upper",this.facts[ch],sum+"≤10*"+q+"+9");
  this.lin(n+" numerator lower",lo+"≤"+sum,lt);this.lin(n+" numerator upper",sum+"≤"+hi,ut);
  const a=Math.max(0,Math.ceil((lo-9)/10)),b=Math.floor(hi/10);
  ck("quotient",this.name+" "+n+" interval",lo>=0&&lo<=hi,true);ck("quotient",this.name+" "+n+" unique",a,b);
  roundings.push({context:this.name,name:n,variable:q,numerator:sum,proven_numerator_interval:[lo,hi],column_interval:[this.facts[cl],this.facts[ch]],integer_interval:[a,b],universal:true});
  this.add(n,q+"="+a,"unique universal quotient from exact column bounds");
 };
 Ctx.prototype.local=function(n,expected){const m=new RegExp("\\bhave "+n+"\\s*:\\s*([\\s\\S]*?)\\s*:=").exec(this.proof);ck("source-local",this.name+" "+n+" exists",!!m,true);this.physicalTypes[n]=m[1];type(this.name+" "+n+" source goal",this.abstract(m[1]),expected||this.facts[n]);};
 Ctx.prototype.physicalRewrite=function(n,list){
  let t=P.parse(this.physicalTypes[n]);for(const k of list){const eq=P.parse(this.physicalTypes[k]);if(eq.op!=="=")throw Error("Rewrite not equality "+k);const r=P.rewrite(t,eq.a,eq.b);ck("rewrite",this.name+" "+n+"/"+k+" applies",r.hits>0,true);t=r.term;}
  this.add(n,this.abstract(P.show(t)),"literal source rewrite sequence "+list.join(","));
 };
 try{
  for(const[n,v]of Object.entries(F)){const p=U.pin(v.raw);for(const k of["git_blob","bytes","sha256"])ck("custody",n+" "+k,p[k],v.pin[k]);ck("custody",n+" whole read",v.custody.whole_read,true);}
  const src=F.source.raw,aud=F.audit.raw,md=JSON.parse(F.metadata.raw),pr=JSON.parse(F.parentPeer.raw),ar=JSON.parse(F.authorReport.raw),re=JSON.parse(F.repro.raw);
  ck("identity","source",F.source.pin.git_blob,"4d074a92bc0ef718e8a1d958c028fbea37d5e43c");ck("identity","audit",F.audit.pin.git_blob,"e244d079c6601a7a072e940a45e49cf14047c932");
  ck("scope","Foundation-only import",[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]);
  ck("scope","audit selected module",[...aud.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[E.module]);
  ck("scope","exact namespace",src.includes("namespace "+E.module+"\n")&&src.includes("end "+E.module),true);
  for(const[n,s]of[["source",src],["audit",aud]]){ck("scope",n+" all required opens",s.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"),true);ck("scope",n+" no holes/unavailable tactic",/\b(sorry|admit|axiom|unsafe|by_contra|native_decide)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"")),false);ck("audit",n+" two fully qualified queries",[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),E.targets.map(t=>E.module+"."+t.name));}
  ck("source","two public endpoints",[...src.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),E.targets.map(t=>t.name));
  ck("source","four literal helpers",[...src.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),E.helpers);
  for(const n of E.helpers)ck("reused-helper",n,H.block(src,n),H.block(F.parent.raw,n));
  ck("reused-helper","exact08606 parent",F.parent.pin.git_blob,"08606b22bcc6b8abf32630e6d72cfc4d5fbd8629");
  ck("reused-helper","closed362/18 source",[pr.checks,pr.findings,pr.source.git_blob],[362,18,F.parent.pin.git_blob]);
  ck("metadata","both public arities",md.endpoints.map(t=>t.full_arity),[23,13]);
  ck("metadata","all helper names",md.helpers.map(t=>t.name),E.helpers);
  const APIs=[];
  for(const T of E.targets){
   const C=new Ctx(T.name,T),sig=H.signature(src,T.name),asig=H.signature(aud,"audit_"+T.name);C.sig=sig;
   const block=H.block(src,T.name);C.proof=block.slice(block.indexOf(sig.header)+sig.header.length+2).trim();
   const ps=H.binders(sig.header,T.name);ck("API",T.name+" exact arguments",ps.map(p=>p.name),T.args);ck("API",T.name+" arity",ps.length,T.arity);
   ps.forEach((p,j)=>{type(T.name+" parameter "+p.name,p.type,T.types[j]);C.physicalTypes[p.name]=p.type;});
   ck("API",T.name+" no guard/orbit premise",ps.some(p=>/\b(Guard|DoubleLowGuard|Palindrome|orbit)\b/.test(p.type)),false);
   ck("audit",T.name+" complete identical binders",asig.binders,sig.binders);type(T.name+" audit result",asig.result,sig.result);
   const ab=H.block(aud,"audit_"+T.name),ap=ab.slice(ab.indexOf(asig.header)+asig.header.length+2),m=/\bexact ([^\n]+)/.exec(ap),w=H.words(m[1]);
   ck("audit",T.name+" exact qualified application",w[0],E.module+"."+T.name);ck("audit",T.name+" all operands",w.slice(1),T.args);
   for(const[label,endpoint,args]of T.calls){
    const cm=new RegExp("have "+label+" := ([^\\n]+)").exec(C.proof);ck("call",T.name+" "+label+" present",!!cm,true);const words=H.words(cm[1]);
    ck("call",label+" endpoint",words[0],endpoint);ck("call",label+" exact operands",words.slice(1),args);
    const hs=H.signature(H.block(src,endpoint).replace(/^private /,""),endpoint),hp=H.binders(hs.header,endpoint),sub={};
    ck("call",label+" full arity",args.length,hp.length);
    hp.forEach((p,j)=>{const expected=X.subst(p.type,sub),arg=args[j],pp=/^([A-Za-z][A-Za-z0-9_]*)(\.[12])+$/.exec(arg),actual=pp?X.project(C.physicalTypes[pp[1]],arg.split(".").slice(1).map(Number)):C.physicalTypes[arg];type(label+" "+p.name,actual,expected);arguments.push({scope:T.name,call:label,index:j+1,parameter:p.name,argument:arg,type:expected});sub[p.name]=arg;});
    const out=X.subst(hs.result,sub);C.physicalTypes[label]=out;calls.push({scope:T.name,label,endpoint,arguments:args,result:out});
    if(endpoint==="column_constraints"){const fields=chain(out);ck("projection",label+" all9",fields.length,9);fields.forEach((t,j)=>{C.add(label+"_"+j,C.abstract(t),"literal helper field");projections.push({scope:T.name,call:label,index:j,type:t,scalar:C.abstract(t)});});}
   }
   APIs.push(C);
  }
  ck("calls","ten helper calls",calls.length,10);ck("calls","all56 helper arguments",arguments.length,56);ck("projection","all45 fields",projections.length,45);
  const A=APIs[0],B=APIs[1];
  for(const[param,names]of[["hLower",["hKL","hJL","hCL","hBL"]],["hBack",["hKB","hJB","hCBk","hBB"]]]){
   const fs=chain(A.physicalTypes[param]);ck("projection",param+" four",fs.length,4);ck("source",param+" exact destructure",A.proof.includes("obtain ⟨"+names.join(",")+"⟩ := "+param),true);
   fs.forEach((t,j)=>{A.physicalTypes[names[j]]=t;A.add(names[j],A.abstract(t),"public conjunction field");});
  }
  for(const n of["hPrevious","hLower","hPreviousBack","hBack","hSmall"])B.add(n,B.abstract(B.physicalTypes[n]),"public premise");
  const choices=chain(A.physicalTypes.hChoices,"∨");ck("API","four exact F cases",choices.map(t=>A.abstract(t)),["(F = 5)","(F = 6)","(F = 14)","(F = 15)"]);

  A.lin("Jhi","J≤9",[fact("hJCst_8"),fact("hJB",-10),nat("jb")]);
  A.quot("hJNextLow","jn","J+jl",0,9,"hJCst_5","hJCst_6",
    [nat("J"),fact("hJL")],[fact("Jhi"),fact("hJL",-1)]);
  A.local("hJNextLow");
  A.lin("Chi","C≤9",[fact("hCC_8"),fact("hCBk",-10),nat("cb")]);
  A.quot("hCNextLow","cn","C+cl",0,9,"hCC_5","hCC_6",
    [nat("C"),fact("hCL")],[fact("Chi"),fact("hCL",-1)]);
  A.local("hCNextLow");
  A.lin("hBLo","9≤B",[fact("hBC_7"),fact("hBB",10),fact("hBC_4")]);A.local("hBLo");
  A.quot("hBNextLow","bn","B+bl",10,19,"hBC_5","hBC_6",
    [fact("hBLo"),fact("hBL")],[fact("hBC_0"),fact("hBL",-1)]);
  A.local("hBNextLow");
  for(const[n,rw]of[["eKJ",["hKJ","hKL","hKB"]],["eJC",["hJC","hJL","hJB","hJNextLow"]],
    ["eCB",["hCB","hCL","hCBk","hCNextLow"]],["eBF",["hBF","hBL","hBB","hBNextLow"]]]){
    ck("source-rewrite",n,A.proof.includes("rw ["+rw.join(",")+"] at "+n),true);A.physicalRewrite(n,rw);
  }
  type("mapped KJ",A.facts.eKJ,"J+10*kn=2*K+1+kb");
  type("mapped JC",A.facts.eJC,"C=2*J+jb");
  type("mapped CB",A.facts.eCB,"B=2*C+cb");
  type("mapped BF",A.facts.eBF,"F+20=2*B+1+bb");
  ck("source-cases","exact range cases",A.proof.includes("rcases hChoices with hFive | hSix | hFourteen | hFifteen <;> omega"),true);
  for(const v of[5,6,14,15]){
   const c=A.child("range F"+v);c.add("Fcase","F="+v,"one of the exact public disjuncts");
   c.lin("lo","5≤F",[fact("Fcase"),{constant:v-5}]);c.lin("hi","F≤15",[fact("Fcase",-1),{constant:15-v}]);
   cases.push({kind:"public-disjunction",parent:A.name,context:c.name,assumption:c.facts.Fcase,conclusions:[c.facts.lo,c.facts.hi]});
  }
  A.add("FLo","5≤F","exhaustive four public disjuncts above");A.add("FHi","F≤15","exhaustive four public disjuncts above");
  A.local("hFRange","5≤F ∧ F≤15");
  ck("source-cases","kn zero branch",A.proof.includes("by_cases hZero : carry k (i+1)=0\n    · exact hZero"),true);
  const KBad=A.child("kn nonzero");
  KBad.add("knPositive","1≤kn","Nat kn != 0 in the exact negative hZero branch");
  KBad.unique("hOne","kn",1,1,1,[fact("knPositive")],[fact("hKC_2")]);KBad.local("hOne");
  KBad.unique("hKNine","K",1,9,9,
    [fact("hKC_5"),fact("hOne",10),fact("hKL",-1)],
    [fact("hKC_8"),fact("hKB",-10),nat("kb")]);KBad.local("hKNine");
  KBad.unique("hKNextBack","kb",1,0,0,[nat("kb")],
    [fact("hKC_8"),fact("hKB",-10),fact("hKNine")]);KBad.local("hKNextBack");
  KBad.lin("hJNine","J=9",[fact("eKJ"),fact("hKNine",2),fact("hKNextBack"),fact("hOne",-10)]);KBad.local("hJNine");
  KBad.unique("hJNextBack","jb",1,0,0,[nat("jb")],
    [fact("hJCst_8"),fact("hJB",-10),fact("hJNine")]);KBad.local("hJNextBack");
  KBad.lin("hCEighteen","C=18",[fact("eJC"),fact("hJNine",2),fact("hJNextBack")]);KBad.local("hCEighteen");
  KBad.lin("contradiction","9≤0",[fact("hCC_8"),fact("hCBk",-10),fact("hCEighteen"),nat("cb")]);
  ck("contradiction","negative constant closes exact kn nonzero branch",L.relation(P.parse(KBad.facts.contradiction)).vector,{"$constant":-9});
  cases.push({kind:"Nat-zero-or-positive",parent:A.name,context:KBad.name,variable:"kn",zero_branch:"kn=0",positive_branch:"1≤kn",contradiction:KBad.facts.contradiction});
  A.add("hKNextLow","kn=0","Nat kn=0 or positive, positive branch proved impossible");A.local("hKNextLow");
  A.lin("hCombined","F+11=16*K+8*kb+4*jb+2*cb+bb",
    [fact("eBF"),fact("eCB",2),fact("eJC",4),fact("eKJ",8),fact("hKNextLow",-80)]);
  A.local("hCombined");
  A.unique("hKOne","K",16,1,26,
    [fact("FLo"),fact("hKC_4",8),fact("hJCst_4",4),fact("hCC_4",2),fact("hBC_4"),fact("hCombined",-1)],
    [fact("FHi"),fact("hCombined"),nat("kb",8),nat("jb",4),nat("cb",2),nat("bb")]);
  A.local("hKOne");
  const resultFields=chain(A.sig.result);ck("result","five common fields plus complete cases",resultFields.length,6);
  for(let j=0;j<5;j++)type("common result "+j,A.abstract(resultFields[j]),A.facts[["hKNextLow","hJNextLow","hCNextLow","hBNextLow","hKOne"][j]]);
  ck("source-tuple","exact five common projections",A.proof.includes("refine ⟨hKNextLow,hJNextLow,hCNextLow,hBNextLow,hKOne,?_⟩"),true);
  const returns=chain(resultFields[5],"∨");ck("result","four complete result alternatives",returns.length,4);
  const bitVars=["kb","jb","cb","bb"],weights=[8,4,2,1],boundNames=["hKC_4","hJCst_4","hCC_4","hBC_4"];
  for(let ri=0;ri<E.rows.length;ri++){
   const row=E.rows[ri],c=A.child("result F"+row.f);c.add("Fcase","F="+row.f,"one of the four exact public disjuncts");
   let rem=row.f-5,expr="8*kb+4*jb+2*cb+bb",eq="residual0";
   c.lin(eq,expr+"="+rem,[fact("Fcase"),fact("hCombined",-1),fact("hKOne",-16)]);
   for(let bi=0;bi<4;bi++){
    const x=bitVars[bi],w=weights[bi],cap=weights.slice(bi+1).reduce((a,b)=>a+b,0),lo=Math.max(0,rem-cap);
    const lower=rem>cap?[fact(eq),...weights.slice(bi+1).map((v,j)=>fact(boundNames[bi+1+j],v))]:[nat(x,w)];
    const upper=[fact(eq,-1),...weights.slice(bi+1).map((v,j)=>nat(bitVars[bi+1+j],v))];
    const n="bit"+bi;c.unique(n,x,w,lo,rem,lower,upper);type(c.name+" bit value"+bi,c.facts[n],x+"="+row.bits[bi]);
    const nextRem=rem-w*row.bits[bi];ck("bit-residual",c.name+" remainder"+bi,nextRem>=0&&nextRem<=cap,true);
    if(bi<3){const ne="residual"+(bi+1),ex=weights.slice(bi+1).map((v,j)=>v+"*"+bitVars[bi+1+j]).join("+");c.lin(ne,ex+"="+nextRem,[fact(eq),fact(n,-w)]);eq=ne;}
    rem=nextRem;
   }
   ck("bit-residual",c.name+" final remainder",rem,0);
   c.lin("Jrow","J="+row.j,[fact("eKJ"),fact("hKOne",2),fact("bit0"),fact("hKNextLow",-10)]);
   c.lin("Crow","C="+row.c,[fact("eJC"),fact("Jrow",2),fact("bit1")]);
   c.lin("Brow","B="+row.b,[fact("eCB"),fact("Crow",2),fact("bit2")]);
   const fields=chain(returns[ri]),names=["Fcase","Jrow","Crow","Brow","bit0","bit1","bit2","bit3"];
   ck("result",c.name+" exact field count",fields.length,8);
   fields.forEach((t,j)=>type(c.name+" return field "+(j+1),c.abstract(t),c.facts[names[j]]));
   cases.push({kind:"result-disjunction",parent:A.name,context:c.name,assumption:c.facts.Fcase,returned_fact_names:names,complete_result:returns[ri]});
  }
  const branchNames=["hFive","hSix","hFourteen","hFifteen"];
  const expectedTail=[
   "rcases hChoices with hFive | hSix | hFourteen | hFifteen",
   "· exact Or.inl ⟨hFive,by omega,by omega,by omega, by omega,by omega,by omega,by omega⟩",
   "· exact Or.inr (Or.inl ⟨hSix,by omega,by omega,by omega, by omega,by omega,by omega,by omega⟩)",
   "· exact Or.inr (Or.inr (Or.inl ⟨hFourteen,by omega,by omega,by omega, by omega,by omega,by omega,by omega⟩))",
   "· exact Or.inr (Or.inr (Or.inr ⟨hFifteen,by omega,by omega,by omega, by omega,by omega,by omega,by omega⟩))"
  ].join("\n");
  ck("source-tuple","four result branch placements",A.proof.slice(A.proof.lastIndexOf("rcases hChoices")).replace(/\s/g,""),expectedTail.replace(/\s/g,""));

  ck("source-rewrite","mixed growing rewrite exact",B.proof.includes("rw [hMK,hPrevious,hLower,hPreviousBack,hBack] at hBalance"),true);
  B.physicalRewrite("hBalance",["hMK","hPrevious","hLower","hPreviousBack","hBack"]);
  type("mixed normalized growing balance",B.facts.hBalance,"K+10*(mn+1)=M+10");
  B.lin("hMLo","9≤M",[fact("hMC_7"),fact("hBack",10),fact("hMC_4")]);B.local("hMLo");
  B.lin("mixedExact","M=K+10*mn",[fact("hBalance",-1)]);
  B.unique("hNextLow","mn",10,1,18,
    [fact("hMLo"),fact("hSmall"),fact("mixedExact",-1)],
    [fact("hMC_0"),fact("mixedExact"),nat("K")]);B.local("hNextLow");
  B.lin("Moutput","M=K+10",[fact("mixedExact"),fact("hNextLow",10)]);
  const mixed=chain(B.sig.result);ck("result","mixed two complete fields",mixed.length,2);
  type("mixed M result",B.abstract(mixed[0]),B.facts.Moutput);type("mixed lower result",B.abstract(mixed[1]),B.facts.hNextLow);
  ck("source-tuple","mixed exact assembly",B.proof.includes("exact ⟨by omega,hNextLow⟩"),true);

  ck("proof-coverage","all first typed arithmetic goals",[...A.proof.matchAll(/\bhave (\w+) :(?!=)/g)].map(m=>m[1]),["hJNextLow","hCNextLow","hBLo","hBNextLow","hFRange","hKNextLow","hOne","hKNine","hKNextBack","hJNine","hJNextBack","hCEighteen","hCombined","hKOne"]);
  ck("proof-coverage","all mixed typed arithmetic goals",[...B.proof.matchAll(/\bhave (\w+) :(?!=)/g)].map(m=>m[1]),["hMLo","hNextLow"]);
  ck("proof-coverage","one zero split",[...A.proof.matchAll(/\bby_cases\b/g)].length,1);
  ck("proof-coverage","two public choice splits",[...A.proof.matchAll(/\brcases hChoices\b/g)].length,2);
  ck("proof-coverage","no mixed case split",/\b(by_cases|rcases)\b/.test(B.proof),false);
  ck("certificates","96 fresh affine certificates",certificates.length,96);
  ck("certificates","25 universal rounding arguments",roundings.length,25);
  ck("certificates","nine exhaustive source branch records",cases.length,9);
  const parentName="growing_nine_mixed_five_six_profile",parentSig=H.signature(F.parent.raw,parentName),parentParams=H.binders(parentSig.header,parentName);
  ck("generalization","old/new first12 parameters",parentParams.slice(0,12),H.binders(B.sig.header,B.target.name).slice(0,12));
  type("old selected-output domain",parentParams[12].type,"k i=5 ∨ k i=6");type("new small-output domain",B.physicalTypes.hSmall,"k i≤8");
  type("retained first two conclusions",chain(parentSig.result).slice(0,2).join(" ∧ "),B.sig.result);
  ck("free-port","mixed after-reflected bit absent from result",/\bmbn\b/.test(B.abstract(B.sig.result)),false);
  ck("free-port","mixed after-reflected bit absent from domain",B.target.types.some(t=>/backCarry m N \(i\+1\)/.test(t)),false);
  ck("API","no F admissibility",A.target.types.some(t=>t==="Admissible W f"),false);
  ck("API","no next-column room",E.targets.some(t=>t.types.some(x=>/i\+1\s*[<≤]/.test(x))),false);
  const one=H.signature(F.existingOneEleven.raw,"growing_matched_one_eleven_frame");
  ck("duplicate-scope","held one-eleven equal-inlet header",one.binders.includes("carry q i=h")&&one.binders.includes("backCarry q L (i-1)=h"),true);
  ck("duplicate-scope","new mixed0/1 inlet",B.physicalTypes.hLower==="carry m i=0"&&B.physicalTypes.hPreviousBack==="backCarry m N (i-1)=1",true);
  const ae=JSON.parse(F.authorExecution.raw),be=JSON.parse(F.buildExecution.raw);
  ck("author-passive-binding","254/11",[ar.check_count,ar.finding_count],[254,11]);
  ck("author-passive-binding","source/audit",[ar.source.git_blob,ar.audit.git_blob],[F.source.pin.git_blob,F.audit.pin.git_blob]);
  ck("author-passive-binding","one build/comparison",[be.builds,re.history.author_comparisons],[1,1]);
  ck("author-passive-binding","source/audit edits0",[re.history.source_edits,re.history.audit_edits],[0,0]);
  ck("author-passive-binding","native/old replay0",[ar.native,ar.old_proof_replays],[0,0]);
  ck("author-passive-binding","status",ae.status,"PASS_SOURCE_COMPARISON_ONLY");ck("author-passive-binding","report locator",ae.report.git_blob,F.authorReport.pin.git_blob);
  ck("scope","source-only",md.status,"SOURCE_ONLY_UNCOMPILED");ck("scope","Foundation identity",md.foundation_source,I.foundation_source.git_blob);
  findings.push(
   "Exact source/audit and all ten complete independent-review inputs match their byte, SHA256 and Git identities.",
   "Both complete full23/full13 domains and results bind all36 imported-audit operands. Source and audit each contain the two qualified axiom queries.",
   "The only source import is the established Foundation; all four required namespaces are opened, with no hole, fresh axiom or unavailable contradiction tactic.",
   "Four helpers are literal08606 copies under the existing362/18 peer. No helper, parent proof, author suite or native stage was rerun.",
   "All ten helper calls,56 dependent operands and45 complete column-constraint fields are checked.",
   "Reflected J/C zero and current lower J/C zero give next lower J/C zero. Reflected B one with lowerB one gives B>=9 and next lowerB one.",
   "The next-lower-K nonzero branch forces K9/nextBackK0/J9/nextBackJ0/C18, contradicting reflectedCzero; next lowerK is0.",
   "The SAME four nongrowing maps give F+11=16K+8*nextBackK+4*nextBackJ+2*nextBackC+nextBackB.",
   "F in5..15 and the binary after-bits imply1<=16K<=26, so the unique natural K is1.",
   "The four supplied F disjuncts uniquely determine weighted residues0/1/9/10 without selecting any reflected-after bit in advance.",
   "Rows are F5/J3/C6/B12/reflected0000; F6/J3/C6/B12/0001; F14/J4/C8/B16/1001; F15/J4/C8/B17/1010. Every next-lower tuple is0001.",
   "The mixed theorem retains previousM9/lowerM0/previous-and-currentBackM1 and derives M=K+10*nextLowerM from the SAME growing map.",
   "M>=9 and K<=8 give1<=10*nextLowerM<=18, hence nextLowerM1 and M=K+10. Next reflectedM remains free.",
   "Every fresh arithmetic obligation is covered by96 exact affine certificates and25 universal integer-rounding arguments, using only the displayed disjuncts and Nat-zero case.",
   "The mixed theorem extends the old K5-or6 domain to K<=8. The separately held one-eleven theorem has an equal-inlet phase and is not applied.",
   "Source/API/mathematical review only: no actual24 attachment, finite-word realization, Lean compilation, object, admission, activation or original196 closure."
  );
 }catch(e){error={name:e.name,message:e.message,stack:String(e.stack||"")};}
 return{schema:"p196-three-five-six-fourteen-fifteen-independent-review-v1",reviewer:"verification_route / original387; Root relay only",
  decision:error||checks.some(c=>!c.ok)?"FAIL_REVIEW_CHECKER":"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",
  source:F.source.pin,audit:F.audit.pin,checks:checks.length,findings:findings.length,error,
  counts:{public_arities:[23,13],audit_arguments:36,helper_calls:calls.length,helper_arguments:arguments.length,column_fields:projections.length,new_affine_certificates:certificates.length,new_universal_roundings:roundings.length,source_branch_records:cases.length},
  check_results:checks,typed_calls:calls,typed_arguments:arguments,projection_records:projections,new_affine_certificates:certificates,new_integer_roundings:roundings,source_branch_records:cases,
  contexts:contexts.map(c=>({name:c.name,parent:c.parent||null,physical_types:c.physicalTypes,scalar_facts:c.facts,derivations:c.derivations})),
  finding_results:findings,reuse:{helper_source:F.parent.pin,peer362:F.parentPeer.pin,author_reproduction:F.repro.pin,author_report:F.authorReport.pin,author_input:I.author_complete_input},
  scope:{source_only:true,native:0,host:0,source_edits:0,audit_edits:0,old_suite_replay:0,helper_reproof:0,author_replay:0,enumeration:0,actual24_edits:0}};
}
