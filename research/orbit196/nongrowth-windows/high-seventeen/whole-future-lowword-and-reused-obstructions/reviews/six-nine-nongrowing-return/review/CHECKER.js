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

function reviewSixNine19(I) {
 const F=I.files,E=I.expectations,P=e3Parser(),L=e3Linear(P);
 const checks=[],calls=[],argumentsChecked=[],projectionRecords=[],certificates=[],quotients=[],sourceGoals=[],branchRecords=[],normalizations=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b), compact=s=>s.replace(/\s+/g,"");
 function ck(group,label,actual,expected){const ok=same(actual,expected);checks.push({id:checks.length+1,group,label,ok,actual,expected});if(!ok)throw Error(group+": "+label);}
 function type(label,a,b){const x=typeof a==="string"?P.parse(a):a,y=typeof b==="string"?P.parse(b):b;ck("type",label,P.key(x),P.key(y));}
 function scalar(t){let z=typeof t==="string"?P.parse(t):t;for(const [name,term]of Object.entries(atoms).sort((a,b)=>b[1].length-a[1].length))z=P.rewrite(z,P.parse(term),{v:name}).term;return P.show(z);}
 const atoms={W1:"w (i-1)",W2:"w i"};
 for(const q of ["s","v"]){
   for(let j=0;j<3;j++)atoms[q.toUpperCase()+j]=q+" "+["(i-2)","(i-1)","i"][j];
   for(let j=0;j<4;j++){atoms[q+"l"+j]="carry "+q+" "+["(i-2)","(i-1)","i","(i+1)"][j];atoms[q+"b"+j]="backCarry "+q+" L "+["(i-2)","(i-1)","i","(i+1)"][j];}
 }
 const splitOr=t=>t.op==="∨"?[t.a,...splitOr(t.b)]:[t];
 function firstConj(t,n){const fields=[];for(let j=0;j<n;j++){if(t.op!=="∧")throw Error("Missing conjunction "+j);fields.push(t.a);t=t.b;}return{fields,tail:t};}
 const term=fact=>({fact}), neg=fact=>({fact,mult:-1}), mult=(fact,n)=>({fact,mult:n}), nat=x=>({nat:x}), con=x=>({constant:x});
 let scope="common",facts={},report;
 function put(name,t,origin){facts[name]=t;return{scope,name,type:t,origin};}
 function affine(name,goal,terms){
   const r=L.certificate(P.parse(goal),terms,k=>{if(!facts[k])throw Error("Missing fact "+scope+":"+k);return P.parse(facts[k]);});
   ck("new-affine",scope+":"+name,r.ok,true);certificates.push({scope,name,goal,certificate:r});put(name,goal,"new exact signed affine certificate");
 }
 function quotient(name,q,sum,lo,hi,lowFact,highFact,loTerms,hiTerms){
   type(scope+":"+name+" lower column",facts[lowFact],"10*"+q+"≤"+sum);
   type(scope+":"+name+" upper column",facts[highFact],sum+"≤10*"+q+"+9");
   affine(name+"NumeratorLower",lo+"≤"+sum,loTerms);
   affine(name+"NumeratorUpper",sum+"≤"+hi,hiTerms);
   const lower=Math.max(0,Math.ceil((lo-9)/10)),upper=Math.floor(hi/10);
   ck("new-Nat-rounding",scope+":"+name+" valid numerator interval",0<=lo&&lo<=hi,true);
   ck("new-Nat-rounding",scope+":"+name+" unique quotient",lower,upper);
   quotients.push({scope,name,variable:q,numerator:sum,interval:[lo,hi],quotient_interval:[lower,upper],lower_column:facts[lowFact],upper_column:facts[highFact],rule:"10*q<=sum<=10*q+9 with Nat q; intersect ceil((lower-9)/10)..floor(upper/10).",universal:true});
   put(name,q+"="+lower,"integer quotient interval");
 }
 function natZero(name,v,upper){
   type(scope+":"+name+" upper",facts[upper],v+"≤0");
   put(name,v+"=0","Nat nonnegativity and upper zero");
   branchRecords.push({scope,name,rule:"Nat zero from upper zero",premise:facts[upper],conclusion:facts[name]});
 }
 function proved(sourceName,physical,proofName=sourceName){
   if(!facts[proofName])throw Error("Missing proved source goal "+scope+":"+sourceName);
   type(scope+":"+sourceName+" exact source goal",scalar(physical),facts[proofName]);
   sourceGoals.push({scope,name:sourceName,physical,scalar:facts[proofName],proofName});
 }
 try {
  ck("scope","input schema",I.schema,"p196-independent-six-nine19-input-v1");
  for(const [id,entry]of Object.entries(F)){
   ck("custody",id+" complete text",typeof entry.raw,"string");
   const pin=U.pin(entry.raw);
   for(const k of ["bytes","sha256","git_blob"])ck("custody",id+" "+k,pin[k],entry.pin[k]);
   ck("custody",id+" whole readback",entry.custody.whole_read,true);
   if(E.pins[id])ck("scope","selected "+id,pin.git_blob,E.pins[id]);
  }
  const src=F.source.raw,aud=F.audit.raw,donor=F.donorSource.raw;
  const sig=H.signature(src,E.endpoint),asig=H.signature(aud,E.auditEndpoint),bs=H.binders(sig.header,E.endpoint),abs=H.binders(asig.header,E.auditEndpoint);
  ck("API","public full19 names",bs.map(x=>x.name),E.args);
  ck("API","audit full19 names",abs.map(x=>x.name),E.args);
  ck("API","one new public declaration",[...src.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[E.endpoint]);
  ck("API","exact three copied private declarations",[...src.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),E.helpers);
  ck("API","one imported audit declaration",[...aud.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[E.auditEndpoint]);
  bs.forEach((b,j)=>{type("public argument "+b.name,b.type,E.types[j]);type("audit argument "+b.name,abs[j].type,b.type);});
  type("complete imported audit result",asig.result,sig.result);
  ck("imports","Foundation only",[...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]);
  ck("imports","audit selected module",[...aud.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[E.module]);
  ck("namespace","exact declaration namespace",src.includes("namespace "+E.module+"\n")&&src.includes("end "+E.module+"\n"),true);
  for(const [id,raw]of [["source",src],["audit",aud]]){
   ck("lexical",id+" required open namespaces",raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"),true);
   ck("lexical",id+" explicit binders",raw.includes("set_option autoImplicit false"),true);
   ck("lexical",id+" synchronous elaboration",raw.includes("set_option Elab.async false"),true);
   ck("lexical",id+" no holes or new axioms",/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(raw.replace(/\/-[\s\S]*?-\//g,"")),false);
   ck("audit",id+" qualified axiom query",[...raw.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),[E.module+"."+E.endpoint]);
  }
  const md=JSON.parse(F.metadata.raw),dp=JSON.parse(F.donorPeer.raw),dr=JSON.parse(F.donorReport.raw),ar=JSON.parse(F.authorReport.raw),ap=JSON.parse(F.authorRepro.raw);
  ck("metadata","full19",md.full_arity,19);ck("metadata","caller list",md.arguments,E.args);
  ck("metadata","whole public type",compact(md.complete_type),compact(sig.type));
  ck("metadata","selected source",md.source.git_blob,E.pins.source);ck("metadata","selected audit",md.audit.git_blob,E.pins.audit);
  ck("reuse","donor peer549/16",[dp.checks,dp.findings,dr.checks,dr.findings],[549,16,549,16]);
  ck("reuse","donor selected source",dp.source.git_blob,E.pins.donorSource);
  ck("reuse","donor source-only status",dp.decision,"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED");
  ck("author","bound194/12",[ar.check_count,ar.finding_count],[194,12]);
  ck("author","one completed comparison",ap.author.comparison_invocations,1);
  ck("author","no failed comparison",ap.author.failed_comparisons,0);
  ck("author","candidate unchanged",[ap.author.source_corrections,ap.author.audit_corrections],[0,0]);
  ck("author","one unexecuted checker preparation adjustment",ap.author.preexecution_checker_adjustments,1);
  ck("author","report source/audit",[ar.source.git_blob,ar.audit.git_blob],[E.pins.source,E.pins.audit]);
  const helperSigs={};
  for(const name of E.helpers){
   const a=H.block(src,name),b=H.block(donor,name);
   ck("literal-reuse",name+" whole exact body",a,b);
   if(name!=="back_bit")helperSigs[name]=H.signature(a.replace(/^private /,""),name);
   ck("literal-reuse",name+" remains private",a.startsWith("private theorem "+name),true);
  }
  type("copied column constraint complete result",helperSigs.column_constraints.result,E.columnsResult);
  type("copied balance complete result",helperSigs.nongrowing_balance.result,E.balanceResult);
  ck("copied-interface","constraint full5",H.binders(helperSigs.column_constraints.header,"column_constraints").map(b=>b.name),["q","L","i","ha","hi"]);
  ck("copied-interface","balance full6",H.binders(helperSigs.nongrowing_balance.header,"nongrowing_balance").map(b=>b.name),["q","L","i","ha","hi","hGrow"]);
  const out=firstConj(P.parse(sig.result),8),outRows=splitOr(out.tail).map(P.chain);
  ck("API","three final alternatives",outRows.length,3);
  out.fields.forEach((t,j)=>type("shared result field "+j,t,E.common[j]));
  outRows.forEach((r,j)=>{ck("API","row "+j+" complete field count",r.length,E.outputRows[j].length);r.forEach((t,k)=>type("row "+j+" field "+k,t,E.outputRows[j][k]));});
  const bm=Object.fromEntries(bs.map(b=>[b.name,b.type])),inputRows=splitOr(P.parse(bm.hRows));
  ck("API","three exact inlet alternatives",inputRows.length,3);
  inputRows.forEach((r,j)=>{const fs=P.chain(r);ck("API","inlet row "+j+" field count",fs.length,E.inputRows[j].length);fs.forEach((t,k)=>type("inlet row "+j+" field "+k,t,E.inputRows[j][k]));});
  const proof=src.slice(src.indexOf(sig.header)+sig.header.length+2,src.indexOf("\n#print axioms")).trim();
  const goals=[...proof.matchAll(/\bhave (\w+)\s*:(?!=)([\s\S]*?)\s*:=/g)].map(m=>[m[1],m[2].trim()]);
  ck("source-goals","all22 typed goal occurrences",goals.length,E.localGoals.length);
  goals.forEach((g,j)=>{ck("source-goals","goal "+j+" name",g[0],E.localGoals[j][0]);type("goal "+j+" result",g[1],E.localGoals[j][1]);});
  ck("source-control","four complete inlet case splits",(proof.match(/rcases hRows with hEleven \| hTwelve \| hNine/g)||[]).length,4);
  ck("source-control","all33 public omega sites accounted",(proof.match(/\bomega\b/g)||[]).length,33);
  ck("source-control","complete shared tuple",compact(proof).includes("refine⟨"+E.commonNames.join(",")+",?_⟩"),true);
  const indexRules={hTwoNext:P.parse("(i-2)+1=i-1"),hOneNext:P.parse("(i-1)+1=i")};
  for(const [name,t]of Object.entries(indexRules)){
   const c=L.indexCertificate(t,"room2");ck("new-index",name,c.ok,true);
   normalizations.push({name,goal:P.show(t),certificate:c});
  }
  const physical={},scalarBase={};
  for(const c of E.calls){
   const m=new RegExp("\\bhave "+c.id+" := ([^\\n]+)").exec(proof);
   ck("source-call",c.id+" present",!!m,true);
   const ws=H.words(m[1]),args=ws.slice(1),expect=[c.q,"L",c.at,c.ha,c.hi,...(c.hg?[c.hg]:[])];
   ck("source-call",c.id+" helper",ws[0],c.kind);
   ck("source-call",c.id+" complete arity",args.length,expect.length);
   args.forEach((a,j)=>{ck("source-call",c.id+" operand "+(j+1),compact(a),compact(expect[j]));argumentsChecked.push({call:c.id,index:j+1,term:a});});
   type(c.id+" admissibility argument",bm[c.ha],"Admissible L "+c.q);
   const hiType=P.sub(P.parse("i<L"),{i:P.parse(c.at)});
   if(c.hi==="hRoom.2")type(c.id+" original room projection",hiType,P.project(P.parse(bm.hRoom),[2]));
   else {const r=L.indexCertificate(hiType,"room2");ck("new-index",c.id+" index room",r.ok,true);normalizations.push({name:c.id+" room",goal:P.show(hiType),certificate:r});}
   if(c.hg)type(c.id+" SAME nongrowth",bm[c.hg],"carry "+c.q+" L=0");
   let t=P.sub(P.parse(helperSigs[c.kind].result),{q:P.parse(c.q),L:P.parse("L"),i:P.parse(c.at)});
   const rewriteEvidence=[];
   if(c.map){
    const e=P.parse(bm[c.map]),r=P.rewrite(t,e.a,e.b);ck("map-transport",c.id+" actual map occurrence",r.hits,1);t=r.term;
    rewriteEvidence.push({premise:c.map,equality:bm[c.map],hits:r.hits});
   }
   if(c.shift){
    const e=indexRules[c.shift],r=P.rewrite(t,e.a,e.b);ck("index-transport",c.id+" successor alias applied",r.hits>0,true);t=r.term;rewriteEvidence.push({premise:c.shift,equality:P.show(e),hits:r.hits});
   }
   physical[c.id]=t;
   if(c.kind==="column_constraints"){
    const fs=P.chain(t);ck("column-interface",c.id+" all9 fields",fs.length,9);
    fs.forEach((field,j)=>{const id=c.scalar+"."+(j+1);scalarBase[id]=scalar(field);projectionRecords.push({call:c.id,field:j+1,physical:P.show(field),scalar:scalarBase[id]});});
   }else scalarBase[c.scalar]=scalar(t);
   calls.push({name:c.id,helper:c.kind,args,complete_type:P.show(t),rewrites:rewriteEvidence});
  }
  ck("source-call","six constraints",calls.filter(c=>c.helper==="column_constraints").length,6);
  ck("source-call","five balances",calls.filter(c=>c.helper==="nongrowing_balance").length,5);
  ck("source-call","all60 helper arguments",argumentsChecked.length,60);
  ck("column-interface","all54 source constraint fields",projectionRecords.length,54);
  for(const s of ["rw [hTwoNext] at hSBeforeC hVBeforeC","rw [hOneNext] at hSPrevC hVPrevC",
   "rw [hSBeforeMap,hTwoNext] at hSBeforeBalance","rw [hSPrevMap,hOneNext] at hSPrevBalance",
   "rw [hSMap] at hSNowBalance","rw [hVPrevMap,hOneNext] at hVPrevBalance","rw [hVMap] at hVNowBalance"])
   ck("source-transport",s,proof.includes(s),true);
  const auditBody=aud.slice(aud.indexOf(asig.header)+asig.header.length+2,aud.indexOf("\n#print axioms")).trim(),aw=H.words(auditBody);
  ck("audit","fully qualified exact application",aw.slice(0,3),["by","exact",E.module+"."+E.endpoint]);
  ck("audit","all19 operands",aw.slice(3),E.args);
  const commonGoalMap={hVLPrev:"VLPrev",hVBBefore:"VBBefore",hVPrev:"VPrev",hVLNow:"VLNow",hVNowBound:"VNowBound",hVLNext:"VLNext",hVBNow:"VBNow",hVBPrev:"VBPrev",hWPrev:"WPrev"};
  for(let row=0;row<3;row++){
   scope=["eleven","twelve","nine"][row];
   const rowFields=P.chain(inputRows[row]),assumptions=[bm.hSBefore,bm.hSLPrev,bm.hSBBefore,...rowFields.map(P.show)],substitutions={},inputTrace=[],extra=[];
   for(let j=0;j<assumptions.length;j++){
    const physicalTerm=P.parse(assumptions[j]),a=P.parse(scalar(physicalTerm));
    inputTrace.push({physical:assumptions[j],scalar:P.show(a)});
    if(a.op==="="&&a.a.v&&a.b.n!==undefined){if(substitutions[a.a.v]&&substitutions[a.a.v].n!==a.b.n)throw Error("Inconsistent input rewrite");substitutions[a.a.v]=a.b;}
    else extra.push(P.show(a));
   }
   const expectedSub=row===0?{S0:6,sl1:0,sb0:0,S1:4,S2:11,sl2:0,sl3:1,sb1:0,sb2:1}:row===1?{S0:6,sl1:0,sb0:0,S1:4,S2:12,sl2:0,sl3:1,sb1:0,sb2:1,sb3:0}:{S0:6,sl1:0,sb0:0,S1:14,S2:9,sl2:1,sl3:1,sb1:1,sb2:1,sb3:1};
   ck("case-inlet",scope+" exact constant source facts",Object.fromEntries(Object.entries(substitutions).map(([k,v])=>[k,v.n])),expectedSub);
   ck("case-inlet",scope+" additional inequality count",extra.length,row===1?1:0);
   facts=Object.fromEntries(Object.entries(scalarBase).map(([k,t])=>[k,P.show(P.sub(P.parse(t),substitutions))]));
   if(row===1){type("twelve exact inherited sum bound",extra[0],"vl2+vb3≤1");put("GuardSum",extra[0],"literal hRows second branch");}
   branchRecords.push({scope,input_rewrites:inputTrace,constant_substitutions:substitutions,additional_inlets:extra});
   const base=row===2?13:12;
   affine("VBefore","V0="+base+"+sl0",[term("BS0")]);
   affine("VBeforeLower","12≤V0",[term("VBefore"),nat("sl0"),con(base-12)]);
   affine("VBeforeUpper","V0≤14",[neg("VBefore"),term("SC0.2"),con(13-base)]);
   put("VBeforeRange","12≤V0 ∧ V0≤14","conjunction of two independently certified bounds");
   quotient("VLPrev","vl1","V0+vl0",12,15,"VC0.6","VC0.7",[term("VBeforeLower"),nat("vl0")],[term("VBeforeUpper"),term("VC0.2")]);
   quotient("VBBefore","vb0","V0+vb1",12,15,"VC0.8","VC0.9",[term("VBeforeLower"),nat("vb1")],[term("VBeforeUpper"),term("VC0.5")]);
   affine("VPrev","V1=9",[term("BS1")]);
   quotient("VLNow","vl2","V1+vl1",10,10,"VC1.6","VC1.7",[term("VPrev"),term("VLPrev")],[neg("VPrev"),neg("VLPrev")]);
   affine("VNow",row===0?"V2=2+sb3":row===1?"V2=4":"V2=0",[term("BS2")]);
   affine("VNowBound","V2≤4",row===0?[neg("VNow"),term("SC2.5"),con(1)]:row===1?[neg("VNow")]:[neg("VNow"),con(4)]);
   quotient("VLNext","vl3","V2+vl2",1,5,"VC2.6","VC2.7",[nat("V2"),term("VLNow")],[term("VNowBound"),neg("VLNow")]);
   quotient("VBNow","vb2","V2+vb3",0,5,"VC2.8","VC2.9",[nat("V2"),nat("vb3")],[term("VNowBound"),term("VC2.5")]);
   quotient("VBPrev","vb1","V1+vb2",9,9,"VC1.8","VC1.9",[term("VPrev"),term("VBNow")],[neg("VPrev"),neg("VBNow")]);
   affine("WPrev","W1=9",[term("BV1"),mult("VPrev",2),term("VLPrev"),term("VBNow"),mult("VLNow",-10),mult("VBPrev",-10)]);
   affine("WRaw","W2=2*V2+1+vb3",[term("BV2"),term("VLNow"),mult("VLNext",-10),mult("VBNow",-10)]);
   if(row===0){
    affine("WNow","W2=5+2*sb3+vb3",[term("WRaw"),mult("VNow",2)]);
    affine("WLower","5≤W2",[term("WNow"),{nat:"sb3",mult:2},nat("vb3")]);
    affine("WUpper","W2≤8",[neg("WNow"),mult("SC2.5",2),term("VC2.5")]);
   }else if(row===1){
    affine("VBNextUpper","vb3≤0",[term("GuardSum"),term("VLNow")]);natZero("VBNext","vb3","VBNextUpper");
    affine("WNow","W2=9",[term("WRaw"),mult("VNow",2),term("VBNext")]);
   }else{
    affine("WNow","W2=1+vb3",[term("WRaw"),mult("VNow",2)]);
    affine("WLower","1≤W2",[term("WNow"),nat("vb3")]);
    affine("WUpper","W2≤2",[neg("WNow"),term("VC2.5")]);
   }
   proved("hVBeforeRange",E.localGoals[2][1],"VBeforeRange");
   for(const [n,p]of Object.entries(commonGoalMap))proved(n,E.localGoals.find(g=>g[0]===n)[1],p);
   const start=row===0?12:row===1?15:19,stop=row===0?15:row===1?19:22;
   for(let j=start;j<stop;j++)proved(E.localGoals[j][0],E.localGoals[j][1],{hVBefore:"VBefore",hVNow:"VNow",hWNow:"WNow",hVBNext:"VBNext"}[E.localGoals[j][0]]);
   const projected=P.project(rowFields.reduceRight((b,a)=>b?{op:"∧",a,b}:a,null),[2,1]);
   type(scope+" direct inlet result projection",projected,outRows[row][0]);
   const rowProofNames=row===1?["VBefore","VNow","VBNext","WNow"]:["VBefore","VNow","WNow","WLower","WUpper"];
   rowProofNames.forEach((n,j)=>{type(scope+" final correlated result "+(j+1),scalar(outRows[row][j+1]),facts[n]);branchRecords.push({scope,result_field:j+2,type:P.show(outRows[row][j+1]),proved_by:n,certificate_type:facts[n]});});
   const commonProofs=["VLPrev","VLNow","VLNext","VBBefore","VBPrev","VBNow","VPrev","WPrev"];
   commonProofs.forEach((n,j)=>type(scope+" common return "+E.commonNames[j],scalar(out.fields[j]),facts[n]));
   if(row===0)ck("free-port",scope+" both reflected-after variables not fixed by inlet",!substitutions.sb3&&!substitutions.vb3,true);
   if(row===2)ck("free-port",scope+" V reflected-after variable not fixed by inlet",!substitutions.vb3,true);
   branchRecords.push({scope,final_common:commonProofs.map(n=>facts[n]),final_fields:rowProofNames.map(n=>facts[n]),free_reflected_after:row===0?["sb3","vb3"]:row===1?[]:["vb3"]});
  }
  for(const x of [
   "exact Or.inl ⟨hEleven.2.1,hVBefore,hVNow,hWNow,by omega,by omega⟩",
   "exact Or.inr (Or.inl ⟨hTwelve.2.1,hVBefore,hVNow,hVBNext,hWNow⟩)",
   "exact Or.inr (Or.inr ⟨hNine.2.1,hVBefore,hVNow,hWNow,by omega,by omega⟩)"])
   ck("final-source-tuple",x,compact(proof).includes(compact(x)),true);
  ck("scope","no W admissibility premise",bs.some(b=>compact(b.type)==="AdmissibleLw"),false);
  ck("scope","no W growth premise",bs.some(b=>/carry w/.test(b.type)),false);
  ck("scope","room exactly original1<i andi<L",compact(bm.hRoom),"1<i∧i<L");
  ck("scope","no extra guard import or premise",/DoubleLowGuard|double_guard/.test(sig.header),false);
  ck("scope","source has no actual-orbit operation",/\borbit\b|\bCanonical\b|\bPalindrome\b/.test(proof),false);
  ck("scope","free ports in first result row",outRows[0].map(P.show).join(" ").includes("backCarry")&&E.outputRows[0][3].includes("backCarry v L (i+1)"),true);
  ck("scope","no old proof or native execution",[I.scope.native,I.scope.host,I.scope.old_program_replay,I.scope.actual_source_edits],[0,0,0,0]);
  const findings=[
   "Exact full19 source and fully applied audit pass source/interface and newly added universal arithmetic review; no native execution occurred.",
   "All nineteen arguments, their complete types and the whole result are checked. The only admissibility premises concern the SAME S and V words.",
   "The three private helpers are literal copies of independently closed donor4d074/549+16. Their proof bodies and earlier scalar suites were reused without replay.",
   "Six complete column-constraint calls and five SAME nongrowing balances account for all sixty new helper operands; all fifty-four constraint fields are transported with exact indices.",
   "Both Nat subtraction aliases are justified from 1<i and i<L. The theorem adds no i+1<L premise.",
   "The source's three inlet alternatives are exhaustive as stated. Every case independently derives Vprevious=Wprevious9 and the eight common carry/reflected/value fields.",
   "The earliest V coefficient is12+incomingSLow in the first two cases and13+incomingSLow in the third; both outgoing lower and reflected earliest V carries are exactly one.",
   "The eleven case retains S-after-back and V-after-back as independent actual variables, returns Vcurrent2+Safter and Wcurrent5+2*Safter+Vafter, and certifies5<=Wcurrent<=8.",
   "The twelve case uses its existing lowerVcurrent+Vafter<=1 inlet after deriving lowerVcurrent1; this forces Vafter0, Vcurrent4 and Wcurrent9.",
   "The nine case returns Vcurrent0 and Wcurrent1+Vafter, preserving the free reflected-after V bit and bounds1..2.",
   "Every local typed arithmetic result, all common tuple projections and all final correlated alternatives match the source. Anonymous final omega bounds are independently certified.",
   "The new proof is checked with exact signed affine certificates and unique Nat quotient intervals; no bounded array census, orbit search or imported helper reproof is used.",
   "Source/audit private and public namespace visibility and all fully qualified axiom queries are explicit. The imported audit applies the complete nineteen-argument theorem.",
   "No W admissibility, W growth, new Double guard, extra room or earlier canonical-w identification is introduced.",
   "The author194/12 comparison and its one unexecuted checker preparation adjustment are retained as provenance only; candidate source/audit corrections remain zero.",
   "This generic SOURCE_ONLY_UNCOMPILED conclusion establishes no actual196 realization or full branch closure, and carries no native admission credit."
  ];
  report={schema:"p196-independent-six-nine19-review-v1",reviewer:"verification_route/387",decision:"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",source:F.source.pin,audit:F.audit.pin,module:E.module,endpoint:E.endpoint,full_arity:19,checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,counts:{source_calls:calls.length,helper_arguments:argumentsChecked.length,audit_arguments:19,column_fields:projectionRecords.length,typed_source_goal_occurrences:goals.length,new_affine_certificates:certificates.length,new_universal_quotient_cuts:quotients.length,new_index_certificates:normalizations.filter(x=>x.certificate).length,source_goal_instances:sourceGoals.length,common_fields:8,final_rows:[6,5,6]},complete_type:sig.type,typed_calls:calls,typed_arguments:argumentsChecked,projection_records:projectionRecords,new_affine_certificates:certificates,new_integer_roundings:quotients,source_goal_records:sourceGoals,branch_records:branchRecords,index_normalizations:normalizations,reuse:{donor:{source:F.donorSource.pin,peer:F.donorPeer.pin,report:F.donorReport.pin,checks:549,findings:16,helper_proof_replay:false},Foundation:F.foundation.pin,author:{reproduction:F.authorRepro.pin,report:F.authorReport.pin,comparisons:1,replayed:false}},history:{source_corrections:0,audit_corrections:0,reviewer_corrections:I.reviewer_history?.corrections||0,failed_review_invocations:I.reviewer_history?.failed_invocations||0,preexecution_lookup_note:I.lookup_history},scope:{native:0,host:0,old_program_replay:0,orbit_enumeration:0,actual_source_edits:0,registry_mutation:0,source_only:true}};
 }catch(e){report={schema:"p196-independent-six-nine19-review-v1",reviewer:"verification_route/387",decision:"FAIL_INDEPENDENT_SOURCE_REVIEW",source:F.source?.pin,audit:F.audit?.pin,error:String(e?.stack||e),checks:checks.length,check_results:checks,typed_calls:calls,new_affine_certificates:certificates,new_integer_roundings:quotients,source_goal_records:sourceGoals,scope:{native:0,host:0,old_program_replay:0}};}
 return report;
}
