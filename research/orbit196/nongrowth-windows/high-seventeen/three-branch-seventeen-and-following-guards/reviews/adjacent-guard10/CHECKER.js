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


function reviewAdjacentTen(I){
 const F=I.files,E=I.expectations,P=e3Parser(),L=e3Linear(P),checks=[],facts={},calls=[],argumentsLedger=[],certificates=[],projections=[],rewrites=[];
 let error=null;
 const canonical=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canonical):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]))):x;
 const equal=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 function check(group,label,a,b){const ok=equal(a,b);checks.push({group,label,ok,actual:a,expected:b});if(!ok)throw Error(group+": "+label);}
 function termSignature(src,name){
  const marker="theorem "+name,start=src.indexOf(marker),after=start+marker.length,stack=[],C={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
  if(start<0)throw Error("Missing theorem "+name);
  for(let p=after;p<src.length;p++){const c=src[p];if(!stack.length&&src.slice(p,p+2)===":="){end=p;break;}if(!stack.length&&colon<0&&c===":")colon=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Header delimiter "+name);}
  if(colon<0||end<0)throw Error("Incomplete theorem "+name);
  return{header:src.slice(start,end),binders:src.slice(after,colon),result:src.slice(colon+1,end).trim()};
 }
 function ast(s){return P.parse(s.replace(/_root_\./g,""));}
 function normalize(s){try{return P.key(ast(s));}catch(_){const m=/^∀\s+(\w+),/.exec(X.strip(s));if(m)s="∀ idx,"+X.subst(X.strip(s).slice(m[0].length),{[m[1]]:"idx"});return s.replace(/\s+/g,"").replace(/_root_\./g,"");}}
 function typed(label,a,b){check("type",label,normalize(a),normalize(b));}
 function add(name,type,origin){facts[name]=type;return {name,type,origin};}
 function proj(name,type,path,expected){const actual=X.project(type,path);typed(name,actual,expected);projections.push({name,path,type:actual});return actual;}
 function cert(name,goal,terms,extra={}){
  const r=L.certificate(ast(goal),terms,k=>ast(extra[k]??facts[k]??(()=>{throw Error("Unknown fact "+k)})()));
  check("new-universal-affine",name,r.ok,true);certificates.push({name,goal,temporary:extra,...r});if(!Object.keys(extra).length)add(name,goal,"certificate");
 }
 function simplify(t){t=P.norm(t);if(!t.op)return t;const a=simplify(t.a),b=simplify(t.b),op=t.op;
  if(op==="∧"){if(a.bool===false||b.bool===false)return{bool:false};if(a.bool===true)return b;if(b.bool===true)return a;}
  if(op==="∨"){if(a.bool===true||b.bool===true)return{bool:true};if(a.bool===false)return b;if(b.bool===false)return a;}
  if(a.n!==undefined&&b.n!==undefined&&["=","≠","≤","<","≥",">"].includes(op))return{bool:op==="="?a.n===b.n:op==="≠"?a.n!==b.n:op==="≤"?a.n<=b.n:op==="<"?a.n<b.n:op==="≥"?a.n>=b.n:a.n>b.n};
  return{op,a,b};
 }
 function auditUniversal(raw){
  const a=H.signature(raw,"",true);let s=a.result.trim();if(!s.startsWith("∀"))throw Error("Missing universal audit");s=s.slice(1);
  const st=[],cl={")":"(","]":"[","}":"{"};let at=-1;
  for(let i=0;i<s.length;i++){const c=s[i];if(c===","&&!st.length){at=i;break;}if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==cl[c])throw Error("Audit delimiter");}
  if(at<0)throw Error("Missing audit domain");return{signature:a,domain:s.slice(0,at),result:s.slice(at+1).trim(),params:H.binders("theorem audit"+s.slice(0,at)+" : False","audit")};
 }
 try{
  for(const[k,v]of Object.entries(F)){const p=U.pin(v.raw);for(const n of["bytes","sha256","git_blob"])check("custody",k+" "+n,p[n],v.pin[n]);check("custody",k+" wholly read",v.custody.whole_read,true);}
  check("scope","source exact",F.source.pin.git_blob,"5142ec1b9d306b2f8f53e5e0e294ccef1e4554df");
  check("scope","audit exact",F.audit.pin.git_blob,"bd35f68116d5386a1d901a9b26b7374970b3681f");
  const src=F.source.raw,aud=F.audit.raw,sig=termSignature(src,E.endpoint),params=H.binders(sig.header,E.endpoint),au=auditUniversal(aud);
  check("scope","imports",[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.Double"]);
  check("scope","audit imports",[...aud.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[E.module]);
  check("scope","source and audit namespaces",src.includes("open DecimalDigits FoldedDecimal DecimalZeroGap")&&aud.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"),true);
  check("scope","one public endpoint",[...src.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[E.endpoint]);
  check("scope","no private proof copies",/^private theorem/m.test(src),false);
  check("scope","no holes or axioms",/\b(sorry|admit|axiom|unsafe)\b/.test(src.replace(/\/-[\s\S]*?-\//g,"")),false);
  check("header","exact full10 names",params.map(p=>p.name),E.parameters);
  check("header","exact source-audit binders",params,au.params);
  typed("source False",sig.result,"False");typed("audit False",au.result,"False");
  const exp=["Nat → Nat","Nat → Nat","Nat","Nat","Admissible L s","0<i ∧ i<L","9≤s (i-1)","s i=7",
   "_root_.Direct196Nongrowth.DoubleLowGuard (s (i-1)) (carry s (i-1)+backCarry s L ((i-1)+1)) (carry v (i-1)+backCarry v L ((i-1)+1))",
   "_root_.Direct196Nongrowth.DoubleLowGuard (s i) (carry s i+backCarry s L (i+1)) (carry v i+backCarry v L (i+1))"];
  params.forEach((p,n)=>{typed("public parameter "+p.name,p.type,exp[n]);add(p.name,p.type,"public");});
  const proof=src.slice(src.indexOf(sig.header)+sig.header.length+2,src.indexOf("\n#print axioms")).trim();
  const auditProof=aud.slice(aud.indexOf(au.signature.header)+au.signature.header.length+2,aud.indexOf("\n#print axioms"));
  const callLine=auditProof.split("\n").find(x=>x.trim().startsWith("exact "));
  const callWords=H.words(callLine.trim().slice(6));
  check("audit","qualified endpoint",callWords[0],E.module+"."+E.endpoint);
  check("audit","all10 applied",callWords.slice(1),E.parameters);
  check("audit","universal intro order",auditProof.match(/intro ([^\n]+)/)[1].trim().split(/\s+/),E.parameters);
  check("audit","qualified axiom query",[...aud.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[E.module+"."+E.endpoint]);
  check("audit","source axiom query",[...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[E.endpoint]);
  const originalAdmissible=F.foundation.raw.slice(F.foundation.raw.indexOf("def Admissible "),F.foundation.raw.indexOf("def Admissible ")+500);
  check("foundation","Admissible actual source found",originalAdmissible.startsWith("def Admissible "),true);
  check("foundation","bound and symmetry exact fields",originalAdmissible.includes("∀ i, i < L → q i ≤ 18")&&originalAdmissible.includes("∀ i, i < L → q i = q (L - 1 - i)"),true);
  const admissible="0<L ∧ 0<s 0 ∧ (∀ j, j<L → s j≤18) ∧ (∀ j, j<L → s j=s (L-1-j)) ∧ (∀ j, j<L → j=L-1-j → s j%2=0)";
  const bounded=proj("hs.2.2.1",admissible,[2,2,1],"∀ j, j<L → s j≤18");
  const symmetric=proj("hs.2.2.2.1",admissible,[2,2,2,1],"∀ j, j<L → s j=s (L-1-j)");
  const hi=proj("hRoom.2",facts.hRoom,[2],"i<L");
  const context={"hs.2.2.1":bounded,"hs.2.2.2.1":symmetric,"hRoom.2":hi};
  for(const c of E.foundationCalls){
   const declaration=termSignature(F.foundation.raw,c.endpoint),bs=H.binders(declaration.header,c.endpoint),map={};
   check("Foundation-call",c.label+" arity",bs.length,c.args.length);
   const re=new RegExp("^  have "+c.label+" := "+c.endpoint+" ([^\\n]+)$","m"),m=re.exec(proof);
   check("Foundation-call",c.label+" unique literal declaration",!!m,true);
   const actual=H.words(m[1]);check("Foundation-call",c.label+" full argument order",actual,c.args);
   bs.forEach((p,n)=>{
    const type=X.subst(p.type,map),arg=actual[n];
    if(type==="Nat → Nat")typed(c.label+"."+p.name,facts[arg],type);
    else if(type==="Nat")check("Foundation-type",c.label+"."+p.name,/^[Li()\d+\- ]+$/.test(arg),true);
    else typed(c.label+"."+p.name,context[arg],type);
    argumentsLedger.push({call:c.label,index:n+1,name:p.name,argument:arg,type});map[p.name]=arg;
   });
   const out=X.subst(declaration.result,map);add(c.label,out,"exact Foundation application");calls.push({label:c.label,endpoint:c.endpoint,args:actual,result:out});
  }
  const match=/def DoubleLowGuard \(a s t : Nat\) : Prop :=\s*([\s\S]*?)(?=\n\/--)/.exec(F.guardSource.raw);
  check("guard","exact DoubleLowGuard definition",!!match,true);const gd=ast(match[1].trim());
  const g7=simplify(P.sub(gd,{a:{n:7},s:{v:"lowSum"},t:{v:"nextSum"}}));
  check("guard","seven guard exact specialization",P.key(g7),P.key(ast("lowSum=0 ∧ nextSum≤1")));
  check("proof","uses exact current guard",proof.includes("simpa [_root_.Direct196Nongrowth.DoubleLowGuard,hSeven] using hGuard"),true);
  const currentSum="carry s i+backCarry s L (i+1)=0";
  add("hSumZero",currentSum,"current guard7");
  cert("lower-current-zero-upper","carry s i≤0",[{fact:"hSumZero",mult:-1},{nat:"backCarry s L (i+1)"}]);
  add("hLowZero","carry s i=0","Nat zero from nonpositive");
  typed("next reflected bound",facts.hNextBack,"backCarry s L (i+1)≤1");
  cert("reflected-current-positive-impossible","0<0",[{fact:"hHigh",mult:-1},{fact:"hSeven",mult:-1},{nat:"backOutput s L i"},{fact:"hNextBack"},{fact:"positive",mult:10},{constant:1}],{positive:"1≤backCarry s L i"});
  add("hBackZero","backCarry s L i=0","Nat zero after positive excluded");
  const indexGoal=ast("i-1+1=i"),idx=P.sub(indexGoal,{i:ast("z+1"),L:ast("z+2+w")}),index=L.relation(idx,"adjacent-room");
  check("symbolic-index","i-1+1=i under exact0<i",Object.values(index.vector).every(x=>x===0),true);
  rewrites.push({kind:"index",goal:"i-1+1=i",substitution:"i=z+1,L=z+2+w with arbitrary Nat z,w",result:index});
  check("proof","exact single index identity",proof.includes("have hIndex : i-1+1=i := by omega"),true);
  const low0=ast(facts.hLow),r1=P.rewrite(low0,ast("i-1+1"),ast("i"));
  check("symbolic-index","rewrite previous carry exactly once",r1.hits,1);
  const r2=P.rewrite(r1.term,ast("carry s i"),{n:0});
  check("symbolic-index","actual zero lower rewrite exactly once",r2.hits,1);
  typed("previous exact lower equation",P.show(r2.term),"output s (i-1)=s (i-1)+carry s (i-1)");
  add("hLowChanged",P.show(r2.term),"index and actual lower-zero rewrite");
  rewrites.push({kind:"actual-lower-equation",original:facts.hLow,index_rewritten:P.show(r1.term),zero_rewritten:P.show(r2.term)});
  check("proof","source exact two rewrites",proof.includes("rw [hIndex,hLowZero] at hLow"),true);
  cert("previous-upper-nine","s (i-1)≤9",[{fact:"hLowChanged"},{fact:"hOut"},{nat:"carry s (i-1)"}]);
  typed("retained previous lower",facts.hPrevious,"9≤s (i-1)");
  add("hPreviousNine","s (i-1)=9","Nat antisymmetry");
  cert("previous-lower-zero-upper","carry s (i-1)≤0",[{fact:"hLowChanged"},{fact:"hPreviousNine"},{fact:"hOut"}]);
  add("hPreviousLow","carry s (i-1)=0","Nat zero from nonpositive");
  const g9=simplify(P.sub(gd,{a:{n:9},s:{n:0},t:{v:"arbitraryNextSum"}}));
  check("guard","previous9 zero incoming guard contradiction",g9,{bool:false});
  const prev=ast(facts.hPreviousGuard),p1=P.rewrite(prev,ast("i-1+1"),ast("i"));
  check("guard","both previous mirrored index occurrences normalized",p1.hits,2);
  let prevReduced=p1.term;for(const name of["hPreviousNine","hPreviousLow","hBackZero"]){const eq=ast(facts[name]),rw=P.rewrite(prevReduced,eq.a,eq.b);check("guard",name+" used in exact previous guard",rw.hits,1);prevReduced=rw.term;}
  typed("actual previous guard after all rewrites",P.show(prevReduced),"Direct196Nongrowth.DoubleLowGuard 9 0 (carry v (i-1)+backCarry v L i)");
  check("proof","exact final simplification",proof.includes("simp [_root_.Direct196Nongrowth.DoubleLowGuard,hIndex,\n    hPreviousNine,hPreviousLow,hBackZero] at hPreviousGuard"),true);
  const declarations=[...proof.matchAll(/^  have (\w+)/gm)].map(m=>m[1]);
  check("proof","all local declarations accounted",declarations,["hGuardSeven","hLowZero","hNextBack","hHigh","hBackZero","hIndex","hLow","hOut","hPreviousNine","hPreviousLow"]);
  check("interface","no V admissibility",params.some(p=>/Admissible.*\bv\b/.test(p.type)),false);
  check("interface","no next-index room assumption",params.some(p=>/i\+1\s*</.test(p.type)),false);
  check("interface","no clock or growth premise",params.some(p=>/\borbit\b|carry\s+\w+\s+L\s*=/.test(p.type)),false);
  check("argument-count","all Foundation13",argumentsLedger.length,13);
  check("audit-count","full10",params.length,10);
  const hist=JSON.parse(F.authorHistory.raw);check("history","author source corrections",hist.source_corrections,0);check("history","author audit corrections",hist.audit_corrections,0);
 }catch(e){error={name:e.name,message:e.message};}
 const findings=[
  "One full10 endpoint and its complete universally quantified imported audit have exactly matching parameter order, result and guard expressions.",
  "The theorem requires only Admissible L s, 0<i and i<L, a previous coefficient at least9 and current coefficient7, with the two exact adjacent guards.",
  "All four Foundation applications and their13 arguments use the same row s, exact previous/current indices and correct boundedness/symmetry projections.",
  "The literal guard at coefficient7 forces the actual incoming sum to zero; Nat nonnegativity gives lowerS-current zero.",
  "The actual reflected equation and the next reflected-bit bound force the current reflected bit zero without a next-column room hypothesis.",
  "The exact symbolic identity i-1+1=i follows from0<i; no stronger room or fixed numeric index is used.",
  "The actual previous lower equation plus the output bound and previous coefficient>=9 force the previous coefficient9 and previous lower carry zero.",
  "The previous guard then has both actual incoming carries zero at coefficient9, which is impossible independently of all V carries.",
  "The four new universal affine certificates and one symbolic index certificate use exact equations and nonnegative Nat variables; no finite search or older suite is rerun.",
  "There is no V-admissibility, time, growth, extra room, future guard or independently selected reflected carry premise.",
  "Complete source/audit, copied Foundation definitions, author-selector failure history and exact imported axiom query are preserved.",
  "This is a static source/mathematical/API review. No compiler, native admission, object, activation, source mutation or old proof execution is claimed."
 ];
 return{schema:"p196-adjacent10-independent-source-review-v1",decision:error?"FAIL_REVIEW":"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,error,source:F.source.pin,audit:F.audit.pin,check_records:checks,findings_detail:findings,calls,typed_arguments:argumentsLedger,projections,new_affine_certificates:certificates,symbolic_rewrites:rewrites,local_facts:facts,source_edits:0,audit_edits:0,native:0,old_suites_executed:0};
}
