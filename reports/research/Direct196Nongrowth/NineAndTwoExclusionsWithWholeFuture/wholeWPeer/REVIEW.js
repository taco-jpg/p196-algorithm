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


function reviewWholeFuture(INPUT) {
 const checks=[], calls=[], interfaces=[], evidence=[];
 const file=id=>{const x=INPUT.files[id];if(!x)throw Error("Missing input "+id);return x.raw;};
 function check(label,pass,detail){checks.push({label,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass){const e=new Error(label);e.partial={checks,calls,interfaces,evidence};throw e;}}
 const compact=s=>s.replace(/\s+/g,"");
 const eqText=(label,a,b)=>check(label,compact(a)===compact(b),{actual:a,expected:b});
 const P=e3Parser();
 function flat(t){
   if(t.app){const aa=t.app.map(flat);return {app:aa[0].app?[...aa[0].app,...aa.slice(1)]:aa};}
   if(t.op)return P.norm({op:t.op,a:flat(t.a),b:flat(t.b)});
   return t;
 }
 function canon(s,depth=0){
   s=X.strip(s).replace(/(?:_root_\.)?Direct196Nongrowth\./g,"");
   const q=/^∀\s+([A-Za-z_][A-Za-z0-9_']*)\s*,\s*([\s\S]*)$/.exec(s);
   if(q)return {forall:"bound"+depth,body:canon(X.subst(q[2],{[q[1]]:"bound"+depth}),depth+1)};
   try{return flat(P.parse(s));}catch(e){
     for(const op of ["↔","∧","→"]){try{const [a,b]=X.split(s,op);return {op,a:canon(a,depth),b:canon(b,depth)};}catch(z){if(!String(z.message).startsWith("Missing top-level"))throw z;}}
     throw e;
   }
 }
 function same(label,a,b){const aa=canon(a),bb=canon(b);check(label,JSON.stringify(aa)===JSON.stringify(bb),{actual:a,expected:b});}
 function sig(src,n){return H.signature(H.block(src,n).replace(/^private\s+/,""),n);}
 function api(id,n,names,types,result){
   const z=sig(file(id),n),bs=H.binders(z.header,n);
   check("API "+n+" arity",bs.length===names.length);
   bs.forEach((b,i)=>{check("API "+n+" argument "+(i+1)+" name",b.name===names[i]);same("API "+n+" argument "+(i+1)+" type",b.type,types[i]);});
   same("API "+n+" return",z.result,result);
   interfaces.push({name:n,arity:bs.length,binders:bs,result:z.result});
   return {name:n,binders:bs,result:z.result};
 }
 function posScope(src,n,kind="theorem"){
   const m=new RegExp("^(?:private )?"+kind+" "+n+"\\b","m").exec(src);if(!m)throw Error("Scope declaration "+n);
   const stack=[];for(const line of src.slice(0,m.index).split("\n")){
     const a=/^namespace\s+([A-Za-z0-9_.]+)/.exec(line);if(a)stack.push(a[1]);
     else if(/^end(?:\s+[A-Za-z0-9_.]+)?\s*$/.test(line))stack.pop();
   }return stack.join(".");
 }
 for(const [id,rec] of Object.entries(INPUT.files)){
   const pin=U.pin(rec.raw);
   for(const k of ["git_blob","bytes","sha256"])check("input "+id+" "+k,pin[k]===rec.pin[k]);
   check("input "+id+" whole original read",rec.custody.whole_read===true);
 }
 const S=file("source"),A=file("audit"),F=file("foundation"),D=file("double"),SC=file("scalar");
 check("selected source exact",U.pin(S).git_blob===INPUT.scope.selected_source);
 check("selected audit exact",U.pin(A).git_blob===INPUT.scope.selected_audit);
 check("one public declaration",S.match(/^theorem /gm)?.length===1);
 check("one private declaration",S.match(/^private theorem /gm)?.length===1);
 for(const text of [S,A])check("no holes or added axioms",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(text.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")));
 check("no new carry induction",!/\binduction\b/.test(S));
 check("no enumeration or finite certificate generator",!/\b(interval_cases|fin_cases|native_decide|decide)\b/.test(S));
 eqText("exact imports",S.split("\n").filter(x=>x.startsWith("import ")).join("\n"),"import P196.Foundations.LychrelDigitSums\nimport P196.Direct196Nongrowth.Double");
 eqText("audit import",A.split("\n").filter(x=>x.startsWith("import ")).join("\n"),"import P196.Direct196Nongrowth.DoubleGuardWholeFuture");
 for(const [id,t]of [["source",S],["audit",A]])check(id+" complete open namespaces",t.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
 check("private source scope",posScope(S,"nongrowing_image")==="P196.Direct196Nongrowth.DoubleGuardWholeFuture");
 check("public source scope",posScope(S,"double_guard_whole_future_small")==="P196.Direct196Nongrowth.DoubleGuardWholeFuture");
 const pubNames=["s","v","w","L","hs","hv","hSNG","hVNG","hSV","hVW","hGuard"];
 const pubTypes=["Nat → Nat","Nat → Nat","Nat → Nat","Nat","Admissible L s","Admissible L v","carry s L=0","carry v L=0","∀ i, i<L → nextColumns s L i=v i","∀ i, i<L → nextColumns v L i=w i","∀ i, i<L → _root_.Direct196Nongrowth.DoubleLowGuard (s i) (carry s i+backCarry s L (i+1)) (carry v i+backCarry v L (i+1))"];
 const conclusions=["Admissible L w","∀ i, i<L → w i≤9","∀ i, i≤L → carry w i=0","∀ i, i≤L → backCarry w L i=0","carry w L=0","∀ i, i<L → output w i=output w (L-1-i)"];
 const pub=api("source","double_guard_whole_future_small",pubNames,pubTypes,conclusions.map(x=>"("+x+")").join(" ∧ "));
 const bridge=api("source","nongrowing_image",["q","r","L","i","hq","hi","hNG","hMap"],["Nat → Nat","Nat → Nat","Nat","Nat","Admissible L q","i<L","carry q L=0","nextColumns q L i=r i"],"r i=_root_.Direct196Nongrowth.image (q i) (carry q i) (backCarry q L (i+1))");
 const audit=H.signature(A,"",true),abs=H.binders(audit.header,"example");
 check("audit full11",abs.length===11);
 abs.forEach((b,i)=>{check("audit caller "+(i+1)+" order",b.name===pubNames[i]);same("audit caller "+(i+1)+" type",b.type,pubTypes[i]);});
 same("audit entire result",audit.result,pub.result);
 const fields=H.chain(pub.result);check("exact six conclusions",fields.length===6);
 fields.forEach((f,i)=>same("conclusion "+(i+1),f,conclusions[i]));
 const fqn="P196.Direct196Nongrowth.DoubleGuardWholeFuture.double_guard_whole_future_small";
 const auditBody=A.slice(A.indexOf(":= by")+2,A.indexOf("#print axioms")).trim();
 eqText("audit complete application",auditBody,"by\n exact "+fqn+" "+pubNames.join(" "));
 eqText("audit exact axiom query",A.match(/^#print axioms.*$/gm)?.join("\n")||"","#print axioms "+fqn);
 eqText("source exact axiom query",S.match(/^#print axioms.*$/gm)?.join("\n")||"","#print axioms double_guard_whole_future_small");

 const metadata=JSON.parse(file("metadata")),ledger=JSON.parse(file("ledger"));
 check("metadata source identity",metadata.source.git_blob===U.pin(S).git_blob);
 check("metadata audit identity",metadata.audit.git_blob===U.pin(A).git_blob);
 check("metadata endpoint one",metadata.endpoints.length===1);
 check("metadata caller names exact",JSON.stringify(metadata.endpoints[0].arguments)===JSON.stringify(pubNames));
 same("metadata complete conclusion",metadata.endpoints[0].return_type,pub.result);
 check("ledger full11",ledger.arity===11&&JSON.stringify(ledger.arguments)===JSON.stringify(pubNames));
 ledger.conclusion_order.forEach((f,i)=>same("ledger conclusion "+(i+1),f,conclusions[i]));
 check("no actual adapter authored",ledger.no_actual_source_authored===true);
 check("finite width outside values unrestricted",!pub.binders.some(x=>/outside|support|∀ i, L≤i/.test(x.type)));

 function defBody(src,name){
   const b=H.block(src,name),p=b.indexOf(":=");if(p<0)throw Error("Equation definition "+name);
   return b.slice(p+2).split("\n\n")[0].trim();
 }
 const adBody=defBody(F,"Admissible");
 same("Admissible exact five fields",adBody,"0<L ∧ 0<q 0 ∧ (∀ i, i<L → q i≤18) ∧ (∀ i, i<L → q i=q (L-1-i)) ∧ (∀ i, i<L → i=L-1-i → q i%2=0)");
 check("Admissible defining namespace",posScope(F,"Admissible","def")==="FoldedDecimal");
 const adFields=H.chain(adBody);check("Admissible five fields without outside-zero",adFields.length===5);
 same("Admissible bound projection",X.project(adBody,[2,2,1]),"∀ i,i<L → q i≤18");
 same("Admissible symmetry projection",X.project(adBody,[2,2,2,1]),"∀ i,i<L → q i=q(L-1-i)");
 same("Admissible center projection",X.project(adBody,[2,2,2,2]),"∀ i,i<L → i=L-1-i → q i%2=0");
 same("Scalar.image definition",defBody(SC,"image"),"(a+l)%10+(a+h)%10");
 same("output definition",defBody(F,"output"),"(q i+carry q i)%10");
 same("reflected definition",defBody(F,"reflected"),"d(L-1-i)");
 same("columnSum definition",defBody(F,"columnSum"),"d i+reflected d L i");
 same("backCarry definition",defBody(F,"backCarry"),"carry q (L-i)");
 eqText("nextColumns exact nongrowth branch",defBody(F,"nextColumns"),"if carry q L = 0 then columnSum (output q) L i\n  else columnSum (extended q L) (L + 1) i");
 eqText("nextWidth exact nongrowth branch",defBody(F,"nextWidth"),"if carry q L = 0 then L else L + 1");
 check("carry zero definition rfl",/^def carry \(q : Nat → Nat\) : Nat → Nat\s*\| 0 => 0\s*\| i \+ 1 => \(q i \+ carry q i\) \/ 10/.test(H.block(F,"carry")));
 const defs={Admissible:adBody,image:defBody(SC,"image"),output:defBody(F,"output"),reflected:defBody(F,"reflected"),columnSum:defBody(F,"columnSum"),backCarry:defBody(F,"backCarry"),nextColumns:defBody(F,"nextColumns"),nextWidth:defBody(F,"nextWidth")};

 const next=api("foundation","admissible_next",["q","L","ha"],["Nat → Nat","Nat","Admissible L q"],"Admissible (nextWidth q L) (nextColumns q L)");
 const congr=api("foundation","admissible_congr",["L","q","r","ha","he"],["Nat","Nat → Nat","Nat → Nat","Admissible L q","∀ i,i<L → q i=r i"],"Admissible L r");
 const dbl=api("double","double_image_small_iff",["a","l","h","u","v","ha","hl","hh","hu","hv"],["Nat","Nat","Nat","Nat","Nat","a≤18","l≤1","h≤1","u≤1","v≤1"],"image (image a l h) u v≤9 ↔ DoubleLowGuard a (l+h) (u+v)");
 const low=api("foundation","small_digit_sums_give_palindrome",["L","q","c","s","hq","hsmall","hadd","hc0"],["Nat","Nat → Nat","Nat → Nat","Nat → Nat","∀ i,i<L → q i=q(L-1-i)","∀ i,i<L → q i≤9","∀ i,i<L → s i+10*c(i+1)=q i+c i","c 0=0"],"(∀ i,i≤L → c i=0) ∧ (∀ i,i<L → s i=s(L-1-i))");
 const cb0=api("foundation","carry_bounded",["q","L","hq"],["Nat → Nat","Nat","∀ i,i<L → q i≤18"],"∀ i,i≤L → carry q i≤1");
 const cb={name:cb0.name,binders:[...cb0.binders,{name:"i",type:"Nat"},{name:"hi",type:"i≤L"}],result:"carry q i≤1"};
 const bb=api("foundation","backCarry_bounded",["q","L","i","hq"],["Nat → Nat","Nat","Nat","∀ j,j<L → q j≤18"],"backCarry q L i≤1");
 const ce=api("foundation","column_equation",["q","i"],["Nat → Nat","Nat"],"output q i+10*carry q(i+1)=q i+carry q i");
 for(const [n,scope]of [["admissible_next","NormalizationBridge"],["admissible_congr","NormalizationBridge"],["small_digit_sums_give_palindrome","DecimalCarry"],["carry_bounded","DecimalDigits"],["backCarry_bounded","DecimalZeroGap"],["column_equation","DecimalDigits"]])check("exact imported namespace "+n,posScope(F,n)===scope);
 check("Double source namespace",posScope(D,"double_image_small_iff")==="Direct196Nongrowth");
 check("Double imports exact Scalar",D.startsWith("import P196.Direct196Nongrowth.Scalar\n"));
 check("Scalar imports Std",SC.startsWith("import Std\n"));

 function callArgs(src,token,n,occurrence=0){
   let p=-1;for(let z=0;z<=occurrence;z++){p=src.indexOf(token,p+1);if(p<0)throw Error("Call not found "+token);}p+=token.length;
   const out=[],C={")":"(","]":"[","}":"{"};
   while(out.length<n){
     while(/\s/.test(src[p]||""))p++;let st=p;
     if("([{".includes(src[p])){let stack=[];do{const c=src[p++];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Call delimiter "+token);}while(stack.length&&p<src.length);}
     else {while(p<src.length&&!/\s/.test(src[p])&&!")]},".includes(src[p]))p++;}
     if(st===p)throw Error("Call arity "+token+" at "+out.length);out.push(src.slice(st,p));
   }return out;
 }
 function bind(label,callee,token,args,actualTypes,occurrence=0){
   const found=callArgs(S,token,args.length,occurrence);check(label+" complete arity",found.length===callee.binders.length);
   const subst={};
   for(let i=0;i<args.length;i++){
     eqText(label+" operand "+(i+1),found[i],args[i]);
     const expected=X.subst(callee.binders[i].type,subst);
     same(label+" operand "+(i+1)+" supplied type",actualTypes[i],expected);
     subst[callee.binders[i].name]="("+X.strip(found[i])+")";
   }
   const ret=X.subst(callee.result,subst);
   calls.push({label,callee:callee.name,arguments:found,actual_types:actualTypes,instantiated_return:ret});
   return ret;
 }
 const rNext=bind("next V admissibility",next,"NormalizationBridge.admissible_next",["v","L","hv"],["Nat → Nat","Nat","Admissible L v"]);
 same("next admissibility with same V nongrowth",rNext.replace("nextWidth (v) (L)","L"),"Admissible L (nextColumns v L)");
 check("source nextWidth simp is exact",S.includes("simpa only [nextWidth, hVNG, ite_true] using\n      NormalizationBridge.admissible_next v L hv"));
 const rW=bind("finite-range W congruence",congr,"NormalizationBridge.admissible_congr",["L","(nextColumns v L)","w","hNextV","hVW"],["Nat","Nat → Nat","Nat → Nat","Admissible L (nextColumns v L)","∀ i,i<L → nextColumns v L i=w i"]);
 same("derived exact W admissibility",rW,"Admissible L w");

 const rSV=bind("same S to V image",bridge,"have hSVImage := nongrowing_image",["s","v","L","i","hs","hi","hSNG","(hSV i hi)"],["Nat → Nat","Nat → Nat","Nat","Nat","Admissible L s","i<L","carry s L=0","nextColumns s L i=v i"]);
 const rVW=bind("same V to W image",bridge,"have hVWImage := nongrowing_image",["v","w","L","i","hv","hi","hVNG","(hVW i hi)"],["Nat → Nat","Nat → Nat","Nat","Nat","Admissible L v","i<L","carry v L=0","nextColumns v L i=w i"]);
 same("same S/V image output",rSV,"v i=image (s i) (carry s i) (backCarry s L(i+1))");
 same("same V/W image output",rVW,"w i=image (v i) (carry v i) (backCarry v L(i+1))");

 const cbCalls=[
   {label:"S ordinary binary input",token:"carry_bounded s",args:["s","L","hs.2.2.1","i","(Nat.le_of_lt hi)"],types:["Nat → Nat","Nat","∀ j,j<L → s j≤18","Nat","i≤L"],expected:"carry s i≤1"},
   {label:"V ordinary binary input",token:"carry_bounded v",args:["v","L","hv.2.2.1","i","(Nat.le_of_lt hi)"],types:["Nat → Nat","Nat","∀ j,j<L → v j≤18","Nat","i≤L"],expected:"carry v i≤1"}
 ];
 for(let c of cbCalls){const tok=c.token.slice(0,c.token.length-2);const occurrence=c.label.startsWith("S")?0:1;const ret=bind(c.label,cb,tok,c.args,c.types,occurrence);same(c.label+" result",ret,c.expected);}
 const bbs=bind("S reflected binary input",bb,"backCarry_bounded",["s","L","(i+1)","hs.2.2.1"],["Nat → Nat","Nat","Nat","∀ j,j<L → s j≤18"],0);
 const bbv=bind("V reflected binary input",bb,"backCarry_bounded",["v","L","(i+1)","hv.2.2.1"],["Nat → Nat","Nat","Nat","∀ j,j<L → v j≤18"],1);
 same("S reflected bound output",bbs,"backCarry s L(i+1)≤1");
 same("V reflected bound output",bbv,"backCarry v L(i+1)≤1");
 const dRet=bind("Double full10 exact physical inputs",dbl,"_root_.Direct196Nongrowth.double_image_small_iff",["(s i)","(carry s i)","(backCarry s L (i+1))","(carry v i)","(backCarry v L (i+1))","(hs.2.2.1 i hi)","hsLow","hsBack","hvLow","hvBack"],["Nat","Nat","Nat","Nat","Nat","s i≤18","carry s i≤1","backCarry s L(i+1)≤1","carry v i≤1","backCarry v L(i+1)≤1"]);
 const iffParts=X.split(dRet,"↔");
 same("Double sufficiency exact guard",iffParts[1],pubTypes[10].replace(/^∀ i, i<L → /,""));
 same("Double double-image bound",iffParts[0],"image (image (s i) (carry s i) (backCarry s L(i+1))) (carry v i) (backCarry v L(i+1))≤9");
 check("source uses sufficiency projection2",compact(S).includes("hsLowhsBackhvLowhvBack).2(hGuardihi)"));
 check("source universal physical index",compact(S).includes("havehSmall:∀i,i<L→wi≤9:=byintroihi"));
 check("source SAME W/S images rewrites",compact(S).includes("rw[hVWImage,hSVImage]exacthImage"));
 const lowRet=bind("existing whole-word induction full8",low,"DecimalCarry.small_digit_sums_give_palindrome",["L","w","(carry w)","(output w)","hw.2.2.2.1","hSmall","(fun i _ => column_equation w i)","rfl"],["Nat","Nat → Nat","Nat → Nat","Nat → Nat","∀ i,i<L → w i=w(L-1-i)","∀ i,i<L → w i≤9","∀ i,i<L → output w i+10*carry w(i+1)=w i+carry w i","carry w 0=0"]);
 const ceRet=bind("same W column identity",ce,"column_equation",["w","i"],["Nat → Nat","Nat"]);
 same("column identity supplies universal addition",ceRet,"output w i+10*carry w(i+1)=w i+carry w i");
 const lowFields=H.chain(lowRet);check("old full8 supplies exactly two fields",lowFields.length===2);
 same("old full8 all carry-zero output",lowFields[0],conclusions[2]);
 same("old full8 symmetry output",lowFields[1],conclusions[5]);
 check("source carry-zero first projection",compact(S).includes("havehZero:∀i,i≤L→carrywi=0:=hCarryAndOutput.1"));
 check("source reflected-carry proof has no recurrence",compact(S).includes("havehBack:∀i,i≤L→backCarrywLi=0:=byintroi_hiexacthZero(L-i)(Nat.sub_leLi)"));
 same("reflected output after definition",X.subst(defs.backCarry,{q:"w",L:"L",i:"i"})+"=0","carry w(L-i)=0");
 check("source terminal nongrowth from same hZero",compact(S).includes("hZeroL(Nat.le_reflL)"));
 check("source final six-field order",compact(S).includes("exact⟨hw,hSmall,hZero,hBack,hZeroL(Nat.le_reflL),hCarryAndOutput.2⟩"));
 check("no W non-growth premise",!pub.binders.slice(4).some(b=>compact(b.type)==="carrywL=0"));
 check("W admissibility only derived",!pub.binders.slice(4).some(b=>compact(b.type)==="AdmissibleLw"));

 const bridgeBlock=H.block(S,"nongrowing_image");
 check("bridge exact symmetry projection",compact(bridgeBlock).includes("havehSym:qi=q(L-1-i):=hq.2.2.2.1ihi"));
 check("bridge exact Nat index equality",compact(bridgeBlock).includes("havehIndex:L-1-i=L-(i+1):=byomega"));
 check("bridge consumes SAME map symm",compact(bridgeBlock).includes("ri=nextColumnsqLi:=hMap.symm"));
 check("bridge definition-only nongrowth conversion",compact(bridgeBlock).includes("simponly[nextColumns,hNG,ite_true,columnSum,reflected,output]"));
 check("bridge symmetry rewrite direction",compact(bridgeBlock).includes("rw[←hSym]"));
 check("bridge final image/back expansion",compact(bridgeBlock).includes("simponly[_root_.Direct196Nongrowth.image,backCarry,hIndex]"));
 function indexNorm(t){
   t=flat(t);
   if(t.app)return {app:t.app.map(indexNorm)};
   if(!t.op)return t;
   let a=indexNorm(t.a),b=indexNorm(t.b),op=t.op;
   if(op==="-"&&a.op==="-")return indexNorm({op:"-",a:a.a,b:{op:"+",a:a.b,b}});
   if(op==="+"&&a.n!==undefined&&b.n===undefined){const z=a;a=b;b=z;}
   return P.norm({op,a,b});
 }
 const idxA=indexNorm(P.parse("L-1-i")),idxB=indexNorm(P.parse("L-(i+1)"));
 check("symbolic all-Nat reflected-index normalization",P.key(idxA)===P.key(idxB),{rule:"(a-b)-c=a-(b+c), addition commutativity; Nat truncated subtraction",left:P.show(idxA),right:P.show(idxB)});
 const unfoldNG=P.parse("(q i+carry q i)%10+(q(L-1-i)+carry q(L-1-i))%10");
 const afterSym=P.rewrite(indexNorm(unfoldNG),indexNorm(P.parse("q(L-1-i)")),P.parse("q i"));
 check("symmetry rewrites exactly one reflected coefficient",afterSym.hits===1);
 const imageExpanded=indexNorm(P.parse("(q i+carry q i)%10+(q i+carry q(L-(i+1)))%10"));
 check("nongrowing image identity complete AST",P.key(indexNorm(afterSym.term))===P.key(imageExpanded),{left:P.show(afterSym.term),right:P.show(imageExpanded)});
 evidence.push({kind:"definition_transport",scope:"private nongrowing_image only",physical_expr:P.show(unfoldNG),symmetry_from:"Admissible.2.2.2.1",index_identity:"L-1-i=L-(i+1)",normal_form:P.show(imageExpanded),old_scalar_reproof:false});
 evidence.push({kind:"terminal_and_reflected_zero",premise:lowFields[0],backCarry_definition:defs.backCarry,reflection_argument:"L-i≤L by Nat.sub_le L i",terminal_argument:"L≤L by Nat.le_refl L",outside_word_values:"unrestricted",new_induction:false});

 const actual=JSON.parse(file("actualInterface"));
 check("ledger exact held interface",ledger.actual_interface===INPUT.files.actualInterface.pin.git_blob);
 check("held actual interface source",actual.source.git_blob==="851faa902352543fce7156e2ba9b50e1003587fd");
 check("existing actual peer has exact source",file("actualParentPeer").includes(actual.source.git_blob));
 check("existing actual peer PASS422 reused",JSON.parse(file("actualParentReport")).decision.startsWith("PASS")&&JSON.parse(file("actualParentReport")).check_count===422);
 const FFields=actual.frameFields;
 for(const [i,target]of [[14,"Admissible (U+4) ss"],[15,"Admissible (U+4) vv"],[16,"carry ss(U+4)=0"],[17,"carry vv(U+4)=0"]])same("retained frame field "+(i+1),FFields[i].exact_type,target);
 const publicGuardAtActual=X.subst(pubTypes[10],{s:"ss",v:"vv",L:"(U+4)"});
 same("universal guard same future S/V",actual.sameAllColumnGuard,publicGuardAtActual);
 const futureW=actual.futureRows.find(x=>x.name==="futureW");
 eqText("fresh future W definition",futureW.definition,"nextColumns vv (U+4)");
 check("distinct future row from canonical w",/never identify.*m or w/.test(futureW.qualification));
 check("same-index maps remain definitional",ledger.intended_instantiation.hSV==="by intro i hi; rfl"&&ledger.intended_instantiation.hVW==="by intro i hi; rfl");
 check("no actual source authored by generic packet",ledger.no_actual_source_authored&&ledger.no_new_actual_caller);
 evidence.push({kind:"inlet_compatibility_only",interface:INPUT.files.actualInterface.pin,frame_fields:[15,16,17,18],same_guard:actual.sameAllColumnGuard,instantiation:{s:"ss",v:"vv",w:"nextColumns vv (U+4)",L:"U+4"},actual_attachment_review:false});

 const ex=JSON.parse(file("authorExecution")),ar=JSON.parse(file("authorReport")),repro=JSON.parse(file("authorRepro"));
 check("author report201 separate from peer",ar.check_count===201&&ar.finding_count===14);
 check("author execution carries all four attempts",ex.attempts.length===4&&ex.attempts[0].status==="CHECKER_ONLY_FAILURE"&&ex.attempts[1].status==="CHECKER_ONLY_FAILURE"&&ex.attempts[2].status==="PASS"&&ex.attempts[3].status==="PASS_IDENTICAL_WHOLE_REPORT");
 check("author report exact binding",ex.report.git_blob===INPUT.files.authorReport.pin.git_blob);
 check("author source/audit unchanged",ex.source.git_blob===U.pin(S).git_blob&&ex.audit.git_blob===U.pin(A).git_blob&&ex.source_corrections===0&&ex.audit_corrections===0);
 for(let i=1;i<=2;i++){const fail=JSON.parse(file("authorFailure"+i));check("preserved author failure "+i,fail.candidate_changed===false&&fail.native===false&&ex.attempts[i-1].failure.git_blob===INPUT.files["authorFailure"+i].pin.git_blob);}
 const c1=JSON.parse(file("authorCorrection1")),c2=JSON.parse(file("authorCorrection2"));
 const r0=file("authorCheckerR0"),r1=file("authorCheckerR1"),r2=file("authorChecker");
 check("checker whitespace correction occurs once",r0.split(c1.find).length===2);
 check("checker whitespace correction exact forward",r0.replace(c1.find,c1.replace)===r1);
 check("checker whitespace correction exact inverse",r1.replace(c1.replace,c1.find)===r0);
 let rr=r1;for(const e of c2.edits){check("binder grouping correction occurs once",rr.split(e.find).length===2);rr=rr.replace(e.find,e.replace);}check("binder grouping correction whole forward",rr===r2);
 for(const e of [...c2.edits].reverse())rr=rr.replace(e.replace,e.find);check("binder grouping correction whole inverse",rr===r1);
 check("author specification resolution not source failure",JSON.parse(file("specification")).classification==="RESOLVED_SPECIFICATION_QUESTION_NOT_SOURCE_FAILURE");
 check("author full reproduction selected source",repro.source.git_blob===U.pin(S).git_blob&&repro.audit.git_blob===U.pin(A).git_blob);
 const context=JSON.parse(file("doubleContext"));
 check("bounded Double runtime context qualification",JSON.stringify(context).includes("460")&&JSON.stringify(context).includes("365"));
 check("independent review remains source-only",INPUT.scope.native===0&&INPUT.scope.new_induction===0&&INPUT.scope.new_scalar_classification===0&&INPUT.scope.old_suite_replays===0);
 check("preparation parser issue preserved",INPUT.preparation_history[0].classification==="READ_ONLY_SIGNATURE_INSPECTION_FAILURE"&&INPUT.preparation_history[0].candidate_changed===false);
 const callArgsTotal=calls.reduce((s,c)=>s+c.arguments.length,0);
 check("eleven new proof API applications",calls.length===11);
 check("62 complete proof API arguments",callArgsTotal===62);
 const findings=[
  "The exact selected source exports one full11 endpoint with six complete conclusions; the imported audit applies every original argument and queries its fully qualified axioms.",
  "The sole private full8 helper converts the SAME nongrowing nextColumns map into Scalar.image using only source definitions, Admissible symmetry and the universal truncated-subtraction identity.",
  "The exact five-field Admissible predicate has no outside-zero requirement. Values beyond the finite width remain unrestricted.",
  "W admissibility follows from the existing full3 admissible_next theorem and full5 finite-range admissible_congr theorem, using the SAME V→W map.",
  "The two physical image applications and four actual carry bounds supply all ten Double operands without choosing any carry bit or altering a width.",
  "Double.full10 is used in its sufficiency direction. The universal guard bounds every physical W coefficient by9.",
  "The existing Foundation full8 small_digit_sums_give_palindrome theorem supplies ordinary carry-zero through the terminal index and output symmetry; no old induction is replayed.",
  "Reflected carry-zero is obtained by the exact backCarry definition at L-i and Nat.sub_le. W nongrowth is the terminal instance of the same carry-zero result.",
  "All eleven proof API applications,62 arguments, six tuple fields and the full11 imported audit are checked against exact source interfaces.",
  "The retained actual interface provides compatible S/V admissibility, nongrowth and the SAME universal guard at widthU+4. Future W remains nextColumns V and is distinct from earlier canonical witnesses; no actual24 adapter is authored here.",
  "Both actual author checker failures, both exact checker-only inverses and the pre-freeze specification resolution are preserved. The selected Lean source and audit are unchanged.",
  "This is an independent source/API/definition-transport review. Historical Double custody is reused with its bounded current runtime/Std-join qualification; no native admission, solver, census, new scalar classification or prior review replay is claimed."
 ];
 return {schema:"verification387-whole-future11-independent-report-v1",decision:"PASS",status:"SOURCE_ONLY_UNCOMPILED",reviewer:"verification387",source:U.pin(S),audit:U.pin(A),check_count:checks.length,finding_count:findings.length,checks,findings,interfaces,typed_applications:calls,definitions:defs,evidence,counts:{public_arity:11,conclusion_fields:6,private_arity:8,proof_api_calls:calls.length,proof_api_arguments:callArgsTotal,imported_audit_arguments:11,source_axiom_queries:1,audit_axiom_queries:1},reused:{Foundation:INPUT.files.foundation.pin,Double:INPUT.files.double.pin,Scalar:INPUT.files.scalar.pin,actualParentPeer:INPUT.files.actualParentPeer.pin,doubleContext:INPUT.files.doubleContext.pin},author_history:{reproduction:INPUT.files.authorRepro.pin,report:INPUT.files.authorReport.pin,failures:[INPUT.files.authorFailure1.pin,INPUT.files.authorFailure2.pin],corrections:[INPUT.files.authorCorrection1.pin,INPUT.files.authorCorrection2.pin]},preparation_history:INPUT.preparation_history,scope:INPUT.scope,native:0};
}
return reviewWholeFuture(INPUT);
