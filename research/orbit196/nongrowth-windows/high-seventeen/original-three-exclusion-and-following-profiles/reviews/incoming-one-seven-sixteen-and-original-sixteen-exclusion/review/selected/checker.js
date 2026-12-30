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

const P=e3Parser(),L=e3Linear(P);
function reviewU16Unit(I){
 const checks=[],calls=[],projections=[],certificates=[],findings=[],endpoints=[];
 const check=(label,ok,detail)=>{checks.push({label,ok:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(label);};
 const eqPin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const clean=s=>{let out="",depth=0;for(let n=0;n<s.length;){if(s.slice(n,n+2)==="/-"){depth++;n+=2;}else if(depth&&s.slice(n,n+2)==="-/"){depth--;n+=2;}else if(depth)n++;else if(s.slice(n,n+2)==="--"){while(n<s.length&&s[n]!=="\n")n++;}else out+=s[n++];}if(depth)throw Error("comment depth");return out;};
 function norm(s){s=X.strip(clean(s)).replace(/\bLychrel196\.(orbit|step)\b/g,"$1").replace(/\bDecimalPrefixObstruction\.Prefix\b/g,"Prefix");let iff;try{iff=X.split(s,"↔");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;}if(iff)return"iff:"+norm(iff[0])+":"+norm(iff[1]);const m=/^∀\s*([A-Za-z_]\w*)\s*,([\s\S]*)$/.exec(s);if(m)return"forall:"+norm(X.subst(m[2],{[m[1]]:"_qidx"}));try{return P.key(P.parse(s));}catch{return s.replace(/\s+/g,"");}}
 const same=(a,b)=>norm(a)===norm(b);
 function chain(s,op){const out=[];for(;;){try{const[a,b]=X.split(s,op);out.push(a);s=b;}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(X.strip(s));return out;}}}
 function decl(raw,name){
  const s=clean(raw),m=new RegExp("^(?:private\\s+)?(?:theorem|def)\\s+"+name+"\\b","m").exec(s);if(!m)throw Error("missing declaration "+name);
  const t=s.slice(m.index),next=/\n(?:private\s+)?(?:theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(t),block=t.slice(0,next?next.index:t.length).trim(),eq=block.indexOf(":="),header=block.slice(0,eq),binders=H.binders(header,name);let dp=0,colon=-1;
  for(let n=header.indexOf(name)+name.length;n<header.length;n++){const c=header[n];if(!dp&&c===":"){colon=n;break;}if("([{".includes(c))dp++;else if(")]}".includes(c))dp--;}
  if(eq<0||colon<0)throw Error("boundary "+name);return{name,block,header,binders,result:header.slice(colon+1).trim(),body:block.slice(eq+2).trim()};
 }
 function inst(s,map){return X.subst(s,Object.fromEntries(Object.entries(map).map(([k,v])=>[k,/^[A-Za-z_][A-Za-z0-9_'.]*$|^\d+$/.test(v)?v:"("+v+")"])));}
 function terms(body,needle,n,occ=0){let p=-1;for(let z=0;z<=occ;z++){p=body.indexOf(needle,p+1);if(p<0)throw Error("missing call "+needle);}p+=needle.length;const out=[];for(let z=0;z<n;z++){while(/\s/.test(body[p]||""))p++;const st=p;if("([{⟨".includes(body[p]||"\0")){const stack=[],close={")":"(","]":"[","}":"{","⟩":"⟨"};do{const c=body[p++];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==close[c])throw Error("argument brackets");}while(stack.length&&p<body.length);while(body[p]==="."&&/[12]/.test(body[p+1]||"")){p++;while(/\d/.test(body[p]||""))p++;}}else while(p<body.length&&!/\s|[(),]/.test(body[p]))p++;out.push(body.slice(st,p));}return out;}
 function call(label,body,needle,d,args,types,occ=0){
  const actual=terms(body,needle,args.length,occ);check(label+" full arity",d.binders.length===args.length);
  check(label+" literal operands",actual.every((x,n)=>same(x,args[n])),{operands:actual});
  const map={};d.binders.forEach((f,n)=>{const expected=inst(f.type,map),ok=same(expected,types[n]);calls.push({label,callee:d.name,index:n+1,formal:f.name,argument:actual[n],expected,actual:types[n],ok});check(label+" type "+(n+1)+" "+f.name,ok);map[f.name]=args[n];});return inst(d.result,map);
 }
 function setEnv(d){return Object.fromEntries(d.binders.map(b=>[b.name,b.type]));}
 function ref(E,name){const[root,...p]=name.split(".");if(E[root]===undefined)throw Error("unknown fact "+root);const type=p.length?X.project(E[root],p.map(Number)):E[root];projections.push({reference:name,type});return type;}
 function cert(label,premises,goal,terms){const c=L.certificate(P.parse(goal),terms,k=>P.parse(premises[k]));certificates.push({label,premises,goal,...c});check(label,c.ok);return goal;}
 function anti(label,lo,hi,goal){const a=P.parse(lo),b=P.parse(hi),g=P.parse(goal);const ok=a.op==="≤"&&b.op==="≤"&&g.op==="="&&same(P.show(a.a),P.show(b.b))&&same(P.show(a.b),P.show(b.a))&&((same(P.show(g.a),P.show(a.a))&&same(P.show(g.b),P.show(a.b)))||(same(P.show(g.a),P.show(b.a))&&same(P.show(g.b),P.show(b.b))));check(label,ok);certificates.push({label,kind:"Nat.le_antisymm",premises:[lo,hi],goal,ok});return goal;}
 function bit(label,bound,name){check(label,same(bound,name+"≤1"));certificates.push({label,kind:"Nat binary interval",premise:bound,result:name+"=0 ∨ "+name+"=1",rule:"Nat nonnegativity and upper bound1",ok:true});}
 function roundedZero(label,bound,name){check(label,same(bound,"10*"+name+"≤9"));certificates.push({label,kind:"positive integer quotient bound",premise:bound,result:name+"=0",denominator:10,upperQuotient:0,divisionCheck:Math.floor(9/10)===0,ok:true});}
 function mapEq(type,facts){let t=P.parse(type);for(const f of facts){const e=P.parse(f);if(e.op!=="=")throw Error("expected equality");t=P.rewrite(t,e.a,e.b).term;}return P.show(P.norm(t));}
 function idx(label,goal,subst,reason){
  const add=(a,b,m=1)=>{const r={...a};for(const[k,v]of Object.entries(b))r[k]=(r[k]||0)+m*v;return Object.fromEntries(Object.entries(r).filter(([,v])=>v!==0).sort());};
  const mul=(a,m)=>Object.fromEntries(Object.entries(a).map(([k,v])=>[k,v*m]).filter(([,v])=>v!==0));
  function lin(t){t=P.norm(t);if(t.n!==undefined)return t.n?{$constant:t.n}:{};if(t.v)return subst[t.v]?lin(P.parse(subst[t.v])):{[t.v]:1};if(t.op==="+")return add(lin(t.a),lin(t.b));if(t.op==="*"){if(t.a.n!==undefined)return mul(lin(t.b),t.a.n);if(t.b.n!==undefined)return mul(lin(t.a),t.b.n);}if(t.op==="-"){const r=add(lin(t.a),lin(t.b),-1);if(Object.values(r).some(v=>v<0))throw Error("unjustified truncated subtraction "+label);return r;}throw Error("index expression "+label);}
  const g=P.parse(goal);let r=add(lin(g.b),lin(g.a),-1);if(g.op==="<")r=add(r,{$constant:-1});
  const ok=g.op==="="?Object.keys(r).length===0:(g.op==="≤"||g.op==="<")&&Object.values(r).every(v=>v>=0);check(label,ok);certificates.push({label,kind:"Nat slack substitution",goal,substitution:subst,reason,normalized:r,ok});return goal;
 }
 function audit(label,raw,pubs,namespace){
  let z=0;const named=raw.replace(/^example\b/gm,()=> "theorem imported_audit_"+(++z));check(label+" exact example count",z===pubs.length);
  for(let n=0;n<pubs.length;n++){const d=pubs[n],a=decl(named,"imported_audit_"+(n+1));check(label+" caller names "+d.name,JSON.stringify(a.binders.map(b=>b.name))===JSON.stringify(d.binders.map(b=>b.name)));check(label+" complete result "+d.name,same(a.result,d.result));const needle=namespace+"."+d.name;const actualNeedle=a.body.includes(needle)?needle:d.name;call(label+" "+d.name,a.body,actualNeedle,d,d.binders.map(b=>b.name),a.binders.map(b=>b.type));check(label+" full imported axiom query "+d.name,raw.includes("#print axioms "+needle));}
 }
 function ret(status,error){return{schema:"p196-review387-u16-incoming-original8-report-v1",status,reviewer:387,selected:{generic:I.files.generic.pin,genericAudit:I.files.genericAudit.pin,actual:I.files.actual.pin,actualAudit:I.files.actualAudit.pin,root:I.files.root.pin,rootAudit:I.files.rootAudit.pin},counts:{checks:checks.length,passed:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length,typed_arguments:calls.length,projections:projections.length,certificates:certificates.length,findings:findings.length},checks,calls,projections,certificates,findings,endpoints,scope:I.scope,qualifications:I.qualifications,source_edits:0,audit_edits:0,old_suite_replay:0,donor_proof_replay:0,author_replay:0,native:0,host:0,activation:0,...(error?{error}:{}),qualification:"Source/API and new all-Nat affine proof review only. Existing Foundation, PrefixObstruction, minimum15 and global-history proofs are reused without execution. Draft import object binding remains unknown; old native timeouts remain recorded."};}
 try{
  for(const[k,f]of Object.entries(I.files))check("whole input "+k,eqPin(U.pin(f.raw),f.pin));
  const F=I.files,G=F.generic.raw,A=F.actual.raw,R=F.root.raw,FD=F.foundation.raw,PR=F.prefix.raw;
  check("exact Foundation",F.foundation.pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  const C=JSON.parse(F.commentCorrection.raw),cOld=F.genericR0.raw;
  check("comment-only source forward",cOld.split(C.removed_text).length===2&&cOld.replace(C.removed_text,"")===G);
  check("comment-only source inverse",G.replace(C.anchor,C.removed_text+C.anchor)===cOld);
  check("comment-stripped entire generic literal",clean(cOld).replace(/\s+/g,"")===clean(G).replace(/\s+/g,""));
  check("generic immutable selected",F.generic.pin.git_blob==="1536928b34a1da06eb275c0d854b9d8a664fe80a");
  check("generic sole Foundation import",JSON.stringify([...G.matchAll(/^import (\S+)/gm)].map(m=>m[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
  for(const[k,s]of[["generic",G],["actual",A],["root",R]])check(k+" required carry namespaces",s.includes("open Lychrel196 DecimalDigits FoldedDecimal"));
  check("no source holes native or extra axioms",[G,A,R].every(s=>!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(clean(s))));
  const oldNG=decl(PR,"no_overflow_outer_ge_two"),ng=decl(G,"no_overflow_outer_ge_two");
  check("literal nongrowing helper reused",ng.block.replace(/^private /,"")===oldNG.block);
  const adm=decl(FD,"Admissible");
  check("exact finite Admissible definition",same(adm.body,"0<L ∧ 0<q 0 ∧ (∀ i, i<L → q i≤18) ∧ (∀ i, i<L → q i=q (L-1-i)) ∧ (∀ i, i<L → i=L-1-i → q i%2=0)"));
  const cb0=decl(FD,"carry_bounded"),cb={...cb0,binders:[...cb0.binders,{name:"i",type:"Nat"},{name:"hi",type:"i≤L"}],result:"carry q i≤1"};
  check("carry bound quantified continuation",same(cb0.result,"∀ i, i≤L → carry q i≤1"));
  const col=decl(FD,"column_equation"),out=decl(FD,"output_bounded");
  const ord=decl(G,"ordinary_window"),refl=decl(G,"reflected_window");
  const ordinaryEq=call("ordinary column equation",ord.body,"column_equation",col,["p","i"],["Nat → Nat","Nat"]);
  const ordinaryOut=call("ordinary digit bound",ord.body,"output_bounded",out,["p","i"],["Nat → Nat","Nat"]);
  const windowPrem={eq:"o+10*l=a+h",digit:"o≤9"};
  check("ordinary exact input equation",same(ordinaryEq,"output p i+10*carry p (i+1)=p i+carry p i"));
  check("ordinary exact digit bound",same(ordinaryOut,"output p i≤9"));
  cert("ordinary lower window",windowPrem,"10*l≤a+h",[{fact:"eq",mult:-1},{nat:"o"}]);
  cert("ordinary upper window",windowPrem,"a+h≤10*l+9",[{fact:"eq"},{fact:"digit"}]);
  const reflectedEq=call("reflected column equation",refl.body,"column_equation",col,["p","(N-1-i)"],["Nat → Nat","Nat"]);
  const reflectedOut=call("reflected digit bound",refl.body,"output_bounded",out,["p","(N-1-i)"],["Nat → Nat","Nat"]);
  idx("reflected successor index","N-1-i+1=N-i",{N:"i+1+s"},"i<N gives N=i+1+s for some Nat s");
  check("reflected source symmetry rewrite",refl.body.includes("rw [hIndex, ← hs i hi] at he"));
  check("reflected exact normalized equation",same(mapEq(reflectedEq,["N-1-i+1=N-i","p (N-1-i)=p i"]),"output p (N-1-i)+10*carry p (N-i)=p i+carry p (N-1-i)"));
  check("reflected exact digit bound",same(reflectedOut,"output p (N-1-i)≤9"));
  cert("reflected lower window",windowPrem,"10*l≤a+h",[{fact:"eq",mult:-1},{nat:"o"}]);
  cert("reflected upper window",windowPrem,"a+h≤10*l+9",[{fact:"eq"},{fact:"digit"}]);


  const scalarSpecs=[
   ["outer_one_forces_ten",["a","c","hPositive","hBound","hBit","hEq"],["Nat","Nat","0<a","a≤18","c≤1","1+10*c=a+1"],"a=10 ∧ c=1"],
   ["second_seven_profiles",["a","l","b","z","hA","hL","hB","hZ","hOrd","hRef","hEq"],["Nat","Nat","Nat","Nat","a≤18","l≤1","b≤1","z≤1","10*l≤a+1 ∧ a+1≤10*l+9","10*b≤a+z ∧ a+z≤10*b+9","7+10*(l+1)=a+10+1+b"],"(a=6 ∧ l=0 ∧ b=0) ∨ (a=15 ∧ l=1 ∧ b=1)"],
   ["sixteen_after_six",["a","l","b","hA","hB","hOrd","hEq"],["Nat","Nat","Nat","a≤18","b≤1","a≤10*l+9","16+10*l=a+6+b"],"a=9 ∧ l=0 ∧ b=1"],
   ["sixteen_after_fifteen_false",["a","l","b","hA","hB","hOrd","hEq"],["Nat","Nat","Nat","a≤18","b≤1","a+1≤10*l+9","16+10*(l+1)=a+15+1+b"],"False"],
   ["nine_reflected_one_next",["b","hB","hLower"],["Nat","b≤1","10≤9+b"],"b=1"]
  ],scalars={};
  for(const[name,names,types,result]of scalarSpecs){const d=decl(G,name);scalars[name]=d;check("new scalar arity "+name,d.binders.length===names.length);d.binders.forEach((b,j)=>check("new scalar exact contract "+name+" "+b.name,b.name===names[j]&&same(b.type,types[j])));check("new scalar exact conclusion "+name,same(d.result,result));}
  {
   const C=setEnv(scalars.outer_one_forces_ten);bit("outer carry binary",C.hBit,"c");
   cert("outer carry zero impossible",{eq:C.hEq,pos:C.hPositive,zero:"c=0"},"1≤0",[{fact:"eq"},{fact:"pos"},{fact:"zero",mult:-10}]);
   cert("outer carry one coefficient ten",{eq:C.hEq,one:"c=1"},"a=10",[{fact:"eq",mult:-1},{fact:"one",mult:10}]);
  }
  {
   const C=setEnv(scalars.second_seven_profiles);bit("second lower bit",C.hL,"l");bit("second reflected bit",C.hB,"b");
   const alternatives=[];
   for(const[lo,ba,a]of[[0,0,6],[0,1,5],[1,0,16],[1,1,15]]){
    const prem={eq:C.hEq,lo:"l="+lo,ba:"b="+ba};
    const ae=cert("second exact coefficient bits"+lo+ba,prem,"a="+a,[{fact:"eq",mult:-1},{fact:"lo",mult:10},{fact:"ba",mult:-1}]);
    if(lo===0&&ba===1)cert("second bits01 impossible",{low:X.project(C.hRef,[1]),z:C.hZ,a:ae,b:prem.ba},"4≤0",[{fact:"low"},{fact:"z"},{fact:"a",mult:-1},{fact:"b",mult:10}]);
    else if(lo===1&&ba===0)cert("second bits10 impossible",{hi:X.project(C.hRef,[2]),a:ae,b:prem.ba},"7≤0",[{fact:"hi"},{nat:"z"},{fact:"a"},{fact:"b",mult:-10}]);
    else alternatives.push({a,l:lo,b:ba});
   }
   check("only two correlated second-column alternatives",JSON.stringify(alternatives)===JSON.stringify([{a:6,l:0,b:0},{a:15,l:1,b:1}]));
   check("source explicitly splits both bits",scalars.second_seven_profiles.body.includes("rcases hLCases with hl | hl")&&scalars.second_seven_profiles.body.includes("rcases hBCases with hb | hb"));
  }
  for(const name of["sixteen_after_six","sixteen_after_fifteen_false"]){
   const C=setEnv(scalars[name]),bound=cert(name+" next-lower bound",{eq:C.hEq,a:C.hA,b:C.hB},"10*l≤9",[{fact:"eq",mult:-1},{fact:"a"},{fact:"b"}]);
   roundedZero(name+" next-lower zero",bound,"l");
   const lower=cert(name+" coefficient at least nine",{eq:C.hEq,b:C.hB,l:"l=0"},"9≤a",[{fact:"eq",mult:-1},{fact:"b"},{fact:"l",mult:10}]);
   if(name==="sixteen_after_six"){
    const upper=cert("six coefficient at most nine",{upper:C.hOrd,l:"l=0"},"a≤9",[{fact:"upper"},{fact:"l",mult:-10}]);
    anti("six coefficient exactly nine",lower,upper,"a=9");
    cert("six reflected bit exactly one",{eq:C.hEq,l:"l=0",a:"a=9"},"b=1",[{fact:"eq",mult:-1},{fact:"l",mult:10},{fact:"a",mult:-1}]);
   }else{
    const upper=cert("fifteen coefficient at most eight",{upper:C.hOrd,l:"l=0"},"a≤8",[{fact:"upper"},{fact:"l",mult:-10}]);
    cert("fifteen branch contradiction",{lo:lower,hi:upper},"1≤0",[{fact:"lo"},{fact:"hi"}]);
   }
  }
  {
   const C=setEnv(scalars.nine_reflected_one_next);
   const lower=cert("following reflected bit lower one",{lo:C.hLower},"1≤b",[{fact:"lo"}]);
   anti("following reflected bit exactly one",lower,C.hB,"b=1");
  }
  const gp=decl(G,"incoming_one_seven_sixteen_fourth_bound"),GE=setEnv(gp);
  check("generic exact full5",JSON.stringify(gp.binders.map(b=>b.name))===JSON.stringify(["p","N","hp","hN","hPrefix"]));
  check("generic lower room no other inlet",same(gp.binders[3].type,"4≤N")&&same(gp.binders[4].type,"nextColumns p N 0=1 ∧ nextColumns p N 1=7 ∧ nextColumns p N 2=16"));
  check("generic exact fourth bound",same(gp.result,"nextColumns p N 3≤9"));
  GE.hp=inst(adm.body,{q:"p",L:"N"});
  const bSpec=[
   ["N","(Nat.le_refl N)","hGrowBit"],
   ["1","(by omega)","hLow1Bit"],
   ["2","(by omega)","hLow2Bit"],
   ["(N-1)","(Nat.sub_le _ _)","hRef1Bit"],
   ["(N-2)","(Nat.sub_le _ _)","hRef2Bit"],
   ["(N-3)","(Nat.sub_le _ _)","hRef3Bit"]
  ];
  for(let j=0;j<bSpec.length;j++){
   const[i,proof,key]=bSpec[j];
   GE[key]=call("generic bound "+key,gp.body,"carry_bounded",cb,["p","N","hp.2.2.1",i,proof],["Nat → Nat","Nat",ref(GE,"hp.2.2.1"),"Nat",i+"≤N"],j);
   idx("room for "+key,i+"≤N",{N:"4+s"},"4≤N");
  }
  const ngType=call("nongrowth alternative",gp.body,"no_overflow_outer_ge_two",ng,["p","N","hp","hZero"],["Nat → Nat","Nat","Admissible N p","carry p N=0"]);


  GE.h0=ref(GE,"hPrefix.1");GE.h1=ref(GE,"hPrefix.2.1");GE.h2=ref(GE,"hPrefix.2.2");
  check("nongrowing outer contradicts prefix one",same(mapEq(ngType,[GE.h0]),"2≤1"));
  bit("growth carry interval",GE.hGrowBit,"carry p N");GE.hGrow="carry p N=1";
  certificates.push({label:"actual growth forced",kind:"binary disjunction elimination",premises:[GE.hGrowBit,GE.h0,ngType],excluded:"carry p N=0",result:GE.hGrow,ok:true});
  GE.hOuter=call("overflow outer exact",gp.body,"next_column_overflow_outer",decl(FD,"next_column_overflow_outer"),["p","N","hp.1","hGrow"],["Nat → Nat","Nat",ref(GE,"hp.1"),GE.hGrow]);
  for(const[j,name]of[[0,"hP0Bound"],[1,"hP1Bound"],[2,"hP2Bound"]]){
   const d={name:"Admissible.coefficient_bound",binders:[{name:"i",type:"Nat"},{name:"hi",type:"i<N"}],result:"p i≤18"};
   GE[name]=call("coefficient bound "+j,gp.body,"have "+name+" : p "+j+"≤18 := hp.2.2.1",d,[String(j),"(by omega)"],["Nat",j+"<N"]);
   idx("coefficient room "+j,j+"<N",{N:"4+s"},"4≤N");
  }
  const outerType=mapEq(GE.hOuter,[GE.h0]);
  GE.hOuterPorts=call("outer scalar exact",gp.body,"outer_one_forces_ten",scalars.outer_one_forces_ten,
   ["(p 0)","(carry p 1)","hp.2.1","hP0Bound","hLow1Bit","(by simpa only [h0] using hOuter)"],
   ["Nat","Nat",ref(GE,"hp.2.1"),GE.hP0Bound,GE.hLow1Bit,outerType]);
  GE.hP0=ref(GE,"hOuterPorts.1");GE.hLow1=ref(GE,"hOuterPorts.2");
  const ow1=call("ordinary first interior",gp.body,"ordinary_window",ord,["p","1"],["Nat → Nat","Nat"],0);
  GE.hOrd1=mapEq(ow1,[GE.hLow1]);
  check("first ordinary window normalization",same(GE.hOrd1,"10*carry p 2≤p 1+1 ∧ p 1+1≤10*carry p 2+9"));
  const rw1=call("reflected first interior",gp.body,"reflected_window",refl,["p","N","1","hp.2.2.2.1","(by omega)"],["Nat → Nat","Nat","Nat",ref(GE,"hp.2.2.2.1"),"1<N"],0);
  idx("first reflected subtraction","N-1-1=N-2",{N:"4+s"},"4≤N");
  GE.hRef1=mapEq(rw1,["N-1-1=N-2"]);
  idx("first interior mirror","N-1+1=N",{N:"4+s"},"4≤N");
  const interior=decl(FD,"next_column_overflow_interior");
  const ie1=call("overflow first interior",gp.body,"next_column_overflow_interior",interior,["p","N","1","(by omega)","(by omega)","hp.2.2.2.1","hGrow"],["Nat → Nat","Nat","Nat","0<1","1<N",ref(GE,"hp.2.2.2.1"),GE.hGrow],0);
  GE.hEq1=mapEq(ie1,[GE.h1,GE.hP0,GE.hLow1,"N-1+1=N",GE.hGrow]);
  check("first growing balance after substitutions",same(GE.hEq1,"7+10*(carry p 2+1)=p 1+10+1+carry p (N-1)"));
  GE.hSecond=call("second-column two profiles",gp.body,"second_seven_profiles",scalars.second_seven_profiles,
   ["(p 1)","(carry p 2)","(carry p (N-1))","(carry p (N-2))","hP1Bound","hLow2Bit","hRef1Bit","hRef2Bit","hOrd1","hRef1","hEq1"],
   ["Nat","Nat","Nat","Nat",GE.hP1Bound,GE.hLow2Bit,GE.hRef1Bit,GE.hRef2Bit,GE.hOrd1,GE.hRef1,GE.hEq1]);
  GE.hOrd2=call("ordinary second interior",gp.body,"ordinary_window",ord,["p","2"],["Nat → Nat","Nat"],1);
  const rw2=call("reflected second interior",gp.body,"reflected_window",refl,["p","N","2","hp.2.2.2.1","(by omega)"],["Nat → Nat","Nat","Nat",ref(GE,"hp.2.2.2.1"),"2<N"],1);
  idx("second reflected subtraction","N-1-2=N-3",{N:"4+s"},"4≤N");GE.hRef2=mapEq(rw2,["N-1-2=N-3"]);
  idx("second interior mirror","N-2+1=N-1",{N:"4+s"},"4≤N");
  const ie2=call("overflow second interior",gp.body,"next_column_overflow_interior",interior,["p","N","2","(by omega)","(by omega)","hp.2.2.2.1","hGrow"],["Nat → Nat","Nat","Nat","0<2","2<N",ref(GE,"hp.2.2.2.1"),GE.hGrow],1);
  GE.hEq2=mapEq(ie2,[GE.h2,"N-2+1=N-1"]);
  check("second balance exact index",same(GE.hEq2,"16+10*(carry p 3+carry p (N-1))=p 2+p 1+carry p 2+carry p (N-2)"));
  const secondRows=X.split(GE.hSecond,"∨");check("only two source second alternatives",secondRows.length===2);
  GE.hSix=secondRows[0];GE.hFifteen=secondRows[1];
  const sixLow=ref(GE,"hSix.2.1"),sixRef=ref(GE,"hSix.2.2"),sixValue=ref(GE,"hSix.1");
  const sixOrd=mapEq(ref(GE,"hOrd2.2"),[sixLow]),sixEq=mapEq(GE.hEq2,[sixValue,sixLow,sixRef]);
  const sixPorts=call("third column after six",gp.body,"sixteen_after_six",scalars.sixteen_after_six,
   ["(p 2)","(carry p 3)","(carry p (N-2))","hP2Bound","hRef2Bit","(by simpa only [hSix.2.1,Nat.add_zero] using hOrd2.2)","(by simpa only [hSix.1,hSix.2.1,hSix.2.2,Nat.add_zero] using hEq2)"],
   ["Nat","Nat","Nat",GE.hP2Bound,GE.hRef2Bit,sixOrd,sixEq]);
  const fifLow=ref(GE,"hFifteen.2.1"),fifRef=ref(GE,"hFifteen.2.2"),fifValue=ref(GE,"hFifteen.1");
  const fifOrd=mapEq(ref(GE,"hOrd2.2"),[fifLow]),fifEq=mapEq(GE.hEq2,[fifValue,fifLow,fifRef]);
  const fifFalse=call("third column after fifteen contradiction",gp.body,"sixteen_after_fifteen_false",scalars.sixteen_after_fifteen_false,
   ["(p 2)","(carry p 3)","(carry p (N-2))","hP2Bound","hRef2Bit","(by simpa only [hFifteen.2.1] using hOrd2.2)","(by simpa only [hFifteen.1,hFifteen.2.1,hFifteen.2.2] using hEq2)"],
   ["Nat","Nat","Nat",GE.hP2Bound,GE.hRef2Bit,fifOrd,fifEq]);
  check("fifteen branch returns False",same(fifFalse,"False")&&gp.body.includes("exact False.elim (sixteen_after_fifteen_false"));
  GE.hP2Ports=sixPorts;
  check("exact third input ports",same(GE.hP2Ports,"p 2=9 ∧ carry p 3=0 ∧ carry p (N-2)=1"));
  const r3lo=mapEq(ref(GE,"hRef2.1"),[ref(GE,"hP2Ports.1"),ref(GE,"hP2Ports.2.2")]);
  GE.hRef3=call("reflected next bit",gp.body,"nine_reflected_one_next",scalars.nine_reflected_one_next,
   ["(carry p (N-3))","hRef3Bit","(by simpa only [hP2Ports.1,hP2Ports.2.2,Nat.mul_one] using hRef2.1)"],
   ["Nat",GE.hRef3Bit,r3lo]);
  GE.hEmission=call("fourth growing emission",gp.body,"folded_emission_overflow",decl(FD,"folded_emission_overflow"),["p","N","3","(by omega)","hGrow"],["Nat → Nat","Nat","Nat","3<N",GE.hGrow]);
  GE.hDelay=call("same physical delayed digit",gp.body,"folded_delay_update",decl(FD,"folded_delay_update"),["p","N","2","(by omega)","hp.2.2.2.1"],["Nat → Nat","Nat","Nat","2<N",ref(GE,"hp.2.2.2.1")]);
  idx("fourth output interior room","3<N",{N:"4+s"},"4≤N");
  const delayZero=mapEq(GE.hDelay,["N-1-2=N-3",ref(GE,"hP2Ports.1"),GE.hRef3]);
  check("actual delayed digit is zero",same(delayZero,"extended p N (N-3)=0"));
  const emissionOnly=mapEq(GE.hEmission,[delayZero]);
  check("fourth output is one decimal digit",same(emissionOnly,"nextColumns p N 3=(p 3+carry p 3)%10"));
  check("source final exact decimal modulus theorem",gp.body.includes("Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))"));
  certificates.push({label:"fourth output at most nine",kind:"Nat.mod_lt and integer successor",premises:[emissionOnly,"0<10"],result:gp.result,denominator:10,ok:true});
  endpoints.push({module:"IncomingOneSevenSixteen",name:gp.name,arity:5,status:"PASS_SOURCE_ONLY",no_new_input_or_guard:true});


  const pos=decl(A,"positive_step_one_seven_sixteen_fourth_bound"),act=decl(A,"actual196_one_seven_sixteen_fourth_bound");
  check("positive-step full6 names",JSON.stringify(pos.binders.map(b=>b.name))===JSON.stringify(["n","hn","d","L","hd","hPrefix"]));
  check("numeric full5 names",JSON.stringify(act.binders.map(b=>b.name))===JSON.stringify(["t","d","L","hd","hPrefix"]));
  check("positive-step exact canonical domain",same(pos.binders[4].type,"Canonical (step n) d L"));
  check("numeric exact canonical domain",same(act.binders[3].type,"Canonical (orbit 196 t) d L"));
  check("positive and numeric common bound",[pos,act].every(d=>same(d.result,"columnSum d L 3≤9")));
  const pref=decl(PR,"Prefix");
  check("exact Prefix width plus three coefficients",same(pref.body,"3≤L ∧ q 0=a ∧ q 1=b ∧ q 2=c"));
  const can=decl(FD,"canonical_admissible"),an=decl(FD,"admissible_next"),rep=decl(FD,"representation_next"),agree=decl(PR,"canonical_columns_agree"),trans=decl(PR,"represented_prefix_iff"),inputWidth=decl(PR,"input_width_ge_four"),prefixWidth=decl(PR,"prefix_width_ge_five"),width=decl(FD,"numeric196_width_bounds");
  const canonical=call("positive predecessor existence",pos.body,"canonical_exists",decl(FD,"canonical_exists"),["n","hn"],["Nat","0<n"]);
  check("canonical predecessor existential has no extra premise",same(canonical,"∃ d L, Canonical n d L"));
  call("positive predecessor admissibility",pos.body,"NormalizationBridge.canonical_admissible",can,["n","e","N","he"],["Nat","Nat → Nat","Nat","Canonical n e N"]);
  const repOut=call("positive same predecessor representation",pos.body,"representation_next",rep,["n","e","p","N","he","(fun _ _ => rfl)"],["Nat","Nat → Nat","Nat → Nat","Nat","Canonical n e N","∀ i, i<N → columnSum e N i=p i"]);
  check("predecessor p is the same column sum",pos.body.includes("let p : Nat → Nat := columnSum e N"));
  check("representation exact next width",same(repOut,"∃ e, Canonical (step n) e (nextWidth p N) ∧ ∀ i, i<nextWidth p N → columnSum e (nextWidth p N) i=nextColumns p N i"));
  const agreeOut=call("positive canonical column alignment",pos.body,"DecimalPrefixObstruction.canonical_columns_agree",agree,
   ["(step n)","a","d","(nextWidth p N)","L","ha","hd"],
   ["Nat","Nat → Nat","Nat → Nat","Nat","Nat","Canonical (step n) a (nextWidth p N)","Canonical (step n) d L"]);
  const prefixIff=call("positive exact prefix transport",pos.body,"DecimalPrefixObstruction.represented_prefix_iff",trans,
   ["(step n)","a","d","(nextColumns p N)","(nextWidth p N)","L","1","7","16","ha","hd","hRep"],
   ["Nat","Nat → Nat","Nat → Nat","Nat → Nat","Nat","Nat","Nat","Nat","Nat","Canonical (step n) a (nextWidth p N)","Canonical (step n) d L","∀ i, i<nextWidth p N → columnSum a (nextWidth p N) i=nextColumns p N i"]);
  check("prefix transport uses reverse implication",pos.body.includes("ha hd hRep).mpr hPrefix"));
  check("transported exact three prefix values",same(prefixIff,"Prefix (nextColumns p N) (nextWidth p N) 1 7 16 ↔ Prefix (columnSum d L) L 1 7 16"));
  call("positive input room internal",pos.body,"DecimalPrefixObstruction.input_width_ge_four",inputWidth,
   ["p","N","1","7","16","hp","hOutputPrefix","(by decide)","(by decide)"],
   ["Nat → Nat","Nat","Nat","Nat","Nat","Admissible N p","Prefix (nextColumns p N) (nextWidth p N) 1 7 16","1≠16","7≠16"]);
  const outPrefix=inst(pref.body,{q:"nextColumns p N",L:"nextWidth p N",a:"1",b:"7",c:"16"});
  const prefixTriple=[X.project(outPrefix,[2,1]),X.project(outPrefix,[2,2,1]),X.project(outPrefix,[2,2,2])].join(" ∧ ");
  call("positive incoming full5",pos.body,"IncomingOneSevenSixteen.incoming_one_seven_sixteen_fourth_bound",gp,
   ["p","N","hp","hN","⟨hOutputPrefix.2.1,hOutputPrefix.2.2.1,hOutputPrefix.2.2.2⟩"],
   ["Nat → Nat","Nat","Admissible N p","4≤N",prefixTriple]);
  check("next width has only the two original branches",same(decl(FD,"nextWidth").body,"if carry q L=0 then L else L+1"));
  cert("nextWidth nondecrease zero branch",{},"N≤N",[]);
  cert("nextWidth nondecrease one branch",{},"N≤N+1",[{constant:1}]);
  cert("positive fourth room",{base:"4≤N",next:"N≤nextWidth p N"},"3<nextWidth p N",[{fact:"base"},{fact:"next"}]);
  const sameCols=X.project(agreeOut,[2]);
  check("alignment ranges only over actual next width",same(sameCols,"∀ i, i<nextWidth p N → columnSum a (nextWidth p N) i=columnSum d L i"));
  check("same fourth column uses transitive equality",pos.body.includes("(hRep 3 hRoom).symm.trans (hColumns 3 hRoom)")&&pos.body.includes("rw [← hSame]\n  exact hBound"));
  certificates.push({label:"positive numerical transfer",kind:"same-width canonical equality transitivity",premises:["columnSum a (nextWidth p N) 3=nextColumns p N 3","columnSum a (nextWidth p N) 3=columnSum d L 3","3<nextWidth p N","nextColumns p N 3≤9"],result:pos.result,ok:true});
  call("zero-time admissibility",act.body,"NormalizationBridge.canonical_admissible",can,["(orbit 196 0)","d","L","hd"],["Nat","Nat → Nat","Nat","Canonical (orbit 196 0) d L"]);
  call("zero-time required width five",act.body,"DecimalPrefixObstruction.prefix_width_ge_five",prefixWidth,
   ["(columnSum d L)","L","1","7","16","hAdmissible","hPrefix","(by decide)","(by decide)"],
   ["Nat → Nat","Nat","Nat","Nat","Nat","Admissible L (columnSum d L)","Prefix (columnSum d L) L 1 7 16","1≠16","7≠16"]);
  const zeroWidth=call("zero-time numeric width",act.body,"DecimalWidthGrowth.numeric196_width_bounds",width,["0"],["Nat"]);
  check("zero-time width upper bound",same(zeroWidth,"∃ e W, Canonical (orbit 196 0) e W ∧ 0+11≤4*W ∧ 2*W≤0+7"));
  call("zero-time canonical width equality",act.body,"DecimalPrefixObstruction.canonical_columns_agree",agree,
   ["(orbit 196 0)","d","e","L","W","hd","he"],
   ["Nat","Nat → Nat","Nat → Nat","Nat","Nat","Canonical (orbit 196 0) d L","Canonical (orbit 196 0) e W"]);
  cert("zero-time contradiction",{lower:"5≤L",same:"L=W",upper:"2*W≤7"},"3≤0",[{fact:"lower",mult:2},{fact:"same",mult:-2},{fact:"upper"}]);
  call("numeric positive orbit",act.body,"orbit_positive",decl(FD,"orbit_positive"),["196","(by decide)","k"],["Nat","0<196","Nat"]);
  check("numeric successor is exact step",clean(FD).includes("| k + 1 => step (orbit n k)"));
  call("numeric successor positive-step full6",act.body,"positive_step_one_seven_sixteen_fourth_bound",pos,
   ["(orbit 196 k)","(orbit_positive 196 (by decide) k)","d","L","hd","hPrefix"],
   ["Nat","0<orbit 196 k","Nat → Nat","Nat","Canonical (step (orbit 196 k)) d L","Prefix (columnSum d L) L 1 7 16"]);
  check("numeric time split adds no time premise",act.body.includes("cases t with")&&act.binders.length===5);
  endpoints.push({module:"ActualIncomingOneSevenSixteen",name:pos.name,arity:6,status:"PASS_SOURCE_ONLY",canonical_predecessor_internal:true},{module:"ActualIncomingOneSevenSixteen",name:act.name,arity:5,status:"PASS_SOURCE_ONLY",zero_and_successor_covered:true});


  const local=decl(R,"actual_three_zero_fifteen"),glob=decl(R,"global_not_nine_three_zero_fifteen"),oldGlobal=decl(F.global.raw,"global_not_nine_earlier_history"),third=decl(F.global.raw,"ThreeZeroPrefix"),history=decl(F.global.raw,"EarlierHistory"),fifteen=decl(R,"FifteenThirdRow");
  check("local original eight callers",JSON.stringify(local.binders.map(b=>b.name))===JSON.stringify(["t","p","L","hp","hL","hUNg","hVNg","hPrefix"]));
  check("global exact original8 domain",JSON.stringify(glob.binders)===JSON.stringify(oldGlobal.binders));
  check("local only two nongrowth clocks",same(local.binders[4].type,"4≤L")&&same(local.binders[5].type,"carry (columnSum p L) L=0")&&same(local.binders[6].type,"carry (T (columnSum p L) L) L=0"));
  check("local full prefix premise",same(local.binders[7].type,"ThreeZeroPrefix (columnSum p L) L"));
  check("local same physical u",local.body.includes("let u := columnSum p L"));
  call("local canonical admissibility",local.body,"NormalizationBridge.canonical_admissible",can,["(orbit 196 t)","p","L","hp"],["Nat","Nat → Nat","Nat","Canonical (orbit 196 t) p L"]);
  const localV=call("local V admissibility",local.body,"NormalizationBridge.admissible_next",an,["u","L","hu"],["Nat → Nat","Nat","Admissible L u"],0);
  const localR=call("local R admissibility",local.body,"NormalizationBridge.admissible_next",an,["(T u L)","L","hv"],["Nat → Nat","Nat","Admissible L (T u L)"],1);
  check("exact existing T definition",same(decl(F.outerSupport.raw,"T").body,"nextColumns U L"));
  check("exact existing R definition",same(decl(F.outerSupport.raw,"R").body,"nextColumns (T U L) L"));
  check("V admissibility same nongrowth width",same(localV,"Admissible (nextWidth u L) (nextColumns u L)")&&local.body.includes("simpa only [T, nextWidth, hCU, if_true]"));
  check("R admissibility same nongrowth width",same(localR,"Admissible (nextWidth (T u L) L) (nextColumns (T u L) L)")&&local.body.includes("simpa only [R, nextWidth, hCV, if_true]"));
  const LE={hu:inst(adm.body,{q:"u",L:"L"}),hv:inst(adm.body,{q:"T u L",L:"L"})};
  for(const[q,h,key,n]of[["u","hu","hU2Bit",0],["(T u L)","hv","hV2Bit",1]]){
   LE[key]=call("local predecessor bit "+key,local.body,"carry_bounded",cb,[q,"L",h+".2.2.1","2","(by omega)"],["Nat → Nat","Nat",ref(LE,h+".2.2.1"),"Nat","2≤L"],n);
  }
  idx("local index2 room","2≤L",{L:"4+s"},"4≤L");
  idx("local index3 room","3<L",{L:"4+s"},"4≤L");
  check("local source names all eight prefix fields",local.body.includes("⟨hU0,hU1,hV1,hR1,hUBack1,hVBack1,hRBack1,hRows⟩"));
  const thirdType=inst(third.body,{u:"u",L:"L"}),rowPair=X.project(thirdType,[2,2,2,2,2,2,2]),rows=X.split(rowPair,"∨");
  check("full inherited third disjunction",rows.length===2);
  const fbody=inst(fifteen.body,{u:"u",L:"L"});
  check("fifteen output is literal retained first alternative",same(rows[0],fbody));
  check("fifteen branch returns old row directly",local.body.includes("· exact hFifteen"));
  const sixteenParts=chain(rows[1],"∧"),sixteenNames=["hU16","hV13","hR7","hG16","hUBack","hVBack","hRBack"];
  check("sixteen has all seven correlated fields",sixteenParts.length===7);
  sixteenNames.forEach((n,j)=>{LE[n]=sixteenParts[j];projections.push({reference:"sixteen."+n,type:LE[n]});});
  check("critical reflected ends from same row",same(LE.hUBack,"carry u (L-3)=1")&&same(LE.hRBack,"carry (R u L) (L-3)=1"));
  check("input coefficients are exact16/13",same(LE.hU16,"u 2=16")&&same(LE.hV13,"T u L 2=13"));
  for(const[c,key]of[[16,"hULow"],[13,"hVLow"]]){
   const lower=cert(key+" quotient lower",{bit:"b≤1"},"10≤"+c+"+b",[{nat:"b"},{constant:c-10}]);
   const upper=cert(key+" quotient upper",{bit:"b≤1"},c+"+b<20",[{fact:"bit"},{constant:18-c}]);
   certificates.push({label:key+" decimal carry exactly one",kind:"Nat.div interval",premises:[lower,upper],result:"("+c+"+b)/10=1",denominator:10,quotient:1,ok:true});
  }
  check("carry successor definition retained",clean(FD).includes("| i + 1 => (q i + carry q i) / 10"));
  check("both local carry recurrences explicit",local.body.includes("change (u 2 + carry u 2) / 10 = 1")&&local.body.includes("change (T u L 2 + carry (T u L) 2) / 10 = 1"));
  const min=decl(F.minimum.raw,"nongrowing_one_one_reflected_ends_minimum");
  const minResult=call("same-word minimum15 at3",local.body,"NongrowingOneOneReflectedEndsMinimum.nongrowing_one_one_reflected_ends_minimum",min,
   ["u","(T u L)","(R u L)","L","3","hu","hv","hr","(by omega)","hCU","hCV","rfl","rfl","⟨hULow,hVLow⟩","⟨hUBack,hRBack⟩"],
   ["Nat → Nat","Nat → Nat","Nat → Nat","Nat","Nat","Admissible L u","Admissible L (T u L)","Admissible L (R u L)","3<L","carry u L=0","carry (T u L) L=0","nextColumns u L 3=T u L 3","nextColumns (T u L) L 3=R u L 3","carry u 3=1 ∧ carry (T u L) 3=1",LE.hUBack+" ∧ "+LE.hRBack]);
  check("minimum is exactly same fourth coefficient",same(minResult,"10≤u 3"));
  check("numeric prefix exact original tuple",local.body.includes("⟨by omega,hU0,hU1,hU16⟩"));
  idx("numeric prefix room from local4","3≤L",{L:"4+s"},"4≤L");
  const upperResult=call("same numeric incoming full5",local.body,"ActualIncomingOneSevenSixteen.actual196_one_seven_sixteen_fourth_bound",act,
   ["t","p","L","hp","hNumericPrefix"],
   ["Nat","Nat → Nat","Nat","Canonical (orbit 196 t) p L","Prefix (columnSum p L) L 1 7 16"]);
  check("incoming upper refers to same u",same(upperResult,"columnSum p L 3≤9"));
  cert("local sixteen branch contradiction",{lower:"10≤u 3",upper:"u 3≤9"},"1≤0",[{fact:"lower"},{fact:"upper"}]);
  check("local contradiction closes only sixteen branch",local.body.trim().endsWith("exfalso\n    omega"));
  const expectedGlobal="ExistingHeadRefinement t ell W d e g ∧ ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L ∧ (columnSum g W 0=11 → carry (columnSum p L) L=0 → carry (T (columnSum p L) L) L=0 → carry (R (columnSum p L) L) L=0 → columnSum g W 1=2 → FifteenThirdRow (columnSum p L) L)";
  check("global retains whole history and conditional complement",same(glob.result,expectedGlobal));
  const oldResult=call("exact original global8 reused",glob.body,"global_not_nine_earlier_history",oldGlobal,
   ["t","ell","W","d","e","g","hCommon","hK3"],
   ["Nat","Nat","Nat","Nat → Nat","Nat → Nat","Nat → Nat","CommonFrame t ell d","K3NotNine t ell W d e g"]);
  check("old global result complete same witness",same(oldResult,"ExistingHeadRefinement t ell W d e g ∧ ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L"));
  check("global returns the same witnesses and entire EarlierHistory",glob.body.includes("obtain ⟨hHead,p,L,hHistory⟩ :=")&&glob.body.includes("refine ⟨hHead,p,L,hHistory,?_⟩"));
  check("EarlierHistory uses exact same u",history.body.startsWith("let u := columnSum p L"));
  const histBody=history.body.replace(/^let u := columnSum p L\s*/,"");
  const histExpanded=inst(histBody,{u:"columnSum p L"});
  const historyCanonical=X.project(histExpanded,[1]),historyWidth=X.project(histExpanded,[2,1]),zeroFn=X.project(histExpanded,[2,2,2,2,2,2,2]);
  projections.push({reference:"hHistory.1",type:historyCanonical},{reference:"hHistory.2.1",type:historyWidth},{reference:"hHistory.2.2.2.2.2.2.2",type:zeroFn});
  check("exact original earlier clock t-6",same(historyCanonical,"Canonical (orbit 196 (t-6)) p L"));
  check("exact original width29",same(historyWidth,"29≤L"));
  const zeroPieces=chain(zeroFn,"→");
  check("conditional zero arm has four exact inherited inputs",zeroPieces.length===5&&same(zeroPieces[0],"columnSum g W 0=11")&&same(zeroPieces[1],"carry (columnSum p L) L=0")&&same(zeroPieces[2],"carry (T (columnSum p L) L) L=0")&&same(zeroPieces[3],"carry (R (columnSum p L) L) L=0"));
  const threeFn=X.project(zeroPieces[4],[2,1]),threeParts=X.split(threeFn,"→");
  check("second-two refinement uses exact old prefix",threeParts.length===2&&same(threeParts[0],"columnSum g W 1=2")&&same(threeParts[1],"ThreeZeroPrefix (columnSum p L) L"));
  check("source exact projection paths",glob.body.includes("have hZero := hHistory.2.2.2.2.2.2.2")&&glob.body.includes("(hZero hG0 hCU hCV hCR).2.1 hG1"));
  cert("old width29 supplies local4",{old:"29≤L"},"4≤L",[{fact:"old"},{constant:25}]);
  const globalExtra=call("original8 same earlier local8 attachment",glob.body,"actual_three_zero_fifteen",local,
   ["(t - 6)","p","L","hHistory.1","(by have hw := hHistory.2.1; omega)","hCU","hCV","hThree"],
   ["Nat","Nat → Nat","Nat",historyCanonical,"4≤L","carry (columnSum p L) L=0","carry (T (columnSum p L) L) L=0",threeParts[1]]);
  check("global consequence exactly fifteen old row",same(globalExtra,"FifteenThirdRow (columnSum p L) L"));
  check("no selected seed or original premise added",!/\b(?:SeedSelected|FutureGuardEntry)\b/.test(glob.header)&&glob.binders.length===8);
  endpoints.push({module:"K3NotNineSixteenExclusion",name:local.name,arity:8,status:"PASS_SOURCE_ONLY",same_column:true},{module:"K3NotNineSixteenExclusion",name:glob.name,arity:8,status:"PASS_SOURCE_ONLY",same_original_domain_and_witness:true,all_old_histories_retained:true});


  audit("generic imported audit",F.genericAudit.raw,[gp],"P196.Direct196Nongrowth.IncomingOneSevenSixteen");
  audit("numeric imported audit",F.actualAudit.raw,[pos,act],"P196.Direct196Nongrowth.ActualIncomingOneSevenSixteen");
  audit("original8 imported audit",F.rootAudit.raw,[local,glob],"P196.Direct196Nongrowth.K3NotNineSixteenExclusion");
  check("five public endpoints with exact32 total callers",JSON.stringify(endpoints.map(e=>e.arity))===JSON.stringify([5,6,5,8,8])&&endpoints.reduce((n,e)=>n+e.arity,0)===32);
  const MB=JSON.parse(F.minimumBinding.raw),GB=JSON.parse(F.globalBinding.raw),IA=JSON.parse(F.incomingAuthorReport.raw),RA=JSON.parse(F.rootAuthorReport.raw),RM=JSON.parse(F.rootManifest.raw),IM=JSON.parse(F.incomingManifest.raw);
  check("minimum159 exact supplier reuse",MB.checks===159&&MB.findings===12&&eqPin(MB.source,F.minimum.pin));
  check("global127 exact source reuse",GB.checks===127&&GB.findings===12&&eqPin(GB.source,F.global.pin)&&GB.original_peer.checks===389);
  check("minimum and global native scope not promoted",MB.scope.native===0&&GB.scope.native===0&&GB.qualification.old_head_forward_predecessor_source_only===true);
  check("selected incoming author238 exact immutable pair",IA.checks===238&&IA.findings===14&&eqPin(IA.source,F.generic.pin)&&eqPin(IA.actual_source,F.actual.pin)&&eqPin(IA.generic_audit,F.genericAudit.pin)&&eqPin(IA.actual_audit,F.actualAudit.pin));
  check("Root author36/6 exact source audit",RA.passed===36&&RA.failures===0&&RA.mathematicalReview.length===6&&eqPin(RA.source,F.root.pin)&&eqPin(RA.audit,F.rootAudit.pin));
  check("incoming history retains two checker failures",IM.comparisonHistory===undefined&&typeof IM.comparison_history==="string"&&IM.comparison_history.includes("Two preserved checker-boundary failures"));
  check("incoming complete34 originals",IM.files.length===34);
  check("Root complete9 originals",RM.files.length===9&&RM.authorComparisons===1&&RM.failedComparisons===0);
  check("Root frozen predecessor qualification is unchanged",RM.upstream.incoming==="AUTHOR_ACTIVE_AT_FIRST_FREEZE"&&RM.qualifications.draftObjectBinding==="UNKNOWN");
  check("external selected generic is comment-only",C.original.git_blob===I.qualifications.rootFrozenInputUsesR0Generic&&C.selected_computed.git_blob===I.qualifications.selectedGenericCommentOnly&&C.inverse_exact===true);
  check("all recorded typed applications pass",calls.length>150&&calls.every(c=>c.ok));
  check("all new scalar and index certificates pass",certificates.every(c=>c.ok));
  findings.push(
   {scope:"generic5",finding:"Exact incoming output prefix1/7/16 and4≤N suffice; no extra guard, input phase or future carry assumption is introduced."},
   {scope:"growth",finding:"The copied nongrowing outer bound is literal. Prefix-one excludes nongrowth; same-word overflow forces input outer10/lower1."},
   {scope:"new scalar proofs",finding:"Five all-Nat contracts are checked by exact affine certificates and Nat bit/quotient rules, including all four second-column bit assignments."},
   {scope:"third input",finding:"Only second-input six survives; the third input is9 with next lower0 and reflected carry1, with the fifteen alternative contradictory."},
   {scope:"delayed digit",finding:"The exact N−3 reflected bit makes extended p N (N−3)=0; fourth output is a single remainder mod10."},
   {scope:"indices",finding:"All reflected successor and subtraction equalities are checked under the actual finite-width room. No outside-width zero field is assumed."},
   {scope:"positive-step6",finding:"The numeric predecessor digits and width are constructed internally, then canonical agreement transports only in-range columns."},
   {scope:"numeric5",finding:"Time0 is impossible by prefix width5 versus numeric initial width; successor time uses the same positive orbit and step definition."},
   {scope:"local8",finding:"Both U/V lower carries at3 are derived from the same16/13 row. Literal reflected U/R carries at L−3 match minimum15 exactly."},
   {scope:"contradiction",finding:"The same fourth coefficient has lower bound10 from minimum15 and upper bound9 from incoming5; only the sixteen row is removed."},
   {scope:"global8",finding:"The complete original CommonFrame/K3NotNine caller domain is preserved. SAME p,L and entire EarlierHistory are returned before the added conditional implication."},
   {scope:"complements",finding:"All prior outer histories, head alternatives and conditional complements remain; no selected seed or global contradiction is supplied."},
   {scope:"audits",finding:"All five public applied audits,32 caller arguments and five fully qualified axiom queries are checked."},
   {scope:"source history",finding:"Selected generic1536928 differs from086ed only by unrelated documentation. Root's frozen historical input stays immutable with an external selected binding."},
   {scope:"reuse",finding:"Minimum159, original global389 and reuse127 are bound without proof or review replay. Existing Prefix and Foundation API bodies are reused."},
   {scope:"qualification",finding:"All new endpoints remain SOURCE_ONLY_UNCOMPILED. Draft Prefix object binding is unknown and the old head native timeouts remain qualified."},
   {scope:"author history",finding:"Incoming two checker-only boundary failures and Root's single successful author comparison are preserved in their complete original packages."},
   {scope:"execution",finding:"This unit performs one new source comparison, no native/compiler/host work, no actual source mutation and no old producer or classification run."}
  );
  return ret("PASS_SOURCE_ONLY_UNCOMPILED_WITH_DEPENDENCY_QUALIFICATIONS");
 }catch(e){return ret("FAIL_SOURCE_REVIEW",String(e?.stack||e));}
}
return reviewU16Unit(input);
