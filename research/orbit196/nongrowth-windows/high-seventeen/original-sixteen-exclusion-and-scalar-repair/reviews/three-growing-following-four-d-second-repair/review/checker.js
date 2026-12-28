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

function reviewR2(I){
 const checks=[],certificates=[],scalarFacts=[],auditArguments=[],findings=[];
 const check=(label,ok,detail)=>{checks.push({label,ok:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(label);};
 const eqPin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const norm=s=>{try{return P.key(P.parse(s));}catch{return X.strip(s).replace(/\s+/g,"");}};
 const same=(a,b)=>norm(a)===norm(b);
 function decl(raw,name){
  const m=new RegExp("^(?:private\\s+)?theorem\\s+"+name+"\\b","m").exec(raw);if(!m)throw Error("declaration "+name);
  const t=raw.slice(m.index),next=/\n(?:private\s+)?(?:theorem|def|abbrev|namespace|end|#print)\b/.exec(t),block=t.slice(0,next?next.index:t.length).trim(),eq=block.indexOf(":=");
  const header=block.slice(0,eq),binders=H.binders(header,name);let dep=0,colon=-1;
  for(let n=header.indexOf(name)+name.length;n<header.length;n++){const ch=header[n];if(!dep&&ch===":"){colon=n;break;}if("([{".includes(ch))dep++;else if(")]}".includes(ch))dep--;}
  if(eq<0||colon<0)throw Error("declaration boundary "+name);
  return{name,block,header,binders,result:header.slice(colon+1).trim(),body:block.slice(eq+2).trim()};
 }
 let env={},scope="";
 function derive(name,goal,terms){
  const c=L.certificate(P.parse(goal),terms,key=>{if(!env[key])throw Error("unbound certificate fact "+key);return P.parse(env[key]);});
  certificates.push({scope,name,goal,...c});check(scope+" "+name,c.ok);env[name]=goal;scalarFacts.push({scope,name,type:goal,rule:"exact affine certificate"});return goal;
 }
 function roundLower(name,v,a,b,fact){
  const lo=Math.ceil(b/a),gap=b-a*(lo-1),saved={...env};
  check(scope+" "+name+" exact integer gap",a>0&&Number.isSafeInteger(a)&&gap>0&&gap<=a);
  env.$neg=v+"≤"+(lo-1);
  derive(name+"_contradiction",gap+"≤0",[{fact,mult:1},{fact:"$neg",mult:a}]);
  env=saved;env[name]=lo+"≤"+v;scalarFacts.push({scope,name,type:env[name],rule:"Nat lower rounding",premise:fact,negated: v+"≤"+(lo-1),contradiction:gap+"≤0"});
  return env[name];
 }
 function roundUpper(name,v,a,b,fact){
  const hi=Math.floor(b/a),gap=a*(hi+1)-b,saved={...env};
  check(scope+" "+name+" exact integer gap",a>0&&Number.isSafeInteger(a)&&gap>0&&gap<=a);
  env.$neg=(hi+1)+"≤"+v;
  derive(name+"_contradiction",gap+"≤0",[{fact,mult:1},{fact:"$neg",mult:a}]);
  env=saved;env[name]=v+"≤"+hi;scalarFacts.push({scope,name,type:env[name],rule:"Nat upper rounding",premise:fact,negated:(hi+1)+"≤"+v,contradiction:gap+"≤0"});
  return env[name];
 }
 function anti(name,lo,hi,goal){
  const a=P.parse(lo),b=P.parse(hi),g=P.parse(goal);
  check(scope+" "+name+" Nat antisymmetry",a.op==="≤"&&b.op==="≤"&&g.op==="="&&same(P.show(a.a),P.show(b.b))&&same(P.show(a.b),P.show(b.a))&&((same(P.show(g.a),P.show(a.a))&&same(P.show(g.b),P.show(a.b)))||(same(P.show(g.a),P.show(a.b))&&same(P.show(g.b),P.show(a.a)))));
  env[name]=goal;scalarFacts.push({scope,name,type:goal,rule:"Nat.le_antisymm",premises:[lo,hi]});
 }
 function result(status,error){return{schema:"p196-review387-full15-r2-two-proof-report-v1",status,reviewer:387,source:I.files.sourceR2.pin,audit:I.files.audit.pin,original_source:I.files.sourceR1.pin,counts:{checks:checks.length,passed:checks.filter(c=>c.ok).length,findings:findings.length,affine_certificates:certificates.length,derived_fact_records:scalarFacts.length,audit_arguments:auditArguments.length},checks,certificates,scalarFacts,auditArguments,findings,scope:I.scope,consultation:I.consultation,native_history:I.native_history,native:0,host:0,activation:0,source_edits_by_reviewer:0,author_builder_replay:0,old_classifier_or_suite_replay:0,...(error?{error}:{}),qualification:"Source proof-delta and affine-implication review only. No elaborator, kernel, runtime, performance or admission claim. The failed R1 native result and all charged costs remain historical."};}
 try{
  for(const[k,v]of Object.entries(I.files))check("whole original "+k,eqPin(U.pin(v.raw),v.pin));
  const old=I.files.sourceR1.raw,src=I.files.sourceR2.raw,audit=I.files.audit.raw,delta=JSON.parse(I.files.delta.raw),BI=JSON.parse(I.files.buildInput.raw),BE=JSON.parse(I.files.buildExecution.raw),peer=JSON.parse(I.files.peerReportR1.raw);
  check("exact old source in build input",BI.original.source===old&&BI.original.sourceGit===I.files.sourceR1.pin.git_blob);
  check("unchanged whole imported audit",BI.original.audit===audit&&BI.original.auditGit===I.files.audit.pin.git_blob);
  check("exact two private repairs",JSON.stringify(delta.replacements.map(r=>r.name))===JSON.stringify(["repair_first_ae","repair_second_ae"]));
  let forward=old;
  for(const r of delta.replacements){
   check(r.name+" exact old interval",forward.slice(r.start,r.start+r.before.length)===r.before);
   check(r.name+" old omega body only",r.before==="  omega\n");
   const d=decl(forward,r.name);
   check(r.name+" interval belongs to selected private",forward.indexOf(d.header.trim())<r.start&&r.start<forward.indexOf(d.header.trim())+d.block.length);
   check(r.name+" source fix body binding",r.after==="\n"+BI.fixes.find(f=>f.name===r.name).body+"\n");
   forward=forward.slice(0,r.start)+r.after+forward.slice(r.start+r.before.length);
  }
  check("whole forward inverse exact current",forward===src);
  let inverse=src;
  for(const r of [...delta.replacements].reverse()){
   check(r.name+" exact current interval",inverse.slice(r.start,r.start+r.after.length)===r.after);
   inverse=inverse.slice(0,r.start)+r.before+inverse.slice(r.start+r.after.length);
  }
  check("whole reverse returns historical R1",inverse===old);
  const oldNames=[...old.matchAll(/^(?:private\s+)?theorem\s+(\w+)/gm)].map(m=>m[1]),newNames=[...src.matchAll(/^(?:private\s+)?theorem\s+(\w+)/gm)].map(m=>m[1]);
  check("declaration list unchanged",JSON.stringify(oldNames)===JSON.stringify(newNames));
  for(const n of oldNames){
   const a=decl(old,n),b=decl(src,n);check(n+" exact header",a.header===b.header);
   if(!I.scope.only_private_proofs.includes(n))check(n+" whole old body literal",a.block===b.block);
  }
  check("exact Foundation-only import",JSON.stringify([...src.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
  check("no inserted source holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(src.replace(/\/-[\s\S]*?-\//g,"")));
  check("old801 exact source scope",peer.checks===801&&peer.findings===18&&eqPin(peer.source,I.files.sourceR1.pin)&&eqPin(peer.audit,I.files.audit.pin));
  check("old801 reused, not executed",I.scope.old_classifier_or_suite_replay===0&&BI.reuse.oldComparisonsReexecuted===0&&BI.reuse.oldClassifierReexecuted===0);
  check("one author source build preserved",BE.builds===1&&BE.failedBuilds===0&&BE.native===0&&eqPin(BE.source,I.files.sourceR2.pin)&&eqPin(BE.audit,I.files.audit.pin));
  check("exact native failure stdout preserved",BI.failure.stdout===I.files.failureStdout.raw&&BI.failure.actual.results[0].stdout===I.files.failureStdout.raw);
  check("actual R1 compile failure remains failed",BI.failure.actual.status==="FAILED_OR_INCOMPLETE"&&BI.failure.actual.results[0].status==="FAILED"&&BI.failure.actual.results[0].exit_code===1);
  check("actual failed declarations remain exact",JSON.stringify(BI.failure.sourceLines)===JSON.stringify([54,66])&&BI.failure.stdout.includes("sorryAx"));
  check("same native owner and residual",BI.nativeResidual.owner===365&&BI.nativeResidual.active===76.73611072399945&&BI.nativeResidual.cleanup===4.963136748003308&&BI.nativeResidual.automaticRetry===false&&JSON.stringify(BI.nativeResidual)===JSON.stringify(I.native_history.remaining));
  check("consultation disclosed without independent promotion",BI.prebuild.consultation===I.consultation&&I.consultation.includes("388")&&I.consultation.includes("387"));
  const pub=decl(src,"three_growing_following_four_D_profiles"),aud=decl(audit,"audit_three_growing_following_four_D_profiles");
  check("literal old full15 public declaration",pub.block===decl(old,pub.name).block);
  check("all fifteen caller arguments retained",pub.binders.length===15&&aud.binders.length===15);
  pub.binders.forEach((b,n)=>{const a=aud.binders[n],ok=b.name===a.name&&same(b.type,a.type);auditArguments.push({index:n+1,parameter:b.name,expected:b.type,actual:a.type,ok});check("full15 audit argument "+b.name,ok);});
  check("full15 entire correlated result retained",same(pub.result,aud.result));
  check("full15 fully applied imported example",aud.body==="by\n  exact P196.Direct196Nongrowth.ThreeGrowingFollowingFourD."+pub.name+" "+pub.binders.map(b=>b.name).join(" "));
  check("unchanged full15 axiom query",audit.includes("#print axioms P196.Direct196Nongrowth.ThreeGrowingFollowingFourD."+pub.name));

  for(const [first,name]of[[true,"repair_first_ae"],[false,"repair_second_ae"]]){
   scope=name;env={};const d=decl(src,name);
   const natNames=first?["A","E","D","an","ab","ax","en","eb","ex"]:["A","E","D","an","ax","en","eb","ex"];
   check(name+" exact Nat and premise order",JSON.stringify(d.binders.map(b=>b.name))===JSON.stringify([...natNames,"hA","hE","hD","hAE","hED"]));
   d.binders.slice(0,natNames.length).forEach(b=>check(name+" Nat "+b.name,same(b.type,"Nat")));
   for(const b of d.binders.slice(natNames.length)){
    env[b.name]=b.type;
    const fields=P.chain(P.parse(b.type));
    fields.forEach((t,n)=>env[b.name+"."+n]=P.show(t));
   }
   const aExpected=first?["A≤18","an≤1","ab≤1","ax≤1","10*an≤A","A≤10*an+9","10*ab≤A+ax","A+ax≤10*ab+9"]:["A≤18","an≤1","ax≤1","10*an≤A+1","A+1≤10*an+9","A+ax≤9"];
   aExpected.forEach((t,n)=>check(name+" original A constraint "+n,same(env["hA."+n],t)));
   const eExpected=first?["E≤18","en≤1","eb≤1","ex≤1","10*en≤E+1","E+1≤10*en+9","10*eb≤E+ex","E+ex≤10*eb+9"]:["E≤18","en≤1","eb≤1","ex≤1","10*en≤E","E≤10*en+9","10*eb≤E+ex","E+ex≤10*eb+9"];
   eExpected.forEach((t,n)=>check(name+" original E constraint "+n,same(env["hE."+n],t)));
   check(name+" original D interval",same(env.hD,"4≤D ∧ D≤9"));
   check(name+" original AE balance",same(env.hAE,first?"E+10*(an+0)=A+8+0+ab":"E+10*(an+0)=A+9+1+0"));
   check(name+" original ED balance",same(env.hED,first?"D+10*(en+1)=E+11+1+eb":"D+10*(en+0)=E+2+0+eb"));
   check(name+" original full conclusion",same(d.result,first?"en=1 ∧ eb=1 ∧ E=D+7 ∧ an=ab ∧ A+1=D+9*ab":"an=0 ∧ en=1 ∧ eb=1 ∧ E=D+7 ∧ A+3=D"));
   const sequence=["have hEPositive","have hEn","have hEb","have hEValue",first?"have hAnEq":"have hAnZero","exact ⟨"];
   const positions=sequence.map(s=>d.body.indexOf(s));check(name+" ordered proof facts",positions.every((p,n)=>p>=0&&(n===0||p>positions[n-1])));
   derive("hEPositive",first?"8≤E":"9≤E",[{fact:"hAE"},{fact:first?"hA.4":"hA.3"},...(first?[{nat:"ab"}]:[])]);
   derive("hEnNumerator",first?"1≤10*en":"2≤10*en",[{fact:"hED"},{fact:"hEPositive"},{fact:"hD.1"},{nat:"eb"}]);
   roundLower("hEnLower","en",10,first?1:2,"hEnNumerator");
   anti("hEn",env.hEnLower,env["hE.1"],"en=1");
   derive("hEBackBalance","E+eb=D+8",[{fact:"hED",mult:-1},{fact:"hEn",mult:10}]);
   derive("hEbNumerator","3≤11*eb",[{fact:"hEBackBalance"},{fact:"hE.7"},{fact:"hD.0"},{nat:"ex"}]);
   roundLower("hEbLower","eb",11,3,"hEbNumerator");
   anti("hEb",env.hEbLower,env["hE.2"],"eb=1");
   derive("hEValue","E=D+7",[{fact:"hEBackBalance"},{fact:"hEb",mult:-1}]);
   if(first){
    check(name+" exact one-variable case split",d.body.includes("by_cases hAnZero : an = 0 <;> omega"));
    const base={...env};
    scope=name+"/an=0";env.hAnZero="an=0";scalarFacts.push({scope,name:"hAnZero",type:env.hAnZero,rule:"explicit Lean by_cases branch"});
    derive("hAEquation","A+ab+1=D",[{fact:"hAE",mult:-1},{fact:"hEValue"},{fact:"hAnZero",mult:10}]);
    derive("hAbUpperNumerator","11*ab≤9",[{fact:"hA.6"},{fact:"hA.3"},{fact:"hD.1"},{fact:"hAEquation",mult:-1}]);
    roundUpper("hAbUpper","ab",11,9,"hAbUpperNumerator");anti("hAbZero","0≤ab",env.hAbUpper,"ab=0");
    derive("hAnEq","an=ab",[{fact:"hAnZero"},{fact:"hAbZero",mult:-1}]);
    env={...base};scope=name+"/an≠0";
    scalarFacts.push({scope,name:"hAnPositive",type:"1≤an",rule:"Nat.pos_of_ne_zero from the complementary explicit by_cases branch",premise:"¬an=0"});
    env.hAnPositive="1≤an";anti("hAnOne",env.hAnPositive,env["hA.1"],"an=1");
    derive("hAEquation","A+ab=D+9",[{fact:"hAE",mult:-1},{fact:"hEValue"},{fact:"hAnOne",mult:10}]);
    derive("hAbLowerNumerator","4≤11*ab",[{fact:"hA.7"},{fact:"hAEquation"},{fact:"hD.0"},{nat:"ax"}]);
    roundLower("hAbLower","ab",11,4,"hAbLowerNumerator");anti("hAbOne",env.hAbLower,env["hA.2"],"ab=1");
    derive("hAnEq","an=ab",[{fact:"hAnOne"},{fact:"hAbOne",mult:-1}]);
    env={...base,hAnEq:"an=ab"};scope=name;scalarFacts.push({scope,name:"hAnEq",type:"an=ab",rule:"exhaustive an=0 / an≠0 proof branches, both checked"});
    derive("hFinal","A+1=D+9*ab",[{fact:"hAE",mult:-1},{fact:"hEValue"},{fact:"hAnEq",mult:10}]);
   }else{
    derive("hAUpper","A≤9",[{fact:"hA.5"},{nat:"ax"}]);
    derive("hAnUpperNumerator","10*an≤8",[{fact:"hAE",mult:-1},{fact:"hEValue"},{fact:"hAUpper"},{fact:"hD.0"}]);
    roundUpper("hAnUpper","an",10,8,"hAnUpperNumerator");anti("hAnZero","0≤an",env.hAnUpper,"an=0");
    derive("hFinal","A+3=D",[{fact:"hAE",mult:-1},{fact:"hEValue"},{fact:"hAnZero",mult:10}]);
   }
   const tuple=first?["hEn","hEb","hEValue","hAnEq","hFinal"]:["hAnZero","hEn","hEb","hEValue","hFinal"],goalFields=P.chain(P.parse(d.result));
   check(name+" exact final tuple syntax",d.body.endsWith(first?"exact ⟨hEn, hEb, hEValue, hAnEq, by omega⟩":"exact ⟨hAnZero, hEn, hEb, hEValue, by omega⟩"));
   check(name+" all five returned facts",goalFields.length===tuple.length);
   tuple.forEach((f,n)=>check(name+" final field "+(n+1),same(P.show(goalFields[n]),env[f])));
  }
  findings.push(
   {scope:"inverse",finding:"Exactly two private proof bodies change. The literal forward patch yields R2 and its reverse yields the entire R1 source."},
   {scope:"interface",finding:"Both private contracts, all nine private declaration headers, every other declaration body, the full15 public theorem and the complete imported audit remain literal."},
   {scope:"first",finding:"The first new E≥8 cut follows directly from hAE, the ordinary A lower bound and Nat ab≥0."},
   {scope:"second",finding:"The second new E≥9 cut follows directly from hAE and the ordinary A lower bound."},
   {scope:"common",finding:"Each en=1 and eb=1 step has an exact affine numerator bound and a checked Nat integer-rounding contradiction; E=D+7 then follows by equality cancellation."},
   {scope:"first",finding:"The explicit an=0 / an≠0 split is exhaustive. Each branch derives ab with the actual bounds and retains ax/ex as free Nat values subject only to original bit limits."},
   {scope:"second",finding:"The second an=0 step follows from 10*an≤8, with no additional premise or reflected bit choice."},
   {scope:"assembly",finding:"All five final conjunction components of each changed proof are checked in source order."},
   {scope:"reuse",finding:"The original801/18 mathematical/caller review is reused without old helper, classifier, author comparison or native replay."},
   {scope:"history",finding:"The genuine R1 failed compile stdout, sorryAx output, measured prior charges, original R0 timeout identities and unchanged365 residual are retained without promotion."},
   {scope:"qualification",finding:"R2 is source-only and still awaits owner365 native selection/execution. This review neither activates the queue nor predicts compilation or performance."},
   {scope:"custody",finding:"Exact source/input/checker are preserved before this one independent comparison; the prebuild388 lower-bound consultation is disclosed."}
  );
  return result("PASS_SOURCE_ONLY_UNCOMPILED");
 }catch(e){return result("FAIL",{message:String(e?.message||e),stack:String(e?.stack||"")});}
}

return reviewR2(input);
