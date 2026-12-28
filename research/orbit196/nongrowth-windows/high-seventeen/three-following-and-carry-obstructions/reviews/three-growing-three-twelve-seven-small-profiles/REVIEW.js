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


function reviewThreeTwelveSeven(I){
 const F=I.files,E=I.expectations,P=e3Parser(),L=e3Linear(P),checks=[],arguments=[],calls=[],projections=[],certificates=[],quotients=[],cases=[],sourceFacts={},findings=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=x=>typeof x==="string"&&x.length>1800?{identity:U.pin(x),preview:x.slice(0,80)+" ... "+x.slice(-80)}:x;
 function ck(g,n,a,b){const ok=same(a,b);checks.push({group:g,label:n,ok,actual:compact(a),expected:compact(b)});if(!ok)throw Error(g+": "+n);}
 const strip=s=>s.replace(/\s+/g,""),parse=s=>P.parse(s),key=s=>P.key(parse(s));
 function type(n,a,b){let x,y;try{x=key(a);y=key(b);}catch(_){x=strip(a);y=strip(b);}ck("type",n,x,y);}
 function termSig(src,name){const st=src.indexOf("theorem "+name);if(st<0)throw Error("No theorem "+name);const after=st+("theorem "+name).length,C={")":"(","]":"[","}":"{"},stack=[];let colon=-1,end=-1;for(let p=after;p<src.length;p++){const c=src[p];if(!stack.length&&src.slice(p,p+2)===":="){end=p;break;}if(!stack.length&&colon<0&&c===":")colon=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Header delimiters");}if(colon<0||end<0)throw Error("Header incomplete");return{header:src.slice(st,end),binders:src.slice(after,colon),result:src.slice(colon+1,end).trim(),start:st,end};}
 function chain(s,op="∧"){const out=[];for(;;){let q;try{q=X.split(s,op);}catch(e){if(!e.message.startsWith("Missing top-level"))throw e;out.push(X.strip(s));return out;}out.push(X.strip(q[0]));s=q[1];}}
 function readCall(s,name,n){const at=s.indexOf(name);if(at<0||s.indexOf(name,at+name.length)>=0)throw Error("Nonunique call "+name);let p=at+name.length;const out=[],C={")":"(","]":"[","}":"{","⟩":"⟨"};while(out.length<n){while(/\s/.test(s[p]||""))p++;const st=p,stack=[];while(p<s.length){const c=s[p];if(!stack.length&&(/\s/.test(c)||")]}⟩".includes(c)))break;if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==C[c])throw Error("Call delimiter");p++;}if(st===p||stack.length)throw Error("Incomplete call");out.push(s.slice(st,p));}return out;}
 function room(name,t){const z=P.sub(parse(t),{i:parse("roomIndex+1"),N:parse("roomIndex+2+roomSlack")}),r=L.relation(z,"symbolic");const ok=r.kind==="eq"?Object.values(r.vector).every(v=>v===0):Object.values(r.vector).every(v=>v>=0);ck("room",name,ok,true);certificates.push({name,kind:"symbolic-index",goal:t,substitution:"i=roomIndex+1,N=roomIndex+2+roomSlack; both arbitrary Nat",normalized:r});}
 let proof="",error=null,outputRows=[];
 function snippet(n,s){ck("source-proof",n,proof.includes(s),true);}
 function local(name){const m=new RegExp("^  have "+name+"(?:\\s|:)","m").exec(proof);if(!m)throw Error("Local "+name);const t=proof.slice(m.index),next=/\n  (?:have |rw |refine |rcases )/.exec(t.slice(1));return t.slice(0,next?next.index+1:t.length);}
 const physical={};
 function phys(variable,term){physical[variable]=term;}
 for(const [q,w,up]of[["f","N","F"],["a","(N+1)","A"],["e","(N+2)","E"],["d","(N+3)","D"]]){
  phys(up,q+" i");phys(q+"l","carry "+q+" i");phys(q+"n","carry "+q+" (i+1)");phys(q+"b","backCarry "+q+" "+w+" i");phys(q+"t","backCarry "+q+" "+w+" (i+1)");
  if(q!=="d"){phys(q+"p",q+" (i-1)");phys(q+"lp","carry "+q+" (i-1)");phys(q+"bp","backCarry "+q+" "+w+" (i-1)");}
 }
 function abstract(s){let t=parse(s);for(const [v,x]of Object.entries(physical).sort((a,b)=>b[1].length-a[1].length))t=P.rewrite(t,parse(x),{v}).term;return P.show(t);}
 function Context(parent,label){this.label=label;this.facts=Object.assign({},parent?parent.facts:{});this.proven=[];}
 Context.prototype.add=function(n,t,origin){this.facts[n]=t;this.proven.push({name:n,type:t,origin});return t;};
 Context.prototype.lin=function(n,t,terms){
  const r=L.certificate(parse(t),terms,k=>{if(!this.facts[k])throw Error("Unknown "+this.label+" fact "+k);return parse(this.facts[k]);});
  ck("new-affine",this.label+" / "+n,r.ok,true);certificates.push({scope:this.label,name:n,goal:t,...r});return this.add(n,t,{kind:"affine"});
 };
 Context.prototype.quot=function(n,q,sum,lo,hi,colLo,colHi,loTerms,hiTerms){
  type(this.label+" "+n+" lower interval",this.facts[colLo],"10*"+q+"≤"+sum);
  type(this.label+" "+n+" upper interval",this.facts[colHi],sum+"≤10*"+q+"+9");
  this.lin(n+" rangeLo",lo+"≤"+sum,loTerms);this.lin(n+" rangeHi",sum+"≤"+hi,hiTerms);
  ck("new-quotient",this.label+" "+n+" ordered Nat interval",0<=lo&&lo<=hi,true);
  const lower=Math.max(0,Math.ceil((lo-9)/10)),upper=Math.floor(hi/10);
  ck("new-quotient",this.label+" "+n+" unique quotient",lower,upper);
  quotients.push({scope:this.label,name:n,q,sum,column_interval:[this.facts[colLo],this.facts[colHi]],proved_numerator_bounds:[lo,hi],quotient_bounds:[lower,upper],universal:true});
  return this.add(n,q+"="+lower,{kind:"unique-integer-quotient",bounds:[lo,hi]});
 };
 Context.prototype.zero=function(n,v,from){type(this.label+" "+n+" zero upper",this.facts[from],v+"≤0");certificates.push({scope:this.label,name:n,kind:"Nat-zero-from-upper",premise:this.facts[from],goal:v+"=0"});return this.add(n,v+"=0",{kind:"Nat-nonnegative-and-upper"});};
 const fct=(fact,mult)=>mult===undefined?{fact}:{fact,mult},nat=x=>({nat:x});
 try{
  for(const [n,v]of Object.entries(F)){const pin=U.pin(v.raw);for(const k of["bytes","sha256","git_blob"])ck("custody",n+" "+k,pin[k],v.pin[k]);ck("custody",n+" whole-read",v.custody.whole_read,true);}
  const src=F.source.raw,aud=F.audit.raw,S=termSig(src,E.endpoint),AS=termSig(aud,E.auditEndpoint),params=H.binders(S.header,E.endpoint),metadata=JSON.parse(F.metadata.raw);
  ck("scope","source pin",F.source.pin.git_blob,"6be10dfe794cbdef7fac7a06de5acb120c3a7a67");ck("scope","audit pin",F.audit.pin.git_blob,"b5f365d58339b934d210ad3d433371c703893085");
  ck("scope","Foundation-only import",[...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]);
  ck("scope","exact imported audit",[...aud.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[E.module]);
  ck("scope","one public endpoint",[...src.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[E.endpoint]);
  ck("scope","exact three private helpers",[...src.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),E.helpers);
  ck("scope","namespaces open",src.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization")&&aud.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),true);
  ck("scope","no holes or new axioms",/\b(sorry|admit|axiom|unsafe)\b/.test(src.replace(/\/-[\s\S]*?-\//g,"")),false);
  ck("API","full22 binder names",params.map(p=>p.name),E.args);
  params.forEach((p,n)=>{type("binder "+p.name,p.type,E.types[n]);sourceFacts[p.name]=p.type;});
  ck("audit","literal domain",AS.binders,S.binders);
  type("complete imported result",AS.result,S.result);
  const auditBody=aud.slice(AS.end+2,aud.indexOf("\n#print axioms"));
  ck("audit","all22 exact application arguments",readCall(auditBody,E.module+"."+E.endpoint,22),E.args);
  ck("audit","full axiom query",[...aud.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[E.module+"."+E.endpoint]);
  ck("audit","source axiom query",[...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[E.module+"."+E.endpoint]);
  ck("metadata","arity22",metadata.full_arity,22);ck("metadata","arguments22",metadata.arguments,E.args);
  type("metadata entire type",metadata.complete_type,S.binders.trim()+" : "+S.result);
  for(const name of E.helpers){
   const a=H.block(src,name),b=H.block(F.donorSource.raw,name);ck("literal-helper",name,a,b);
   const p=metadata.helpers.find(h=>h.name===name);ck("literal-helper",name+" donor",p.parent,F.donorSource.pin.git_blob);
   ck("literal-helper",name+" exact block hash",U.pin(a).git_blob,p.pin.git_blob);
  }
  ck("helper-authority","donor620 receipt",F.donorPeer.pin.git_blob,E.donorPeer);ck("helper-authority","donor620 report",F.donorReport.pin.git_blob,E.donorReport);
  ck("helper-authority","donor checks",JSON.parse(F.donorReport.raw).checks,620);
  proof=src.slice(S.end+2,src.indexOf("\n#print axioms",S.end)).trim()+"\n";
  snippet("current predecessor index","have hPIndex : i-1+1=i := by omega");
  room("previous successor exactly current","i-1+1=i");
  for(const c of E.calls){
   const sig=termSig(src,c.endpoint),pp=H.binders(sig.header,c.endpoint),actual=readCall(local(c.label),c.endpoint,pp.length),map={};
   ck("helper-call",c.label+" argument order",actual,c.args);
   pp.forEach((p,n)=>{const typ=X.subst(p.type,map),arg=actual[n];
    if(typ==="Nat → Nat")ck("helper-call",c.label+" row "+p.name,["f","a","e","d"].includes(arg),true);
    else if(typ==="Nat")ck("helper-call",c.label+" index syntax "+p.name,/^[Ni()\d+\- ]+$/.test(arg),true);
    else if(arg==="(by omega)")room(c.label+" "+p.name,typ);
    else type(c.label+" "+p.name,sourceFacts[arg],typ);
    arguments.push({call:c.label,index:n+1,parameter:p.name,type:typ,argument:arg});map[p.name]=arg;
   });
   let res=X.subst(sig.result,map);
   if(["hFP","hAP","hEP"].includes(c.label)){const r=P.rewrite(parse(res),parse("i-1+1"),parse("i"));ck("index-rewrite",c.label+" at least low/back after atoms",r.hits>=2,true);res=P.show(r.term);}
   sourceFacts[c.label]=res;calls.push({label:c.label,endpoint:c.endpoint,arguments:actual,result:res});
  }
  ck("helper-call","all ten calls",calls.length,10);ck("helper-call","all56 explicit arguments",arguments.length,56);
  snippet("previous-column index rewrite","rw [hPIndex] at hFP hAP hEP");
  const C=new Context(null,"common");
  for(const c of E.calls.filter(c=>c.endpoint==="column_constraints")){
   const fields=chain(sourceFacts[c.label]);ck("helper-return",c.label+" nine complete fields",fields.length,9);
   fields.forEach((t,n)=>{const math=abstract(t);C.add(c.label+"_"+n,math,{kind:"literal-helper-projection",actual:t,index:n});projections.push({call:c.label,index:n,type:t,abstract:math});});
  }
  for(const [name,symbol,type0]of[["hFPrev","fp","fp=3"],["hAPrev","ap","ap=12"],["hEPrev","ep","ep=7"],["hDBack","db","db=0"]]){type(name+" abstraction",abstract(sourceFacts[name]),type0);C.add(name,type0,{kind:"public-premise"});}
  for(const [name,out,map]of[["eF","A","hFA"],["eA","E","hAE"],["eE","D","hED"]]){
   const e=parse(sourceFacts[map]),r=P.rewrite(parse(sourceFacts[name]),e.a,e.b);ck("same-growing-map",name+" exact substitution",r.hits,1);
   C.add(name+"Raw",abstract(P.show(r.term)),{kind:"literal-growing-balance",actual:P.show(r.term)});
   snippet("exact growing rewrite "+name,"rw ["+map+"] at "+name);
  }


  C.quot("hFLow","fl","fp+flp",3,4,"hFP_5","hFP_6",[fct("hFPrev"),nat("flp")],[fct("hFPrev",-1),fct("hFP_1")]);
  C.quot("hALow","al","ap+alp",12,13,"hAP_5","hAP_6",[fct("hAPrev"),nat("alp")],[fct("hAPrev",-1),fct("hAP_1")]);
  C.quot("hELow","el","ep+elp",7,8,"hEP_5","hEP_6",[fct("hEPrev"),nat("elp")],[fct("hEPrev",-1),fct("hEP_1")]);
  C.quot("hFPrevBack","fbp","fp+fb",3,4,"hFP_7","hFP_8",[fct("hFPrev"),nat("fb")],[fct("hFPrev",-1),fct("hFP_4")]);
  C.quot("hAPrevBack","abp","ap+ab",12,13,"hAP_7","hAP_8",[fct("hAPrev"),nat("ab")],[fct("hAPrev",-1),fct("hAP_4")]);
  C.quot("hEPrevBack","ebp","ep+eb",7,8,"hEP_7","hEP_8",[fct("hEPrev"),nat("eb")],[fct("hEPrev",-1),fct("hEP_4")]);
  C.lin("balanceF","A+10*fn=F+3+fb",[fct("eFRaw"),fct("hFPrevBack",-10),fct("hFPrev"),fct("hFLow")]);
  C.lin("balanceA","E+10*an=A+3+ab",[fct("eARaw"),fct("hAPrevBack",-10),fct("hAPrev"),fct("hALow")]);
  C.lin("balanceE","D+10*en=E+7+eb",[fct("eERaw"),fct("hEPrevBack",-10),fct("hEPrev"),fct("hELow")]);
  C.lin("hDSmall","D≤9",[fct("hDC_8"),fct("hDBack",-10),nat("dt")]);
  C.lin("hAUpper","A≤13",[fct("balanceF",-1),fct("hFC_6"),fct("hFLow"),fct("hFC_3")]);
  const intervals=[[0,6],[7,7],[8,8],[9,9],[10,13]];
  ck("universal-partition","A intervals cover0..13",intervals[0][0]===0&&intervals.at(-1)[1]===13&&intervals.every((r,n)=>r[0]<=r[1]&&(!n||r[0]===intervals[n-1][1]+1)),true);
  cases.push({variable:"A",upper:C.facts.hAUpper,lower:"Nat nonnegative",intervals,kind:"complete integer interval partition"});
  const sm=new Context(C,"A<=6");sm.add("ASmall","A≤6",{kind:"partition-case",interval:[0,6]});
  sm.quot("AN","an","A+al",0,7,"hAC_5","hAC_6",[nat("A"),nat("al")],[fct("ASmall"),fct("hALow",-1)]);
  sm.quot("AB","ab","A+at",0,7,"hAC_7","hAC_8",[nat("A"),nat("at")],[fct("ASmall"),fct("hAC_4")]);
  sm.lin("EA","E=A+3",[fct("balanceA"),fct("AN",-10),fct("AB")]);
  sm.lin("EUpper","E≤9",[fct("EA",-1),fct("ASmall")]);
  sm.quot("EN","en","E+el",0,9,"hEC_5","hEC_6",[nat("E"),nat("el")],[fct("EUpper"),fct("hELow",-1)]);
  sm.lin("DE","D=E+7+eb",[fct("balanceE"),fct("EN",-10)]);
  sm.lin("DTooLarge","10≤D",[fct("DE"),fct("EA"),nat("A"),nat("eb")]);
  sm.lin("closed","0<0",[fct("DTooLarge"),fct("hDSmall")]);
  cases.push({case:"A<=6",contradiction:sm.facts.closed,derivations:sm.proven});
  const lg=new Context(C,"10<=A<=13");lg.add("ALarge","10≤A",{kind:"partition-case",interval:[10,13]});
  lg.quot("AN","an","A+al",11,14,"hAC_5","hAC_6",[fct("ALarge"),fct("hALow")],[fct("hAUpper"),fct("hALow",-1)]);
  lg.quot("AB","ab","A+at",10,14,"hAC_7","hAC_8",[fct("ALarge"),nat("at")],[fct("hAUpper"),fct("hAC_4")]);
  lg.lin("EA","E+6=A",[fct("balanceA"),fct("AN",-10),fct("AB")]);
  lg.lin("ELower","4≤E",[fct("EA"),fct("ALarge")]);
  lg.lin("EUpper","E≤7",[fct("EA",-1),fct("hAUpper")]);
  lg.quot("EN","en","E+el",4,7,"hEC_5","hEC_6",[fct("ELower"),fct("hELow")],[fct("EUpper"),fct("hELow",-1)]);
  lg.quot("EB","eb","E+et",4,8,"hEC_7","hEC_8",[fct("ELower"),nat("et")],[fct("EUpper"),fct("hEC_4")]);
  lg.lin("DE","D=E+7",[fct("balanceE"),fct("EN",-10),fct("EB")]);
  lg.lin("DTooLarge","11≤D",[fct("DE"),fct("ELower")]);
  lg.lin("closed","0<0",[fct("DTooLarge"),fct("hDSmall"),{constant:1}]);
  cases.push({case:"10<=A<=13",contradiction:lg.facts.closed,derivations:lg.proven});
  const rowContexts=[];
  for(const v of[7,8]){
   const R=new Context(C,"A="+v);R.add("AV","A="+v,{kind:"partition-case",interval:[v,v]});
   R.quot("AN","an","A+al",v+1,v+1,"hAC_5","hAC_6",[fct("AV"),fct("hALow")],[fct("AV",-1),fct("hALow",-1)]);
   R.quot("AB","ab","A+at",v,v+1,"hAC_7","hAC_8",[fct("AV"),nat("at")],[fct("AV",-1),fct("hAC_4")]);
   R.lin("EV","E="+(v+3),[fct("balanceA"),fct("AN",-10),fct("AB"),fct("AV")]);
   R.quot("EN","en","E+el",v+3,v+3,"hEC_5","hEC_6",[fct("EV"),fct("hELow")],[fct("EV",-1),fct("hELow",-1)]);
   R.quot("EB","eb","E+et",v+3,v+4,"hEC_7","hEC_8",[fct("EV"),nat("et")],[fct("EV",-1),fct("hEC_4")]);
   R.lin("DV","D="+(v+1),[fct("balanceE"),fct("EN",-10),fct("EV"),fct("EB")]);
   if(v===8){R.lin("DTUpper","dt≤0",[fct("hDC_8"),fct("hDBack",-10),fct("DV")]);R.zero("DT","dt","DTUpper");}
   rowContexts.push(R);
  }
  const nine=new Context(C,"A=9");nine.add("AV","A=9",{kind:"partition-case",interval:[9,9]});
  nine.quot("AN","an","A+al",10,10,"hAC_5","hAC_6",[fct("AV"),fct("hALow")],[fct("AV",-1),fct("hALow",-1)]);
  nine.lin("EA","E=2+ab",[fct("balanceA"),fct("AN",-10),fct("AV")]);
  nine.lin("ELower","2≤E",[fct("EA"),nat("ab")]);
  nine.lin("EUpper","E≤3",[fct("EA",-1),fct("hAC_3")]);
  nine.quot("EN","en","E+el",2,3,"hEC_5","hEC_6",[fct("ELower"),fct("hELow")],[fct("EUpper"),fct("hELow",-1)]);
  nine.quot("EB","eb","E+et",2,4,"hEC_7","hEC_8",[fct("ELower"),nat("et")],[fct("EUpper"),fct("hEC_4")]);
  nine.lin("DE","D=9+ab",[fct("balanceE"),fct("EN",-10),fct("EB"),fct("EA")]);
  nine.lin("ABUpper","ab≤0",[fct("hDSmall"),fct("DE")]);nine.zero("AB","ab","ABUpper");
  nine.lin("EV","E=2",[fct("EA"),fct("AB")]);nine.lin("DV","D=9",[fct("DE"),fct("AB")]);
  nine.lin("ATUpper","at≤0",[fct("hAC_8"),fct("AB",-10),fct("AV")]);nine.zero("AT","at","ATUpper");
  nine.lin("DTUpper","dt≤0",[fct("hDC_8"),fct("hDBack",-10),fct("DV")]);nine.zero("DT","dt","DTUpper");
  rowContexts.push(nine);
  for(let ix=0;ix<rowContexts.length;ix++){
   const R=rowContexts[ix],v=ix+7,ev=v===9?2:v+3,dv=v===7?8:9;
   type(R.label+" reflectedA zero",R.facts.AB,"ab=0");type(R.label+" exactE",R.facts.EV,"E="+ev);type(R.label+" exactD",R.facts.DV,"D="+dv);
   R.lin("DLower","8≤D",[fct("DV"),{constant:dv-8}]);
   const fBranches=[];
   for(const bit of[0,1]){
    const T=new Context(R,R.label+",fn="+bit);T.add("FN","fn="+bit,{kind:"complete-Nat-bit-partition",upper:C.facts.hFC_2});
    if(bit===0){
     T.lin("FUpper","F≤"+(v-3),[fct("balanceF"),fct("AV",-1),fct("FN",-10),nat("fb")]);
     T.quot("FB","fb","F+ft",0,v-2,"hFC_7","hFC_8",[nat("F"),nat("ft")],[fct("FUpper"),fct("hFC_4")]);
     T.lin("FV","F="+(v-3),[fct("balanceF",-1),fct("AV"),fct("FN",10),fct("FB",-1)]);
    }else{
     T.lin("FLower","10≤F",[fct("hFC_5"),fct("FN",10),fct("hFLow",-1)]);
     T.quot("FB","fb","F+ft",10,19,"hFC_7","hFC_8",[fct("FLower"),nat("ft")],[fct("hFC_0"),fct("hFC_4")]);
     T.lin("FV","F="+(v+6),[fct("balanceF",-1),fct("AV"),fct("FN",10),fct("FB",-1)]);
    }
    outputRows.push([v+(bit?6:-3),v,ev,dv,bit,bit,v===9?1:0,v===9?0:1,v===9?0:1]);
    fBranches.push({context:T,case:bit});
   }
   cases.push({case:R.label,derivations:R.proven,Fbranches:fBranches.map(x=>({case:x.case,derivations:x.context.proven}))});
   R.Fbranches=fBranches;
  }
  ck("new-math","all six exact rows",outputRows,E.rows);
  type("complete followingF bit domain",C.facts.hFC_2,"fn≤1");
  const conclusion=chain(S.result),commonExpected=["fl=0","al=1","el=0","ab=0","8≤D","D≤9"];
  ck("return","six common fields plus profile alternatives",conclusion.length,7);
  conclusion.slice(0,6).forEach((t,n)=>type("common output "+n,abstract(t),commonExpected[n]));
  for(const [n,k]of[[0,"hFLow"],[1,"hALow"],[2,"hELow"],[5,"hDSmall"]])type("common output certificate "+n,C.facts[k],commonExpected[n]);
  for(const R of rowContexts){type(R.label+" common ab0",R.facts.AB,commonExpected[3]);type(R.label+" common Dlower",R.facts.DLower,commonExpected[4]);}
  const profiles=chain(conclusion[6],"∨");
  ck("return","three correlated A profiles",profiles.length,3);
  profiles.forEach((p,idx)=>{
   const R=rowContexts[idx],fields=chain(p),keys=idx===0?["AV","EV","DV","AN","EN","EB"]:idx===1?["AV","EV","DV","AN","EN","EB","DT"]:["AV","EV","DV","AN","EN","EB","AT","DT"];
   ck("return",R.label+" retained common fields",fields.length,keys.length+1);
   keys.forEach((k,n)=>type(R.label+" field "+k,abstract(fields[n]),R.facts[k]));
   const ff=chain(fields.at(-1),"∨");ck("return",R.label+" two F phases",ff.length,2);
   ff.forEach((branch,h)=>{const terms=chain(branch),T=R.Fbranches[h].context;ck("return",R.label+" F phase "+h+" complete3",terms.length,3);["FV","FN","FB"].forEach((k,n)=>type(R.label+" F phase "+h+" "+k,abstract(terms[n]),T.facts[k]));});
  });


  const commonFacts=[
   ["hFLow","carry f i=0","hFLow"],["hALow","carry a i=1","hALow"],
   ["hELow","carry e i=0","hELow"],
   ["hFPrevBack","backCarry f N (i-1)=0","hFPrevBack"],
   ["hAPrevBack","backCarry a (N+1) (i-1)=1","hAPrevBack"],
   ["hEPrevBack","backCarry e (N+2) (i-1)=0","hEPrevBack"],
   ["hDSmall","d i≤9","hDSmall"],["hAUpper","a i≤13","hAUpper"]];
  for(const [name,t,f]of commonFacts){
   snippet("exact common arithmetic goal "+name,"have "+name+" : "+t+" := by omega");
   type("common arithmetic proof "+name,abstract(t),C.facts[f]);
  }
  snippet("complete A split","have hAChoices : a i=7 ∨ a i=8 ∨ a i=9 := by omega");
  snippet("reflectedA conclusion","have hABack : backCarry a (N+1) i=0 := by omega");
  snippet("D lower conclusion","have hDLower : 8≤d i := by omega");
  snippet("complete common constructor","refine ⟨hFLow,hALow,hELow,hABack,hDLower,hDSmall,?_⟩");
  snippet("A split order","rcases hAChoices with hSeven | hEight | hNine");
  const branchStarts=["  · left\n","  · right; left\n","  · right; right\n"],branchTexts=[];
  const lastSplit=proof.indexOf("  rcases hAChoices with hSeven | hEight | hNine");
  let branchCursor=lastSplit;
  for(let j=0;j<3;j++){
   const st=proof.indexOf(branchStarts[j],branchCursor),end=j<2?proof.indexOf(branchStarts[j+1],st+branchStarts[j].length):proof.length;
   ck("source-branches","A profile "+(j+7)+" exists and ordered",st>=branchCursor&&end>st,true);
   branchTexts.push(proof.slice(st,end));branchCursor=end;
  }
  const expectedBranchGoals=[
   [["hETen","e i=10","EV"],["hDEight","d i=8","DV"],["hANextLow","carry a (i+1)=0","AN"],["hENextLow","carry e (i+1)=1","EN"],["hEBack","backCarry e (N+2) i=1","EB"]],
   [["hEEleven","e i=11","EV"],["hDNine","d i=9","DV"],["hANextLow","carry a (i+1)=0","AN"],["hENextLow","carry e (i+1)=1","EN"],["hEBack","backCarry e (N+2) i=1","EB"],["hDNextBack","backCarry d (N+3) (i+1)=0","DT"]],
   [["hETwo","e i=2","EV"],["hDNine","d i=9","DV"],["hANextLow","carry a (i+1)=1","AN"],["hENextLow","carry e (i+1)=0","EN"],["hEBack","backCarry e (N+2) i=0","EB"],["hANextBack","backCarry a (N+1) (i+1)=0","AT"],["hDNextBack","backCarry d (N+3) (i+1)=0","DT"]]
  ];
  const ctor=[
   "refine ⟨hSeven,hETen,hDEight,hANextLow,hENextLow,hEBack,?_⟩",
   "refine ⟨hEight,hEEleven,hDNine,hANextLow,hENextLow,hEBack,hDNextBack,?_⟩",
   "refine ⟨hNine,hETwo,hDNine,hANextLow,hENextLow,hEBack,hANextBack,hDNextBack,?_⟩"];
  const fNames=[["hFour","hThirteen"],["hFive","hFourteen"],["hSix","hFifteen"]];
  for(let n=0;n<3;n++){
   const branch=branchTexts[n],R=rowContexts[n],vals=[n+4,n+13];
   expectedBranchGoals[n].forEach(([name,t,f])=>{
    ck("source-branches",R.label+" exact goal "+name,branch.includes("have "+name+" : "+t+" := by omega"),true);
    type(R.label+" derived local "+name,abstract(t),R.facts[f]);
   });
   ck("source-branches",R.label+" complete F alternatives",branch.includes("have hFChoices : f i="+vals[0]+" ∨ f i="+vals[1]+" := by omega"),true);
   ck("source-branches",R.label+" tuple field order",branch.includes(ctor[n]),true);
   ck("source-branches",R.label+" complete case names",branch.includes("rcases hFChoices with "+fNames[n][0]+" | "+fNames[n][1]),true);
   for(let bit=0;bit<2;bit++){
    const T=R.Fbranches[bit].context;
    type(R.label+" F value maps uniquely to bit"+bit,T.facts.FV,"F="+vals[bit]);
    ck("source-branches",R.label+" phase values distinct",vals[0]!==vals[1],true);
    ck("source-branches",R.label+" exact terminal"+bit,branch.includes("exact Or.in"+(bit?"r":"l")+" ⟨"+fNames[n][bit]+",(by omega),(by omega)⟩"),true);
   }
   ck("source-branches",R.label+" no extra local premise",branch.includes("intro "),false);
   ck("source-branches",R.label+" exact number of local have goals",[...branch.matchAll(/\bhave \w+ :/g)].length,expectedBranchGoals[n].length+1);
  }
  const returned=abstract(S.result);
  ck("free-ports","following F and E reflected bits absent",/\b(ft|et)\b/.test(returned),false);
  ck("free-ports","D incoming/following lower bits absent",/\b(dl|dn)\b/.test(returned),false);
  ck("free-ports","A7 followingA/D reflected bits free",/\b(at|dt)\b/.test(abstract(profiles[0])),false);
  ck("free-ports","A8 followingA reflected bit free",/\bat\b/.test(abstract(profiles[1])),false);
  ck("free-ports","A9 followingA reflected zero exactly",abstract(profiles[2]).includes("(at = 0)"),true);
  ck("scope","no guard/orbit/tail premise",params.some(p=>/\b(DoubleLowGuard|Palindrome|orbit|SGuard|Guard)\b/.test(p.type)),false);
  ck("scope","strict room exactly i<N",params.find(p=>p.name==="hi").type.replace(/\s/g,""),"i<N");
  const author=JSON.parse(F.authorReport.raw),ae=JSON.parse(F.authorExecution.raw),be=JSON.parse(F.buildExecution.raw);
  ck("author-custody","historical author checks310",author.check_count,310);
  ck("author-custody","one saved build",be.builds,1);
  ck("author-custody","no source-build failure",be.failed_builds,0);
  ck("author-custody","author comparison no error",ae.error,null);
  ck("author-custody","author source exact",ae.selected_source.git_blob,F.source.pin.git_blob);
  ck("author-custody","author audit exact",ae.selected_audit.git_blob,F.audit.pin.git_blob);
  ck("author-custody","author report exact",ae.report.git_blob,F.authorReport.pin.git_blob);
  findings.push(
   "The only new public interface has all22 explicit arguments. No lower carry, palindrome, double-guard, time, tail or actual-orbit premise is added.",
   "The source imports accepted Foundation only, opens DecimalDigits/FoldedDecimal/DecimalZeroGap/OverflowCarryNormalization explicitly, and contains no admitted hole or fresh axiom.",
   "All22 imported-audit arguments and its fully qualified axiom query match the exact complete public type.",
   "The three private helper declarations match the independently reviewed b13f donor literally. The donor620/16 authority is reused; no helper proof is rerun.",
   "All ten helper calls and56 arguments are checked against their dependent types. The symbolic room proof covers every Nat i,N satisfying0<i<N, including i=N-1.",
   "The predecessor index rewrite i-1+1=i is checked on exact source-return atoms before incoming low and reflected carry constraints are used.",
   "Six universal quotient interval derivations give incoming lows0/1/0 and previous reflected0/1/0 for F/A/E.",
   "The three growing maps retain the SAME rows and widths and reduce to A+10fn=F+3+fb, E+10an=A+3+ab, D+10en=E+7+eb.",
   "The current reflectedDzero column gives D<=9, and the F-column constraints give A<=13 without assigning any free outgoing reflected bit.",
   "A complete integer partition of A0..13 excludes A<=6 by D>=10 and A>=10 by D>=11. Only7,8,9 survive.",
   "For A7/8, exact quotient constraints give E10/11 and D8/9; for A9, D<=9 forces reflectedAzero, E2 and D9.",
   "The complete following-lowF bit partition derives six correlated rows4/7/10/8,13/7/10/8,5/8/11/9,14/8/11/9,6/9/2/9,15/9/2/9 with the exact displayed carries.",
   "D9 forces following reflectedDzero. A9 additionally forces following reflectedAzero. Following reflectedF/E and all other unassigned bits remain free.",
   "Every source local arithmetic goal and final branch constructor matches an independently derived universal fact; the full result is checked field by field.",
   "The old author310 comparison, its26 quotient/21 affine checks, and earlier suites were not replayed. This review executes only newly authored proof certificates and static interface checks.",
   "This is a source/math/API review. It provides no native elaboration, compiler, imported-object, timing, actual196 occurrence or global branch-closure claim."
  );
 }catch(e){error={message:e.message,stack:e.stack};}
 return{
  schema:"p196-three-twelve-seven-independent-report-v1",
  decision:error?"FAIL_INDEPENDENT_REVIEW":"PASS_SOURCE_ONLY_UNCOMPILED",
  reviewer:"verification_route",checks:checks.length,failed_checks:checks.filter(x=>!x.ok).length,
  findings:findings.length,source:F.source.pin,audit:F.audit.pin,
  input_identity:U.pin(JSON.stringify(I,null,2)+"\n"),
  helper_authority:{source:F.donorSource.pin,peer:F.donorPeer.pin,report:F.donorReport.pin,replayed:false},
  full_arity:22,helper_calls:calls.length,helper_arguments:arguments.length,
  new_universal_affine_certificates:certificates.filter(x=>x.target).length,
  new_universal_quotient_certificates:quotients.length,
  new_symbolic_index_certificates:certificates.filter(x=>x.kind==="symbolic-index").length,
  rows:outputRows,check_records:checks,argument_ledger:arguments,helper_calls_exact:calls,
  projections,certificates,quotients,complete_cases:cases,source_fact_types:sourceFacts,
  substantive_findings:findings,error,scope:{source_edits:0,audit_edits:0,old_helper_reproofs:0,old_author_or_peer_replays:0,native:0,host:0,objects:0,activation:false,actual196_occurrence:false},
  author_run_qualification:"The saved author package records one source build and one author comparison, no source/audit correction. Its preparation abort before dispatch is not an executed checker failure."
 };
}
