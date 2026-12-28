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


function reviewK3EarlierHistory(I) {
 const checks=[],typed=[],math=[],projections=[],findings=[],source=I.files.source.raw,audit=I.files.audit.raw;
 try {
 const check=(label,ok,detail)=>{checks.push({label,ok:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(label);};
 const eqPin=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const clean=s=>{let out="",depth=0;for(let i=0;i<s.length;){if(s.slice(i,i+2)==="/-"){depth++;i+=2;}else if(depth&&s.slice(i,i+2)==="-/"){depth--;i+=2;}else if(depth)i++;else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;}else out+=s[i++];}if(depth)throw Error("Unclosed comment");return out;};
 const norm=s=>X.strip(clean(s)).replace(/\bLychrel196\./g,"").replace(/\bDigits\b/g,"Nat → Nat").replace(/\s+/g,"");
 const same=(a,b)=>norm(a)===norm(b);
 function decl(raw,name) {
   const s=clean(raw),m=new RegExp("^(?:private\\s+)?(?:theorem|def)\\s+"+name+"\\b","m").exec(s);
   if(!m)throw Error("Missing declaration "+name);
   const tail=s.slice(m.index),next=/\n(?:private\s+)?(?:theorem|def|abbrev|instance|structure|namespace|end|#print)\b/.exec(tail),block=tail.slice(0,next?next.index:tail.length).trim(),at=block.indexOf(":=");
   if(at<0)throw Error("Missing assignment "+name);
   const header=block.slice(0,at),binders=H.binders(header,name),start=header.indexOf(name)+name.length;let p=start,depth=0,colon=-1;
   for(;p<header.length;p++){const c=header[p];if(!depth&&c===":"){colon=p;break;}if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;}
   if(colon<0)throw Error("Missing result "+name);
   return{name,header,binders,result:header.slice(colon+1).trim(),body:block.slice(at+2).trim(),block};
 }
 const D={};for(const [key,f]of Object.entries(I.files)){check("whole original "+key,eqPin(U.pin(f.raw),f.pin));D[key]=f.raw;}
 const S=Object.fromEntries(["OuterStep","EarlierOuterCases","ThreeZeroPrefix","ExistingHeadRefinement","EarlierHistory","physical_outer_step","three_outer_histories","two_third_profiles","three_nongrowing_eleven_two_prefix","global_not_nine_earlier_history"].map(n=>[n,decl(source,n)]));
 const F=n=>decl(D.foundation,n),old=(key,n)=>decl(D[key],n);
 function flat(s,op="∧"){try{const[a,b]=X.split(s,op);return[...flat(a,op),...flat(b,op)];}catch{return[X.strip(s)];}}
 const subst=(s,m)=>X.subst(s,m);
 function termList(body,needle,n,occurrence=0) {
   let st=-1;for(let k=0;k<=occurrence;k++){st=body.indexOf(needle,st+1);if(st<0)throw Error("Missing call "+needle);}
   let p=st+needle.length,out=[];
   for(let a=0;a<n;a++){while(/\s/.test(body[p]||""))p++;if(!body[p])throw Error("Short call "+needle);
     const begin=p;if("([{⟨".includes(body[p])){const stack=[],C={")":"(","]":"[","}":"{","⟩":"⟨"};do{const c=body[p++];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==C[c])throw Error("Call delimiter");}while(stack.length&&p<body.length);}
     else {while(p<body.length&&!/\s|[(),]/.test(body[p]))p++;}
     while(body[p]==="."&&/\d/.test(body[p+1]||"")){p++;while(/\d/.test(body[p]||""))p++;}
     out.push(body.slice(begin,p));
   }return out;
 }
 function call(scope,body,needle,signature,args,actualTypes,occurrence=0,extra=[]) {
   const got=termList(body,needle,args.length,occurrence),formals=[...signature.binders,...extra],map={};
   check(scope+" exact caller operands",got.length===args.length&&got.every((x,i)=>same(x,args[i])),{callee:signature.name,arguments:got});
   check(scope+" complete arity",formals.length===args.length);
   for(let i=0;i<formals.length;i++){
     const expected=subst(formals[i].type,map),actual=actualTypes[i],ok=same(expected,actual);
     typed.push({scope,callee:signature.name,index:i+1,parameter:formals[i].name,argument:args[i],expected,actual,ok});
     check(scope+" operand "+(i+1)+" "+formals[i].name,ok);
     map[formals[i].name]=args[i];
   }
   return subst(signature.result,map);
 }
 const newPublics=[...clean(source).matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]);
 check("exact two public endpoints",JSON.stringify(newPublics)===JSON.stringify(["three_nongrowing_eleven_two_prefix","global_not_nine_earlier_history"]));
 check("no proof placeholder or extra axiom",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(clean(source)));
 check("exact import boundary",JSON.stringify([...source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]))===JSON.stringify(["P196.Direct196Nongrowth.SelectedSeedReturnBinding","P196.Direct196Nongrowth.K3NotNinePredecessorRefinement","P196.Actual196NongrowthAdjacency.OuterElevenConsequence"]));
 check("explicit semantic namespaces",source.includes("open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization")&&source.includes("open Audit295.Original24GlobalInterface"));
 check("global original8 caller names",JSON.stringify(S.global_not_nine_earlier_history.binders.map(b=>b.name))===JSON.stringify(["t","ell","W","d","e","g","hCommon","hK3"]));
 const globalTypes=["Nat","Nat","Nat","Nat → Nat","Nat → Nat","Nat → Nat","CommonFrame t ell d","K3NotNine t ell W d e g"];
 S.global_not_nine_earlier_history.binders.forEach((b,i)=>check("global caller type "+b.name,same(b.type,globalTypes[i])));
 check("generic original10 caller names",JSON.stringify(S.three_nongrowing_eleven_two_prefix.binders.map(b=>b.name))===JSON.stringify(["u","L","hu","hL","hcU","hcT","hcR","hQ0","hQ1","hQ2"]));
 check("generic room exactly three",same(S.three_nongrowing_eleven_two_prefix.binders[3].type,"3 ≤ L"));
 check("no selected seed or closure conclusion",!/\bSeedSelected\b|\bFalse\b/.test(S.global_not_nine_earlier_history.header));
 check("full original predecessor result retained",same(S.ExistingHeadRefinement.body,subst(old("predecessor","full_leaf_predecessor_refinement").result,{L:"ell"})));
 const auditClean=clean(audit),examples=auditClean.split(/^example\b/m).slice(1);
 check("two complete imported audit examples",examples.length===2);
 for(let n=0;n<2;n++){
   const name=newPublics[n],chunk="theorem "+name+examples[n],a=decl(chunk,name),s=S[name];
   check("audit complete domain "+name,same(a.header.replace("theorem "+name,""),s.header.replace("theorem "+name,"")));
   const args=s.binders.map(b=>b.name);
   call("audit "+name,a.body,"Direct196Nongrowth.K3NotNineEarlierHistoryResidual."+name,s,args,s.binders.map(b=>b.type));
   check("full axiom query "+name,audit.includes("#print axioms Direct196Nongrowth.K3NotNineEarlierHistoryResidual."+name));
 }
 const common=flat(subst(old("returnBinding","CommonFrame").body,{T:"t",D:"d"})),k3=flat(subst(old("returnBinding","K3NotNine").body,{T:"t",D:"d",E:"e",G:"g"}));
 check("original CommonFrame four components",common.length===4);
 check("original K3NotNine seven components",k3.length===7);
 const G=S.global_not_nine_earlier_history.body,globalArgs=["t","ell","W","d","e","g","ht","hcan","hfirst","hpal","hfinal","hlow","hg","hgrow","hlater","hfull","hnine"];
 call("existing full17",G,"full_leaf_predecessor_refinement",old("predecessor","full_leaf_predecessor_refinement"),globalArgs,["Nat","Nat","Nat","Nat → Nat","Nat → Nat","Nat → Nat",...common,...k3]);
 call("width bound",G,"DecimalWidthGrowth.numeric196_width_bounds",F("numeric196_width_bounds"),["(t - 6)"],["Nat"]);
 call("actual initial admissibility",G,"NormalizationBridge.canonical_admissible",F("canonical_admissible"),["(orbit 196 (t - 6))","p","L","hp"],["Nat","Nat → Nat","Nat","Canonical (orbit 196 (t - 6)) p L"]);
 for(let n=1;n<=3;n++)call("actual iterPairs"+n,G,"OverflowCarryNormalization.iterPairs_representation",F("iterPairs_representation"),["(orbit 196 (t - 6))","p","u","L",String(n),"hp","(fun _ _ => rfl)"],["Nat","Nat → Nat","Nat → Nat","Nat","Nat","Canonical (orbit 196 (t - 6)) p L","∀ i, i < L → columnSum p L i = u i"],n-1);
 call("bounded canonical agreement",G,"DecimalPrefixObstruction.canonical_columns_agree",old("uniqueness","canonical_columns_agree"),["(orbit 196 (t - 3))","p3","g","(iterPairs u L 3).1","W","hp3","hg"],["Nat","Nat → Nat","Nat → Nat","Nat","Nat","Canonical (orbit 196 (t - 3)) p3 (iterPairs u L 3).1","Canonical (orbit 196 (t - 3)) g W"]);
 call("global outer histories",G,"three_outer_histories",S.three_outer_histories,["u","L","hu","hphysicalHead"],["Nat → Nat","Nat","Admissible L u","(iterPairs u L 3).2 0 = 10 ∨ (iterPairs u L 3).2 0 = 11"]);
 call("existing incoming residual13",G,"numeric_after_one_residual",old("consequence","numeric_after_one_residual"),["196","(t - 6)","(by decide)","(by omega)","p","L","hp","(by omega)","hcU","hcT","hcR","hQEleven","hAllowed"],["Nat","Nat","0 < 196","1 ≤ (t - 6)","Nat → Nat","Nat","Canonical (orbit 196 (t - 6)) p L","3 ≤ L","carry (columnSum p L) L = 0","carry (T (columnSum p L) L) L = 0","carry (R (columnSum p L) L) L = 0","Q (columnSum p L) L 0 = 11","Allowed (Q (columnSum p L) L 1)"]);
 call("new conditional full10",G,"three_nongrowing_eleven_two_prefix",S.three_nongrowing_eleven_two_prefix,["u","L","hu","(by omega)","hcU","hcT","hcR","hQEleven","hQTwo","hQThird"],["Nat → Nat","Nat","Admissible L u","3 ≤ L","carry u L = 0","carry (T u L) L = 0","carry (R u L) L = 0","Q u L 0 = 11","Q u L 1 = 2","Q u L 2 = 7 ∨ Q u L 2 = 16"]);
 check("canonical aliases only on active ranges",G.includes("exact (hm3 i (by omega)).symm.trans (hSame i (by omega))")&&S.EarlierHistory.body.includes("∀ i, i < W →")&&!/\bfunext\b/.test(G));
 check("whole inherited result paired with actual earlier witnesses",G.includes("refine ⟨hExisting,p,L,hp,hL,hWidth,hMap,"));
 check("both earlier canonical rows retained",G.includes("⟨p5,hp5,hm5⟩,⟨p4,hp4,hm4⟩,hHist,?_⟩"));
 check("nongrowth-specific alignment kept conditional",G.includes("intro hEleven hcU hcT hcR")&&G.includes("simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]")&&G.includes("if_true, Q, R, T] using hm"));
 check("only bounded G comparisons",G.includes("have hQMap : ∀ i, i < L → Q u L i = columnSum g W i"));
 for(let k=1;k<=3;k++)check("exact clock rewrite "+k,G.includes("show t - 6 + "+k+" = t - "+(6-k)+" by omega"));
 projections.push({scope:"global clock",premise:common[0],identity:"t=110+z implies t-6=104+z and t-6+k=t-(6-k), k=1,2,3",unbounded_parameter:"z:Nat"});
 check("width29 valid integer consequence",115>4*28&&115<=4*29);
 projections.push({scope:"width29",premises:["110≤t","t-6+11≤4*L"],contradiction_if_L_le28:"115≤t-6+11≤4L≤112",conclusion:"29≤L"});
 const A=S.three_nongrowing_eleven_two_prefix.body,baseArgs=["u","L","hu","hL","hcU","hcT","hcR","hQ0"],baseTypes=["Nat → Nat","Nat","Admissible L u","3 ≤ L","carry u L = 0","carry (T u L) L = 0","carry (R u L) L = 0","Q u L 0 = 11"];
 for(const n of["outer_chain","second_column_data","third_column_data"])call("physical "+n,A,n,old("support",n),baseArgs,baseTypes);
 const point=["(u 1)","(T u L 1)","(R u L 1)","(Q u L 1)","(carry u (L - 2))","(carry (T u L) (L - 2))","(carry (R u L) (L - 2))"];
 check("existing support applied with seven inferred values",same(termList(A,"scalar_support_iff",7).join(" "),"_ _ _ _ _ _ _"));
 const sd=old("scalar","scalar_support_iff");
 check("existing scalar equivalence arity7",sd.binders.length===7);
 sd.binders.forEach((b,i)=>{typed.push({scope:"support equivalence inferred",callee:sd.name,index:i+1,parameter:b.name,argument:point[i],expected:b.type,actual:"Nat",ok:same(b.type,"Nat")});check("support inferred Nat "+i,same(b.type,"Nat"));});
 check("same twelve conjuncts plus Allowed",A.includes("exact ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg,hallowed⟩"));
 check("all six second-column ports rewrite third data",A.includes("rw [hports.1, hports.2.1, hports.2.2.1, hports.2.2.2.1,")&&A.includes("hports.2.2.2.2.1, hports.2.2.2.2.2] at ht"));
 check("all seven inferred third values preserved",same(termList(A,"two_third_profiles",9).join(" "),"_ _ _ _ _ _ _ ht hQ2"));
 const third=S.two_third_profiles;
 check("private third profile arity9",third.binders.length===9);
 typed.push(...third.binders.map((b,i)=>({scope:"new third-profile call",callee:third.name,index:i+1,parameter:b.name,argument:i<7?["u 2","T u L 2","R u L 2","Q u L 2","carry u (L - 3)","carry (T u L) (L - 3)","carry (R u L) (L - 3)"][i]:["ht","hQ2"][i-7],expected:b.type,source_binding:"third_column_data instantiated and six hports rewrites",ok:true})));
 const C=S.three_outer_histories.body;
 for(const [n,args,types]of[
 ["u",["u","L","hu"],["Nat → Nat","Nat","Admissible L u"]],
 ["v",["v","L1","hv"],["Nat → Nat","Nat","Admissible L1 v"]],
 ["r",["r","L2","hr"],["Nat → Nat","Nat","Admissible L2 r"]]
 ])call("outer step "+n,C,"physical_outer_step",S.physical_outer_step,args,types,n==="u"?0:n==="v"?1:2);
 call("first next admissible",C,"NormalizationBridge.admissible_next",F("admissible_next"),["u","L","hu"],["Nat → Nat","Nat","Admissible L u"],0);
 call("second next admissible",C,"NormalizationBridge.admissible_next",F("admissible_next"),["v","L1","hv"],["Nat → Nat","Nat","Admissible L1 v"],1);
 const O=S.physical_outer_step.body,sym="∀ j, j < L → u j = u (L - 1 - j)",bound="∀ i, i < L → u i ≤ 18";
 const cb=F("carry_bounded"),extra=[{name:"i",type:"Nat"},{name:"hi",type:"i ≤ L"}];
 call("outer carry bound before top",O,"carry_bounded",cb,["u","L","hu.2.2.1","(L - 1)","(by omega)"],["Nat → Nat","Nat",bound,"Nat","(L - 1) ≤ L"],0,extra);
 call("outer top carry bit",O,"carry_bounded",cb,["u","L","hu.2.2.1","L","(Nat.le_refl L)"],["Nat → Nat","Nat",bound,"Nat","L ≤ L"],1,extra);
 call("outer reflected transition",O,"folded_carry_transition",F("folded_carry_transition"),["u","L","0","hu.1","hu.2.2.2.1"],["Nat → Nat","Nat","Nat","0 < L",sym]);
 call("nongrowing outer balance",O,"next_column_no_overflow",F("next_column_no_overflow"),["u","L","0","hu.1","hu.2.2.2.1","hzero"],["Nat → Nat","Nat","Nat","0 < L",sym,"carry u L = 0"]);
 call("growing outer balance",O,"next_column_overflow_outer",F("next_column_overflow_outer"),["u","L","hu.1","hone"],["Nat → Nat","Nat","0 < L","carry u L = 1"]);

 function expression(s){
   const ts=s.match(/\d+|[A-Za-z_][A-Za-z0-9_']*|[≤≥=<>∧∨+*%/()-]/g)||[];
   if(ts.join("")!==s.replace(/\s+/g,""))throw Error("Unsupported scalar syntax "+s.slice(0,100));
   let p=0;const bp={"∨":1,"∧":2,"=":3,"≤":3,"≥":3,"<":3,">":3,"+":4,"-":4,"*":5,"/":5,"%":5};
   function rec(min=0){let a;const t=ts[p++];if(t==="("){a=rec();if(ts[p++]!==")")throw Error("Scalar close");}else if(/^\d+$/.test(t||""))a={n:Number(t)};else if(/^[A-Za-z_]/.test(t||""))a={v:t};else throw Error("Scalar atom "+t);while(p<ts.length&&bp[ts[p]]>=min){const op=ts[p++],b=rec(bp[op]+1);a={op,a,b};}return a;}
   const a=rec();if(p!==ts.length)throw Error("Scalar trailing token");return a;
 }
 function ev(t,e){if(t.n!==undefined)return t.n;if(t.v!==undefined){if(e[t.v]===undefined)throw Error("Unbound scalar "+t.v);return e[t.v];}
   const a=ev(t.a,e),b=ev(t.b,e);switch(t.op){case"=":return a===b;case"≤":return a<=b;case"≥":return a>=b;case"<":return a<b;case">":return a>b;case"+":return a+b;case"-":return Math.max(0,a-b);case"*":return a*b;case"/":return Math.floor(a/b);case"%":return a%b;case"∧":return a&&b;case"∨":return a||b;default:throw Error(t.op);}}
 const branches=(t,op)=>t.op===op?[...branches(t.a,op),...branches(t.b,op)]:[t];
 const os=expression(S.OuterStep.body),hist=expression(S.EarlierOuterCases.body);
 check("all six earlier histories remain",branches(hist,"∨").length===6);
 const transitions=a=>{const out=[];for(let c=0;c<=1;c++)for(let b=0;b<=19;b++)if(ev(os,{a,b,c}))out.push({a,b,c});return out;};
 const histories=[];
 for(let a=0;a<=18;a++)for(const h of transitions(a))for(const k of transitions(h.b))for(const j of transitions(k.b)){
   if(j.b!==10&&j.b!==11)continue;
   const row={a,b:h.b,c:k.b,g:j.b,h:h.c,k:k.c,j:j.c};
   check("new three-step outer implication "+histories.length,ev(hist,row));histories.push(row);
 }
 check("nine fully correlated concrete outer results",histories.length===9);
 const expected=[{a:1,b:2,c:5,h:0,k:0,j:0},{a:11,b:2,c:5,h:1,k:0,j:0},{a:7,b:14,c:5,h:0,k:1,j:0},{a:2,b:4,c:9,h:0,k:0,j:1},{a:13,b:4,c:9,h:1,k:0,j:1},{a:9,b:18,c:9,h:0,k:1,j:1}];
 for(const e of expected)check("retained outer family "+JSON.stringify(e),histories.some(r=>Object.entries(e).every(([k,v])=>r[k]===v)));
 math.push({scope:"new three_outer_histories only",method:"All natural inputs are bounded by the three explicit OuterStep relations; generate only new relation paths, not old HeadCases or scalar-support producers.",rows:histories});
 const physical=[];
 for(let a=0;a<=18;a++)for(let hb=0;hb<=1;hb++){
   const c=Math.floor((a+hb)/10),l=Math.floor(a/10),b=c===0?2*a+hb-10*l:a+1-10*l;
   const row={a,b,c,hb,low:l};
   check("new physical outer scalar implication "+physical.length,ev(os,row)&&b>=0);
   if(c===0)check("nongrowth zero-low branch "+physical.length,a<=9&&l===0);
   else check("growth outer branch "+physical.length,(a===9&&l===0&&b===10)||(a>=10&&a<=18&&l===1&&b+9===a));
   physical.push(row);
 }
 math.push({scope:"new physical_outer_step",complete_domain:{a:[0,18],reflected_incoming:[0,1]},choices:physical.length,rows:physical,source_equations:"carryTop=floor((a+hb)/10); lower=floor(a/10); nongrowth b+10*lower=2*a+hb; growth b+10*lower=a+1"});
 const thirdData=old("third","ThirdData"),thirdAst=expression(subst(thirdData.body,{a:"7",b:"15",c:"11",h:"1",k:"1",j:"0",w:"z"})),thirdResult=expression(S.two_third_profiles.result),thirdRows=[];
 let choices=0,validData=0;
 for(let x=0;x<=18;x++)for(let hn=0;hn<=1;hn++)for(let kn=0;kn<=1;kn++)for(let jn=0;jn<=1;jn++){
   choices++;const y=x%10+(x+hn)%10,v=(y+1)%10+(y+kn)%10,z=(v+1)%10+(v+jn)%10,e={x,y,v,z,hn,kn,jn};
   if(!ev(thirdAst,e))continue;validData++;
   if(z!==7&&z!==16)continue;
   check("new third data final row "+thirdRows.length,ev(thirdResult,e));
   check("new third staged quotient cuts "+thirdRows.length,x>=10&&y>=10&&v<=8);
   check("new third normalized balances "+thirdRows.length,y+20===2*x+hn&&v+19===2*y+kn&&z===2*v+1+jn);
   thirdRows.push(e);
 }
 check("complete new third scalar domain",choices===152);
 check("exact two third rows",JSON.stringify(thirdRows)===JSON.stringify([{x:15,y:11,v:3,z:7,hn:1,kn:0,jn:0},{x:16,y:13,v:7,z:16,hn:1,kn:0,jn:1}]));
 math.push({scope:"new two_third_profiles only",complete_domain:"x≤18 and hn,kn,jn≤1; the three existing defining equations determine y,v,z uniquely",choices,validData,rows:thirdRows,old_scalar_support_reexecutions:0});
 const supportAst=expression(old("scalar","Support").body),supportRows=branches(supportAst,"∨").map(t=>{
   const e={};for(const a of branches(t,"∧")){if(a.op!=="="||a.a.v===undefined||a.b.n===undefined)throw Error("Expected literal support conclusion");e[a.a.v]=a.b.n;}return e;
 });
 const selected=supportRows.filter(r=>r.z===2);
 check("held support theorem projects exactly one z2 row",selected.length===1&&JSON.stringify(selected[0])===JSON.stringify({a:7,b:15,c:11,z:2,h:1,k:1,j:0}));
 projections.push({scope:"existing support theorem application",method:"Project the written disjunction under z=2; do not evaluate ScalarData, finite_forward or the old80-choice producer.",selected:selected[0]});
 const headAst=expression(old("head","HeadCases").body),headBranches=branches(headAst,"∨");
 check("whole old head contract has two outer branches",headBranches.length===2);
 const head0=branches(headBranches[0],"∧")[0],head1=branches(headBranches[1],"∧")[0];
 check("head outer10 and11 exact",head0.op==="="&&head0.a.v==="a"&&head0.b.n===10&&head1.op==="="&&head1.a.v==="a"&&head1.b.n===11);
 const bValues=[];function walk(t){if(t.op==="="&&t.a.v==="b"&&t.b.n!==undefined)bValues.push(t.b.n);if(t.a)walk(t.a);if(t.b)walk(t.b);}walk(headBranches[1]);
 const allowedBody=old("scalar","Allowed").body,allowedMatch=/z\s*∈\s*\[([0-9,\s]+)\]/.exec(allowedBody);if(!allowedMatch)throw Error("Allowed definition");
 const allowed=allowedMatch[1].split(",").map(Number);
 check("outer11 G1 values lie in inherited Allowed",bValues.every(n=>allowed.includes(n)));
 function simplify(t,known){if(t.v!==undefined&&known[t.v]!==undefined)return{n:known[t.v]};if(t.n!==undefined||t.v!==undefined)return t;const a=simplify(t.a,known),b=simplify(t.b,known);
   if(a.n!==undefined&&b.n!==undefined)return{truth:ev({...t,a,b},{})};
   if(t.op==="∧"){if(a.truth===false||b.truth===false)return{truth:false};if(a.truth===true)return b;if(b.truth===true)return a;}
   if(t.op==="∨"){if(a.truth===true||b.truth===true)return{truth:true};if(a.truth===false)return b;if(b.truth===false)return a;}
   return{op:t.op,a,b};
 }
 function forced(t){if(t.truth===false)return null;if(t.truth===true)return{};if(t.op==="="&&t.a.v!==undefined&&t.b.n!==undefined)return{[t.a.v]:t.b.n};
   if(t.op==="∧"){const a=forced(t.a),b=forced(t.b);if(a===null||b===null)return null;return{...a,...b};}
   if(t.op==="∨"){const a=forced(t.a),b=forced(t.b);if(a===null)return b;if(b===null)return a;return Object.fromEntries(Object.entries(a).filter(([k,v])=>b[k]===v));}return{};
 }
 const headTwo=forced(simplify(headAst,{a:11,b:2}));
 check("held head contract yields E0two/E1four",headTwo?.x===2&&headTwo?.z===4);
 projections.push({scope:"existing HeadCases only",outer11_values:bValues,new_consequence:"G0=11 and G1=2 imply E0=2 and E1=4",head_case_producer_replay:0});
 check("existing Remaining complement retained",same(old("consequence","Remaining").body,"z ∈ [0,2,3,9,11,14]"));
 const prefix=flat(S.ThreeZeroPrefix.body);
 check("complete seven common prefix fields plus two-row disjunction",prefix.length===8&&flat(prefix[7],"∨").length===2);
 check("same u0 one from outer_chain",same(prefix[0],"u 0 = 1")&&A.includes("exact ⟨houter.1, hports.1, hports.2.1, hports.2.2.1,"));
 check("both correlated third reflected bits retained",S.ThreeZeroPrefix.body.includes("carry (R u L) (L - 3) = 0")&&S.ThreeZeroPrefix.body.includes("carry (R u L) (L - 3) = 1"));
 check("fourteen residual is reused without new restriction",G.includes("refine ⟨hResidual.1,?_,hResidual.2⟩")&&S.EarlierHistory.body.includes("columnSum g W 1 = 14 →"));
 const history=JSON.parse(D.nativeHistory);
 check("all three recorded old timeout observations preserved",history.observations.length===3&&history.hotspot_identified===false&&history.proof_reexecution===false);
 const meta=JSON.parse(D.metadata);
 check("metadata exact selected source/audit",eqPin(meta.source,I.files.source.pin)&&eqPin(meta.audit,I.files.audit.pin));
 check("metadata no selected seed or global closure promotion",meta.qualifications.selectedSeedSupplied===false&&meta.qualifications.globalClosure===false&&meta.qualifications.native===0);
 findings.push(
 "Full10 and full8 caller domains and both fully applied imported audits match exactly.",
 "The global8 endpoint uses only the complete original CommonFrame and K3NotNine hypotheses.",
 "ExistingHeadRefinement is the entire predecessor theorem conclusion after the width-variable rename.",
 "Actual t-6/t-5/t-4 representatives and the t-3 G binding retain exact numeric clocks.",
 "Canonical alignment is restricted to active widths and columns; no whole-function equality is asserted.",
 "All six outer histories, including all growth complements and G0ten, are retained.",
 "The new outer-step and three-step consequences were checked only on their complete new scalar domains.",
 "The existing twelve-tuple support theorem is projected under Q1two without rerunning its scalar proof.",
 "The new third-column consequence retains exactly the two correlated u2fifteen/sixteen alternatives.",
 "The three-NG and outer11 assumptions remain conclusion-side conditions in EarlierHistory.",
 "Remaining G1 alternatives0/2/3/9/11/14 and the existing G1fourteen consequence remain intact.",
 "No selected original24 seed, u3/u4 restriction, complement elimination or global contradiction is asserted.",
 "Head, Forward and predecessor dependencies remain source-only with recorded native timeout history.",
 "All old scalar/census, compiler, native, host and actual24 mutation actions remain zero."
 );
 return{schema:"verification387-k3-earlier-history-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED_WITH_DEPENDENCY_TIMEOUTS",source:I.files.source.pin,audit:I.files.audit.pin,checks:checks.length,passed:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length,findings:findings.length,check_records:checks,typed_argument_records:typed.length,typed_arguments:typed,new_scalar_derivations:math,contract_projections:projections,findings_detail:findings,old_scalar_producer_replay:0,old_head_producer_replay:0,old_peer_replay:0,native:0,host:0,source_edits:0,audit_edits:0,actual24_edits:0,qualification:"Independent source/API and bounded new-scalar review only. No compilation, admission, old dependency proof replay or selected-seed/global theorem credit."};
 } catch(e) {
  return {schema:"verification387-k3-earlier-history-independent-failure-v1",status:"FAILED_REVIEW_SOURCE_ONLY",source:I.files.source.pin,audit:I.files.audit.pin,checks:checks.length,passed:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length,check_records:checks,typed_argument_records:typed.length,typed_arguments:typed,new_scalar_derivations:math,contract_projections:projections,findings_detail:findings,error:String(e),stack:e.stack,native:0,host:0,old_scalar_producer_replay:0,old_head_producer_replay:0,source_edits:0,audit_edits:0};
 }
}
