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

function reviewOneK(I) {
 const checks=[],calls=[],projections=[],rewrites=[],certificates=[],findings=[],endpointStatus={};
 const check=(label,ok,detail)=>{checks.push({label,ok:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(label);};
 const clean=s=>{let o="",d=0;for(let i=0;i<s.length;){if(s.slice(i,i+2)==="/-"){d++;i+=2;}else if(d&&s.slice(i,i+2)==="-/"){d--;i+=2;}else if(d)i++;else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;}else o+=s[i++];}if(d)throw Error("unclosed comment");return o;};
 const compact=s=>X.strip(clean(s)).replace(/\s+/g,"");
 const norm=s=>{const t=clean(s).trim();if(t.startsWith("¬"))return "not:"+norm(t.slice(1));try{return P.key(P.parse(t));}catch{return compact(t);}};
 const same=(a,b)=>norm(a)===norm(b);
 const eqPin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 function decl(raw,name){
  const s=clean(raw),m=new RegExp("^(?:private\\s+)?(?:theorem|def)\\s+"+name+"\\b","m").exec(s);
  if(!m)throw Error("missing declaration "+name);
  const tail=s.slice(m.index),n=/\n(?:private\s+)?(?:theorem|def|abbrev|instance|structure|namespace|end|#print)\b/.exec(tail),block=tail.slice(0,n?n.index:tail.length).trim(),at=block.indexOf(":=");
  if(at<0)throw Error("assignment "+name);
  const header=block.slice(0,at),binders=H.binders(header,name);let p=header.indexOf(name)+name.length,d=0,c=-1;
  for(;p<header.length;p++){const v=header[p];if(!d&&v===":"){c=p;break;}if("([{".includes(v))d++;else if(")]}".includes(v))d--;}
  if(c<0)throw Error("result "+name);
  return{name,header,binders,result:header.slice(c+1).trim(),body:block.slice(at+2).trim(),block};
 }
 function terms(body,needle,n,occ=0){
  let at=-1;for(let z=0;z<=occ;z++){at=body.indexOf(needle,at+1);if(at<0)throw Error("call "+needle+" occurrence "+occ);}
  let p=at+needle.length,a=[];
  for(let z=0;z<n;z++){
   while(/\s/.test(body[p]||""))p++;const st=p;if(!body[p])throw Error("short call "+needle);
   if("([{⟨".includes(body[p])){const stack=[],pair={")":"(","]":"[","}":"{","⟩":"⟨"};do{const ch=body[p++];if("([{⟨".includes(ch))stack.push(ch);else if(")]}⟩".includes(ch)&&stack.pop()!==pair[ch])throw Error("call delimiter");}while(stack.length&&p<body.length);
    while(body[p]==="."&&/\d/.test(body[p+1]||"")){p++;while(/\d/.test(body[p]||""))p++;}
   }else while(p<body.length&&!/\s|[(),]/.test(body[p]))p++;
   a.push(body.slice(st,p));
  }return a;
 }
 function inst(s,map){return X.subst(s,Object.fromEntries(Object.entries(map).map(([k,v])=>[k,/^[A-Za-z_][A-Za-z0-9_'.]*$|^\d+$/.test(v)?v:"("+v+")"])));}
 function call(scope,body,needle,D,args,types,occ=0){
  const got=terms(body,needle,args.length,occ);check(scope+" complete arity",D.binders.length===args.length);
  check(scope+" exact operands",got.every((v,n)=>same(v,args[n])),{callee:D.name,operands:got});
  const map={};for(let n=0;n<D.binders.length;n++){
   const f=D.binders[n],expected=inst(f.type,map),actual=types[n],ok=same(expected,actual);
   calls.push({scope,callee:D.name,index:n+1,formal:f.name,argument:got[n],expected,actual,ok});
   check(scope+" typed operand "+(n+1)+" "+f.name,ok);
   map[f.name]=args[n];
  }return inst(D.result,map);
 }
 const E={};
 function ref(name){const [root,...path]=name.split(".");if(E[root]===undefined)throw Error("unknown fact "+root);if(!path.length)return E[root];const type=P.show(P.project(P.parse(E[root]),path.map(Number)));projections.push({reference:name,type});return type;}
 function eqFact(label,got,expected){check(label,same(got,expected),{actual:got,expected});return got;}
 function rewrite(type,refs,scope){
  let t=P.parse(type);for(const name of refs){const e=P.parse(ref(name));if(e.op!=="=")throw Error("rewrite not equality "+name);const r=P.rewrite(t,e.a,e.b);check(scope+" rewrite "+name,r.hits>0,{equality:P.show(e),occurrences:r.hits});t=r.term;}
  const result=P.show(P.norm(t));rewrites.push({scope,input:type,facts:refs,result});return result;
 }
 function bindFields(scope,type,names){const a=P.chain(P.parse(type));check(scope+" full conjunction length",a.length===names.length);a.forEach((t,n)=>{E[names[n]]=P.show(t);projections.push({reference:scope+"["+n+"]",binder:names[n],type:E[names[n]]});});}
 function exists(scope,body,fragment){check(scope,compact(body).includes(compact(fragment)));}
 function scalarContract(file,name,types,result){const d=decl(file,name);check(name+" private scalar",/^private theorem /.test(d.block));check(name+" full scalar arity",d.binders.length===types.length);d.binders.forEach((b,n)=>check(name+" scalar binder "+b.name,same(b.type,types[n])));check(name+" full scalar result",same(d.result,result));return d;}
 function cert(label,premises,goal,ts){const c=L.certificate(P.parse(goal),ts,k=>P.parse(premises[k]));certificates.push({label,premises,goal,...c});check(label,c.ok);return goal;}
 function roundUpper(label,variable,a,b,fact){
  const bound=Math.floor(b/a),gap=a*(bound+1)-b;
  check(label+" positive integer divisor",Number.isSafeInteger(a)&&a>0);
  check(label+" exact integer gap",gap>0&&gap<=a);
  cert(label+" negated bound contradiction",{h:fact,neg:(bound+1)+"≤"+variable},gap+"≤0",[{fact:"h"},{fact:"neg",mult:a}]);
  certificates.push({label,kind:"Nat upper rounding",premise:fact,conclusion:variable+"≤"+bound,complement:(bound+1)+"≤"+variable,positiveContradiction:gap});
  return variable+"≤"+bound;
 }
 function roundLower(label,variable,a,b,fact){
  const bound=Math.ceil(b/a),gap=b-a*(bound-1);
  check(label+" positive integer divisor",Number.isSafeInteger(a)&&a>0);
  check(label+" exact integer gap",gap>0&&gap<=a);
  cert(label+" negated bound contradiction",{h:fact,neg:variable+"≤"+(bound-1)},gap+"≤0",[{fact:"h"},{fact:"neg",mult:a}]);
  certificates.push({label,kind:"Nat lower rounding",premise:fact,conclusion:bound+"≤"+variable,complement:variable+"≤"+(bound-1),positiveContradiction:gap});
  return bound+"≤"+variable;
 }
 function antisymm(label,lo,hi,result){const a=P.parse(lo),b=P.parse(hi),r=P.parse(result);check(label+" exact antisymmetry",a.op==="≤"&&b.op==="≤"&&r.op==="="&&same(P.show(a.a),P.show(b.b))&&same(P.show(a.b),P.show(b.a))&&((same(P.show(r.a),P.show(a.a))&&same(P.show(r.b),P.show(a.b)))||(same(P.show(r.a),P.show(a.b))&&same(P.show(r.b),P.show(a.a)))));certificates.push({label,rule:"Nat.le_antisymm",premises:[lo,hi],result});}
 function ret(status,error){
  return{schema:"p196-review387-one-k-core16-consumer34-report-v1",status,reviewer:387,scope:I.scope,counts:{checks:checks.length,passed:checks.filter(x=>x.ok).length,findings:findings.length,typed_arguments:calls.length,projection_records:projections.length,rewrite_records:rewrites.length,scalar_certificates:certificates.length},
   endpoints:endpointStatus,checks,calls,projections,rewrites,certificates,findings,reused:I.reused,source_edits:0,audit_edits:0,old_suite_replay:0,author_builder_replay:0,native:0,host:0,activation:0,...(error?{error}:{}),
   limits:["Independent source/API/mathematical transport review; no Lean elaboration, kernel or native admission.","Parent34 and donor21 proofs reused at their exact frozen peer scopes.","One-K excludes M next0 and9 conditionally; it does not choose the later M reflected bit or delete either inherited zero-K branch."]};
 }
 try{
  const D={};for(const [k,v]of Object.entries(I.files)){check("whole input identity "+k,eqPin(U.pin(v.raw),v.pin));D[k]=v.raw;}
  const core=decl(D.coreSource,"nongrowing_one_back_minimum"),consumer=decl(D.consumerSource,"earlier_eighteen_following_one_k_minimum"),parent=decl(D.parent,"earlier_eighteen_following_zero_k_profiles");
  for(const [lane,raw,audit,meta,d,arity,imports]of[
   ["core",D.coreSource,D.coreAudit,JSON.parse(D.coreMetadata),core,16,["P196.Foundations.LychrelDigitSums"]],
   ["consumer",D.consumerSource,D.consumerAudit,JSON.parse(D.consumerMetadata),consumer,34,["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.EarlierEighteenFollowingZeroK","P196.Direct196Nongrowth.NongrowingOneBackMinimum"]]
  ]){
   check(lane+" exact public list",JSON.stringify([...clean(raw).matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]))===JSON.stringify([d.name]));
   check(lane+" source import boundary",JSON.stringify([...raw.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]))===JSON.stringify(imports));
   check(lane+" namespace visibility",raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization")&&audit.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"));
   check(lane+" source placeholders absent",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(clean(raw)));
   check(lane+" complete public arity",d.binders.length===arity&&meta.full_arity===arity);
   check(lane+" metadata caller order",JSON.stringify(meta.arguments)===JSON.stringify(d.binders.map(x=>x.name)));
   check(lane+" metadata full type",same(meta.complete_type,d.header.slice(d.header.indexOf(d.name)+d.name.length)));
   check(lane+" source status",meta.status==="SOURCE_ONLY_UNCOMPILED"&&meta.native===null);
   const a=decl(audit,"audit_"+d.name);
   check(lane+" complete audit header",same(a.header.slice(a.header.indexOf(a.name)+a.name.length),d.header.slice(d.header.indexOf(d.name)+d.name.length)));
   call(lane+" audit",a.body,meta.module+"."+d.name,d,d.binders.map(x=>x.name),d.binders.map(x=>x.type));
   check(lane+" full imported axiom query",audit.includes("#print axioms "+meta.module+"."+d.name));
   check(lane+" source axiom query",raw.includes("#print axioms "+meta.module+"."+d.name));
   check(lane+" public arithmetic has no omega",!/\bomega\b/.test(d.body));
  }
  for(const [lane,raw,names]of[["core",D.coreSource,["back_bit","column_constraints","nongrowing_balance"]],["consumer",D.consumerSource,["back_bit","column_constraints","growing_balance"]]]){
   for(const n of names)check(lane+" literal reused helper "+n,decl(raw,n).block===decl(D.donor,n).block);
  }
  check("core exact original16 names",JSON.stringify(core.binders.map(x=>x.name))===JSON.stringify(["k","j","c","L","i","hk","hj","hc","hi","hKNG","hJNG","hKJ","hJC","hLow","hBackK","hBackJC"]));
  check("core complete minimal conclusion",same(core.result,"10≤k i"));
  const requiredCoreTypes=["Nat → Nat","Nat → Nat","Nat → Nat","Nat","Nat","Admissible L k","Admissible L j","Admissible L c","i<L","carry k L=0","carry j L=0","nextColumns k L i=j i","nextColumns j L i=c i","carry k i=1 ∧ carry j i=0","backCarry k L i=1","backCarry j L i=1 ∨ backCarry c L i=1"];
  core.binders.forEach((b,n)=>check("core original inlet "+b.name,same(b.type,requiredCoreTypes[n])));
  const S={};
  S.upper=scalarContract(D.coreSource,"not_ten_le_upper",["Nat","¬10≤x"],"x≤9");
  S.pair=scalarContract(D.coreSource,"reflected_one_small",["Nat","Nat","x≤9","r≤1","10≤x+r"],"x=9 ∧ r=1");
  S.ten=scalarContract(D.coreSource,"ten_carry",["Nat","10*n≤10","10≤10*n+9"],"n=1");
  S.cancel=scalarContract(D.coreSource,"twenty_cancel",["Nat","x+20=20"],"x=0");
  S.zero=scalarContract(D.coreSource,"zero_carry",["Nat","10*n≤0"],"n=0");
  S.refzero=scalarContract(D.coreSource,"small_reflected_zero",["Nat","Nat","Nat","x≤1","r≤1","10*b≤x+r"],"b=0");
  check("Nat negated ten bound exact strict-to-predecessor conversion",JSON.stringify(L.relation(P.parse("x<10")))===JSON.stringify(L.relation(P.parse("x≤9"))));
  certificates.push({label:"not_ten_le_upper",rule:"Nat total order and predecessor",premise:"¬10≤x",strict:"x<10",result:"x≤9"});
  cert("reflected small lower x",{hSmall:"x≤9",hBit:"r≤1",hLower:"10≤x+r"},"9≤x",[{fact:"hLower"},{fact:"hBit"}]);
  cert("reflected small lower r",{hSmall:"x≤9",hBit:"r≤1",hLower:"10≤x+r"},"1≤r",[{fact:"hLower"},{fact:"hSmall"}]);
  antisymm("reflected x equality","9≤x","x≤9","x=9");antisymm("reflected r equality","1≤r","r≤1","r=1");
  cert("ten carry positive numerator",{h:"10≤10*n+9"},"1≤10*n",[{fact:"h"}]);
  const ntLo=roundLower("ten carry lower","n",10,1,"1≤10*n"),ntHi=roundUpper("ten carry upper","n",10,10,"10*n≤10");
  antisymm("ten carry equality",ntLo,ntHi,"n=1");
  cert("twenty cancellation",{h:"x+20=20"},"x=0",[{fact:"h"}]);
  const nz=roundUpper("zero carry","n",10,0,"10*n≤0");antisymm("zero carry equality","0≤n",nz,"n=0");
  cert("small reflected numerator",{hSmall:"x≤1",hBit:"r≤1",hLower:"10*b≤x+r"},"10*b≤2",[{fact:"hSmall"},{fact:"hBit"},{fact:"hLower"}]);
  const bz=roundUpper("small reflected zero","b",10,2,"10*b≤2");antisymm("small reflected equality","0≤b",bz,"b=0");

  core.binders.forEach(b=>E[b.name]=b.type);
  E.hNot="¬10≤k i";
  exists("core classical contradiction is explicit",core.body,"apply Classical.byContradiction\n  intro hNot");
  E.hSmall=call("core small hypothesis",core.body,"not_ten_le_upper",S.upper,["(k i)","hNot"],["Nat",E.hNot]);
  const col=decl(D.coreSource,"column_constraints"),ng=decl(D.coreSource,"nongrowing_balance");
  for(const [idx,q,Q,ad]of[[0,"k","K","hk"],[1,"j","J","hj"],[2,"c","C","hc"]]){
   const type=call("core "+Q+" column constraints",core.body,"column_constraints",col,[q,"L","i",ad,"hi"],["Nat → Nat","Nat","Nat",ref(ad),ref("hi")],idx);
   bindFields("core "+Q+" columns",type,["Bound","LowBit","NextBit","BackBit","AfterBit","OrdLo","OrdHi","RefLo","RefHi"].map(s=>"h"+Q+s));
  }
  E.hKReflect=eqFact("core K current reflected one lower",rewrite(E.hKRefLo,["hBackK"],"core K reflected simplification"),"10≤k i+backCarry k L (i+1)");
  exists("core K reflected simpa source",core.body,"simpa only [hBackK] using hKRefLo");
  E.hKPair=call("core reflected pair",core.body,"reflected_one_small",S.pair,["(k i)","(backCarry k L (i+1))","hSmall","hKAfterBit","hKReflect"],["Nat","Nat",E.hSmall,E.hKAfterBit,E.hKReflect]);
  const kLo=rewrite(E.hKOrdLo,["hKPair.1","hLow.1"],"core next K lower"),kHi=rewrite(E.hKOrdHi,["hKPair.1","hLow.1"],"core next K upper");
  E.hKNext=call("core next K carry",core.body,"ten_carry",S.ten,["(carry k (i+1))","(by simpa only [hKPair.1,hLow.1] using hKOrdLo)","(by simpa only [hKPair.1,hLow.1] using hKOrdHi)"],["Nat",kLo,kHi]);
  E.hKBalance=call("core K nongrowing map",core.body,"nongrowing_balance",ng,["k","L","i","hk","hi","hKNG"],["Nat → Nat","Nat","Nat",E.hk,E.hi,E.hKNG],0);
  E.hKBalance=rewrite(E.hKBalance,["hKJ","hLow.1","hBackK","hKPair.1","hKNext","hKPair.2"],"core K balance reduction");
  E.hJZero=call("core J zero",core.body,"twenty_cancel",S.cancel,["(j i)","hKBalance"],["Nat",E.hKBalance]);
  const jLo=rewrite(E.hJOrdLo,["hJZero","hLow.2"],"core next J zero lower");
  E.hJNext=call("core next J carry",core.body,"zero_carry",S.zero,["(carry j (i+1))","(by simpa only [hJZero,hLow.2] using hJOrdLo)"],["Nat",jLo]);
  E.hJSmall="j i≤1";
  eqFact("core J small decidable leaf",rewrite(E.hJSmall,["hJZero"],"core J small rewrite"),"0≤1");
  E.hJBackZero=call("core J reflected zero",core.body,"small_reflected_zero",S.refzero,["(j i)","(backCarry j L i)","(backCarry j L (i+1))","hJSmall","hJAfterBit","hJRefLo"],["Nat","Nat","Nat",E.hJSmall,E.hJAfterBit,E.hJRefLo],0);
  E.hJBalance=call("core J nongrowing map",core.body,"nongrowing_balance",ng,["j","L","i","hj","hi","hJNG"],["Nat → Nat","Nat","Nat",E.hj,E.hi,E.hJNG],1);
  E.hJBalance=rewrite(E.hJBalance,["hJC","hLow.2","hJZero","hJNext","hJBackZero"],"core J balance reduction");
  E.hCValue=eqFact("core C exact free after J bit",E.hJBalance,"c i=backCarry j L (i+1)");
  exists("core C zero/add/mul normalization",core.body,"simpa only [Nat.add_zero,Nat.zero_add,Nat.mul_zero] using hJBalance");
  E.hCSmall="c i≤1";
  cert("core C upper bound transitivity",{v:E.hCValue,b:E.hJAfterBit},E.hCSmall,[{fact:"v",mult:-1},{fact:"b"}]);
  E.hCBackZero=call("core C reflected zero",core.body,"small_reflected_zero",S.refzero,["(c i)","(backCarry c L i)","(backCarry c L (i+1))","hCSmall","hCAfterBit","hCRefLo"],["Nat","Nat","Nat",E.hCSmall,E.hCAfterBit,E.hCRefLo],1);
  const backCases=P.parse(E.hBackJC);check("core both original reflected alternatives",backCases.op==="∨");
  for(const [tag,left,right]of[["J",E.hJBackZero,P.show(backCases.a)],["C",E.hCBackZero,P.show(backCases.b)]]){
   const a=P.parse(left),b=P.parse(right);
   check("core "+tag+" final zero-one contradiction",a.op==="="&&b.op==="="&&same(P.show(a.a),P.show(b.a))&&a.b.n===0&&b.b.n===1);
   exists("core "+tag+" exact no-confusion proof",core.body,"cases (h"+tag+"BackZero.symm.trans h"+tag+"One)");
  }
  endpointStatus.core16={status:"PASS_SOURCE_API_MATHEMATICS",source:I.files.coreSource.pin,audit:I.files.coreAudit.pin,new_scalar_lemmas:6,old_helpers_replayed:0,native:0};

  check("consumer original34 arity",consumer.binders.length===parent.binders.length&&parent.binders.length===34);
  consumer.binders.forEach((b,n)=>check("consumer retained caller "+b.name,b.name===parent.binders[n].name&&same(b.type,parent.binders[n].type)));
  const [retained,extra]=X.split(consumer.result,"∧");
  check("consumer whole exact parent first conjunct",same(retained,parent.result));
  check("consumer one-K implication only",same(extra,"backCarry k (N+1) (i+1)=1 → 10≤k (i+1) ∧ m (i+1)≠0 ∧ m (i+1)≠9"));
  const pa=decl(D.parentAudit,"audit_earlier_eighteen_following_zero_k_profiles");
  check("reused parent34 fully applied audit domain",same(pa.header.slice(pa.header.indexOf(pa.name)+pa.name.length),parent.header.slice(parent.header.indexOf(parent.name)+parent.name.length)));
  check("one-K added result does not assign later M bit",!compact(extra).includes("backCarrymN(i+2)")&&!compact(extra).includes("carrym(i+2)="));
  exists("consumer explicit whole-parent pairing",consumer.body,"refine ⟨hParent,?_⟩\n  intro hOne");
  for(const k of Object.keys(E))delete E[k];consumer.binders.forEach(b=>E[b.name]=b.type);
  E.hParent=call("consumer full parent34",consumer.body,"EarlierEighteenFollowingZeroK.earlier_eighteen_following_zero_k_profiles",parent,parent.binders.map(b=>b.name),consumer.binders.map(b=>b.type));
  E.h31=ref("hParent.1");E.hCore=ref("h31.2");
  E.hOne="backCarry k (N+1) (i+1)=1";
  const branches=(function flatten(t){return t.op==="∨"?[...flatten(t.a),...flatten(t.b)]:[t];})(P.parse(ref("h31.1.2")));
  check("consumer all eleven inherited correlated rows",branches.length===11);
  branches.forEach((t,n)=>E["h"+n]=P.show(t));
  const phaseStart=consumer.body.indexOf("  have hPhase"),phaseEnd=consumer.body.indexOf("  have hWide"),phaseBody=consumer.body.slice(phaseStart,phaseEnd);
  exists("consumer phase split all eleven rows",phaseBody,"rcases h31.1.2 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10");
  const rawRefs=[...phaseBody.matchAll(/\bh(?:10|[0-9])(?:\.[12])+/g)].map(m=>m[0]);
  check("consumer exactly eleven branch projections",rawRefs.length===11);
  const phaseExpected={4:"backCarry j (N+1) (i+1)=1",5:"backCarry j (N+1) (i+1)=1",6:"backCarry c (N+1) (i+1)=1",9:"backCarry c (N+1) (i+1)=1",10:"backCarry j (N+1) (i+1)=1"};
  rawRefs.forEach((r,n)=>{
   check("consumer branch reference index "+n,r.startsWith("h"+n+"."));
   const ty=ref(r);
   if(n<4){eqFact("consumer M9 branch "+n,ty,"m i=9");eqFact("consumer retained M18 branch contradiction "+n,ref("hCore.2.1"),"m i=18");}
   else if(n===7||n===8){eqFact("consumer K zero branch "+n,ty,"backCarry k (N+1) (i+1)=0");eqFact("consumer K one branch contradiction "+n,E.hOne,"backCarry k (N+1) (i+1)=1");}
   else eqFact("consumer surviving phase branch "+n,ty,phaseExpected[n]);
  });
  E.hPhase="backCarry j (N+1) (i+1)=1 ∨ backCarry c (N+1) (i+1)=1";
  E.hWide="i+1<N+1";
  eqFact("consumer strict next room inlet",E.hNextRoom,"i+1<N");
  exists("consumer wider row derived without new premise",consumer.body,"Nat.lt_trans hNextRoom (Nat.lt_succ_self N)");
  cert("consumer wider room exact Nat inequality",{a:E.hNextRoom},E.hWide,[{fact:"a"},{constant:1}]);
  const lowPair=ref("hCore.2.2.2.2.2.1")+" ∧ "+ref("hCore.2.2.2.2.2.2.1");
  E.hBig=call("consumer core16 at next actual index",consumer.body,"NongrowingOneBackMinimum.nongrowing_one_back_minimum",core,
   ["k","j","c","(N+1)","(i+1)","hk","hj","hc","hWide","hNG.1","hNG.2.1","hNextMaps.2","hNextMiddleMaps.1","⟨hCore.2.2.2.2.2.1,hCore.2.2.2.2.2.2.1⟩","hOne","hPhase"],
   ["Nat → Nat","Nat → Nat","Nat → Nat","Nat","Nat",E.hk,E.hj,E.hc,E.hWide,ref("hNG.1"),ref("hNG.2.1"),ref("hNextMaps.2"),ref("hNextMiddleMaps.1"),lowPair,E.hOne,E.hPhase]);
  const cm=decl(D.consumerSource,"column_constraints"),gm=decl(D.consumerSource,"growing_balance");
  const mtype=call("consumer M next constraints",consumer.body,"column_constraints",cm,["m","N","(i+1)","hm","hNextRoom"],["Nat → Nat","Nat","Nat",E.hm,E.hNextRoom]);
  bindFields("consumer M next fields",mtype,["Bound","LowBit","NextBit","BackBit","AfterBit","OrdLo","OrdHi","RefLo","RefHi"].map(s=>"hM"+s));
  E.hIndex="(i+1)-1=i";
  exists("consumer exact predecessor normalization",consumer.body,"have hIndex : (i+1)-1=i := Nat.add_sub_cancel i 1");
  E.hMG=call("consumer M next growing balance",consumer.body,"growing_balance",gm,["m","N","(i+1)","hm","(Nat.zero_lt_succ i)","hNextRoom","hGrowth.1"],["Nat → Nat","Nat","Nat",E.hm,"0<i+1",E.hNextRoom,ref("hGrowth.1")]);
  E.hMG=rewrite(E.hMG,["hNextMaps.1","hIndex","hCore.2.1","hCore.2.2.2.2.1","hCore.2.2.2.1"],"consumer next M balance");
  const sc=scalarContract(D.consumerSource,"previous_eighteen_zero_or_nine_output_small",["Nat","Nat","Nat","Nat","Nat","10*n≤q+1","q+1≤10*n+9","10*b≤q+x","b≤1","x≤1","k+10*(n+1)=q+18+1+b","q=0 ∨ q=9"],"k≤9");
  const tn=scalarContract(D.consumerSource,"ten_not_small",["Nat","10≤q","q≤9"],"False");
  check("consumer scalar full two-case split",sc.body.includes("rcases hQ with rfl | rfl"));
  for(const [phase,q,expected]of[
   ["zero","0",{"hOrdLo":"10*n≤1","hOrdHi":"1≤10*n+9","hRefLo":"10*b≤x","hBalance":"k+10*(n+1)=19+b"}],
   ["nine","9",{"hOrdLo":"10*n≤10","hOrdHi":"10≤10*n+9","hRefLo":"10*b≤9+x","hBalance":"k+10*(n+1)=28+b"}]
  ])for(const [binder,ty]of Object.entries(expected)){
   const original=sc.binders.find(b=>b.name===binder).type;
   eqFact("consumer scalar "+phase+" normalized "+binder,inst(original,{q}),ty);
  }
  cert("consumer q9 positive numerator",{h:"10≤10*n+9"},"1≤10*n",[{fact:"h"}]);
  const n0=roundUpper("consumer q0 low carry","n",10,1,"10*n≤1");antisymm("consumer q0 n0","0≤n",n0,"n=0");
  cert("consumer q0 reflected bound",{h:"10*b≤x",hx:"x≤1"},"10*b≤1",[{fact:"h"},{fact:"hx"}]);
  const b0=roundUpper("consumer q0 reflected zero","b",10,1,"10*b≤1");antisymm("consumer q0 b0","0≤b",b0,"b=0");
  cert("consumer q0 balance value",{h:"k+10=19"},"k=9",[{fact:"h"}]);
  const n9lo=roundLower("consumer q9 low lower","n",10,1,"1≤10*n"),n9hi=roundUpper("consumer q9 low upper","n",10,10,"10*n≤10");
  antisymm("consumer q9 n1",n9lo,n9hi,"n=1");
  cert("consumer q9 output upper with free b",{h:"k+20=28+b",hb:"b≤1"},"k≤9",[{fact:"h",mult:-1},{fact:"hb"}]);
  cert("consumer ten and small contradiction",{hBig:"10≤q",hSmall:"q≤9"},"1≤0",[{fact:"hBig"},{fact:"hSmall"}]);
  const mlo=rewrite(E.hMOrdLo,["hCore.2.2.2.1"],"consumer scalar ordinary lower"),mhi=rewrite(E.hMOrdHi,["hCore.2.2.2.1"],"consumer scalar ordinary upper");
  E.hSmallM="m (i+1)=0 ∨ m (i+1)=9";
  E.hSmallIf=call("consumer zero-or-nine scalar actual bits",consumer.body,"previous_eighteen_zero_or_nine_output_small",sc,
   ["(m (i+1))","(k (i+1))","(carry m ((i+1)+1))","(backCarry m N (i+1))","(backCarry m N ((i+1)+1))","(by simpa only [hCore.2.2.2.1] using hMOrdLo)","(by simpa only [hCore.2.2.2.1] using hMOrdHi)","hMRefLo","hMBackBit","hMAfterBit","hMG","hSmallM"],
   ["Nat","Nat","Nat","Nat","Nat",mlo,mhi,E.hMRefLo,E.hMBackBit,E.hMAfterBit,E.hMG,E.hSmallM]);
  for(const [occ,tag,choice]of[[0,"zero","Or.inl hZero"],[1,"nine","Or.inr hNine"]]){
   call("consumer rejects M "+tag,consumer.body,"ten_not_small",tn,["(k (i+1))","hBig","(hSmallIf ("+choice+"))"],["Nat",E.hBig,E.hSmallIf],occ);
  }
  exists("consumer exact output assembly",consumer.body,"refine ⟨hBig,?_,?_⟩");
  endpointStatus.consumer34={status:"PASS_SOURCE_API_MATHEMATICS",source:I.files.consumerSource.pin,audit:I.files.consumerAudit.pin,parent_preserved:true,conditional_one_back:true,new_scalar_lemmas:2,native:0};
  findings.push(
   {scope:"core16",finding:"Original sixteen arguments and current-column maps retained. J or C reflected-one disjunction is explicit; no C low/carry-growth or future-map assumption added."},
   {scope:"core16",finding:"Three old Foundation helpers are literal donor copies and are reused without arithmetic replay."},
   {scope:"core16",finding:"Six new scalar implications are checked universally by affine certificates, Nat integer rounding and explicit order conversions."},
   {scope:"core16",finding:"All three column constraint tuples, both nongrowing balances and every resulting scalar argument are traced."},
   {scope:"core16",finding:"Under K≤9 the proof derives K9, nextK1, nextKback1, J0, nextJ0, Jback0 and C≤1/Cback0, contradicting the original disjunction."},
   {scope:"core16",finding:"The standalone imported audit fully applies all sixteen parameters and includes the public axiom query."},
   {scope:"consumer34",finding:"All original34 names/types and the entire old result are preserved as one first conjunct; the old zero-K M0/M9 alternatives are unchanged."},
   {scope:"consumer34",finding:"All eleven inherited row projections are checked: four M9 rows contradict M18, two Kback0 rows contradict the one-K condition, and five supply exact Jback1 or Cback1."},
   {scope:"consumer34",finding:"The new core16 is applied at i+1 with existing strict room and SAME K/J/C maps and outgoing low carries."},
   {scope:"consumer34",finding:"Existing M growing balance is normalized at i+1 using actual M18/current lower1/previous reflected1; no boundary extension is invented."},
   {scope:"consumer34",finding:"Two new scalar lemmas exclude Mnext0/nine while retaining the actual following reflected M variable x with its original ≤1 bound."},
   {scope:"consumer34",finding:"No conclusion assigns the following M reflected bit, no new original34 premise or guard is added, and all prior conclusions remain available."},
   {scope:"consumer34",finding:"The standalone imported audit fully applies all34 parameters and prints the public axiom query."},
   {scope:"custody",finding:"Exact author packets, including the consumer unexecuted input-selection correction, are preserved without running their builders or comparisons."},
   {scope:"qualification",finding:"This is source/API/mathematical review only. No compiler, native, object, actual196 occurrence, activation or historical status promotion."},
   {scope:"comparison",finding:"One selected independent comparison; literal parent/donor peers are reused, not replayed."}
  );
  return ret("PASS");
 }catch(e){return ret("FAIL",{message:String(e?.message||e),stack:String(e?.stack||"")});}
}

return reviewOneK(input);
