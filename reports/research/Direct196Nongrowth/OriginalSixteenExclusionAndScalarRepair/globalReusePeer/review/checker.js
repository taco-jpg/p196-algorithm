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

function reviewK3Reuse(I){
 const checks=[],typed_arguments=[],audit_arguments=[],declarations=[],findings=[];
 const check=(label,ok,detail)=>{checks.push({label,ok:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(label);};
 const eqPin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const clean=s=>{let out="",depth=0;for(let n=0;n<s.length;){if(s.slice(n,n+2)==="/-"){depth++;n+=2;}else if(depth&&s.slice(n,n+2)==="-/"){depth--;n+=2;}else if(depth)n++;else if(s.slice(n,n+2)==="--"){while(n<s.length&&s[n]!=="\n")n++;}else out+=s[n++];}if(depth)throw Error("unclosed comment");return out;};
 const resolved=s=>s.replace(/(?:P196\.Actual196NongrowthAdjacency\.)?(?:OuterElevenThirdColumn\.)?ThirdData\b/g,"P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn.ThirdData");
 const norm=s=>X.strip(resolved(clean(s))).replace(/\s+/g,"");
 const same=(a,b)=>norm(a)===norm(b);
 function decl(raw,name){
  const s=clean(raw),m=new RegExp("^(?:private\\s+)?(?:theorem|def)\\s+"+name+"\\b","m").exec(s);if(!m)throw Error("missing declaration "+name);
  const t=s.slice(m.index),next=/\n(?:private\s+)?(?:theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(t),block=t.slice(0,next?next.index:t.length).trim(),eq=block.indexOf(":="),header=block.slice(0,eq),binders=H.binders(header,name);let dp=0,colon=-1;
  for(let n=header.indexOf(name)+name.length;n<header.length;n++){const c=header[n];if(!dp&&c===":"){colon=n;break;}if("([{".includes(c))dp++;else if(")]}".includes(c))dp--;}
  if(eq<0||colon<0)throw Error("declaration boundary "+name);return{name,block,header,binders,result:header.slice(colon+1).trim(),body:block.slice(eq+2).trim()};
 }
 const imported=s=>[...clean(s).matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
 const registry=s=>[...clean(s).matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z_][\w']*)/gm)].map(m=>({private:!!m[1],kind:m[2],name:m[3]}));
 const fullName="P196.Actual196NongrowthAdjacency.OuterElevenForwardPrefix.two_third_of_backward_data";
 const moduleName="Direct196Nongrowth.K3NotNineEarlierHistoryResidual";
 function result(status,error){return{schema:"p196-review387-k3-existing-reuse-amendment-report-v1",status,reviewer:387,source:I.files.source.pin,audit:I.files.audit.pin,parent:I.files.oldSource.pin,donor:I.files.donor.pin,counts:{checks:checks.length,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,findings:findings.length,new_typed_arguments:typed_arguments.length,retained_audit_arguments:audit_arguments.length},checks,typed_arguments,audit_arguments,declarations,findings,scope:I.scope,qualifications:I.qualifications,source_edits:0,audit_edits:0,substantive_comparisons:1,old389_replay:0,donor_proof_replay:0,classification_replay:0,native:0,host:0,activation:0,...(error?{error}:{}),qualification:"Independent source and exact API reuse review only. Donor and old head/forward/predecessor native admission are not held; the three recorded native timeouts remain historical and unmodified. No selected-seed or global contradiction result is supplied."};}
 try{
  for(const[k,f]of Object.entries(I.files))check("whole input "+k,eqPin(U.pin(f.raw),f.pin));
  const F=I.files,src=F.source.raw,old=F.oldSource.raw,audit=F.audit.raw,D=JSON.parse(F.delta.raw),M=JSON.parse(F.authorReproduction.raw),A=JSON.parse(F.authorReport.raw),E=JSON.parse(F.authorExecution.raw),P0=JSON.parse(F.oldPeerReport.raw),N=JSON.parse(F.nativeHistory.raw);
  check("selected immutable source",F.source.pin.git_blob==="eb44e079637e0ea67995afea6b423334a31262a6");
  check("original reviewed source",F.oldSource.pin.git_blob==="075691e7000af496b5d5e5a929b3b543197b0bdf");
  check("unchanged audit identity",F.audit.pin.git_blob==="3c65d9a2bcf35192e23d070a77f6dc25e82c44c6"&&eqPin(F.audit.pin,F.oldAudit.pin));
  check("whole audit byte literal",audit===F.oldAudit.raw);
  check("single original edit span",old.split(D.edit.old).length===2);
  check("single selected edit span",src.split(D.edit.new).length===2);
  check("whole forward edit",old.replace(D.edit.old,D.edit.new)===src);
  check("whole inverse edit",src.replace(D.edit.new,D.edit.old)===old);
  check("whole outside span literal",old.replace(D.edit.old,"__EXACT_PRIVATE_PROOF__")===src.replace(D.edit.new,"__EXACT_PRIVATE_PROOF__"));
  check("edit ledger old/new/source pins",eqPin(D.parent,F.oldSource.pin)&&eqPin(D.current,F.source.pin)&&eqPin(D.audit,F.audit.pin));
  check("edit ledger one replacement",D.edit.occurrences===1&&D.edit.inverseExact===true);
  check("source byte difference",F.oldSource.pin.bytes-F.source.pin.bytes===757);
  const reg=registry(src),oldReg=registry(old);
  check("all declaration kinds names privacy retained",JSON.stringify(reg)===JSON.stringify(oldReg));
  check("no added public declarations",reg.filter(d=>d.kind==="theorem"&&!d.private).length===2);
  const p=decl(src,"two_third_profiles"),p0=decl(old,"two_third_profiles"),donor=decl(F.donor.raw,"two_third_of_backward_data");
  check("private full header literal",p.header===p0.header);
  check("private exact result literal",p.result===p0.result);
  check("private status retained",/^private theorem\b/.test(p.block));
  check("donor remains public",/^theorem\b/.test(donor.block));
  const expectedArgs=["x","y","v","z","hn","kn","jn","hdata","hz"];
  const expectedDonor=["x","y","v","w","hn","kn","jn","hd","hforward"];
  check("private nine exact callers",JSON.stringify(p.binders.map(b=>b.name))===JSON.stringify(expectedArgs));
  check("donor nine exact callers",JSON.stringify(donor.binders.map(b=>b.name))===JSON.stringify(expectedDonor));
  const tokens=p.body.trim().split(/\s+/);
  check("private proof only exact donor application",tokens.length===12&&tokens[0]==="by"&&tokens[1]==="exact"&&tokens[2]===fullName);
  const operands=tokens.slice(3);
  check("nine donor operands in source",JSON.stringify(operands)===JSON.stringify(expectedArgs));
  const map={};
  donor.binders.forEach((f,n)=>{
   const expected=X.subst(f.type,map),actual=p.binders[n].type,ok=same(expected,actual);
   typed_arguments.push({index:n+1,formal:f.name,operand:operands[n],expected:resolved(expected),actual:resolved(actual),ok});
   check("new typed argument "+(n+1)+" "+f.name,ok);
   map[f.name]=operands[n];
  });
  check("fully instantiated donor result",same(X.subst(donor.result,map),p.result),{substitution:map,instantiated:X.subst(donor.result,map),expected:p.result});
  check("exact first alternative",same(X.split(p.result,"∨")[0],"(x=15 ∧ y=11 ∧ v=3 ∧ z=7 ∧ hn=1 ∧ kn=0 ∧ jn=0)"));
  check("exact second alternative",same(X.split(p.result,"∨")[1],"(x=16 ∧ y=13 ∧ v=7 ∧ z=16 ∧ hn=1 ∧ kn=0 ∧ jn=1)"));
  check("no retained local scalar tactic in replaced proof",!/\b(?:omega|decide|native_decide|rcases|by_cases)\b/.test(p.body));
  for(const d of reg){
   const a=decl(src,d.name),b=decl(old,d.name);
   check("literal header "+d.name,a.header===b.header);
   if(d.name!=="two_third_profiles")check("literal declaration "+d.name,a.block===b.block);
   declarations.push({name:d.name,kind:d.kind,private:d.private,header_literal:a.header===b.header,body_literal:a.body===b.body,only_changed_private:d.name==="two_third_profiles"});
  }
  check("source imports literal",JSON.stringify(imported(src))===JSON.stringify(imported(old)));
  check("source imports exact predecessor",imported(src).includes("P196.Direct196Nongrowth.K3NotNinePredecessorRefinement"));
  check("predecessor imports forward",imported(F.predecessor.raw).includes("P196.Direct196Nongrowth.K3NotNineForwardRefinement"));
  check("forward imports donor module",imported(F.forward.raw).includes("P196.Actual196NongrowthAdjacency.OuterElevenForwardPrefix"));
  check("donor imports ThirdData",imported(F.donor.raw).includes("P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn"));
  check("exact donor namespace",/^namespace P196\.Actual196NongrowthAdjacency\.OuterElevenForwardPrefix$/m.test(clean(F.donor.raw)));
  check("exact ThirdData namespace",/^namespace P196\.Actual196NongrowthAdjacency\.OuterElevenThirdColumn$/m.test(clean(F.third.raw)));
  check("source explicit ThirdData open",/^open P196\.Actual196NongrowthAdjacency\.OuterElevenThirdColumn$/m.test(clean(src)));
  check("audit explicit ThirdData open",/^open P196\.Actual196NongrowthAdjacency\.OuterElevenThirdColumn$/m.test(clean(audit)));
  check("no local ThirdData shadow",!reg.some(d=>d.name==="ThirdData"));
  check("held ThirdData exact 13 Nat binders",decl(F.third.raw,"ThirdData").binders.length===13&&decl(F.third.raw,"ThirdData").binders.every(b=>b.type==="Nat"));
  const publics=[{name:"three_nongrowing_eleven_two_prefix",args:["u","L","hu","hL","hcU","hcT","hcR","hQ0","hQ1","hQ2"],result:"ThreeZeroPrefix u L"},{name:"global_not_nine_earlier_history",args:["t","ell","W","d","e","g","hCommon","hK3"],result:"ExistingHeadRefinement t ell W d e g ∧ ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L"}];
  let ai=0;const auditNamed=audit.replace(/^example\b/gm,()=> "theorem imported_audit_"+(++ai));
  check("exact two fully applied audit examples",ai===2);
  publics.forEach((q,n)=>{
   const d=decl(src,q.name),a=decl(auditNamed,"imported_audit_"+(n+1));
   check("public caller order "+q.name,JSON.stringify(d.binders.map(b=>b.name))===JSON.stringify(q.args));
   check("public result "+q.name,same(d.result,q.result));
   check("audit caller order "+q.name,JSON.stringify(a.binders.map(b=>b.name))===JSON.stringify(q.args));
   d.binders.forEach((b,j)=>{
    const ok=same(b.type,a.binders[j].type);
    audit_arguments.push({endpoint:q.name,index:j+1,formal:b.name,operand:q.args[j],source:b.type,audit:a.binders[j].type,ok});
    check("retained audit argument "+q.name+" "+(j+1),ok);
   });
   check("audit result "+q.name,same(a.result,d.result));
   check("audit exact fully qualified application "+q.name,a.body.replace(/\s+/g," ").trim()==="by exact "+moduleName+"."+q.name+" "+q.args.join(" "));
   check("source axiom query "+q.name,src.includes("#print axioms "+q.name));
   check("audit fully qualified axiom query "+q.name,audit.includes("#print axioms "+moduleName+"."+q.name));
  });
  check("original global8 domain unchanged",same(decl(src,publics[1].name).binders[6].type,"CommonFrame t ell d")&&same(decl(src,publics[1].name).binders[7].type,"K3NotNine t ell W d e g"));
  check("no selected seed or new global contradiction premise",!/\b(?:SeedSelected|False)\b/.test(decl(src,publics[1].name).header));
  check("no holes added axioms native or unsafe proof",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(clean(src)));
  check("old peer exact source audit binding",eqPin(P0.source,F.oldSource.pin)&&eqPin(P0.audit,F.audit.pin)&&P0.checks===389&&P0.findings===14);
  check("old peer source-only recorded timeouts",P0.status==="PASS_SOURCE_ONLY_UNCOMPILED_WITH_DEPENDENCY_TIMEOUTS"&&P0.native===0&&P0.old_peer_replay===0);
  check("exact old peer reproduction binding",D.parentPeer.complete===F.oldPeerReproduction.pin.git_blob&&D.parentPeer.report===F.oldPeerReport.pin.git_blob);
  check("donor proof qualification not promoted",I.qualifications.donor_native_admission_held===false&&M.donorNativeAdmissionHeld===false&&A.donorNativeAdmissionHeld===false);
  check("three historical native runs retained",JSON.stringify(N.observations.map(o=>o.run))===JSON.stringify([51712590932,51717616201,51723128004]));
  check("timeout site remains unlocalized",N.hotspot_identified===false&&N.proof_reexecution===false&&N.resource_increase===false);
  check("author source audit exact",eqPin(A.source,F.source.pin)&&eqPin(A.audit,F.audit.pin)&&A.checks===35&&A.typedBindings===9);
  check("author single comparison no native",A.comparisons===1&&A.native===0&&A.auditChanges===0&&A.sourceChangesOutsidePrivate===0);
  check("author retained pre-execution history",D.preexecutionHistory.length===1&&D.preexecutionHistory[0].includes("structuredClone")&&D.preexecutionHistory[0].includes("before input construction"));
  check("all new donor arguments checked",typed_arguments.length===9&&typed_arguments.every(x=>x.ok));
  check("all retained audit arguments checked",audit_arguments.length===18&&audit_arguments.every(x=>x.ok));
  findings.push(
   {scope:"edit",finding:"Exactly one private proof body is replaced; whole forward/inverse text reconstruction is exact."},
   {scope:"public API",finding:"Both public full10/full8 declarations and all other declaration bodies remain literal."},
   {scope:"audit",finding:"The complete imported audit is byte-identical, with all18 operands and both fully qualified axiom queries retained."},
   {scope:"private contract",finding:"The private full9 contract is unchanged; current proof is only one exact donor application."},
   {scope:"typed operands",finding:"All9 donor operand types match after w→z, hd→hdata and hforward→hz alpha substitution."},
   {scope:"result",finding:"The instantiated donor returns both exact correlated coefficient/carry alternatives without weakening or extra premise."},
   {scope:"namespace",finding:"Explicit ThirdData open and transitive predecessor→forward→donor imports resolve the existing declaration; no shadow definition is added."},
   {scope:"parent reuse",finding:"Original389/14 peer is bound to075691/3c65 and reused without old-classifier or old-review replay."},
   {scope:"scope",finding:"Global8 retains only CommonFrame/K3NotNine inputs; no selected seed, global contradiction or actual24 edit is added."},
   {scope:"history",finding:"The three recorded old native timeouts and unlocalized hotspot remain historical; donor native admission is not held."},
   {scope:"execution",finding:"This is one new source/API comparison only; no donor proof, author builder, classifier or native stage is executed."},
   {scope:"corrections",finding:"No candidate source/audit correction is made; the prior read-only lookup and author pre-execution helper history are retained separately."}
  );
  return result("PASS_SOURCE_ONLY_REUSE_WITH_DEPENDENCY_QUALIFICATIONS");
 }catch(e){return result("FAIL_SOURCE_REVIEW",String(e?.stack||e));}
}
return reviewK3Reuse(input);
