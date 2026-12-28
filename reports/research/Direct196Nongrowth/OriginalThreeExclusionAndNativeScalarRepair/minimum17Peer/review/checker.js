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

function reviewPhysical15(I){
 const checks=[],calls=[],projections=[],certificates=[],findings=[];
 const check=(label,ok,detail)=>{checks.push({label,ok:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(label);};
 const eqPin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const clean=s=>{let out="",depth=0;for(let n=0;n<s.length;){if(s.slice(n,n+2)==="/-"){depth++;n+=2;}else if(depth&&s.slice(n,n+2)==="-/"){depth--;n+=2;}else if(depth)n++;else if(s.slice(n,n+2)==="--"){while(n<s.length&&s[n]!=="\n")n++;}else out+=s[n++];}if(depth)throw Error("comment");return out;};
 const norm=s=>{s=X.strip(clean(s));const m=/^∀\s*([A-Za-z_]\w*)\s*,([\s\S]*)$/.exec(s);if(m)return "forall:"+norm(X.subst(m[2],{[m[1]]:"_quantified"}));try{return P.key(P.parse(s));}catch{return s.replace(/\s+/g,"");}};
 const same=(a,b)=>norm(a)===norm(b);
 function decl(raw,name){
  const s=clean(raw),m=new RegExp("^(?:private\\s+)?(?:theorem|def)\\s+"+name+"\\b","m").exec(s);if(!m)throw Error("declaration "+name);
  const t=s.slice(m.index),next=/\n(?:private\s+)?(?:theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(t),block=t.slice(0,next?next.index:t.length).trim(),eq=block.indexOf(":="),header=block.slice(0,eq),binders=H.binders(header,name);let dp=0,colon=-1;
  for(let n=header.indexOf(name)+name.length;n<header.length;n++){const c=header[n];if(!dp&&c===":"){colon=n;break;}if("([{".includes(c))dp++;else if(")]}".includes(c))dp--;}
  if(eq<0||colon<0)throw Error("boundary "+name);return{name,block,header,binders,result:header.slice(colon+1).trim(),body:block.slice(eq+2).trim()};
 }
 function inst(s,map){return X.subst(s,Object.fromEntries(Object.entries(map).map(([k,v])=>[k,/^[A-Za-z_][A-Za-z0-9_'.]*$|^\d+$/.test(v)?v:"("+v+")"])));}
 function terms(body,needle,n,occ=0){let p=-1;for(let z=0;z<=occ;z++){p=body.indexOf(needle,p+1);if(p<0)throw Error("missing call "+needle);}p+=needle.length;const out=[];for(let z=0;z<n;z++){while(/\s/.test(body[p]||""))p++;const st=p;if("([{⟨".includes(body[p]||"\0")){const stack=[],close={")":"(","]":"[","}":"{","⟩":"⟨"};do{const c=body[p++];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==close[c])throw Error("call bracket");}while(stack.length&&p<body.length);while(body[p]==="."&&/[12]/.test(body[p+1]||"")){p++;while(/\d/.test(body[p]||""))p++;}}else while(p<body.length&&!/\s|[(),]/.test(body[p]))p++;out.push(body.slice(st,p));}return out;}
 function call(label,body,needle,d,args,types,occ=0){const actual=terms(body,needle,args.length,occ);check(label+" full arity",d.binders.length===args.length);check(label+" exact source operands",actual.every((x,n)=>same(x,args[n])),{callee:d.name,operands:actual});const map={};d.binders.forEach((f,n)=>{const expected=inst(f.type,map),type=types[n],ok=same(expected,type);calls.push({label,callee:d.name,index:n+1,formal:f.name,argument:actual[n],expected,actual:type,ok});check(label+" typed argument "+(n+1)+" "+f.name,ok);map[f.name]=args[n];});return inst(d.result,map);}

 const E={};
 function ref(name){const[root,...p]=name.split(".");if(E[root]===undefined)throw Error("fact "+root);const t=p.length?X.project(E[root],p.map(Number)):E[root];projections.push({reference:name,type:t});return t;}
 function rewrite(label,type,facts){let t=P.parse(type);for(const n of facts){const e=P.parse(ref(n));if(e.op!=="=")throw Error("rewrite equality "+n);const r=P.rewrite(t,e.a,e.b);check(label+" uses "+n,r.hits>0);t=r.term;}return P.show(P.norm(t));}
 function bareDecl(raw,name){
  const m=new RegExp("^(?:private\\s+)?theorem\\s+"+name+"\\b","m").exec(raw);if(!m)throw Error("bare declaration "+name);
  const t=raw.slice(m.index),n=/\n(?=\/--|\/-!|(?:private\s+)?(?:theorem|def|abbrev|structure|namespace|end)\b|#print\b)/.exec(t);
  return t.slice(0,n?n.index:t.length).trimEnd();
 }
 function ret(status,error){return{schema:"p196-review387-physical-low01-high111-report-v1",status,reviewer:387,source:I.files.source.pin,audit:I.files.audit.pin,donor:I.files.donor.pin,donor_native_record:I.files.native.pin,counts:{checks:checks.length,passed:checks.filter(c=>c.ok).length,findings:findings.length,typed_arguments:calls.length,projections:projections.length,certificates:certificates.length},checks,calls,projections,certificates,findings,scope:I.scope,source_edits:0,audit_edits:0,donor_scalar_reproof:0,old_suite_replay:0,author_builder_replay:0,native:0,host:0,activation:0,...(error?{error}:{}),qualification:I.qualifications};}
 try{
  for(const[k,f]of Object.entries(I.files))check("whole input "+k,eqPin(U.pin(f.raw),f.pin));
  for(const[k,p]of Object.entries(I.expected))check("selected identity "+k,I.files[k].pin.git_blob===p);
  const src=I.files.source.raw,audit=I.files.audit.raw,foundation=I.files.foundation.raw,donor=I.files.donor.raw,B=JSON.parse(I.files.buildInput.raw),N=JSON.parse(I.files.native.raw),AR=JSON.parse(I.files.authorReport.raw),M=JSON.parse(I.files.authorReproduction.raw);
  check("saved build input exact Foundation",B.foundation.raw===foundation&&eqPin(B.foundation.pin,I.files.foundation.pin));
  check("saved build input exact donor",B.donor.source===donor&&eqPin(B.donor.pin,I.files.donor.pin));
  check("saved build input exact selected outputs",eqPin(B.source_expected,I.files.source.pin)&&eqPin(B.audit_expected,I.files.audit.pin)&&B.audit===audit);
  check("original author report exact source audit",AR.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&AR.observations[0].evidence.git_blob===I.expected.source&&AR.observations[1].evidence.git_blob===I.expected.audit);
  check("author reproduction exact selected outputs",M.source.git_blob===I.expected.source&&M.audit.git_blob===I.expected.audit&&M.source_corrections===0&&M.audit_corrections===0);
  check("prebuild projection correction preserved",M.prebuild_typo_correction.old_fragment==="hr.2.2.2.2.1"&&M.prebuild_typo_correction.new_fragment==="hr.2.2.2.1"&&M.inspection_history.length===2);
  check("only Foundation import",JSON.stringify([...src.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
  check("required source namespaces",src.includes("open DecimalDigits FoldedDecimal OverflowCarryNormalization"));
  check("required audit namespaces",audit.includes("open DecimalDigits FoldedDecimal OverflowCarryNormalization"));
  check("no holes extra axioms or native tactics",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean(src)));
  check("exact two declarations",JSON.stringify([...clean(src).matchAll(/^(private )?theorem\s+(\w+)/gm)].map(m=>[!!m[1],m[2]]))===JSON.stringify([[true,"low01_high111_lower"],[false,"nongrowing_zero_one_reflected_triple_minimum"]]));
  check("private14 declaration whole literal donor copy",bareDecl(src,"low01_high111_lower")===bareDecl(donor,"low01_high111_lower"));
  check("build input private14 literal copy",B.literal_private_helper.trim()===bareDecl(src,"low01_high111_lower"));
  check("donor original native source binding",N.sources.source.binding.git_blob_sha1===I.expected.donor&&N.sources.source.binding.bytes===I.files.donor.pin.bytes&&N.sources.source.binding.sha256===I.files.donor.pin.sha256);
  check("bounded donor record three successful stages",N.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT"&&N.stages.length===3&&N.stages.every(s=>s.returncode===0&&s.timed_out===false));
  const pub=decl(src,"nongrowing_zero_one_reflected_triple_minimum"),sc=decl(src,"low01_high111_lower");
  const names=["u","v","r","L","i","hu","hv","hr","hi","hUNg","hVNg","hUV","hVR","hLow","hReflected"];
  const types=["Nat → Nat","Nat → Nat","Nat → Nat","Nat","Nat","Admissible L u","Admissible L v","Admissible L r","i<L","carry u L=0","carry v L=0","nextColumns u L i=v i","nextColumns v L i=r i","carry u i=0 ∧ carry v i=1","carry u (L-i)=1 ∧ carry v (L-i)=1 ∧ carry r (L-i)=1"];
  check("exact public15 caller names",JSON.stringify(pub.binders.map(b=>b.name))===JSON.stringify(names)&&B.new_arity===15);
  pub.binders.forEach((b,n)=>{check("original caller "+b.name,same(b.type,types[n]));E[b.name]=b.type;});
  check("exact current-column conclusion",same(pub.result,"17≤u i"));
  check("build input public type literal",pub.header.slice(pub.header.indexOf(pub.name)+pub.name.length).trim()===B.new_public);
  check("no extra positive index R nongrowth guard or later map",!/\bGuard\b|\bnextColumns r\b|\bcarry r L\b|0\s*<\s*i|i\s*\+\s*1\s*<\s*L/.test(pub.header));
  check("no reflected namespace alias dependency",!/\bbackCarry\b/.test(clean(src)));
  const aud=decl(audit.replace(/^example\b/m,"theorem imported_audit"),"imported_audit");
  check("complete imported audit header",same(aud.header.slice(aud.header.indexOf(aud.name)+aud.name.length),pub.header.slice(pub.header.indexOf(pub.name)+pub.name.length)));
  const aq="P196.Direct196Nongrowth.NongrowingZeroOneReflectedTripleMinimum."+pub.name;
  const ar=call("full15 imported audit",aud.body,aq,pub,names,types);
  check("audit exact result",same(ar,aud.result));
  check("fully qualified imported axiom query",audit.includes("#print axioms "+aq));
  check("source axiom query",src.includes("#print axioms "+pub.name));
  const adm=decl(foundation,"Admissible");
  check("resolved Admissible exact five fields",same(adm.body,"0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧ (∀ i, i < L → q i = q (L - 1 - i)) ∧ (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
  for(const[q,h]of[["u","hu"],["v","hv"],["r","hr"]])E[h]=inst(adm.body,{L:"L",q});
  const cb=decl(foundation,"carry_bounded");
  check("Foundation bound original quantified continuation",same(cb.result,"∀ i, i≤L → carry q i≤1"));
  const cbFull={...cb,binders:[...cb.binders,{name:"i",type:"Nat"},{name:"hi",type:"i≤L"}],result:"carry q i≤1"};
  const index="L-1-i";
  check("all three bounds use literal reflected-after index",pub.body.match(/\(L - 1 - i\) \(by omega\)/g)?.length===3);
  certificates.push({label:"three literal reflected-after index bounds",kind:"Nat subtraction monotonicity",goal:"L-1-i≤L",derivation:["Nat.sub_le (L-1) i: L-1-i≤L-1","Nat.sub_le L 1: L-1≤L","Nat.le_trans"],conditions:[],applications:3,ok:true});
  for(const[n,q,h,b]of[[0,"u","hu","ha"],[1,"v","hv","hb"],[2,"r","hr","hc"]]){
   E[b]=call("Foundation carry bound "+q,pub.body,"carry_bounded",cbFull,[q,"L",h+".2.2.1","(L - 1 - i)","(by omega)"],["Nat → Nat","Nat",ref(h+".2.2.1"),"Nat",index+"≤L"],n);
  }
  const tr=decl(foundation,"folded_carry_transition"),em=decl(foundation,"folded_emission_no_overflow");
  check("exact five-argument transition contract",tr.binders.length===5&&same(tr.result,"carry q (i+1)=(q i+carry q i)/10 ∧ carry q (L-i)=(q i+carry q (L-1-i))/10"));
  check("exact six-argument nongrowing emission contract",em.binders.length===6&&same(em.result,"nextColumns q L i=(q i+carry q i)%10+(q i+carry q (L-1-i))%10"));
  for(const[n,q,h,key]of[[0,"u","hu","hUCarry"],[1,"v","hv","hVCarry"],[2,"r","hr","hRCarry"]]){
   const out=call("Foundation reflected transition "+q,pub.body,"folded_carry_transition",tr,[q,"L","i","hi",h+".2.2.2.1"],["Nat → Nat","Nat","Nat",E.hi,ref(h+".2.2.2.1")],n);
   E[key]=X.project(out,[2]);projections.push({reference:"folded_carry_transition "+q+".2",type:E[key]});
   check("source selects reflected transition "+q,pub.body.includes("(folded_carry_transition "+q+" L i hi "+h+".2.2.2.1).2"));
  }
  for(const[n,q,h,clock,key]of[[0,"u","hu","hUNg","hUEmit"],[1,"v","hv","hVNg","hVEmit"]]){
   E[key]=call("Foundation nongrowing emission "+q,pub.body,"folded_emission_no_overflow",em,[q,"L","i","hi",h+".2.2.2.1",clock],["Nat → Nat","Nat","Nat",E.hi,ref(h+".2.2.2.1"),E[clock]],n);
  }
  for(const line of["rw [hUV, hLow.1, Nat.add_zero] at hUEmit","rw [hVR, hLow.2] at hVEmit","rw [hReflected.1] at hUCarry","rw [hReflected.2.1] at hVCarry","rw [hReflected.2.2] at hRCarry"])check("literal source rewrite "+line,pub.body.includes(line));
  E.hUEmit=rewrite("U same map and lower zero",E.hUEmit,["hUV","hLow.1"]);
  E.hVEmit=rewrite("V same map and lower one",E.hVEmit,["hVR","hLow.2"]);
  E.hUCarry=rewrite("U current reflected one",E.hUCarry,["hReflected.1"]);
  E.hVCarry=rewrite("V current reflected one",E.hVCarry,["hReflected.2.1"]);
  E.hRCarry=rewrite("R current reflected one",E.hRCarry,["hReflected.2.2"]);
  for(const key of["hUCarry","hVCarry","hRCarry"]){const t=P.parse(E[key]);check("symmetric quotient equation "+key,t.op==="=");E[key+"Symm"]=P.show({op:"=",a:t.b,b:t.a});}
  const scalarNames=["u","t","r","a","b","c","ha","hb","hc","hu","ht","hr","et","er"];
  const scalarTypes=["Nat","Nat","Nat","Nat","Nat","Nat","a≤1","b≤1","c≤1","(u+a)/10=1","(t+b)/10=1","(r+c)/10=1","t=u%10+(u+a)%10","r=(t+1)%10+(t+b)%10"];
  check("literal scalar14 ordered contract",JSON.stringify(sc.binders.map(b=>b.name))===JSON.stringify(scalarNames));
  sc.binders.forEach((b,n)=>check("scalar contract "+b.name,same(b.type,scalarTypes[n])));
  check("literal scalar conclusion",same(sc.result,"17≤u"));
  const applied=call("literal scalar14 physical application",pub.body,"low01_high111_lower",sc,
   ["(u i)","(v i)","(r i)","(carry u (L - 1 - i))","(carry v (L - 1 - i))","(carry r (L - 1 - i))","ha","hb","hc","hUCarry.symm","hVCarry.symm","hRCarry.symm","hUEmit","hVEmit"],
   ["Nat","Nat","Nat","Nat","Nat","Nat",E.ha,E.hb,E.hc,E.hUCarrySymm,E.hVCarrySymm,E.hRCarrySymm,E.hUEmit,E.hVEmit]);
  check("scalar application concludes original public result",same(applied,pub.result));
  check("new physical body only three arithmetic index leaves",(pub.body.match(/\bomega\b/g)||[]).length===3);
  check("all 71 applied argument bindings",calls.length===71&&calls.every(c=>c.ok));
  findings.push(
   {scope:"API",finding:"All fifteen original callers preserve the SAME three admissible rows, physical index, two nongrowing clocks and two current maps."},
   {scope:"API",finding:"The exact low0/1 and reflected1/1/1 inlet concludes17≤u(i), with no positive-index, third nongrowth, R lower carry, guard or actual-history premise."},
   {scope:"reuse",finding:"The complete private14 declaration and proof are literal donor bytes, excluding the following documentation comment; its mathematics is reused without execution."},
   {scope:"Foundation",finding:"Admissible resolves to the original five-field definition. Bounds use .2.2.1 and reflection symmetry uses .2.2.2.1 for all three actual rows."},
   {scope:"Foundation",finding:"All three bit bounds apply at L−1−i. Nat subtraction supplies each required index≤L even at i=0."},
   {scope:"Foundation",finding:"All three reflected quotient equations are the .2 projections of the five-argument transition theorem at the SAME i and L."},
   {scope:"Foundation",finding:"Both six-argument emission equations use their respective nongrowing clock and SAME physical maps."},
   {scope:"transport",finding:"Rewriting the two low carries produces the exact mod10 emissions required by the unchanged private14 contract."},
   {scope:"transport",finding:"The three current reflected equations are rewritten at L−i and reversed explicitly; the following bits remain at L−1−i."},
   {scope:"audit",finding:"The imported example retains the complete public15 type and all fifteen application operands; source and imported axiom queries name the public endpoint."},
   {scope:"history",finding:"The unbuilt hr projection typo and both author inspection errors remain recorded; selected source and audit are unchanged."},
   {scope:"status",finding:"The donor's existing three successful native stages are scoped only to its original module. This adapter has source/API review only, with no native credit or replay."}
  );
  return ret("PASS_SOURCE_ONLY_UNCOMPILED");
 }catch(e){return ret("FAIL",String(e?.stack||e));}
}
