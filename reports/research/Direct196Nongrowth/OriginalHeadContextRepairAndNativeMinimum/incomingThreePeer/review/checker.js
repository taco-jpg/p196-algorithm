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
function reviewIncoming17Unit(I){
 const checks=[],calls=[],projections=[],certificates=[],findings=[],endpoints=[];
 const check=(label,ok,detail)=>{checks.push({label,ok:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(label);};
 const eqPin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const clean=s=>{let out="",depth=0;for(let n=0;n<s.length;){if(s.slice(n,n+2)==="/-"){depth++;n+=2;}else if(depth&&s.slice(n,n+2)==="-/"){depth--;n+=2;}else if(depth)n++;else if(s.slice(n,n+2)==="--"){while(n<s.length&&s[n]!=="\n")n++;}else out+=s[n++];}if(depth)throw Error("comment depth");return out;};
 function norm(s){s=X.strip(clean(s)).replace(/\bLychrel196\.(orbit|step)\b/g,"$1").replace(/\bDecimalPrefixObstruction\.Prefix\b/g,"Prefix");const m=/^∀\s*([A-Za-z_]\w*)\s*,([\s\S]*)$/.exec(s);if(m)return"forall:"+norm(X.subst(m[2],{[m[1]]:"_qidx"}));try{return P.key(P.parse(s));}catch{return s.replace(/\s+/g,"");}}
 const same=(a,b)=>norm(a)===norm(b);
 function decl(raw,name){
  const s=clean(raw),m=new RegExp("^(?:private\\s+)?(?:theorem|def)\\s+"+name+"\\b","m").exec(s);if(!m)throw Error("missing declaration "+name);
  const t=s.slice(m.index),next=/\n(?:private\s+)?(?:theorem|def|abbrev|structure|namespace|end|instance|#print)\b/.exec(t),block=t.slice(0,next?next.index:t.length).trim(),eq=block.indexOf(":="),header=block.slice(0,eq),binders=H.binders(header,name);let dp=0,colon=-1;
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

 function parts(s,op){try{const[a,b]=X.split(s,op);return [...parts(a,op),...parts(b,op)];}catch(e){if(!String(e).includes("Missing top-level"))throw e;return[X.strip(s)];}}
 function bare(raw,name){const m=new RegExp("^(?:private\\s+)?(?:theorem|def)\\s+"+name+"\\b","m").exec(raw);if(!m)throw Error("bare "+name);const t=raw.slice(m.index),n=/\n(?=\/--|\/-!|(?:private\s+)?(?:theorem|def|abbrev|structure|namespace|end|instance)\b|#print\b)/.exec(t);return t.slice(0,n?n.index:t.length).trimEnd();}
 function ret(status,error){return{schema:"p196-review387-incoming17-three-exclusion-report-v1",status,reviewer:387,selected:Object.fromEntries(["generic","genericAudit","actual","actualAudit","root","rootAudit"].map(k=>[k,I.files[k].pin])),counts:{checks:checks.length,passed:checks.filter(c=>c.ok).length,typed_arguments:calls.length,projections:projections.length,certificates:certificates.length,findings:findings.length},checks,calls,projections,certificates,findings,endpoints,scope:I.scope,qualifications:I.qualifications,source_edits:0,audit_edits:0,donor_proof_replay:0,old_support_enumeration:0,old_suite_replay:0,author_replay:0,native:0,host:0,activation:0,...(error?{error}:{}),qualification:"Only new source/API applications, width reasoning, two new affine upper-bound helpers and the new conditional composition are reviewed. Prior incoming helpers, canonical agreement, minimum15 and support classification are reused without execution. All inherited native/context qualifications remain."};}
 try{
  for(const[k,f]of Object.entries(I.files))check("whole input "+k,eqPin(U.pin(f.raw),f.pin));
  const F=I.files,G=F.generic.raw,A=F.actual.raw,R=F.root.raw,FD=F.foundation.raw,D=F.donor.raw,PR=F.canonicalDonor.raw,OS=F.outerSupport.raw,SS=F.scalarSupport.raw;
  check("exact Foundation context",F.foundation.pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  for(const[k,p]of Object.entries(I.selected))check("immutable selected "+k,F[k].pin.git_blob===p);
  for(const[k,s]of[["generic",G],["actual",A],["root",R]]){check(k+" required namespaces",s.includes("open Lychrel196 DecimalDigits FoldedDecimal"));check(k+" no holes or native tactics",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(clean(s)));}
  check("generic sole Foundation import",JSON.stringify([...G.matchAll(/^import (\S+)/gm)].map(m=>m[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
  check("actual sole generic import",JSON.stringify([...A.matchAll(/^import (\S+)/gm)].map(m=>m[1]))===JSON.stringify(["P196.Direct196Nongrowth.IncomingOneSevenThirdBound"]));
  check("Root exact three imports",JSON.stringify([...R.matchAll(/^import (\S+)/gm)].map(m=>m[1]))===JSON.stringify(["P196.Direct196Nongrowth.K3NotNineSixteenExclusion","P196.Direct196Nongrowth.NongrowingZeroOneReflectedTripleMinimum","P196.Direct196Nongrowth.ActualIncomingOneSevenThirdBound"]));
  const reused=["no_overflow_outer_ge_two","ordinary_window","reflected_window","outer_one_forces_ten","second_seven_profiles"];
  for(const n of reused)check("literal prior incoming helper "+n,bare(G,n)===bare(D,n));
  check("literal private canonical agreement",bare(A,"canonical_columns_agree").replace(/^private /,"")===bare(PR,"canonical_columns_agree"));
  check("generic exactly five reused plus two new scalar helpers",JSON.stringify([...clean(G).matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]))===JSON.stringify([...reused,"third_after_six","third_after_fifteen"]));
  const adm=decl(FD,"Admissible");
  check("resolved finite Admissible",same(adm.body,"0<L ∧ 0<q 0 ∧ (∀ i, i<L → q i≤18) ∧ (∀ i, i<L → q i=q (L-1-i)) ∧ (∀ i, i<L → i=L-1-i → q i%2=0)"));
  const cb0=decl(FD,"carry_bounded"),cb={...cb0,binders:[...cb0.binders,{name:"i",type:"Nat"},{name:"hi",type:"i≤L"}],result:"carry q i≤1"};
  check("carry bound continuation retained",same(cb0.result,"∀ i, i≤L → carry q i≤1"));
  const ng=decl(G,"no_overflow_outer_ge_two"),ord=decl(G,"ordinary_window"),refl=decl(G,"reflected_window"),outer=decl(G,"outer_one_forces_ten"),second=decl(G,"second_seven_profiles"),six=decl(G,"third_after_six"),fif=decl(G,"third_after_fifteen"),gp=decl(G,"incoming_one_seven_third_bound"),interior=decl(FD,"next_column_overflow_interior");
  check("generic full5 ordered callers",JSON.stringify(gp.binders.map(b=>b.name))===JSON.stringify(["p","N","hp","hN","hPrefix"]));
  const gtypes=["Nat → Nat","Nat","Admissible N p","2≤N","nextColumns p N 0=1 ∧ nextColumns p N 1=7"];
  gp.binders.forEach((b,n)=>check("generic caller "+b.name,same(b.type,gtypes[n])));
  check("generic current third bound only",same(gp.result,"nextColumns p N 2≤16"));
  for(const d of[six,fif]){check(d.name+" full7 contract",d.binders.length===7);check(d.name+" one affine proof",d.body==="by\n  omega");}
  const st=["Nat","Nat","Nat","Nat","b≤1","z≤10*n+9","o+10*n=z+6+b"],ft=[...st.slice(0,6),"o+10*(n+1)=z+15+b"];
  six.binders.forEach((b,n)=>check("six scalar contract "+b.name,same(b.type,st[n])));
  fif.binders.forEach((b,n)=>check("fifteen scalar contract "+b.name,same(b.type,ft[n])));
  check("six scalar conclusion",same(six.result,"o≤16"));check("fifteen scalar conclusion",same(fif.result,"o≤15"));
  cert("new six affine upper bound",{hb:"b≤1",hz:"z≤10*n+9",he:"o+10*n=z+6+b"},"o≤16",[{fact:"he",mult:-1},{fact:"hz"},{fact:"hb"}]);
  cert("new fifteen affine upper bound",{hb:"b≤1",hz:"z≤10*n+9",he:"o+10*(n+1)=z+15+b"},"o≤15",[{fact:"he",mult:-1},{fact:"hz"},{fact:"hb"}]);
  const GE=setEnv(gp);GE.hp=inst(adm.body,{q:"p",L:"N"});GE.h0=ref(GE,"hPrefix.1");GE.h1=ref(GE,"hPrefix.2");
  GE.hGrowBit=call("generic growing bit",gp.body,"carry_bounded",cb,["p","N","hp.2.2.1","N","(Nat.le_refl N)"],["Nat → Nat","Nat",ref(GE,"hp.2.2.1"),"Nat","N≤N"],0);
  const noGrowOut=call("generic excludes zero clock",gp.body,"no_overflow_outer_ge_two",ng,["p","N","hp","hZero"],["Nat → Nat","Nat","Admissible N p","carry p N=0"]);
  check("zero clock outer lower",same(noGrowOut,"2≤nextColumns p N 0"));
  cert("zero clock incompatible with outer one",{lo:"2≤x",eq:"x=1"},"1≤0",[{fact:"lo"},{fact:"eq",mult:-1}]);
  check("source split on exact zero clock",gp.body.includes("by_cases hZero : carry p N=0"));
  bit("growth upper bound binary",GE.hGrowBit,"carry p N");GE.hGrow="carry p N=1";
  certificates.push({label:"nonzero growing bit",kind:"Nat binary exclusion",premises:[GE.hGrowBit,"carry p N≠0"],result:GE.hGrow,ok:true});
  GE.hOuter=call("generic overflow outer equation",gp.body,"next_column_overflow_outer",decl(FD,"next_column_overflow_outer"),["p","N","hp.1","hGrow"],["Nat → Nat","Nat",ref(GE,"hp.1"),GE.hGrow]);
  const coeff={name:"admissible_coefficient_bound",binders:[{name:"i",type:"Nat"},{name:"hi",type:"i<N"}],result:"p i≤18"};
  GE.hP0Bound=call("same admissible coefficient zero",gp.body,"have hP0Bound : p 0≤18 := hp.2.2.1",coeff,["0","(by omega)"],["Nat","0<N"]);
  GE.hP1Bound=call("same admissible coefficient one",gp.body,"have hP1Bound : p 1≤18 := hp.2.2.1",coeff,["1","(by omega)"],["Nat","1<N"]);
  idx("coefficient0 room","0<N",{N:"2+s"},"2≤N");
  idx("coefficient1 room","1<N",{N:"2+s"},"2≤N");
  for(const[n,index,key,arg]of[[1,"1","hLow1Bit","(by omega)"],[2,"2","hLow2Bit","(by omega)"],[3,"N-1","hRef1Bit","(Nat.sub_le _ _)"],[4,"N-2","hRef2Bit","(Nat.sub_le _ _)"]]){
   GE[key]=call("generic carry bound "+key,gp.body,"carry_bounded",cb,["p","N","hp.2.2.1",index==="1"||index==="2"?index:"("+index+")",arg],["Nat → Nat","Nat",ref(GE,"hp.2.2.1"),"Nat",index+"≤N"],n);
  }
  idx("low1 room","1≤N",{N:"2+s"},"2≤N");idx("low2 room","2≤N",{N:"2+s"},"2≤N");
  certificates.push({label:"both reflected bit indices in range",kind:"Nat.sub_le",goals:["N-1≤N","N-2≤N"],ok:true});
  const outerEq=mapEq(GE.hOuter,[GE.h0]);
  const outerResult=call("existing outer-ten profile",gp.body,"outer_one_forces_ten",outer,["(p 0)","(carry p 1)","hp.2.1","hP0Bound","hLow1Bit","(by simpa only [h0] using hOuter)"],["Nat","Nat",ref(GE,"hp.2.1"),GE.hP0Bound,GE.hLow1Bit,outerEq]);
  GE.hP0=X.project(outerResult,[1]);GE.hLow1=X.project(outerResult,[2]);
  const ord1=call("ordinary window at1",gp.body,"ordinary_window",ord,["p","1"],["Nat → Nat","Nat"],0);
  GE.hOrd1=mapEq(ord1,[GE.hLow1]);
  const ref1=call("reflected window at1",gp.body,"reflected_window",refl,["p","N","1","hp.2.2.2.1","(by omega)"],["Nat → Nat","Nat","Nat",ref(GE,"hp.2.2.2.1"),"1<N"]);
  idx("reflected1 predecessor index","N-1-1=N-2",{N:"2+s"},"2≤N");
  GE.hRef1=mapEq(ref1,["N-1-1=N-2"]);
  idx("first interior reflected predecessor","N-1+1=N",{N:"2+s"},"2≤N");
  const eq1=call("growing interior at1",gp.body,"next_column_overflow_interior",interior,["p","N","1","(by omega)","(by omega)","hp.2.2.2.1","hGrow"],["Nat → Nat","Nat","Nat","0<1","1<N",ref(GE,"hp.2.2.2.1"),GE.hGrow],0);
  GE.hEq1=mapEq(eq1,[GE.h1,GE.hP0,GE.hLow1,"N-1+1=N",GE.hGrow]);
  check("first interior exact normalized equation",same(GE.hEq1,"7+10*(carry p 2+1)=p 1+10+1+carry p (N-1)"));
  GE.hSecond=call("existing two second-column profiles",gp.body,"second_seven_profiles",second,["(p 1)","(carry p 2)","(carry p (N-1))","(carry p (N-2))","hP1Bound","hLow2Bit","hRef1Bit","hRef2Bit","hOrd1","hRef1","hEq1"],["Nat","Nat","Nat","Nat",GE.hP1Bound,GE.hLow2Bit,GE.hRef1Bit,GE.hRef2Bit,GE.hOrd1,GE.hRef1,GE.hEq1]);
  const branches=parts(GE.hSecond,"∨");check("exact six or fifteen alternatives",branches.length===2&&same(branches[0],"p 1=6 ∧ carry p 2=0 ∧ carry p (N-1)=0")&&same(branches[1],"p 1=15 ∧ carry p 2=1 ∧ carry p (N-1)=1"));
  const symmetry={name:"admissible_symmetry",binders:[{name:"j",type:"Nat"},{name:"hi",type:"j<N"}],result:"p j=p (N-1-j)"};
  const sym=call("same two-column symmetry",gp.body,"have hSym := hp.2.2.2.1",symmetry,["0","hp.1"],["Nat",ref(GE,"hp.1")]);
  idx("width2 reflection index","N-1-0=1",{N:"2"},"temporary N=2");
  check("width2 forces exact p0=p1",same(mapEq(sym,["N-1-0=1"]),"p 0=p 1"));
  cert("width2 six alternative contradiction",{p0:"x=10",sym:"x=y",p1:"y=6"},"4≤0",[{fact:"p0"},{fact:"sym",mult:-1},{fact:"p1",mult:-1}]);
  cert("width2 fifteen alternative contradiction",{p0:"x=10",sym:"x=y",p1:"y=15"},"5≤0",[{fact:"p0",mult:-1},{fact:"sym"},{fact:"p1"}]);
  check("generic width3 is derived inside proof",gp.body.includes("have hN3 : 3≤N := by")&&gp.body.includes("by_cases hTwo : N=2")&&gp.body.includes("rcases hSecond with hSix | hFifteen <;> omega"));
  certificates.push({label:"internal predecessor width at least3",kind:"Nat interval exclusion",premises:["2≤N","N≠2"],result:"3≤N",ok:true});
  idx("third interior room","2<N",{N:"3+s"},"derived3≤N");
  idx("third interior reflected predecessor","N-2+1=N-1",{N:"3+s"},"derived3≤N");
  const ord2=call("ordinary third window",gp.body,"ordinary_window",ord,["p","2"],["Nat → Nat","Nat"],1);
  GE.hOrd2=X.project(ord2,[2]);projections.push({reference:"ordinary_window p 2 .2",type:GE.hOrd2});
  const eq2=call("growing interior at2",gp.body,"next_column_overflow_interior",interior,["p","N","2","(by omega)","(by omega)","hp.2.2.2.1","hGrow"],["Nat → Nat","Nat","Nat","0<2","2<N",ref(GE,"hp.2.2.2.1"),GE.hGrow],1);
  GE.hEq2=mapEq(eq2,["N-2+1=N-1"]);
  const eq2Target="nextColumns p N 2+10*(carry p 3+carry p (N-1))=(p 2+carry p 2)+p 1+carry p (N-2)";
  const ordered=v=>JSON.stringify(Object.entries(v).sort(([a],[b])=>a.localeCompare(b)));
  const eq2ActualAst=P.parse(GE.hEq2),eq2TargetAst=P.parse(eq2Target);
  check("third exact additive normalization",eq2ActualAst.op==="="&&eq2TargetAst.op==="="&&ordered(L.lin(eq2ActualAst.a))===ordered(L.lin(eq2TargetAst.a))&&ordered(L.lin(eq2ActualAst.b))===ordered(L.lin(eq2TargetAst.b)));
  check("source explicit addition associativity commutativity",gp.body.includes("simpa only [hIndex2,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using"));
  certificates.push({label:"third equation explicit AC normalization",kind:"equal Nat addition polynomials on each equation side",before:GE.hEq2,after:eq2Target,ok:true});
  GE.hEq2=eq2Target;
  const sixEq=mapEq(GE.hEq2,[X.project(branches[0],[1]),X.project(branches[0],[2,2])]);
  const sixOut=call("new six bound application",gp.body,"third_after_six",six,["(nextColumns p N 2)","(carry p 3)","(p 2+carry p 2)","(carry p (N-2))","hRef2Bit","hOrd2","(by simpa only [hSix.1,hSix.2.2,Nat.add_zero] using hEq2)"],["Nat","Nat","Nat","Nat",GE.hRef2Bit,GE.hOrd2,sixEq]);
  const fifEq=mapEq(GE.hEq2,[X.project(branches[1],[1]),X.project(branches[1],[2,2])]);
  const fifOut=call("new fifteen bound application",gp.body,"third_after_fifteen",fif,["(nextColumns p N 2)","(carry p 3)","(p 2+carry p 2)","(carry p (N-2))","hRef2Bit","hOrd2","(by simpa only [hFifteen.1,hFifteen.2.2] using hEq2)"],["Nat","Nat","Nat","Nat",GE.hRef2Bit,GE.hOrd2,fifEq]);
  check("six output is public bound",same(sixOut,gp.result));
  check("fifteen output is stronger",same(fifOut,"nextColumns p N 2≤15"));
  cert("fifteen-to-sixteen weakening",{bound:"o≤15"},"o≤16",[{fact:"bound"},{constant:1}]);
  check("source explicit weakening",gp.body.includes("exact Nat.le_trans hBound (by decide : (15 : Nat)≤16)"));
  endpoints.push({name:gp.name,arity:5,status:"PASS_SOURCE_ONLY_UNCOMPILED",internal_width:"3≤N derived from original2≤N and SAME prefix",new_affine_helpers:2});

  const pos=decl(A,"positive_step_one_seven_third_bound"),act=decl(A,"actual196_one_seven_third_bound"),width4=decl(A,"one_seven_width_ge_four"),agree=decl(A,"canonical_columns_agree"),can=decl(FD,"canonical_admissible"),an=decl(FD,"admissible_next"),rep=decl(FD,"representation_next"),width=decl(FD,"numeric196_width_bounds");
  check("actual positive full6 names",JSON.stringify(pos.binders.map(b=>b.name))===JSON.stringify(["n","hn","d","L","hd","hPrefix"]));
  check("actual numeric full5 names",JSON.stringify(act.binders.map(b=>b.name))===JSON.stringify(["t","d","L","hd","hPrefix"]));
  check("actual positive canonical",same(pos.binders[4].type,"Canonical (step n) d L"));
  check("actual numeric canonical",same(act.binders[3].type,"Canonical (orbit 196 t) d L"));
  const literalPrefix="3≤L ∧ columnSum d L 0=1 ∧ columnSum d L 1=7";
  check("both actual domains literal two-column conjunction",same(pos.binders[5].type,literalPrefix)&&same(act.binders[4].type,literalPrefix));
  check("both actual conclusions third≤16",[pos,act].every(d=>same(d.result,"columnSum d L 2≤16")));
  check("new center-width full4",width4.binders.length===4&&same(width4.binders[3].type,"3≤L ∧ q 0=1 ∧ q 1=7")&&same(width4.result,"4≤L"));
  const WE=setEnv(width4);WE.hq=inst(adm.body,{q:"q",L:"L"});
  check("center uses exact fifth Admissible field",same(ref(WE,"hq.2.2.2.2"),"∀ i, i<L → i=L-1-i → q i%2=0"));
  const center={name:"admissible_center_even",binders:[{name:"i",type:"Nat"},{name:"hi",type:"i<L"},{name:"hcenter",type:"i=L-1-i"}],result:"q i%2=0"};
  const even=call("width3 central parity",width4.body,"hq.2.2.2.2",center,["1","(by omega)","hCenter"],["Nat","1<L","1=L-1-1"]);
  idx("width3 center identity","1=L-1-1",{L:"3"},"temporary L3");
  idx("width3 center room","1<L",{L:"3"},"temporary L3");
  const evenSeven=mapEq(even,["q 1=7"]);
  check("odd middle coefficient contradicts width3",same(evenSeven,"1=0")&&width4.body.includes("rw [hPrefix.2.2] at hEven"));
  certificates.push({label:"actual output width at least4",kind:"Nat interval exclusion plus closed parity",premises:["3≤L","L=3 implies7%2=0","7%2=1"],result:"4≤L",ok:true});
  const canonical=call("positive predecessor existence",pos.body,"canonical_exists",decl(FD,"canonical_exists"),["n","hn"],["Nat","0<n"]);
  check("positive canonical predecessor",same(canonical,"∃ d L, Canonical n d L"));
  call("positive predecessor admissibility",pos.body,"NormalizationBridge.canonical_admissible",can,["n","e","N","he"],["Nat","Nat → Nat","Nat","Canonical n e N"]);
  check("positive predecessor p exact column sum",pos.body.includes("let p : Nat → Nat := columnSum e N"));
  const repOut=call("positive predecessor representation",pos.body,"representation_next",rep,["n","e","p","N","he","(fun _ _ => rfl)"],["Nat","Nat → Nat","Nat → Nat","Nat","Canonical n e N","∀ i, i<N → columnSum e N i=p i"]);
  check("representation keeps bounded actual next width",same(repOut,"∃ e, Canonical (step n) e (nextWidth p N) ∧ ∀ i, i<nextWidth p N → columnSum e (nextWidth p N) i=nextColumns p N i"));
  const agreeOut=call("positive same canonical column alignment",pos.body,"canonical_columns_agree",agree,["(step n)","a","d","(nextWidth p N)","L","ha","hd"],["Nat","Nat → Nat","Nat → Nat","Nat","Nat","Canonical (step n) a (nextWidth p N)","Canonical (step n) d L"],0);
  check("positive width equality",same(X.project(agreeOut,[1]),"nextWidth p N=L"));
  cert("positive output width3",{same:"nextWidth p N=L",width:"3≤L"},"3≤nextWidth p N",[{fact:"same"},{fact:"width"}]);
  check("nextWidth exact two cases",same(decl(FD,"nextWidth").body,"if carry q L=0 then L else L+1"));
  cert("outputwidth3 nongrowing input2",{width:"3≤N"},"2≤N",[{fact:"width"},{constant:1}]);
  cert("outputwidth3 growing input2",{width:"3≤N+1"},"2≤N",[{fact:"width"}]);
  check("input width2 derived only by nextWidth split",pos.body.includes("unfold nextWidth at hOutputWidth\n    split at hOutputWidth <;> omega"));
  check("canonical alignment remains bounded",same(X.project(agreeOut,[2]),"∀ i, i<nextWidth p N → columnSum a (nextWidth p N) i=columnSum d L i"));
  check("positive local same map transitivity",pos.body.includes("(hRep j hj).symm.trans (hColumns j hj)"));
  const align={name:"bounded_representation",binders:[{name:"j",type:"Nat"},{name:"hj",type:"j<nextWidth p N"}],result:"columnSum a (nextWidth p N) j=nextColumns p N j"};
  const align2={name:"bounded_canonical_alignment",binders:align.binders,result:"columnSum a (nextWidth p N) j=columnSum d L j"};
  const left=call("same map representation operand",pos.body,"hRep",align,["j","hj"],["Nat","j<nextWidth p N"],1);
  const right=call("same map canonical operand",pos.body,"hColumns",align2,["j","hj"],["Nat","j<nextWidth p N"],1);
  check("same map has common canonical middle",same(left,"columnSum a (nextWidth p N) j=nextColumns p N j")&&same(right,"columnSum a (nextWidth p N) j=columnSum d L j"));
  const sameMap={name:"hSame",binders:[{name:"j",type:"Nat"},{name:"hj",type:"j<nextWidth p N"}],result:"nextColumns p N j=columnSum d L j"};
  for(const[n,j]of[[0,0],[1,1],[2,2]]){
   call("same actual output index"+j,pos.body,"hSame",sameMap,[String(j),"(by omega)"],["Nat",j+"<nextWidth p N"],n+1);
   cert("output room at"+j,{width:"3≤nextWidth p N"},j+"<nextWidth p N",[{fact:"width"},{constant:2-j}]);
  }
  check("prefix equality orientations",pos.body.includes("(hSame 0 (by omega)).trans hPrefix.2.1")&&pos.body.includes("(hSame 1 (by omega)).trans hPrefix.2.2"));
  const incomingOut=call("positive generic full5",pos.body,"IncomingOneSevenThirdBound.incoming_one_seven_third_bound",gp,["p","N","hp","hN","hOutputPrefix"],["Nat → Nat","Nat","Admissible N p","2≤N","nextColumns p N 0=1 ∧ nextColumns p N 1=7"]);
  check("positive returned bound uses exact same output2",same(incomingOut,"nextColumns p N 2≤16")&&pos.body.includes("rw [← hSame 2 (by omega)]\n  exact hBound"));
  call("zero-time same admissibility",act.body,"NormalizationBridge.canonical_admissible",can,["(orbit 196 0)","d","L","hd"],["Nat","Nat → Nat","Nat","Canonical (orbit 196 0) d L"]);
  call("zero-time output width4",act.body,"one_seven_width_ge_four",width4,["(columnSum d L)","L","hAdmissible","hPrefix"],["Nat → Nat","Nat","Admissible L (columnSum d L)",literalPrefix]);
  const zeroWidth=call("zero-time inherited numeric width",act.body,"DecimalWidthGrowth.numeric196_width_bounds",width,["0"],["Nat"]);
  check("exact zero-time upper width",same(zeroWidth,"∃ e W, Canonical (orbit 196 0) e W ∧ 0+11≤4*W ∧ 2*W≤0+7"));
  call("zero-time canonical width alignment",act.body,"canonical_columns_agree",agree,["(orbit 196 0)","d","e","L","W","hd","he"],["Nat","Nat → Nat","Nat → Nat","Nat","Nat","Canonical (orbit 196 0) d L","Canonical (orbit 196 0) e W"]);
  cert("zero-time contradiction",{lower:"4≤L",same:"L=W",upper:"2*W≤7"},"1≤0",[{fact:"lower",mult:2},{fact:"same",mult:-2},{fact:"upper"}]);
  call("numeric positive predecessor",act.body,"orbit_positive",decl(FD,"orbit_positive"),["196","(by decide)","k"],["Nat","0<196","Nat"]);
  check("orbit successor is the same step",clean(FD).includes("| k + 1 => step (orbit n k)"));
  call("numeric successor full6",act.body,"positive_step_one_seven_third_bound",pos,["(orbit 196 k)","(orbit_positive 196 (by decide) k)","d","L","hd","hPrefix"],["Nat","0<orbit 196 k","Nat → Nat","Nat","Canonical (step (orbit 196 k)) d L",literalPrefix]);
  check("actual covers zero and successor without extra time premise",act.body.includes("cases t with")&&act.binders.length===5);
  endpoints.push({name:pos.name,arity:6,status:"PASS_SOURCE_ONLY_UNCOMPILED",predecessor_and_width_derived:true},{name:act.name,arity:5,status:"PASS_SOURCE_ONLY_UNCOMPILED",zero_and_successor_covered:true});

  const projection=decl(R,"support_three_projection"),lower=decl(R,"three_nongrowing_eleven_three_lower"),local=decl(R,"actual_three_nongrowing_eleven_ne_three"),glob=decl(R,"global_not_nine_three_zero_ne_three"),retained=decl(R,"RetainedEarlierFifteen"),old=decl(F.parent.raw,"global_not_nine_three_zero_fifteen"),minimum=decl(F.minimum.raw,"nongrowing_zero_one_reflected_triple_minimum");
  check("minimum exact prior reviewed source",F.minimum.pin.git_blob==="9147b0a2adc94cd7e965fb7c857c6bbd8fc9e4f7"&&JSON.parse(F.minimumBinding.raw).checks===185);
  check("same closed parent source",F.parent.pin.git_blob==="d36af1f4547e8e8ebc3119ae011443a30b433e1d");
  const support=decl(SS,"Support"),data=decl(SS,"ScalarData"),emit=decl(SS,"emit"),allowed=decl(SS,"Allowed"),iff=decl(SS,"scalar_support_iff"),chain=decl(OS,"outer_chain"),secondData=decl(OS,"second_column_data");
  check("new support projection full9",projection.binders.length===9&&same(projection.binders[7].type,"Support a b c z h k j")&&same(projection.binders[8].type,"z=3"));
  check("new support projection unfolds only existing Support",projection.body==="by\n  unfold Support at hs\n  omega");
  const supportRows=parts(support.body,"∨"),matching=[];
  check("retained explicit Support alternatives",supportRows.length===12);
  for(let n=0;n<supportRows.length;n++){
   const row=parts(supportRows[n],"∧");check("Support row"+n+" exact seven coordinates",row.length===7);
   const z=P.parse(row[3]);check("Support row"+n+" output coordinate",z.op==="="&&z.a.v==="z"&&Number.isInteger(z.b.n));
   if(z.b.n===3){matching.push(n);check("matching Support row exact projected result",same([row[0],row[1],row[2],row[4],row[5],row[6]].join(" ∧ "),projection.result));}
   else certificates.push({label:"Support row"+n+" incompatible with z3",kind:"closed numeral distinction",premises:[row[3],"z=3"],distinct:[z.b.n,3],ok:z.b.n!==3});
  }
  check("exact single existing z3 branch",matching.length===1&&matching[0]===4);
  certificates.push({label:"Support implication projection",kind:"finite disjunction elimination on an existing explicit proposition",existing_alternatives:12,selected:4,result:projection.result,classification_or_enumeration_replayed:false,ok:true});
  check("existing emit exact definition",same(emit.body,"x%10+(x+incoming)%10"));
  const allowedValues=/z\s*∈\s*\[([^\]]*)\]/.exec(allowed.body)?.[1].split(",").map(s=>Number(s.trim()));
  check("Allowed includes the actual3 numeral",Array.isArray(allowedValues)&&allowedValues.includes(3));
  check("private physical lower original9",JSON.stringify(lower.binders.map(b=>b.name))===JSON.stringify(["u","L","hu","hL","hUNg","hVNg","hRNg","hG0","hG1"])&&same(lower.result,"u 0=1 ∧ u 1=7 ∧ 17≤u 2"));
  const LE=setEnv(lower);
  const dT=decl(OS,"T"),dR=decl(OS,"R"),dQ=decl(OS,"Q");
  check("same T definition",same(dT.body,"nextColumns U L"));
  check("same R definition",same(dR.body,"nextColumns (T U L) L"));
  check("same Q definition",same(dQ.body,"nextColumns (R U L) L"));
  const vOut=call("lower same V admissibility",lower.body,"NormalizationBridge.admissible_next",an,["u","L","hu"],["Nat → Nat","Nat","Admissible L u"],0);
  const rOut=call("lower same R admissibility",lower.body,"NormalizationBridge.admissible_next",an,["(T u L)","L","hv"],["Nat → Nat","Nat","Admissible L (T u L)"],1);
  check("V width normalization uses actual first clock",same(vOut,"Admissible (nextWidth u L) (nextColumns u L)")&&lower.body.includes("simpa only [T, nextWidth, hUNg, if_true]"));
  check("R width normalization uses actual second clock",same(rOut,"Admissible (nextWidth (T u L) L) (nextColumns (T u L) L)")&&lower.body.includes("simpa only [R, nextWidth, hVNg, if_true]"));
  const sharedArgs=["u","L","hu","hL","hUNg","hVNg","hRNg","hG0"],sharedTypes=sharedArgs.map(n=>LE[n]);
  const chainOut=call("existing same outer-chain frame",lower.body,"outer_chain",chain,sharedArgs,sharedTypes);
  const outerFields=parts(chainOut,"∧"),outerNames=["hU0","hV0","hR0","hUL1","hVL1","hRL1","hUBack1","hVBack1","hRBack1"];
  check("all nine outer fields destructured",outerFields.length===9&&lower.body.includes("⟨"+outerNames.join(",")+"⟩"));
  outerNames.forEach((n,j)=>{LE[n]=outerFields[j];projections.push({reference:"outer_chain."+n,type:LE[n]});});
  const physicalData=call("existing exact second-column data",lower.body,"second_column_data",secondData,sharedArgs,sharedTypes);
  const physicalFields=parts(physicalData,"∧"),dataNames=["ha","hb","hc","hh","hk","hj","h0","he","h1","hf","h2","hg"];
  check("all twelve physical data fields destructured",physicalFields.length===12&&lower.body.includes("⟨"+dataNames.join(",")+"⟩"));
  dataNames.forEach((n,j)=>{LE[n]=physicalFields[j];projections.push({reference:"second_column_data."+n,type:LE[n]});});
  const scalarArgs=["(u 1)","(T u L 1)","(R u L 1)","(Q u L 1)","(carry u (L - 2))","(carry (T u L) (L - 2))","(carry (R u L) (L - 2))"];
  const scalarMap=Object.fromEntries(data.binders.map((b,n)=>[b.name,scalarArgs[n]]));
  let dataType=inst(data.body,scalarMap);
  for(const[a,b]of[[scalarArgs[0],scalarArgs[4]],[scalarArgs[1],scalarArgs[5]],[scalarArgs[2],scalarArgs[6]]]){
   const t=P.parse(dataType),replacement=P.parse("("+a+")%10+(("+a+")+("+b+"))%10");
   const step=P.rewrite(t,P.parse("emit "+a+" "+b),replacement);check("definitional same emit "+a,step.hits>0);dataType=P.show(step.term);
  }
  const dataFields=parts(dataType,"∧");check("ScalarData exact thirteen fields",dataFields.length===13);
  dataFields.slice(0,12).forEach((s,n)=>check("physical data supplies scalar coordinate"+n,same(s,physicalFields[n])));
  check("last scalar field is same allowed output",same(dataFields[12],"Allowed (Q u L 1)")&&lower.body.includes("⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg,hAllowed⟩"));
  check("actual Allowed3 decision uses hG1",lower.body.includes("rw [hG1]\n    decide"));
  const iffOut=call("existing scalar support interface only",lower.body,"scalar_support_iff",iff,scalarArgs,Array(7).fill("Nat"));
  const [iffLeft,iffRight]=X.split(iffOut,"↔");
  check("support iff has exact same scalar input",same(iffLeft,"ScalarData "+scalarArgs.join(" ")));
  const mp={name:"Iff.mp",binders:[{name:"h",type:iffLeft}],result:iffRight};
  LE.hSupport=call("existing forward implication application",lower.body,".mp",mp,["hScalar"],[iffLeft]);
  const selectedProjection=call("new support3 projection application",lower.body,"support_three_projection",projection,[...scalarArgs,"hSupport","hG1"],[...Array(7).fill("Nat"),LE.hSupport,LE.hG1]);
  const profileFields=parts(selectedProjection,"∧"),profileNames=["hU7","hV15","hR11","hUBack","hVBack","hRBack"];
  check("all six correlated support fields retained",profileFields.length===6&&lower.body.includes("⟨"+profileNames.join(",")+"⟩"));
  profileNames.forEach((n,j)=>{LE[n]=profileFields[j];projections.push({reference:"support_three_projection."+n,type:LE[n]});});
  check("low carry successor definition",clean(FD).includes("| i + 1 => (q i + carry q i) / 10"));
  check("actual first low carry calculation",same(LE.hU7,"u 1=7")&&same(LE.hUL1,"carry u 1=0")&&lower.body.includes("change (u 1 + carry u 1) / 10 = 0")&&lower.body.includes("rw [hU7,hUL1]"));
  check("actual second low carry calculation",same(LE.hV15,"T u L 1=15")&&same(LE.hVL1,"carry (T u L) 1=0")&&lower.body.includes("change (T u L 1 + carry (T u L) 1) / 10 = 1")&&lower.body.includes("rw [hV15,hVL1]"));
  certificates.push({label:"same lower0/1 at2",kind:"closed Nat quotient evaluations after actual substitutions",equations:["(7+0)/10=0","(15+0)/10=1"],evaluations:[Math.floor(7/10),Math.floor(15/10)],ok:Math.floor(7/10)===0&&Math.floor(15/10)===1});
  idx("minimum physical index2 room","2<L",{L:"3+s"},"original3≤L");
  const minOut=call("reviewed physical15 at2",lower.body,"NongrowingZeroOneReflectedTripleMinimum.nongrowing_zero_one_reflected_triple_minimum",minimum,["u","(T u L)","(R u L)","L","2","hu","hv","hr","(by omega)","hUNg","hVNg","rfl","rfl","⟨hUL2,hVL2⟩","⟨hUBack,hVBack,hRBack⟩"],["Nat → Nat","Nat → Nat","Nat → Nat","Nat","Nat","Admissible L u","Admissible L (T u L)","Admissible L (R u L)","2<L",LE.hUNg,LE.hVNg,"nextColumns u L 2=T u L 2","nextColumns (T u L) L 2=R u L 2","carry u 2=0 ∧ carry (T u L) 2=1",[LE.hUBack,LE.hVBack,LE.hRBack].join(" ∧ ")]);
  check("lower exact current result",same(minOut,"17≤u 2")&&same(LE.hU0,"u 0=1")&&lower.body.includes("exact ⟨hU0,hU7,hMinimum⟩"));

  check("new actual local9 domain",JSON.stringify(local.binders.map(b=>b.name))===JSON.stringify(["t","p","L","hp","hL","hUNg","hVNg","hRNg","hG0"]));
  check("local literal original width3",same(local.binders[4].type,"3≤L"));
  check("local excludes only current G1three",same(local.result,"Q (columnSum p L) L 1≠3"));
  call("local same actual admissibility",local.body,"NormalizationBridge.canonical_admissible",can,["(orbit 196 t)","p","L","hp"],["Nat","Nat → Nat","Nat","Canonical (orbit 196 t) p L"]);
  const locEnv=setEnv(local);
  const lowerOut=call("local physical lower9",local.body,"three_nongrowing_eleven_three_lower",lower,["(columnSum p L)","L","hu","hL","hUNg","hVNg","hRNg","hG0","hG1"],["Nat → Nat","Nat","Admissible L (columnSum p L)",locEnv.hL,locEnv.hUNg,locEnv.hVNg,locEnv.hRNg,locEnv.hG0,"Q (columnSum p L) L 1=3"]);
  const localFields=parts(lowerOut,"∧");check("local all three exact fields",localFields.length===3);
  const upperOut=call("local incoming actual full5",local.body,"ActualIncomingOneSevenThirdBound.actual196_one_seven_third_bound",act,["t","p","L","hp","⟨hL,hU0,hU1⟩"],["Nat","Nat → Nat","Nat","Canonical (orbit 196 t) p L",[locEnv.hL,localFields[0],localFields[1]].join(" ∧ ")]);
  check("same actual coefficient contradiction",same(localFields[2],"17≤columnSum p L 2")&&same(upperOut,"columnSum p L 2≤16"));
  cert("closed lower17 upper16 contradiction",{lo:"17≤x",hi:"x≤16"},"1≤0",[{fact:"lo"},{fact:"hi"}]);
  check("literal transitive closed Nat contradiction",local.body.includes("exact (by decide : ¬((17 : Nat) ≤ 16)) (Nat.le_trans hLower hUpper)"));
  check("closed numeric comparison false",!(17<=16));
  check("global exactly unchanged original8 binders",JSON.stringify(glob.binders)===JSON.stringify(old.binders));
  const [oldHead,oldExist]=X.split(old.result,"∧"),[newHead,newExist]=X.split(glob.result,"∧");
  check("global whole existing head retained",same(newHead,oldHead));
  const getWitness=s=>{const m=/^∃\s*\(p\s*:\s*Nat\s*→\s*Nat\)\s*\(L\s*:\s*Nat\)\s*,([\s\S]+)$/.exec(s);if(!m)throw Error("same p,L witness");return m[1].trim();};
  const oldWitness=getWitness(oldExist),newWitness=getWitness(newExist),[newRetained,newConsequence]=X.split(newWitness,"∧");
  check("global same p,L retained wrapper",same(newRetained,"RetainedEarlierFifteen t W g p L"));
  check("RetainedEarlierFifteen exact whole parent witness",same(retained.body.replace(/\bK3NotNineSixteenExclusion\./g,""),oldWitness));
  check("global new consequence conditional only",same(newConsequence,"columnSum g W 0=11 → carry (columnSum p L) L=0 → carry (T (columnSum p L) L) L=0 → carry (R (columnSum p L) L) L=0 → columnSum g W 1≠3"));
  const originalNames=old.binders.map(b=>b.name);
  const parentOut=call("global exact existing original8",glob.body,"K3NotNineSixteenExclusion.global_not_nine_three_zero_fifteen",old,originalNames,old.binders.map(b=>b.type));
  check("global parent application whole result",same(parentOut,old.result));
  check("global returns same unmodified witness and history",glob.body.includes("obtain ⟨hHead,p,L,hHistory,hFifteen⟩")&&glob.body.includes("refine ⟨hHead,p,L,⟨hHistory,hFifteen⟩,?_⟩"));
  const hist=decl(F.global.raw,"EarlierHistory");
  check("history exact same local u",hist.body.startsWith("let u := columnSum p L\n")&&glob.body.includes("let u := columnSum p L"));
  const HE={hHistory:hist.body.replace(/^let u := columnSum p L\s*/,"")};
  const historyCanonical=ref(HE,"hHistory.1"),historyWidth=ref(HE,"hHistory.2.1"),historyPairWidth=ref(HE,"hHistory.2.2.1"),historyColumns=ref(HE,"hHistory.2.2.2.1");
  check("original earlier actual clock retained",same(historyCanonical,"Canonical (orbit 196 (t-6)) p L"));
  check("original earlier width retained",same(historyWidth,"29≤L"));
  cert("global local width3",{width:"29≤L"},"3≤L",[{fact:"width"},{constant:26}]);
  check("three nongrowth equations bind same iterated rows",glob.body.includes("have hUNg : carry u L = 0 := hCU")&&glob.body.includes("have hCT : carry (nextColumns u L) L = 0 := hCV")&&glob.body.includes("have hCRT : carry (nextColumns (nextColumns u L) L) L = 0 := hCR"));
  const iterRaw=clean(H.block(FD,"iterPairs"));
  check("original iterPairs recurrence",iterRaw.includes("| 0 => (L,q)")&&iterRaw.includes("let prev := iterPairs q L k")&&iterRaw.includes("(nextWidth prev.2 prev.1, nextColumns prev.2 prev.1)"));
  check("iterated width3 normalized under exact three zero clocks",glob.body.includes("simp only [iterPairs, nextWidth, hUNg, hCT, hCRT, if_true]"));
  certificates.push({label:"same three nongrowing iterPairs",kind:"definitional recurrence and three actual conditional reductions",premises:["carry u L=0","carry (T u L) L=0","carry (R u L) L=0"],steps:["(L,u)","(L,T u L)","(L,R u L)","(L,Q u L)"],result:"iterPairs u L 3=(L,Q u L)",ok:true});
  check("history width exact same iterated pair",same(historyPairWidth,"(iterPairs u L 3).1=W"));
  cert("global original output width equality",{first:"x=L",second:"x=W"},"W=L",[{fact:"first"},{fact:"second",mult:-1}]);
  check("history columns only bounded",same(historyColumns,"∀ i, i<W → (iterPairs u L 3).2 i=columnSum g W i"));
  const hcols={name:"EarlierHistory.bounded_columns",binders:[{name:"i",type:"Nat"},{name:"hi",type:"i<W"}],result:"(iterPairs u L 3).2 i=columnSum g W i"};
  const mapped=call("global bounded history application",glob.body,"hHistory.2.2.2.1",hcols,["i","(by omega)"],["Nat","i<W"]);
  cert("global width alignment for actual index",{hi:"i<L",eq:"W=L"},"i<W",[{fact:"hi"},{fact:"eq"}]);
  check("global same Q map normalized under three clocks",same(mapped,"(iterPairs u L 3).2 i=columnSum g W i")&&glob.body.includes("simpa only [iterPairs, nextWidth, hUNg, hCT, hCRT, if_true, Q, R, T] using hm"));
  const qmap={name:"hQMap",binders:[{name:"i",type:"Nat"},{name:"hi",type:"i<L"}],result:"Q u L i=columnSum g W i"};
  call("global output0 map",glob.body,"hQMap",qmap,["0","(by omega)"],["Nat","0<L"],1);
  call("global output1 map",glob.body,"hQMap",qmap,["1","(by omega)"],["Nat","1<L"],2);
  idx("global output0 room","0<L",{L:"3+s"},"derived3≤L");idx("global output1 room","1<L",{L:"3+s"},"derived3≤L");
  check("global Q0/Q1 use exact original equalities",glob.body.includes("(hQMap 0 (by omega)).trans hG0")&&glob.body.includes("(hQMap 1 (by omega)).trans hG1"));
  const notThree=call("global local9 on same earlier row",glob.body,"actual_three_nongrowing_eleven_ne_three",local,["(t - 6)","p","L","hHistory.1","hL","hCU","hCV","hCR","hQ0"],["Nat","Nat → Nat","Nat",historyCanonical,"3≤L","carry (columnSum p L) L=0","carry (T (columnSum p L) L) L=0","carry (R (columnSum p L) L) L=0","Q (columnSum p L) L 0=11"]);
  check("global contradiction only same Q1",same(notThree,"Q (columnSum p L) L 1≠3")&&glob.body.includes("exact hNotThree hQ1"));
  endpoints.push({name:local.name,arity:9,status:"PASS_SOURCE_ONLY_UNCOMPILED",same_actual_lower_upper:true},{name:glob.name,arity:8,status:"PASS_SOURCE_ONLY_UNCOMPILED",whole_parent_and_same_witness_retained:true});
  audit("generic imported full5",F.genericAudit.raw,[gp],"P196.Direct196Nongrowth.IncomingOneSevenThirdBound");
  audit("actual imported full6/full5",F.actualAudit.raw,[pos,act],"P196.Direct196Nongrowth.ActualIncomingOneSevenThirdBound");
  audit("Root imported full9/full8",F.rootAudit.raw,[local,glob],"P196.Direct196Nongrowth.K3NotNineThreeExclusion");
  check("all five endpoint statuses closed",endpoints.length===5&&endpoints.every(x=>x.status==="PASS_SOURCE_ONLY_UNCOMPILED"));
  check("all explicit typed applications valid",calls.every(x=>x.ok));
  findings.push(
   {scope:"reuse",finding:"Five generic physical/profile helpers and the private canonical agreement are literal prior bodies; their proofs are not replayed."},
   {scope:"generic5",finding:"The original generic width remains2≤N. Outer1 forces growth, p0ten and the existing second-column6/15 alternatives."},
   {scope:"generic5",finding:"Width2 is internally impossible by actual reflection p0=p1. Therefore the third interior call has derived3≤N."},
   {scope:"generic5",finding:"Both following reflected carry bits remain actual carry values, bounded from the SAME admissible predecessor."},
   {scope:"generic5",finding:"Two new all-Nat affine implications give output≤16 for previous6 and output≤15 for previous15, without enumerating any old scalar domain."},
   {scope:"actual6",finding:"Canonical predecessor existence and representation retain the same next width;3≤output width implies2≤input width in both nextWidth branches."},
   {scope:"actual6",finding:"The first two coefficients and third upper bound use only bounded canonical equality, without total function equality or an extra prefix predicate."},
   {scope:"actual5",finding:"At time0, middle7 excludes width3 by Admissible center parity; width≥4 contradicts the existing numeric zero-time width bound."},
   {scope:"actual5",finding:"The successor case calls the positive-step theorem on the exact previous orbit and derives positivity internally."},
   {scope:"Root projection",finding:"The existing explicit Support proposition has exactly one z3 alternative. The new projection returns its correlated7/15/11 and reflected111 fields; no support classifier is replayed."},
   {scope:"Root local9",finding:"Actual low carries0/1 at2 follow from7/15 and the existing outer zero lows. The previously reviewed minimum15 supplies17≤u2."},
   {scope:"Root local9",finding:"The new actual incoming bound suppliesu2≤16 for the same canonical row, closing only the conditional G1three branch."},
   {scope:"Root global8",finding:"All original eight callers, the whole head result, SAME p/L witness, EarlierHistory and prior FifteenThirdRow implication remain retained."},
   {scope:"Root global8",finding:"Three existing nongrowth clocks reduce iterPairs3 to the same physical Q row; original width29 and bounded column equality discharge both required output indices."},
   {scope:"audit",finding:"Complete full5,6,5,9,8 imported applications and every public axiom query match the selected source types and caller order."},
   {scope:"history",finding:"Author preexecution checker history and unbuilt Root contradiction normalization remain preserved; selected source and audits are unchanged."},
   {scope:"qualification",finding:"Prior R64 head/forward timeouts and unbound current imported-object contexts remain explicit. No source review promotes an ancestor or new module to native admission."},
   {scope:"execution",finding:"This is one combined new source/API comparison with no old helper, scalar, support-enumeration, author-builder or native replay."}
  );
  return ret("PASS_SOURCE_ONLY_UNCOMPILED");
 }catch(e){return ret("FAIL",String(e?.stack||e));}
}
