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

function reviewWholeFutureActual(I) {
 const E=I.expectations,F=I.files,P=e3Parser(),checks=[],typedArguments=[],projectionRecords=[],localTypes=[];
 const canonObject=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canonObject):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonObject(x[k])]))):x;
 const eq=(a,b)=>JSON.stringify(canonObject(a))===JSON.stringify(canonObject(b));
 const brief=x=>typeof x==="string"&&x.length>1600?{full_identity:U.pin(x),preview:x.slice(0,90)+" ... "+x.slice(-90)}:x;
 function must(group,label,a,b){const ok=eq(a,b);checks.push({group,label,ok,actual:brief(a),expected:brief(b)});if(!ok)throw Error(group+": "+label);}
 function literal(label,a,b){must("literal",label,a,b);}
 function chain(s,op="∧"){const a=[];for(;;){try{const p=X.split(s,op);a.push(X.strip(p[0]));s=p[1];}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;a.push(X.strip(s));return a;}}}
 const clean=s=>X.strip(s).replace(/_root_\./g,"").replace(/\bcolumnSum\s+f\s+U\b/g,"ff");
 function canonical(s) {
  s=clean(s);
  const f=/^∀\s+([A-Za-z_][A-Za-z0-9_']*)\s*,/.exec(s);
  if(f)return ["forall",canonical(X.subst(s.slice(f[0].length),{[f[1]]:"__index"}))];
  for(const op of ["→","∨","∧"]){try{const p=X.split(s,op);return[op,canonical(p[0]),canonical(p[1])];}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;}}
  return P.key(P.parse(s));
 }
 function typed(label,a,b){must("typed-interface",label,canonical(a),canonical(b));}
 function ws(s){return s.replace(/\s+/g,"");}
 function readCall(proof,name,n){
  const at=proof.indexOf(name);if(at<0||proof.indexOf(name,at+name.length)>=0)throw Error("Expected one call "+name);
  let pos=at+name.length;const args=[],close={")":"(","]":"[","}":"{","⟩":"⟨"};
  while(args.length<n){
   while(pos<proof.length&&/\s/.test(proof[pos]))pos++;
   const start=pos,stack=[];
   while(pos<proof.length){
    const c=proof[pos];if(stack.length===0&&(/\s/.test(c)||")]}⟩".includes(c)))break;
    if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==close[c])throw Error("Call delimiter "+name);
    pos++;
   }
   if(pos===start||stack.length)throw Error("Incomplete call "+name);
   args.push(proof.slice(start,pos));
  }
  return{args,end:pos,remaining:proof.slice(pos)};
 }
 function auditUniversal(raw){
  const a=X.signature(raw,"",true),s=a.result.trim();
  if(!s.startsWith("∀"))throw Error("Missing expanded forall audit");
  const body=s.slice(1),stack=[],close={")":"(","]":"[","}":"{"};let comma=-1;
  for(let n=0;n<body.length;n++){const c=body[n];if(c===","&&!stack.length){comma=n;break;}if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Expanded audit delimiter");}
  if(comma<0)throw Error("Expanded audit boundary");
  const domain=body.slice(0,comma),result=body.slice(comma+1).trim();
  return{signature:a,domain,result,binders:H.binders("theorem expanded"+domain+" : True","expanded")};
 }
 function peel(text,n,label){
  const conditions=[];
  for(let i=0;i<n;i++){const p=X.split(text,"→");conditions.push(X.strip(p[0]));text=p[1];}
  const aliases={};
  for(;;){const m=/^\s*let\s+(\w+)\s*:=\s*([^\n]+)\n/.exec(text);if(!m)break;aliases[m[1]]=m[2].trim();text=text.slice(m[0].length);}
  const result=X.strip(text);
  projectionRecords.push({label,conditions,aliases,result:brief(result)});
  return{conditions,aliases,result};
 }
 function expandApps(t){
  if(t.app){let a=t.app.map(expandApps);if(a[0].app)a=[...a[0].app,...a.slice(1)];return P.norm({app:a});}
  if(t.op)return P.norm({op:t.op,a:expandApps(t.a),b:expandApps(t.b)});
  return t;
 }
 function defeqMap(label,type){
  const u=/^∀\s+(\w+)\s*,/.exec(X.strip(type));
  if(!u)throw Error("Map is not universal "+label);
  const tail=X.split(X.strip(type).slice(u[0].length),"→");
  typed(label+" exact room",tail[0],u[1]+"<((U+3)+1)");
  const e=P.parse(tail[1]);
  must("definitional-map",label+" equality operator",e.op,"=");
  const aliases={};
  for(const[k,v]of Object.entries(E.aliases))aliases[k]=expandApps(P.sub(P.parse(v),aliases));
  const left=expandApps(P.sub(e.a,aliases)),right=expandApps(P.sub(e.b,aliases));
  must("definitional-map",label+" same nextColumns function",P.key(left),P.key(right));
  return{universal_index:u[1],room:tail[0],equation:tail[1],expanded_left:P.show(left),expanded_right:P.show(right)};
 }
 const count=(s,t)=>s.split(t).length-1;
 const pin3=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 function bind(label,p,k){must("custody",label,pin3(p),pin3(F[k].pin));}
 function snippet(proof,label,s){must("proof-transport",label,proof.includes(s),true);}
 let error=null,proof=null,selected=null,frameTypes=null,guard=null,call=null;
 const findings=[];
 try{
  must("scope","source-only requested",I.reviewScope.source_only,true);
  must("scope","native action count",I.reviewScope.native,0);
  must("scope","old-suite replay count",I.reviewScope.old_suites_replayed,0);
  for(const[k,v]of Object.entries(F)){
   const actual=U.pin(v.raw);
   for(const field of["bytes","sha256","git_blob"])must("custody",k+" "+field,actual[field],v.pin[field]);
   must("custody",k+" complete held read",v.custody.whole_read,true);
  }
  const fixed={
   source:"4d8e505e532d71874406e028fd27a6bc6d164374",audit:"0ad4b0d91e0b69c0d5dce905f315b867a0dc1216",
   parentSource:"e3194c501686629356a80fae11136555d782e9d7",parentAudit:"864fc26e812ec8e4bc425ac30568687522521be4",
   supplierSource:"c1d244f0cd705811a0f5023269f051c777733afb",supplierAudit:"638aee680a1ef1bb172506a03be33800852a91a5",
   parentPeer:"59af9e8687d81eef7d83978dc46e6cf1142fab44",supplierPeer:"0d41f73d5eeaf828f733703e7da17334a32128ff"
  };
  for(const[k,p]of Object.entries(fixed))must("selected-identities",k,F[k].pin.git_blob,p);
  const src=F.source.raw,aud=F.audit.raw,ps=F.parentSource.raw,pa=F.parentAudit.raw;
  const S=H.signature(src,E.endpoint),PS=H.signature(ps,E.parentEndpoint),A=auditUniversal(aud),PA=auditUniversal(pa);
  const sb=H.binders(S.header,E.endpoint),pb=H.binders(PS.header,E.parentEndpoint);
  literal("all24 source binder names",sb.map(b=>b.name),E.original24);
  literal("all24 parent binder names",pb.map(b=>b.name),E.original24);
  literal("complete source caller domain",S.binders,PS.binders);
  literal("expanded audit retains original domain",A.domain,PA.domain);
  literal("all24 expanded audit binders",A.binders.map(b=>b.name),E.original24);
  for(let n=0;n<24;n++){
   literal("source binder "+(n+1)+" unchanged",sb[n],pb[n]);
   literal("audit binder "+(n+1)+" same name",A.binders[n].name,sb[n].name);
   must("public-interface","audit binder "+(n+1)+" same full type",ws(A.binders[n].type),ws(sb[n].type));
  }
  const imports=[...src.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
  literal("only parent and generic imports",imports,[E.parentModule,E.supplierModule]);
  literal("audit selected module import",[...aud.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),[E.module]);
  must("public-interface","one public theorem",src.match(/^theorem /gm)?.length,1);
  must("public-interface","no new private declarations",/^private /m.test(src),false);
  must("public-interface","no new definitions",/^def /m.test(src),false);
  must("public-interface","correct namespace",src.includes("namespace "+E.module+"\n"),true);
  must("public-interface","explicit standard namespaces",src.includes("open DecimalDigits FoldedDecimal DecimalZeroGap "),true);
  must("public-interface","implicit binders disabled",src.includes("set_option autoImplicit false"),true);
  const inv=JSON.parse(F.inverse.raw),meta=JSON.parse(F.metadata.raw),ledger=JSON.parse(F.ledger.raw);
  for(const k of["parentSource","parentAudit","source","audit"])bind("inverse "+k,inv[k],k);
  for(const[k,newType,oldType]of[["source",S.result,PS.result],["audit",A.result,PA.result]]){
   const newer=inv.palChange[k+"New"],older=inv.palChange[k+"Old"];
   must("whole-parent-inverse",k+" unique new palindrome clause",count(newType,newer),1);
   must("whole-parent-inverse",k+" unique old palindrome clause",count(oldType,older),1);
   literal(k+" full inverse",newType.replace(newer,older),oldType);
   literal(k+" full forward",oldType.replace(older,newer),newType);
   const oldArrow=X.split(older,"→"),newArrow=X.split(newer,"→"),pair=X.split(newArrow[1],"∧");
   typed(k+" unchanged palindrome",newArrow[0],oldArrow[0]);
   typed(k+" exact palindrome clock",oldArrow[0],"Palindrome (orbit 196 (t+7))");
   literal(k+" complete retained parent is left conjunct",X.strip(pair[0]),X.strip(oldArrow[1]));
  }
  literal("whole source header inverse",S.header.replace(E.endpoint,E.parentEndpoint).replace(inv.palChange.sourceNew,inv.palChange.sourceOld).trimEnd(),PS.header.trimEnd());
  const oldPal=X.strip(X.split(inv.palChange.sourceOld,"→")[1]);
  const wholeNew=X.strip(X.split(inv.palChange.sourceNew,"→")[1]);
  const extra=X.split(wholeNew,"∧")[1],auditExtra=X.split(X.split(inv.palChange.auditNew,"→")[1],"∧")[1];
  literal("complete new audit result",ws(auditExtra),ws(extra));
  const prefix=peel(extra,8,"new conditional result"),suffix=peel(prefix.result,2,"same branch");
  selected=suffix.result;
  prefix.conditions.forEach((t,n)=>typed("new condition "+(n+1),t,E.conditions[n]));
  suffix.conditions.forEach((t,n)=>typed("new condition "+(n+9),t,E.conditions[n+8]));
  literal("all ten exact aliases",Object.keys(prefix.aliases),Object.keys(E.aliases));
  for(const[k,v]of Object.entries(prefix.aliases))typed("new alias "+k,v,E.aliases[k]);
  must("no-strengthening","no further condition",chain(selected,"→").length,1);
  const fields=chain(selected);must("complete-output","six fields",fields.length,6);
  fields.forEach((t,n)=>typed("whole future field "+(n+1),t,E.fields[n]));
  must("no-strengthening","new result contains no D19/D20 case premise",/\bdd\s+(19|20)\b/.test(extra),false);
  must("no-strengthening","no outside-width zero field",/outside|i≥|i>|i\s*=\s*L/.test(selected),false);
  proof=src.slice(src.indexOf(S.header)+S.header.length+2,src.indexOf("\n#print axioms",src.indexOf(S.header))).trim();
  literal("complete proof pinned",proof,inv.proof);
  must("proof-transport","inverse no private copies",inv.noPrivateProofCopies,true);
  must("proof-transport","no unchecked proof escape",/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(proof),false);
  const parentCall=readCall(proof,E.parentEndpoint,24);
  literal("complete parent24 call",parentCall.args,E.original24);
  const oldProof=ps.slice(ps.indexOf(PS.header)+PS.header.length+2);
  literal("SAME eight witnesses and stop construction",
   proof.slice(proof.indexOf("  refine ⟨hParent.1"),proof.indexOf("  have hExisting")),
   oldProof.slice(oldProof.indexOf("  refine ⟨hParent.1"),oldProof.indexOf("  have hExisting")));
  snippet(proof,"complete old conclusion retained","have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩");
  snippet(proof,"same eight witness tuple","refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,");
  snippet(proof,"same selected stop","refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,");
  literal("exact alias proof definitions",[...proof.matchAll(/^  let (\w+) := ([^\n]+)$/gm)].map(m=>[m[1],m[2]]),Object.entries(E.aliases));
  const introLines=[...proof.matchAll(/^  intro ([^\n]+)$/gm)].map(m=>m[1]);
  literal("all introduction scopes",introLines,["hr6 hD5 hThird","hM11 hGroup hF6","hPal",E.conditionNames.slice(0,8).join(" "),E.conditionNames.slice(8).join(" ")]);
  literal("no local arithmetic proof",proof.match(/\b(?:omega|simp|simpa|rw|decide|induction|by_cases)\b/g)||[],[]);
  const path="hExisting."+E.inletPath.join("."),inherited=readCall(proof,path,10);
  literal("exact inherited ten condition arguments",inherited.args,E.conditionNames);
  const inletRaw=X.project(oldPal,E.inletPath),inPrefix=peel(inletRaw,8,"inherited inlet prefix"),inSuffix=peel(inPrefix.result,2,"inherited inlet suffix");
  const inConditions=[...inPrefix.conditions,...inSuffix.conditions];
  inConditions.forEach((t,n)=>{typed("inherited operand "+(n+1),t,E.conditions[n]);typedArguments.push({call:"retained inlet",ordinal:n+1,argument:inherited.args[n],type:t});});
  literal("inherited inlet aliases remain nine",Object.keys(inPrefix.aliases),Object.keys(E.aliases).slice(0,9));
  for(const[k,v]of Object.entries(inPrefix.aliases))typed("inherited SAME alias "+k,v,E.aliases[k]);
  frameTypes=chain(X.project(inSuffix.result,[1]));
  must("inherited-frame","complete19 field count",frameTypes.length,19);
  const namesMatch=/obtain\s*⟨([\s\S]*?)⟩\s*:=\s*hInlet\.1/.exec(proof.slice(proof.indexOf("  have hGuards")));
  if(!namesMatch)throw Error("Frame destructuring not located");
  const names=namesMatch[1].split(",").map(x=>x.trim());
  literal("all19 frame projection names",names,E.frameNames);
  const facts={};
  for(let n=0;n<19;n++){
   if(n===0)literal("SAME complete pair equality",ws(frameTypes[n]),ws(E.frameTypes[n]));
   else typed("frame field "+(n+1),frameTypes[n],E.frameTypes[n]);
   facts[names[n]]=frameTypes[n];localTypes.push({name:names[n],type:frameTypes[n],origin:{projection:"hInlet.1",field:n}});
  }
  guard=X.project(inSuffix.result,[2,2,2,2,2]);
  const expectedGuard="∀ i, i<(U+3)+1 → _root_.Direct196Nongrowth.DoubleLowGuard (ss i) (carry ss i+backCarry ss ((U+3)+1) (i+1)) (carry vv i+backCarry vv ((U+3)+1) (i+1))";
  typed("exact universal SAME S/V guard",guard,expectedGuard);
  snippet(proof,"guard projection literal","have hGuards := hInlet.2.2.2.2.2");
  facts.hGuards=guard;localTypes.push({name:"hGuards",type:guard,origin:{projection:"hInlet.2.2.2.2.2"}});
  const G=H.signature(F.supplierSource.raw,E.supplierEndpoint),gb=H.binders(G.header,E.supplierEndpoint);
  const ga=X.signature(F.supplierAudit.raw,"",true);
  must("supplier-interface","full11",gb.length,11);
  literal("supplier11 formal order",gb.map(x=>x.name),["s","v","w","L","hs","hv","hSNG","hVNG","hSV","hVW","hGuard"]);
  literal("supplier audit complete header",ws(ga.binders),ws(G.binders));
  literal("supplier audit complete result",ws(ga.result),ws(G.result));
  const gc=readCall(proof,E.supplierEndpoint,11);
  literal("new full11 complete actual arguments",gc.args,E.supplierArguments);
  literal("new full11 is terminal",gc.remaining.trim(),"");
  const subst={};call={endpoint:E.supplierModule+"."+E.supplierEndpoint,arity:11,arguments:[]};
  for(let n=0;n<gb.length;n++){
   const formal=gb[n],term=gc.args[n],type=X.subst(formal.type,subst);
   let evidence;
   if(n<3){literal("function operand "+(n+1),type,"Nat → Nat");literal("same function operand "+(n+1),term,["ss","vv","futureW"][n]);evidence={kind:"same let-bound Nat function",definition:E.aliases[term]};}
   else if(n===3){literal("width operand type",type,"Nat");typed("same finite width operand",term,"(U+3)+1");evidence={kind:"inherited finite Nat width"};}
   else if(n===8||n===9){literal("map proof is definitional",term,"(fun _ _ => rfl)");evidence={kind:"checked definitional map",...defeqMap(formal.name,type)};}
   else{if(!facts[term])throw Error("Unknown supplier premise "+term);typed("supplier premise "+formal.name,facts[term],type);evidence={kind:"exact inherited projection",available_type:facts[term]};}
   const item={call:"new wholeW11",ordinal:n+1,formal:formal.name,argument:term,expected_type:type,evidence};
   typedArguments.push(item);call.arguments.push(item);subst[formal.name]=term;
  }
  const specialized=X.subst(G.result,subst);
  typed("complete11 specialization is exact result",specialized,selected);
  const sfields=chain(specialized);sfields.forEach((t,n)=>typed("specialized returned field "+(n+1),t,fields[n]));
  const changeStart=proof.indexOf("  change "),changeEnd=proof.indexOf("\n  intro hSFour",changeStart);
  typed("complete change target",proof.slice(changeStart+9,changeEnd),"ss 16=4 → ff 18=4 → "+selected);
  literal("one displayed change",count(proof,"  change "),1);
  literal("new named local facts",[...proof.matchAll(/^  have (\w+)/gm)].map(m=>m[1]),["hParent","hExisting","hInlet","hGuards"]);
  must("SAME-future-W","futureW differs from canonical old w",E.aliases.futureW.includes("vv")&&!E.aliases.futureW.includes("columnSum w"),true);
  must("SAME-future-W","no use of inherited WNG proof",count(proof,"_hWNG"),1);
  must("SAME-future-W","no separate W admissibility input",gb.some(b=>/^Admissible L w$/.test(b.type)),false);
  const outUniversalIndices=[1,2,3,5];
  for(const n of outUniversalIndices){
   const f=/^∀\s+(\w+),\s*([\s\S]+)$/.exec(fields[n]);if(!f)throw Error("Missing finite universal output "+n);
   const g=X.split(f[2],"→");
   typed("finite output bound "+(n+1),g[0],f[1]+(n===1||n===5?"<":"≤")+"((U+3)+1)");
  }
  literal("new audit single example",aud.match(/^example\b/gm)?.length,1);
  const ap=aud.slice(aud.indexOf(":= by"),aud.indexOf("\n#print axioms"));
  literal("complete audit24 call",readCall(ap,E.module+"."+E.endpoint,24).args,E.original24);
  literal("source axiom query",src.match(/^#print axioms .+$/gm),["#print axioms "+E.endpoint]);
  literal("audit fully qualified axiom query",aud.match(/^#print axioms .+$/gm),["#print axioms "+E.module+"."+E.endpoint]);
  literal("unchanged caller ledger",ledger.original24,E.original24);
  literal("unchanged witnesses ledger",ledger.sameWitnesses,[...E.witnesses,"matchedStop"]);
  literal("unique inlet path",ledger.paths,{inlet:E.inletPath});
  literal("complete ledger extra",ws(X.strip(ledger.extra)),ws(X.strip(extra)));
  literal("exact11 ledger call",ledger.calls.map(c=>[c.endpoint,c.arity,c.actualArguments]),[[E.supplierEndpoint,11,E.supplierArguments]]);
  literal("no Foundation call",ledger.foundationCalls,[]);
  literal("no new fixed-index guard",ledger.guardIndices,[]);
  literal("no caller strengthening",ledger.newCallerPremises,[]);
  literal("no guard strengthening",ledger.newGuardPremises,[]);
  must("ledger","whole parent preserved",ledger.wholeParent,true);
  must("ledger","six new conclusions",ledger.returnFields,6);
  literal("metadata24",meta.endpoints[0].arguments,E.original24);
  must("metadata","arity24",meta.endpoints[0].arity,24);
  literal("metadata complete domain",ws(meta.endpoints[0].domain),ws(S.binders));
  literal("metadata complete source type",ws(meta.endpoints[0].complete_type),ws("∀ "+S.binders+", "+S.result));
  literal("metadata complete audit type",ws(meta.endpoints[0].expanded_audit_type),ws("∀ "+A.domain+", "+A.result));
  const prior=JSON.parse(F.parentReport.raw),old=prior.endpoints.find(x=>x.endpoint===E.parentEndpoint),generic=JSON.parse(F.supplierReport.raw),binding=JSON.parse(F.supplierBinding.raw);
  bind("closed parent source",old.source,"parentSource");bind("closed parent audit",old.audit,"parentAudit");
  literal("closed parent scope",[old.checks,old.findings],[511,20]);
  literal("closed parent decision",old.decision,"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED");
  literal("closed generic scope",[generic.check_count,generic.finding_count],[505,12]);
  literal("closed generic decision",generic.decision,"PASS");
  bind("closed generic source",binding.source,"supplierSource");bind("closed generic audit",binding.audit,"supplierAudit");
  bind("closed generic report",binding.report,"supplierReport");
  literal("historical author generic pending label preserved",ledger.supplierQualifications.generic.status,"AUTHOR201_14_INDEPENDENT_PENDING");
  literal("current generic binding status",binding.status,"SOURCE_ONLY_UNCOMPILED");
  const ar=JSON.parse(F.authorReport.raw),ae=JSON.parse(F.authorExecution.raw),am=JSON.parse(F.authorRepro.raw),fail=JSON.parse(F.preflightFailure.raw),fix=JSON.parse(F.inputGroupingCorrection.raw),build=JSON.parse(F.buildReceipt.raw);
  bind("author source",am.source,"source");bind("author audit",am.audit,"audit");bind("author report",am.author_report,"authorReport");bind("author execution",am.author_execution,"authorExecution");
  literal("author153/12",[ar.checks,ar.findings],[153,12]);
  literal("author two identical reports",[ae.selected_reports,ae.whole_reports_identical],[2,true]);
  literal("two selected completed builds",[build.selected_completed_builds,build.all_whole_outputs_identical],[2,true]);
  literal("author preserves preflight error",fail.error,"whole-parent inverse");
  literal("preflight before source and comparison",[fail.source_outputs,fail.author_comparison_calls,fail.native],[0,0,0]);
  literal("only construction grouping fields",fix.changed_fields,["sourceNewPal","auditNewPal"]);
  literal("all other input fields retained",fix.unchanged_other_fields,true);
  literal("no published source/audit/checker correction",[am.source_output_corrections,am.audit_output_corrections,am.author_checker_corrections],[0,0,0]);
  literal("author retains preflight count",am.input_construction_preflight_failures,1);
  bind("exact grouping correction",am.input_grouping_correction,"inputGroupingCorrection");
  for(const k of["source","audit","metadata","ledger","inverse"])bind("build output "+k,build.outputs[k],k);
  literal("author no native or old suite",[am.native,am.old_suite_replays,am.new_enumerations],[0,0,0]);
  findings.push(
   "All original24 parameters and complete expanded audit domain are literal to the closed e319 parent.",
   "Both whole result inverses recover the exact parent, with complete retained parent as the first conjunct.",
   "All eight original witnesses and matchedStop are reused through the literal parent destructuring and reconstruction.",
   "The new branch has only the ten inherited conclusion-side conditions; it adds no D19 or D20 premise.",
   "The exact nineteen-first-projections then second projection supplies the old inlet; every condition matches its argument.",
   "All19 frame fields are retained. S/V admissibility and nongrowth use fields15/16/17/18 without a new W assumption.",
   "The original universal S/V DoubleLowGuard is projected unchanged at the same finite width.",
   "The two universal nextColumns maps are definitional after expanding the SAME aliases; U+4 and (U+3)+1 normalize identically.",
   "All11 generic arguments and all24 imported audit arguments are supplied in the complete formal order.",
   "All six specialized conclusions match exactly: W admissibility, finite coefficient bound, lower and reflected zero carries, terminal zero and output symmetry.",
   "The futureW alias is the next row of V and is distinct from the older canonical witness w.",
   "The finite output bounds preserve strict/weak endpoints; no coefficients outside the width are constrained.",
   "The complete old conclusion, including all M phases and free port correlations, is retained untouched.",
   "Parent511/20 and generic505/12 are reused as separate source authorities; no previous proof or scalar suite is replayed.",
   "The genuine preflight construction-input grouping failure is preserved, with no published source/audit correction or native-failure claim.",
   "The frozen author's historical generic-pending label remains immutable; the independent505 receipt is supplied separately.",
   "This is source/API/composition verification only. Current Double/runtime joins and native admission remain outside the receipt."
  );
 }catch(e){error=String(e.stack||e);}
 return {
  schema:"verification387-actual-whole-future24-source-review-v1",
  reviewer:387,decision:error?"FAILED_SOURCE_REVIEW":"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",
  checks:checks.length,findings:findings.length,error,source:F.source.pin,audit:F.audit.pin,
  module:E.module,endpoint:E.endpoint,original_arity:24,new_supplier_arguments:11,inherited_condition_arguments:10,audit_arguments:24,
  check_records:checks,typed_arguments:typedArguments,projections:projectionRecords,local_types:localTypes,
  full_new_result:selected,new_call:call,
  preservation:{whole_parent:true,same_eight_witnesses:true,same_stop:true,old_qualifications_retained:true},
  reused:{parent:F.parentPeer.pin,parent_report:F.parentReport.pin,generic:F.supplierPeer.pin,generic_report:F.supplierReport.pin,double_context:F.doubleContext.pin},
  author_history:{preflight:F.preflightFailure.pin,correction:F.inputGroupingCorrection.pin,execution:F.authorExecution.pin},
  substantive_findings:findings,complete_input_identity:U.pin(JSON.stringify(I,null,2)+"\n"),
  activity:{native:0,host:0,source_edits:0,audit_edits:0,old_suite_replay:0,new_scalar_proofs:0}
 };
}
