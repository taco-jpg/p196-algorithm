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

function reviewOneReturn(I) {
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
 function defeqMap(label,type,expectedWidth="((U+3)+1)"){
  const u=/^∀\s+(\w+)\s*,/.exec(X.strip(type));
  if(!u)throw Error("Map is not universal "+label);
  const tail=X.split(X.strip(type).slice(u[0].length),"→");
  typed(label+" exact room",tail[0],u[1]+"<("+expectedWidth+")");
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

 const L=e3Linear(P),facts={},calls=[],rowEvidence=[],roomEvidence=[];
 let error=null,proof=null,selected=null;
 const findings=[];
 function fact(name,type,origin){facts[name]=type;localTypes.push({name,type,origin});return type;}
 function factType(term){const m=/^(\w+)((?:\.[12])*)$/.exec(term);if(!m||!facts[m[1]])throw Error("Unbound fact "+term);return X.project(facts[m[1]],m[2].split(".").filter(Boolean).map(Number));}
 function obtainNames(proof,term){const end=proof.indexOf("⟩ := "+term);if(end<0)throw Error("Missing obtain "+term);const start=proof.lastIndexOf("obtain ⟨",end);return proof.slice(start+8,end).split(",").map(s=>s.trim());}
 function destructure(label,term,type,names){
  const fields=chain(type);literal(label+" exact destructuring",obtainNames(proof,term),names);
  must("projection",label+" complete field count",fields.length,names.length);
  fields.forEach((t,n)=>fact(names[n],t,{kind:"conjunction projection",term,field:n}));
  projectionRecords.push({label,term,fields});return fields;
 }
 function internalRoom(label,type){
  const substitution={N:P.parse("27+widthSlack"),U:P.parse("28+widthSlack")};
  const normalized=L.relation(P.sub(P.parse(type),substitution),"derived-room");
  must("internal-room",label+" weak affine positivity",Object.values(normalized.vector).every(v=>v>=0),true);
  roomEvidence.push({label,type,substitution:"N=27+widthSlack; U=N+1; widthSlack:Nat",normalized});
 }
 function closedTruth(label,type){
  const t=P.norm(P.parse(type)),ok=t.op==="<"&&t.a.n!==undefined&&t.b.n!==undefined&&t.a.n<t.b.n;
  must("closed-index",label,ok,true);
 }

 function defeqPoint(label,type){
  const e=P.parse(type);must("definitional-map",label+" equality",e.op,"=");
  const aliases={};for(const[k,v]of Object.entries(E.aliases))aliases[k]=expandApps(P.sub(P.parse(v),aliases));
  const left=expandApps(P.sub(e.a,aliases)),right=expandApps(P.sub(e.b,aliases));
  must("definitional-map",label+" exact SAME row",P.key(left),P.key(right));
  return{type,expanded_left:P.show(left),expanded_right:P.show(right)};
 }
 function specializeForall(label,type,index){
  type=X.strip(type);const m=/^∀\s+(\w+)\s*,/.exec(type);if(!m)throw Error("Missing forall "+label);
  const body=X.subst(type.slice(m[0].length),{[m[1]]:String(index)}),a=X.split(body,"→");
  internalRoom(label+" room",a[0]);return{index,room:a[0],result:a[1]};
 }
 function expandedGuard(label,type){
  const call=P.parse(clean(type));
  must("guard-definition",label+" exact original symbol",call.app?.[0]?.v,"Direct196Nongrowth.DoubleLowGuard");
  must("guard-definition",label+" three operands",call.app.length,4);
  const dm=/^def DoubleLowGuard \(a s t : Nat\) : Prop :=\n([\s\S]*?)\n\n/m.exec(F.double.raw);if(!dm)throw Error("Missing original guard body");
  const result=P.sub(P.parse(dm[1]),{a:call.app[1],s:call.app[2],t:call.app[3]});
  projectionRecords.push({label,definition_source:F.double.pin,definition:dm[1],application:type,expanded:P.show(result)});
  return P.show(result);
 }

 try{
  for(const[k,v]of Object.entries(F)){const p=U.pin(v.raw);for(const field of["bytes","sha256","git_blob"])must("custody",k+" "+field,p[field],v.pin[field]);must("custody",k+" complete held read",v.custody.whole_read,true);}
  const fixed={source:E.source,audit:E.audit,parentSource:"42a73ff7c857faa5cd2c02949811016e3c626431",parentAudit:"972bd1b7ab03a32ec1346ac996be7dacc43a00d6",supplierSource:"411ecf1d0a0c04ec029fe985c0998e7b1d712aaf",supplierAudit:"7819a99a5c71e3f8a8b8a506c5dc8217bc3bac4c",parentPeer:"b8e4a7315f4e378d14ec76363839a8389f70a3e3",supplierPeer:"58493efc972ef08349f9c9ed206df3e21fce6795",double:"a10df83304707039c299ff7737d31a057e5f1749"};
  for(const[k,p]of Object.entries(fixed))literal("exact selected "+k,F[k].pin.git_blob,p);
  const src=F.source.raw,aud=F.audit.raw,ps=F.parentSource.raw,pa=F.parentAudit.raw;
  const S=H.signature(src,E.endpoint),PS=H.signature(ps,E.parentEndpoint),A=auditUniversal(aud),PA=auditUniversal(pa);
  const sb=H.binders(S.header,E.endpoint),pb=H.binders(PS.header,E.parentEndpoint);
  literal("original24 source parameters",sb.map(x=>x.name),E.original24);
  literal("whole unchanged source domain",S.binders,PS.binders);
  literal("whole unchanged expanded audit domain",A.domain,PA.domain);
  literal("original24 audit parameters",A.binders.map(x=>x.name),E.original24);
  sb.forEach((b,n)=>{literal("parent binder "+(n+1),b,pb[n]);literal("audit binder "+(n+1)+" name",A.binders[n].name,b.name);literal("audit binder "+(n+1)+" type",ws(A.binders[n].type),ws(b.type));});
  literal("only exact imports",[...src.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),[E.parentModule,E.supplierModule]);
  literal("audit exact import",[...aud.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),[E.module]);
  must("lexical","correct explicit namespace",src.includes("namespace "+E.module+"\n"),true);
  must("lexical","standard namespaces open",src.includes("open DecimalDigits FoldedDecimal DecimalZeroGap "),true);
  must("lexical","implicit control",src.includes("set_option autoImplicit false"),true);
  must("lexical","no new helper copy",/^private /m.test(src),false);
  literal("one public theorem",(src.match(/^theorem /gm)||[]).length,1);
  const inv=JSON.parse(F.inverse.raw),meta=JSON.parse(F.metadata.raw),ledger=JSON.parse(F.ledger.raw);
  for(const k of["source","audit","parentSource","parentAudit"])bind("whole inverse "+k,inv[k],k);
  for(const[k,newType,oldType]of[["source",S.result,PS.result],["audit",A.result,PA.result]]){
   const old=inv.palChange[k+"Old"],current=inv.palChange[k+"New"];
   literal(k+" unique old palindrome clause",count(oldType,old),1);literal(k+" unique current palindrome clause",count(newType,current),1);
   literal(k+" full inverse",newType.replace(current,old),oldType);literal(k+" full forward",oldType.replace(old,current),newType);
   const oa=X.split(old,"→"),ca=X.split(current,"→"),pair=X.split(ca[1],"∧");
   typed(k+" SAME palindrome clock",ca[0],"Palindrome (orbit 196 (t+7))");
   literal(k+" complete whole-parent conjunction",X.strip(pair[0]),X.strip(oa[1]));
  }
  literal("source whole header inverse",S.header.replace(E.endpoint,E.parentEndpoint).replace(inv.palChange.sourceNew,inv.palChange.sourceOld).trimEnd(),PS.header.trimEnd());
  const parentPal=X.strip(X.split(inv.palChange.sourceOld,"→")[1]),newPal=X.strip(X.split(inv.palChange.sourceNew,"→")[1]);
  const extra=X.split(newPal,"∧")[1],prefix=peel(extra,8,"new prefix"),tail=peel(prefix.result,4,"new inherited branch");
  selected=tail.result;
  [...prefix.conditions,...tail.conditions].forEach((t,n)=>typed("inherited condition "+(n+1),t,E.conditions[n]));
  literal("same nine public aliases",Object.keys(prefix.aliases),Object.keys(E.publicAliases));
  for(const[k,v]of Object.entries(prefix.aliases))typed("same public alias "+k,v,E.publicAliases[k]);
  const auditExtra=X.split(X.split(inv.palChange.auditNew,"→")[1],"∧")[1];
  literal("complete added audit type",ws(X.strip(auditExtra)),ws(X.strip(extra)));
  proof=src.slice(src.indexOf(S.header)+S.header.length+2,src.indexOf("\n#print axioms",src.indexOf(S.header))).trim();
  literal("complete new proof",proof,inv.proof);
  must("proof","no unchecked escape",/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(proof),false);
  literal("exact24 parent call",readCall(proof,E.parentEndpoint,24).args,E.original24);
  const pp=ps.slice(ps.indexOf(PS.header)+PS.header.length+2);
  literal("same8 witness and stop reconstruction",proof.slice(proof.indexOf("  refine ⟨hParent.1"),proof.indexOf("  have hExisting")),pp.slice(pp.indexOf("  refine ⟨hParent.1"),pp.indexOf("  have hExisting")));
  snippet(proof,"whole parent kept","have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩");
  literal("same ten proof aliases",[...proof.matchAll(/^  let (\w+) := ([^\n]+)$/gm)].map(m=>[m[1],m[2]]),Object.entries(E.aliases));
  literal("all introductions",[...proof.matchAll(/^  intro ([^\n]+)$/gm)].map(m=>m[1]),["hr6 hD5 hThird","hM11 hGroup hF6","hPal",E.conditionNames.slice(0,8).join(" "),E.conditionNames.slice(8).join(" ")]);
  typed("inherited width27",X.project(parentPal,E.paths.width27),"27≤N");
  snippet(proof,"exact width projection","have hN27 : 27≤N := hExisting."+E.paths.width27.join("."));
  must("internal-room","retained U=N+1",S.result.includes("U=N+1"),true);
  const inheritedResults={};
  for(const[key,name,n]of[["smallReturn","hSmall",12],["wholeFuture","hWhole",10],["nongrowingReturn","hReturn",12],["inlet","hInlet",10]]){
   const type=X.project(parentPal,E.paths[key]),pre=peel(type,8,key+" prefix"),post=peel(pre.result,n-8,key+" suffix"),types=[...pre.conditions,...post.conditions];
   const args=readCall(proof,"hExisting."+E.paths[key].join("."),n).args;
   literal(name+" exact condition operands",args,E.conditionNames.slice(0,n));
   types.forEach((t,i)=>{typed(name+" condition "+(i+1),t,E.conditions[i]);typedArguments.push({call:name,index:i+1,argument:args[i],expected_type:t});});
   for(const[k,v]of Object.entries(pre.aliases))typed(name+" SAME alias "+k,v,E.aliases[k]);
   inheritedResults[name]=post.result;fact(name,post.result,{kind:"exact retained projection",path:E.paths[key]});
  }
  const frame=destructure("SAME19 frame","hInlet.1",X.project(inheritedResults.hInlet,[1]),E.frameNames);
  frame.forEach((t,n)=>{if(n===0)literal("SAME complete iterPair",ws(t),ws(E.frameTypes[n]));else typed("frame field "+(n+1),t,E.frameTypes[n]);});
  const guards=X.project(inheritedResults.hInlet,[2,2,2,2,2]);
  typed("exact original universal guard",guards,E.guardType);
  snippet(proof,"universal guard exact projection","have hGuards := hInlet.2.2.2.2.2");
  fact("hGuards",guards,{kind:"exact retained universal guard"});
  const small=destructure("complete two-row result","hSmall",inheritedResults.hSmall,E.smallNames),out=chain(selected);
  must("row-retention","old common plus two alternatives",small.length,7);
  must("row-retention","new common plus full twelve-field row",out.length,18);
  for(let n=0;n<6;n++){typed("same common field "+(n+1),small[n],E.common[n]);typed("retained common field "+(n+1),out[n],small[n]);}
  snippet(proof,"literal common assembly","refine ⟨hQL20,hQL21,hQB19,hSL20,hSB19,hVAux20,?_⟩");
  const rows=chain(small[6],"∨"),outRow=X.project(selected,Array(6).fill(2));
  literal("two old rows",rows.length,2);literal("surviving row whole unchanged",X.strip(outRow),X.strip(rows[0]));
  literal("surviving row field count",chain(outRow).length,12);
  snippet(proof,"only two exact branches","rcases hCases with hOne | hTwo\n  · exact hOne\n  · exfalso");
  const two=destructure("exact excluded Q-two row","hTwo",rows[1],E.twoNames);
  typed("excluded Q predecessor",factType("hQTwo"),"qq 21=2");
  typed("excluded S current coefficient",factType("hSTwelve"),"ss 21=12");
  typed("excluded Q lower22",factType("hQL22"),"carry qq 22=0");
  typed("excluded S lower22",factType("hSL22"),"carry ss 22=1");
  typed("excluded Q reflected21",factType("hQB21"),"backCarry qq (U+3) 21=0");
  typed("excluded S reflected22",factType("hSB22"),"backCarry ss ((U+3)+1) 22=0");
  const ret=destructure("complete nongrowing return","hReturn",inheritedResults.hReturn,E.returnNames),returnRows=chain(ret[8],"∨");
  literal("three inherited return rows",returnRows.length,3);
  typed("V lower22 from common return",factType("hVL22"),"carry vv 22=0");
  const rf=returnRows.map(r=>chain(r));
  literal("return row arities",rf.map(x=>x.length),[6,5,6]);
  typed("return S-eleven",rf[0][0],"ss 21=11");typed("return S-twelve",rf[1][0],"ss 21=12");typed("return S-nine",rf[2][0],"ss 21=9");
  typed("middle return zero Vback22",rf[1][3],"backCarry vv ((U+3)+1) 22=0");
  snippet(proof,"exact return three-way split","rcases hNextRows with hEleven | hTwelve | hNine");
  snippet(proof,"middle return exact selected projection","obtain ⟨_hSTwelve,_hV19,_hV21,hVB22,_hW21⟩ := hTwelve\n        exact hVB22");
  for(const [name,row]of[["hEleven",rf[0]],["hNine",rf[2]]]){
   const a=P.parse(factType("hSTwelve")),b=P.parse(row[0]);
   must("new-row-contradiction",name+" same S21 term",P.key(a.a),P.key(b.a));
   must("new-row-contradiction",name+" different fixed values",a.b.n!==undefined&&b.b.n!==undefined&&a.b.n!==b.b.n,true);
   rowEvidence.push({branch:name,actual_hypotheses:[factType("hSTwelve"),row[0]],certificate:{same_lhs:true,values:[a.b.n,b.b.n],distinct:true}});
  }
  const vm=/have hVB22\s*:\s*([\s\S]*?)\s*:= by/.exec(proof);if(!vm)throw Error("Missing Vback22 declared type");
  typed("Vback22 exact declared result",vm[1],rf[1][3]);fact("hVB22",vm[1],{kind:"three return branches; two fixed S contradictions; middle exact projection"});
  const wholeFields=chain(inheritedResults.hWhole);
  literal("wholeW six retained fields",wholeFields.length,6);
  typed("wholeW exact admissibility",wholeFields[0],"Admissible ((U+3)+1) futureW");
  const wholeBack=X.project(inheritedResults.hWhole,[2,2,2,1]);
  typed("wholeW exact universal reflected zero",wholeBack,"∀ i, i≤(U+3)+1 → backCarry futureW ((U+3)+1) i=0");
  snippet(proof,"wholeW reflected projection at22","hWhole.2.2.2.1 22 (by omega)");
  const wapp=specializeForall("wholeW reflected22",wholeBack,22);
  const wm=/have hWB22\s*:\s*([\s\S]*?)\s*:=\s*\n/.exec(proof);if(!wm)throw Error("Missing Wback22 declaration");
  typed("wholeW reflected22 resulting type",wm[1],wapp.result);fact("hWB22",wm[1],{kind:"wholeW universal reflected-zero specialization",...wapp});
  typedArguments.push({call:"hWhole.2.2.2.1",index:1,argument:"22",expected_type:"Nat"},{call:"hWhole.2.2.2.1",index:2,argument:"(by omega)",expected_type:wapp.room});
  const G=H.signature(F.supplierSource.raw,E.supplierEndpoint),gb=H.binders(G.header,E.supplierEndpoint),GA=H.signature(F.supplierAudit.raw,"audit_"+E.supplierEndpoint);
  literal("full21 exact formal names",gb.map(x=>x.name),E.supplierFormals);
  literal("complete21 audit domain",ws(GA.binders),ws(G.binders));literal("complete21 audit result",GA.result,G.result);
  literal("supplier source unchanged closed interface",gb.length,21);
  const ca=readCall(proof,E.supplierEndpoint,21);literal("new full21 actual operands",ca.args,E.supplierArguments);literal("new full21 terminal application",ca.remaining.trim(),"");
  const subst={},callRecord={endpoint:E.supplierModule+"."+E.supplierEndpoint,arity:21,arguments:[]};
  for(let n=0;n<gb.length;n++){
   const b=gb[n],term=ca.args[n],type=X.subst(b.type,subst);let evidence;
   if(n<4){literal("function formal "+(n+1),type,"Nat → Nat");literal("SAME actual row "+(n+1),term,["qq","ss","vv","futureW"][n]);evidence={kind:"SAME aliases",definition:E.aliases[term]};}
   else if(n<6){literal("Nat formal "+(n+1),type,"Nat");literal("Nat actual "+(n+1),term,["(U+3)","22"][n-4]);evidence={kind:"exact width/index"};}
   else if(n===10){
    literal("exact room pair",term,"⟨by decide,by omega⟩");const room=chain(type);literal("room pair fields",room.length,2);closedTruth("positive22",room[0]);internalRoom("strict column22",room[1]);evidence={kind:"closed positive index and retained width27",fields:room};
   }else if(n>=14&&n<=16){
    literal("point map proof "+b.name,term,"rfl");evidence={kind:"definitional point map",...defeqPoint(b.name,type)};
   }else if(n===18){
    const actual=E.supplierArguments[n].slice(1,-1).split(","),fields=chain(type);literal("lower tuple field count",actual.length,fields.length);
    fields.forEach((t,k)=>typed("lower tuple "+(k+1),factType(actual[k]),t));evidence={kind:"exact lower projections",fields:actual.map((t,k)=>({term:t,type:factType(t),expected:fields[k]}))};
   }else if(n===19){
    const actual=E.supplierArguments[n].slice(1,-1).split(","),fields=chain(type);literal("reflected tuple field count",actual.length,fields.length);
    fields.forEach((t,k)=>typed("reflected tuple "+(k+1),factType(actual[k]),t));evidence={kind:"exact reflected projections",fields:actual.map((t,k)=>({term:t,type:factType(t),expected:fields[k]}))};
   }else if(n===20){
    literal("sole inherited guard22 call",term,"(hGuards 22 (by omega))");const guardAt=specializeForall("guard22",guards,22),expanded=expandedGuard("guard22",guardAt.result);
    typed("complete original guard definition",expanded,type);evidence={kind:"inherited universal guard; literal definition expansion",...guardAt,expanded};
    typedArguments.push({call:"hGuards",index:1,argument:"22",expected_type:"Nat"},{call:"hGuards",index:2,argument:"(by omega)",expected_type:guardAt.room});
   }else{typed("full21 premise "+b.name,factType(term),type);evidence={kind:"exact available projection",available_type:factType(term)};}
   const record={index:n+1,formal:b.name,argument:term,type,evidence};callRecord.arguments.push(record);typedArguments.push({call:"new21",...record});subst[b.name]=term;
  }
  literal("contradiction supplier result",X.subst(G.result,subst),"False");calls.push(callRecord);
  literal("no new caller premise",ledger.newCallerPremises,[]);literal("no new guard premise",ledger.newGuardPremises,[]);
  literal("Foundation calls absent",ledger.foundationCalls,[]);literal("sole old guard22 index",ledger.guardIndices,[22]);
  literal("actual proof consumes only guard22",[...proof.matchAll(/\(hGuards (\d+) \(by omega\)\)/g)].map(x=>+x[1]),[22]);
  literal("arithmetic leaves count",(proof.match(/\bomega\b/g)||[]).length,5);
  literal("closed decide count",(proof.match(/\bdecide\b/g)||[]).length,1);
  literal("no other arithmetic rewriting",/\b(?:simp|simpa|rw|by_cases|induction)\b/.test(proof),false);
  const outAst=P.parse(outRow),flat=P.chain(outAst),freeTerms=["backCarry ss ((U+3)+1) 22","backCarry vv ((U+3)+1) 22"];
  for(const t of freeTerms){
   must("free-port","surviving row retains "+t,outRow.includes(t),true);
   must("free-port","no added direct fixed equality for "+t,flat.some(x=>x.op==="="&&P.key(x.a)===P.key(P.parse(t))&&x.b.n!==undefined),false);
  }
  const cs=proof.indexOf("  change "),ce=proof.indexOf("\n  intro hSFour",cs);
  typed("exact changed goal",proof.slice(cs+9,ce),E.conditions.slice(8).join(" → ")+" → "+selected);
  literal("single changed goal",count(proof,"  change "),1);
  literal("all24 audit application",readCall(aud.slice(aud.indexOf(":= by"),aud.indexOf("\n#print axioms")),E.module+"."+E.endpoint,24).args,E.original24);
  literal("one fully qualified audit query",aud.match(/^#print axioms .+$/gm),["#print axioms "+E.module+"."+E.endpoint]);
  literal("source query",src.match(/^#print axioms .+$/gm),["#print axioms "+E.endpoint]);
  literal("ledger original24",ledger.original24,E.original24);literal("ledger SAME8/stop",ledger.sameWitnesses,[...E.witnesses,"matchedStop"]);
  literal("ledger exact paths",ledger.paths,E.paths);
  literal("ledger exact extra",ws(X.strip(ledger.extra)),ws(X.strip(extra)));
  literal("ledger exact21 call",ledger.calls.map(x=>[x.endpoint,x.arity,x.actualArguments]),[[E.supplierEndpoint,21,E.supplierArguments]]);
  literal("metadata24",meta.endpoints[0].arguments,E.original24);
  literal("metadata full source type",ws(meta.endpoints[0].complete_type),ws("∀ "+S.binders+", "+S.result));
  literal("metadata full audit type",ws(meta.endpoints[0].expanded_audit_type),ws("∀ "+A.domain+", "+A.result));
  const pr=JSON.parse(F.parentReport.raw),sr=JSON.parse(F.supplierReport.raw),sp=JSON.parse(F.supplierPeer.raw),late=JSON.parse(F.lateBinding.raw);
  literal("closed parent440/17",[pr.checks,pr.findings],[440,17]);literal("closed parent decision",pr.decision,"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED");
  bind("closed parent source",pr.source,"parentSource");bind("closed parent audit",pr.audit,"parentAudit");
  literal("closed supplier178/14",[sr.checks,sr.findings],[178,14]);literal("closed supplier decision",sr.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  bind("closed supplier source",sr.source,"supplierSource");bind("closed supplier audit",sr.audit,"supplierAudit");
  literal("supplier scoped metrics",[sp.metrics.checks,sp.metrics.findings,sp.metrics.public_arguments],[178,14,21]);
  bind("late source",late.source,"source");bind("late audit",late.audit,"audit");
  bind("late parent peer",late.parent.reproduction,"parentPeer");bind("late parent report",late.parent.report,"parentReport");
  bind("late supplier peer",late.supplier.peer_reproduction,"supplierPeer");bind("late supplier report",late.supplier.peer_report,"supplierReport");
  literal("historical pending retained",ledger.supplierQualifications.parent.status,"AUTHOR216_12_INDEPENDENT_PENDING");
  literal("late source-only dependency219",late.dependency219_native,"unbound");
  const ar=JSON.parse(F.authorReport.raw),ae=JSON.parse(F.authorExecution.raw),am=JSON.parse(F.authorRepro.raw),br=JSON.parse(F.buildReceipt.raw);
  bind("author source",am.source,"source");bind("author audit",am.audit,"audit");bind("author report",am.report,"authorReport");bind("author execution",am.execution,"authorExecution");
  literal("author265/12",[ar.checks,ar.findings],[265,12]);
  literal("author two exact selected reports",[ae.selected_verifier_invocations,ae.whole_reports_identical],[2,true]);
  ae.selected_reports.forEach((p,n)=>bind("selected author report "+n,p,"authorReport"));
  literal("author failed attempt counts",[ae.total_execution_attempts,ae.reconstruction_failures,ae.prior_checker_failures],[5,1,2]);
  literal("author source/audit/input untouched",[am.source_corrections,am.audit_corrections,am.input_corrections],[0,0,0]);
  literal("author correction scope",[am.checker_corrections,am.reconstruction_adapter_corrections],[2,1]);
  literal("build two whole equal",[br.selected_completed_builds,br.all_whole_outputs_identical],[2,true]);
  bind("build source",br.outputs.source,"source");bind("build audit",br.outputs.audit,"audit");
  for(const[k,n]of[["reconstructionFailure",1],["qualifiedGuardFailure",2],["authorityEnvelopeFailure",3]]){const f=JSON.parse(F[k].raw);literal(k+" exact invocation",f.invocation,n);bind(k+" unchanged source",f.source,"source");bind(k+" unchanged audit",f.audit,"audit");literal(k+" no native",f.native,0);}
  for(const k of["envelopeCorrection","qualifiedGuardCorrection","authorityEnvelopeCorrection"]){const h=JSON.parse(F[k].raw);literal(k+" source unchanged",h.source_changed,false);literal(k+" audit unchanged",h.audit_changed,false);literal(k+" input unchanged",h.input_changed,false);literal(k+" native0",h.native,0);}
  literal("failure is before selected source review only",JSON.parse(F.envelopeCorrection.raw).verifier_invocations_in_failed_attempt,0);
  const point=JSON.parse(F.freePortHistory.raw);
  literal("local point history not global realization",point.global_actual_realization,false);literal("local point no enumeration",point.new_enumeration,0);literal("local point no native",point.native,0);
  literal("no native/old suite/new enumeration",[am.native,am.old_suite_replay,am.new_enumeration],[0,0,0]);
  findings.push(
   "The entire original24 source domain and fully quantified audit domain are unchanged.",
   "Exact whole source/audit inverses recover the closed C440 parent, retained as the first conjunct.",
   "The SAME eight witnesses, matchedStop, canonical row aliases and selected palindrome clock are unchanged.",
   "The new implication uses only the inherited D19three/D20seventeen branch, without a new caller or guard.",
   "All44 inherited conditional arguments and19 frame fields are checked against the exact parent result.",
   "All six common return fields and the complete Q21one/S21eleven row are retained literally.",
   "Only the Q21two/S21twelve alternative is eliminated.",
   "That excluded row itself supplies Q lower22zero, S lower22one, Q reflected21zero and S reflected22zero.",
   "The three inherited S/V/W return alternatives derive V reflected22zero: the eleven/nine alternatives contradict S21twelve; the twelve alternative gives the exact projection.",
   "The inherited wholeW theorem supplies the SAME futureW admissibility and reflected22zero within its finite width.",
   "The full21 application uses the exact Q/S/V/futureW functions, common width U+3 and index22, with every argument typed.",
   "All three point maps are definitional after SAME alias expansion. Q21two is exactly the supplier predecessor at22.",
   "The original universal S22 DoubleLowGuard expands definitionally to the supplier guard; no S23 or extra guard is assumed.",
   "All strict or inclusive room obligations follow internally from retained27<=N and U=N+1.",
   "The surviving Sback22 and Vback22 remain in their previous inequality and are not fixed. The retained local point history is not promoted to array or orbit existence.",
   "The imported audit applies all24 arguments and retains its fully qualified axiom query; parent440 and supplier178 authorities are bound separately.",
   "The one reconstruction-envelope failure and two checker-only corrections are preserved. Source/audit remain unchanged; no old proof, native execution, activation or global branch closure is claimed."
  );
 }catch(e){error=String(e.stack||e);}
 return{
  schema:"verification387-actual-one-return21-independent-review-v1",reviewer:387,
  decision:error?"FAILED_SOURCE_REVIEW":"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",error,checks:checks.length,findings:findings.length,
  source:F.source.pin,audit:F.audit.pin,module:E.module,endpoint:E.endpoint,
  original24:24,full21_arguments:21,inherited_condition_arguments:44,audit_arguments:24,
  check_records:checks,typed_arguments:typedArguments,projections:projectionRecords,local_types:localTypes,
  new_calls:calls,new_row_contradictions:rowEvidence,internal_rooms:roomEvidence,
  complete_added_conclusion:selected,substantive_findings:findings,
  complete_input_identity:U.pin(JSON.stringify(I,null,2)+"\n"),
  reused:{parent:F.parentPeer.pin,parent_report:F.parentReport.pin,supplier:F.supplierPeer.pin,supplier_report:F.supplierReport.pin},
  source_qualification:{source_only:true,native:0,host:0,old_generic_or_parent_suite_replay:0,actual_source_edits:0,dependency219_native:"unbound",historical_author_pending_labels_preserved:true}
 };
}
