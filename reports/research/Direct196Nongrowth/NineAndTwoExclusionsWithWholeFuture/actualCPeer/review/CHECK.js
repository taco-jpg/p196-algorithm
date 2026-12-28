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

function reviewSmallReturn(I) {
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
 try{
  for(const[k,v]of Object.entries(F)){const p=U.pin(v.raw);for(const field of["bytes","sha256","git_blob"])must("custody",k+" "+field,p[field],v.pin[field]);must("custody",k+" complete held read",v.custody.whole_read,true);}
  const fixed={source:E.source,audit:E.audit,parentSource:"4d8e505e532d71874406e028fd27a6bc6d164374",parentAudit:"0ad4b0d91e0b69c0d5dce905f315b867a0dc1216",supplierSource:"7e8c96ef7ed804eb4a75fec466146cd2f5430c7e",supplierAudit:"8329c14287c78aca8df3896e1f89eb48e71ae327",parentPeer:"a5ccf3d0df11db3bad3e0ce10668a97f8185647c",supplierPeer:"f45d1bd38114fca9933f5d7c9791571d4ff5a99d"};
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
  literal("same nine aliases",Object.keys(prefix.aliases),Object.keys(E.aliases));
  for(const[k,v]of Object.entries(prefix.aliases))typed("same alias "+k,v,E.aliases[k]);
  const auditExtra=X.split(X.split(inv.palChange.auditNew,"→")[1],"∧")[1];
  literal("complete added audit type",ws(X.strip(auditExtra)),ws(X.strip(extra)));
  proof=src.slice(src.indexOf(S.header)+S.header.length+2,src.indexOf("\n#print axioms",src.indexOf(S.header))).trim();
  literal("complete new proof",proof,inv.proof);
  must("proof","no unchecked escape",/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(proof),false);
  literal("exact24 parent call",readCall(proof,E.parentEndpoint,24).args,E.original24);
  const pp=ps.slice(ps.indexOf(PS.header)+PS.header.length+2);
  literal("same8 witness and stop reconstruction",proof.slice(proof.indexOf("  refine ⟨hParent.1"),proof.indexOf("  have hExisting")),pp.slice(pp.indexOf("  refine ⟨hParent.1"),pp.indexOf("  have hExisting")));
  snippet(proof,"whole parent kept","have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩");
  literal("same alias definitions",[...proof.matchAll(/^  let (\w+) := ([^\n]+)$/gm)].map(m=>[m[1],m[2]]),Object.entries(E.aliases));
  literal("all introductions",[...proof.matchAll(/^  intro ([^\n]+)$/gm)].map(m=>m[1]),["hr6 hD5 hThird","hM11 hGroup hF6","hPal",E.conditionNames.slice(0,8).join(" "),E.conditionNames.slice(8).join(" ")]);
  typed("inherited width27",X.project(parentPal,E.paths.width27),"27≤N");
  snippet(proof,"exact width projection","have hN27 : 27≤N := hExisting."+E.paths.width27.join("."));
  must("internal-room","retained U=N+1",S.result.includes("U=N+1"),true);
  const inheritedResults={};
  for(const[key,name,n]of[["guardedReturn","hGuarded",12],["rawCorridor","hCorridor",12],["inlet","hInlet",10]]){
   const type=X.project(parentPal,E.paths[key]),pre=peel(type,8,key+" prefix"),post=peel(pre.result,n-8,key+" suffix"),types=[...pre.conditions,...post.conditions];
   const args=readCall(proof,"hExisting."+E.paths[key].join("."),n).args;
   literal(name+" exact condition operands",args,E.conditionNames.slice(0,n));
   types.forEach((t,i)=>{typed(name+" condition "+(i+1),t,E.conditions[i]);typedArguments.push({call:name,index:i+1,argument:args[i],expected_type:t});});
   for(const[k,v]of Object.entries(pre.aliases))typed(name+" SAME alias "+k,v,E.aliases[k]);
   inheritedResults[name]=post.result;fact(name,post.result,{kind:"exact retained projection",path:E.paths[key]});
  }
  const frame=destructure("SAME19 frame","hInlet.1",X.project(inheritedResults.hInlet,[1]),E.frameNames);
  frame.forEach((t,n)=>{if(n===0)literal("SAME complete iterPair",ws(t),ws(E.frameTypes[n]));else typed("frame field "+(n+1),t,E.frameTypes[n]);});
  const guarded=destructure("complete guarded result","hGuarded",inheritedResults.hGuarded,E.guardedNames),out=chain(selected);
  must("row-retention","guarded common plus alternatives",guarded.length,7);must("row-retention","new common plus alternatives",out.length,7);
  for(let n=0;n<6;n++){typed("same common field "+(n+1),guarded[n],E.common[n]);typed("retained common field "+(n+1),out[n],guarded[n]);}
  snippet(proof,"literal common assembly","refine ⟨hQL20,hQL21,hQB19,hSL20,hSB19,hVAux20,?_⟩");
  const rows=chain(guarded[6],"∨"),outRows=chain(out[6],"∨");
  literal("three original guarded rows",rows.length,3);literal("two surviving rows",outRows.length,2);
  literal("first row whole unchanged",X.strip(outRows[0]),X.strip(rows[0]));literal("second row whole unchanged",X.strip(outRows[1]),X.strip(rows[1]));
  literal("surviving row field counts",outRows.map(r=>chain(r).length),[12,13]);
  snippet(proof,"full guarded split","rcases hCases with hOne | hTwo | hNine");
  snippet(proof,"first two rows returned literally","· exact Or.inl hOne\n  · exact Or.inr hTwo\n  · exfalso");
  const nine=destructure("exact excluded row","hNine",rows[2],E.nineNames);
  typed("excluded Q predecessor",factType("hQ21"),"qq 21=9");
  typed("excluded Q lower next",factType("hQL22"),"carry qq 22=1");
  typed("excluded Q reflected predecessor",factType("hQB21"),"backCarry qq (U+3) 21=1");
  typed("excluded S reflected current",factType("hSB22"),"backCarry ss ((U+3)+1) 22=1");
  const raw=destructure("raw corridor result","hCorridor",inheritedResults.hCorridor,E.rawNames),rrows=chain(raw[4],"∨");
  literal("three exact raw rows",rrows.length,3);
  snippet(proof,"exact raw split","rcases hRawCases with hRawOne | hRawZero | hRawNine");
  const rb=[];
  ["hRawOne","hRawZero","hRawNine"].forEach((name,n)=>rb.push(destructure("raw branch "+n,name,rrows[n],E.rawBranchNames[n])));
  typed("first incompatible raw row",rb[0][7],"qq 21=1 ∨ qq 21=2");
  typed("second incompatible raw row",rb[1][7],"qq 21=18");
  typed("third raw lower R22",rb[2][4],"carry rr 22=0");
  typed("third raw reflected R22",rb[2][6],"backCarry rr (U+3) 22=1");
  typed("third raw Q21",rb[2][7],"qq 21=9");
  const qKnown=P.parse(factType("hQ21"));
  for(const [branch,type]of[["rawOne.first",chain(rb[0][7],"∨")[0]],["rawOne.second",chain(rb[0][7],"∨")[1]],["rawZero",rb[1][7]]]){
   const c=P.parse(type);must("new-contradiction",branch+" same Q column",P.key(c.a),P.key(qKnown.a));must("new-contradiction",branch+" fixed different values",c.b.n!==undefined&&qKnown.b.n!==undefined&&c.b.n!==qKnown.b.n,true);
   rowEvidence.push({branch,hypotheses:[factType("hQ21"),type],certificate:{equal_lhs:true,left_value:qKnown.b.n,right_value:c.b.n,unequal:true}});
  }
  const rn=/have hRNext\s*:\s*([\s\S]*?)\s*:= by/.exec(proof);if(!rn)throw Error("Missing R-next type");
  typed("RNext exact pair",rn[1],"carry rr 22=0 ∧ backCarry rr (U+3) 22=1");
  fact("hRNext",rn[1],{kind:"two incompatible rows eliminated; third exact pair"});
  snippet(proof,"third branch actual pair","exact ⟨hRL22,hRB22⟩");
  typed("R pair first proof",factType("hRL22"),X.project(factType("hRNext"),[1]));
  typed("R pair second proof",factType("hRB22"),X.project(factType("hRNext"),[2]));
  const G=H.signature(F.supplierSource.raw,E.supplierEndpoint),gb=H.binders(G.header,E.supplierEndpoint),GA=X.signature(F.supplierAudit.raw,"",true);
  literal("full20 exact formal names",gb.map(x=>x.name),["r","q","s","N","j","hr","hq","hs","hj0","hj","hRNG","hQG","hRQ","hQS","hLR","hBR","hLQ","hQP","hBQP","hBS"]);
  literal("complete20 imported audit domain",ws(GA.binders),ws(G.binders));literal("complete20 audit result",GA.result,G.result);
  const ca=readCall(proof,E.supplierEndpoint,20);literal("new full20 actual operands",ca.args,E.supplierArguments);literal("new full20 terminal application",ca.remaining.trim(),"");
  const subst={},callRecord={endpoint:E.supplierModule+"."+E.supplierEndpoint,arity:20,arguments:[]};
  for(let n=0;n<gb.length;n++){
   const b=gb[n],term=ca.args[n],type=X.subst(b.type,subst);let evidence;
   if(n<3){literal("function formal "+(n+1),type,"Nat → Nat");literal("same actual row "+(n+1),term,["rr","qq","ss"][n]);evidence={kind:"SAME aliases",definition:E.aliases[term]};}
   else if(n<5){literal("Nat formal "+(n+1),type,"Nat");literal("Nat actual "+(n+1),term,["(U+3)","22"][n-3]);evidence={kind:"exact width/index"};}
   else if(n===8){literal("positive22 proof",term,"(by decide)");closedTruth("positive22",type);evidence={kind:"closed natural inequality"};}
   else if(n===9){literal("internal22 room proof",term,"(by omega)");internalRoom("room22",type);evidence={kind:"retained27 width and exact clock"};}
   else if(n===12||n===13){literal("global callback proof "+b.name,term,"(fun _ _ => rfl)");evidence={kind:"definitional universal callback",...defeqMap(b.name,type,"U+3")};}
   else{typed("full20 premise "+b.name,factType(term),type);evidence={kind:"exact available projection",available_type:factType(term)};}
   const record={index:n+1,formal:b.name,argument:term,type,evidence};callRecord.arguments.push(record);typedArguments.push({call:"new20",...record});subst[b.name]=term;
  }
  literal("contradiction supplier result",X.subst(G.result,subst),"False");calls.push(callRecord);
  must("no-strengthening","current reflected Q is not public premise",gb.some(b=>/backCarry q N j/.test(b.type)),false);
  literal("current reflected Q22 unused",count(proof,"_hQB22"),1);
  literal("no new fixed guard consumption",ledger.guardIndices,[]);
  literal("no new caller premise",ledger.newCallerPremises,[]);
  literal("no new guard premise",ledger.newGuardPremises,[]);
  literal("Foundation calls absent",ledger.foundationCalls,[]);
  literal("only two contradiction omega and one room omega",(proof.match(/\bomega\b/g)||[]).length,3);
  literal("only one decide",(proof.match(/\bdecide\b/g)||[]).length,1);
  literal("no other arithmetic rewriting",/\b(?:simp|simpa|rw|by_cases|induction)\b/.test(proof),false);
  const cs=proof.indexOf("  change "),ce=proof.indexOf("\n  intro hSFour",cs);
  typed("exact changed goal",proof.slice(cs+9,ce),E.conditions.slice(8).join(" → ")+" → "+selected);
  literal("single changed goal",count(proof,"  change "),1);
  literal("all24 audit application",readCall(aud.slice(aud.indexOf(":= by"),aud.indexOf("\n#print axioms")),E.module+"."+E.endpoint,24).args,E.original24);
  literal("one fully qualified audit query",aud.match(/^#print axioms .+$/gm),["#print axioms "+E.module+"."+E.endpoint]);
  literal("source query",src.match(/^#print axioms .+$/gm),["#print axioms "+E.endpoint]);
  literal("ledger original24",ledger.original24,E.original24);literal("ledger SAME8/stop",ledger.sameWitnesses,[...E.witnesses,"matchedStop"]);
  literal("ledger exact paths",ledger.paths,E.paths);
  literal("ledger exact extra",ws(X.strip(ledger.extra)),ws(X.strip(extra)));
  literal("ledger exact20 call",ledger.calls.map(x=>[x.endpoint,x.arity,x.actualArguments]),[[E.supplierEndpoint,20,E.supplierArguments]]);
  literal("metadata24",meta.endpoints[0].arguments,E.original24);
  literal("metadata full source type",ws(meta.endpoints[0].complete_type),ws("∀ "+S.binders+", "+S.result));
  literal("metadata full audit type",ws(meta.endpoints[0].expanded_audit_type),ws("∀ "+A.domain+", "+A.result));
  const pr=JSON.parse(F.parentReport.raw),sr=JSON.parse(F.supplierReport.raw),sbinding=JSON.parse(F.supplierBinding.raw);
  literal("closed parent389/17",[pr.checks,pr.findings],[389,17]);literal("closed parent decision",pr.decision,"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED");bind("closed parent source",pr.source,"parentSource");bind("closed parent audit",pr.audit,"parentAudit");
  literal("closed extraction345/10",[sr.check_count,sr.finding_count],[345,10]);literal("closed extraction decision",sr.decision,"PASS");bind("closed extraction source",sbinding.source,"supplierSource");bind("closed extraction audit",sbinding.audit,"supplierAudit");
  literal("historical parent pending remains",ledger.supplierQualifications.parent.status,"AUTHOR153_12_INDEPENDENT_PENDING");
  literal("historical extraction pending remains",ledger.supplierQualifications.generic.status,"LITERAL_PRIVATE20_EXTRACTION_AUTHOR_SEAL_PENDING");
  const ar=JSON.parse(F.authorReport.raw),ae=JSON.parse(F.authorExecution.raw),am=JSON.parse(F.authorRepro.raw),br=JSON.parse(F.buildReceipt.raw);
  bind("author source",am.source,"source");bind("author audit",am.audit,"audit");bind("author report",am.report,"authorReport");bind("author execution",am.execution,"authorExecution");
  literal("author216/12",[ar.checks,ar.findings],[216,12]);literal("author two identical reports",[ae.selected_reports,ae.whole_reports_identical],[2,true]);
  literal("author no correction",[am.source_corrections,am.audit_corrections,am.checker_corrections],[0,0,0]);
  literal("author no native/replay",[am.native,am.old_suite_replay,am.new_enumeration],[0,0,0]);
  findings.push(
   "The full original24 source domain and expanded audit are unchanged from actualWholeW.",
   "Complete source and audit inverses recover the exact parent; the entire parent result remains the first conjunct.",
   "All eight original witnesses, matchedStop and the canonical row functions are reused literally.",
   "The new implication uses the existing D19three/D20seventeen branch, with no new public caller or guard.",
   "The exact guard-return, raw-corridor, inlet and width27 projections are checked against the retained parent type.",
   "All34 inherited conditional arguments and all19 frame projections match their exact types.",
   "The six common guarded fields and the two surviving one/two rows are retained literally, including their distinct free-port bounds.",
   "Only the third Q21nine/S21nine row is excluded.",
   "Within that third row, the raw Q21one/two and Q21eighteen cases contradict Q21nine; the remaining raw case gives lowerR22zero and reflectedR22one.",
   "The full20 application supplies the exact R/Q/S functions, common width U+3 and index22.",
   "Both universal row-map callbacks are definitional after SAME alias expansion; they do not add actual map assumptions.",
   "The exact Q21 predecessor, Q lower22, reflectedQ21 and reflectedS22 arguments are preserved.",
   "Current reflectedQ22 is not a full20 premise and is unused in the new contradiction.",
   "Room22 is derived internally from retained27<=N and U=N+1; the positivity check is closed arithmetic.",
   "The full imported audit applies all24 arguments and has one fully qualified axiom query.",
   "Parent389/17 and public20 extraction345/10 are separately bound while immutable author pending labels remain preserved.",
   "This review adds no generic scalar reproof, native compilation, activation, genealogy audit or global branch-closure claim."
  );
 }catch(e){error=String(e.stack||e);}
 return{
  schema:"verification387-actual-small-return20-independent-review-v1",reviewer:387,
  decision:error?"FAILED_SOURCE_REVIEW":"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",error,checks:checks.length,findings:findings.length,
  source:F.source.pin,audit:F.audit.pin,module:E.module,endpoint:E.endpoint,
  original24:24,full20_arguments:20,inherited_condition_arguments:34,audit_arguments:24,
  check_records:checks,typed_arguments:typedArguments,projections:projectionRecords,local_types:localTypes,
  new_calls:calls,new_case_contradictions:rowEvidence,internal_room:roomEvidence,
  full_new_result:selected,substantive_findings:findings,
  complete_input_identity:U.pin(JSON.stringify(I,null,2)+"\n"),
  reused:{parent:F.parentPeer.pin,parent_report:F.parentReport.pin,extraction:F.supplierPeer.pin,extraction_report:F.supplierReport.pin},
  activity:{source_edits:0,audit_edits:0,native:0,host:0,old_suite_replay:0,generic_scalar_reproof:0}
 };
}
