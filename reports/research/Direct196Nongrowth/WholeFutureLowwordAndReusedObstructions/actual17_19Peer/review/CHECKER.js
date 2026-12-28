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
function reviewActualReturnEndpoint(I) {
 const files=I.files,E=I.expectations,checks=[],projectionRecords=[],argumentRecords=[],localTypes=[];
 const canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x;
 const equal=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const compact=x=>typeof x==="string"&&x.length>1700?{complete_text_identity:U.pin(x),preview:x.slice(0,100)+" ... "+x.slice(-100)}:x;
 function ck(group,label,actual,expected){const ok=equal(actual,expected);checks.push({group,label,ok,actual:compact(actual),expected:compact(expected)});return ok;}
 function norm(s){
  s=X.strip(s).replace(/_root_\./g,"").replace(/\bDirect196Nongrowth\./g,"").replace(/\bcolumnSum\s+f\s+U\b/g,"ff");
  for(let n=0;n<5;n++)s=s.replace(/\(\s*(\d+)\s*([+-])\s*(\d+)\s*\)/g,(_,a,o,b)=>String(o==="+"?+a + +b:Math.max(0,+a - +b))).replace(/\(\s*(\d+)\s*\)/g,"$1");
  for(let n=0;n<4;n++)s=s.replace(/\(\s*\(\s*U\s*\+\s*(\d+)\s*\)\s*\+\s*(\d+)\s*\)/g,(_,a,b)=>"(U+"+(+a + +b)+")");
  const af=/^∀\s+([A-Za-z_][A-Za-z0-9_']*)\s*,/.exec(s);
  if(af)s="∀ idx, "+X.subst(s.slice(af[0].length),{[af[1]]:"idx"});
  s=s.replace(/\(\s*U\s*\+\s*(\d+)\s*\)\s*\+\s*(\d+)/g,(_,a,b)=>"U+"+(+a + +b));
  return s.replace(/\s+/g,"");
 }
 function typed(label,a,b){
  const prepare=s=>s.replace(/_root_\./g,"").replace(/\bDirect196Nongrowth\./g,"").replace(/\bcolumnSum\s+f\s+U\b/g,"ff");
  let aa,bb;try{aa=P.key(P.parse(prepare(a)));bb=P.key(P.parse(prepare(b)));}catch(_){aa=norm(a);bb=norm(b);}
  return ck("typed-facts",label,aa,bb);
 }
 ck("reviewer-normalization","function application plus constant is preserved",norm("ff 20+9")===norm("ff 29"),false);
 ck("reviewer-normalization","reflected output equation is not folded across application",norm("backOutput dd (U+3) 20+10*b")===norm("backOutput dd (U+3) 30*b"),false);
 ck("reviewer-normalization","parenthesized literal index reduces",norm("carry ee (19+1)"),norm("carry ee 20"));
 function chain(s,op="∧"){const out=[];for(;;){try{const p=X.split(s,op);out.push(X.strip(p[0]));s=p[1];}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(X.strip(s));return out;}}}
 function peel(s,guards,label){
  const hypotheses=[];
  for(let i=0;i<guards;i++){const p=X.split(s,"→");hypotheses.push(X.strip(p[0]));s=p[1];}
  const aliases={};for(;;){const m=/^\s*let\s+(\w+)\s*:=\s*([^\n]+)\n/.exec(s);if(!m)break;aliases[m[1]]=m[2].trim();s=s.slice(m[0].length);}
  projectionRecords.push({label,preconditions:hypotheses,aliases,result:X.strip(s)});
  return {hypotheses,aliases,result:X.strip(s)};
 }
 function prefix(p,count,label){
  const a=peel(p,count,label);
  a.hypotheses.forEach((x,i)=>typed(label+" inherited condition "+i,x,i===7&&count===8&&x.includes("∨")?"(columnSum f U 16=6 ∨ columnSum f U 16=7)":E.guardPrefixes[i]));
  for(const[k,v]of Object.entries(a.aliases))typed(label+" SAME alias "+k,v,E.inletAliases[k]??E.aliases[k]);
  return a;
 }
 function readCall(proof,name,count){
  const m=proof.indexOf(name);if(m<0||proof.indexOf(name,m+name.length)>=0)throw Error("Unique call "+name);
  let pos=m+name.length;const out=[],close={")":"(","]":"[","}":"{","⟩":"⟨"};
  while(out.length<count){
   while(/\s/.test(proof[pos]||"")&&pos<proof.length)pos++;
   const start=pos,stack=[];
   while(pos<proof.length){
    const c=proof[pos];if((/\s/.test(c)||")]}⟩".includes(c))&&stack.length===0)break;
    if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==close[c])throw Error("Call delimiter "+name);
    pos++;
   }
   if(pos===start||stack.length)throw Error("Incomplete call "+name);
   out.push(proof.slice(start,pos));
  }
  return{args:out,remaining:proof.slice(pos),start:m,end:pos};
 }
 function auditUniversal(raw){
  const a=X.signature(raw,"",true);let s=a.result.trim();
  if(!s.startsWith("∀"))throw Error("Missing complete universal audit");
  s=s.slice(1);const stack=[],cl={")":"(","]":"[","}":"{"};let at=-1;
  for(let i=0;i<s.length;i++){const c=s[i];if(c===","&&!stack.length){at=i;break;}if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==cl[c])throw Error("Universal delimiters");}
  if(at<0)throw Error("Universal domain boundary");
  return {signature:a,domain:s.slice(0,at),result:s.slice(at+1).trim(),binders:H.binders("theorem audit"+s.slice(0,at)+" : True","audit")};
 }


 const P=e3Parser(),L=e3Linear(P),facts={},certificates=[],roomRecords=[],calls=[],guardRecords=[];
 let error=null,sourceResult=null,proof=null,parentPal=null,storeEvidence=null;
 const count=(s,t)=>s.split(t).length-1;
 function must(group,label,a,b){if(!ck(group,label,a,b))throw Error(group+": "+label);}
 function termSignature(src,name){
  const marker="theorem "+name,start=src.indexOf(marker),after=start+marker.length,stack=[],C={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
  if(start<0)throw Error("Missing theorem "+name);
  for(let p=after;p<src.length;p++){const c=src[p];if(!stack.length&&src.slice(p,p+2)===":="){end=p;break;}if(!stack.length&&colon<0&&c===":")colon=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Header delimiter "+name);}
  if(colon<0||end<0)throw Error("Incomplete theorem "+name);
  return{header:src.slice(start,end),binders:src.slice(after,colon),result:src.slice(colon+1,end).trim()};
 }
 function ast(s){return P.parse(s.replace(/_root_\./g,""));}
 function astEqual(label,a,b){must("term-equality",label,P.key(ast(a)),P.key(ast(b)));}
 function addFact(name,type,origin){facts[name]=type;localTypes.push({name,type,origin});return type;}
 function given(name,type,origin){return addFact(name,type,origin);}
 function exactSnippet(label,text){must("source-proof",label,proof.includes(text),true);}
 function localBlock(label){
  const m=new RegExp("^  have "+label+"(?:\\s|:)","m").exec(proof);if(!m)throw Error("Missing local "+label);
  const tail=proof.slice(m.index),next=/\n  (?:have |obtain |refine |intro |change |rw |simp |exact )/.exec(tail.slice(1));
  return tail.slice(0,next?next.index+1:tail.length);
 }
 function projection(name,root,path,expected){
  const actual=X.project(root,path);
  typed(name,actual,expected);
  projectionRecords.push({name,path,actual_type:actual,expected_type:expected});
  return addFact(name,actual,{kind:"projection",path});
 }
 function room(label,type){
  const t=P.sub(ast(type),{U:ast("28+roomSlack"),N:ast("27+roomSlack")});
  const r=L.relation(t,"absolute-room");
  const ok=r.kind==="eq"?Object.values(r.vector).every(v=>v===0):Object.values(r.vector).every(v=>v>=0);
  must("internal-room",label,ok,true);
  roomRecords.push({label,type,substitution:"N=27+roomSlack; U=N+1=28+roomSlack",normalized:r});
  return type;
 }
 function cert(name,goal,terms,branches={}){
  const result=L.certificate(ast(goal),terms,k=>{
   if(Object.prototype.hasOwnProperty.call(branches,k))return ast(branches[k]);
   if(!facts[k])throw Error("Unbound certificate fact "+k);
   return ast(facts[k]);
  });
  must("new-affine-certificate",name,result.ok,true);
  certificates.push({name,goal,temporary_branch_hypotheses:branches,...result});
  if(!Object.keys(branches).length)addFact(name,goal,{kind:"affine-certificate"});
  return result;
 }
 function expandApps(t){
  if(t.app){let a=t.app.map(expandApps);if(a[0].app)a=[...a[0].app,...a.slice(1)];return P.norm({app:a});}
  if(t.op)return P.norm({op:t.op,a:expandApps(t.a),b:expandApps(t.b)});return t;
 }
 function defeq(label,type){
  const eq=ast(type);if(eq.op!=="=")throw Error("Expected equality");
  const expansions={};
  for(const[k,v]of Object.entries(E.aliases)){
   expansions[k]=expandApps(P.sub(ast(v),expansions));
  }
  const left=expandApps(P.sub(eq.a,expansions)),right=expandApps(P.sub(eq.b,expansions));
  must("same-map",label,P.key(left),P.key(right));
 }
 function fieldType(term){
  const m=/^(\w+)((?:\.[12])*)$/.exec(term);if(!m||!facts[m[1]])throw Error("Unknown fact "+term);
  let type=facts[m[1]];
  for(const bit of m[2].split(".").filter(Boolean)){
   if(/^Admissible\b/.test(X.strip(type))){
    const a=H.words(X.strip(type)),width=a[1],q=a[2];
    type="0<"+width+" ∧ 0<"+q+" 0 ∧ (∀ j, j<"+width+" → "+q+" j≤18) ∧ (∀ j, j<"+width+" → "+q+" j="+q+" ("+width+"-1-j)) ∧ (∀ j, j<"+width+" → j="+width+"-1-j → "+q+" j%2=0)";
   }
   type=X.project(type,[+bit]);
  }
  return type;
 }
 function tupleTerms(s){const t=s.trim();if(t[0]!=="⟨"||t.at(-1)!=="⟩")throw Error("Tuple "+s);const b=t.slice(1,-1),out=[],stack=[],cl={")":"(","]":"[","}":"{","⟩":"⟨"};let st=0;
  for(let i=0;i<=b.length;i++){const c=b[i];if((c===","||i===b.length)&&!stack.length){out.push(b.slice(st,i).trim());st=i+1;}else if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==cl[c])throw Error("Tuple delimiter");}return out;
 }
 function checkProofTerm(label,term,type){
  const stripped=X.strip(term);
  if(stripped==="Nat.sub_le _ _"){
   const t=ast(type);must("Nat-subtraction",label+" is weak upper bound",t.op,"≤");
   must("Nat-subtraction",label+" lhs subtraction",t.a.op,"-");
   must("Nat-subtraction",label+" same upper term",P.key(t.a.a),P.key(t.b));return;
  }
  const inj=/^Or\.(inl|inr)\s+([\s\S]+)$/.exec(stripped);
  if(inj){const sides=X.split(type,"∨");checkProofTerm(label+"."+inj[1],inj[2],sides[inj[1]==="inl"?0:1]);return;}

  if(term.startsWith("⟨")){
   const parts=tupleTerms(term),types=chain(type);
   must("tuple-application",label+" arity",parts.length,types.length);
   for(let n=0;n<parts.length;n++)checkProofTerm(label+"."+n,parts[n],types[n]);
  }else if(/^\(?by (?:omega|decide)\)?$/.test(term))room(label,type);
  else if(term==="rfl")defeq(label,type);
  else typed(label,fieldType(term),type);
 }
 function call(label,raw,endpoint,expectedArgs,category){
  const sig=termSignature(raw,endpoint),params=H.binders(sig.header,endpoint);
  if(endpoint==="carry_bounded"){
   const m=/^∀\s+(\w+)\s*,\s*([\s\S]+)$/.exec(sig.result);if(!m)throw Error("carry_bounded universal result");
   const halves=X.split(m[2],"→");params.push({name:m[1],type:"Nat"},{name:"_indexRoom",type:halves[0]});sig.result=halves[1];
   must("Foundation-header","carry bounded exact universal room",norm(halves[0]),norm(m[1]+"≤L"));
  }
  const block=label==="final"?proof:localBlock(label),actual=readCall(block,endpoint,params.length).args;
  must("argument-order",label,actual,expectedArgs);
  const map={};
  params.forEach((p,n)=>{
   const t=X.subst(p.type,map),arg=actual[n];
   if(t==="Nat → Nat"){must("argument-type",label+"."+p.name,Object.keys(E.aliases).includes(arg),true);}
   else if(t==="Nat"){must("argument-type",label+"."+p.name,natTerm(ast(arg)),true);}
   else checkProofTerm(label+"."+p.name,arg,t);
   argumentRecords.push({category,label,index:n+1,parameter:p.name,expected_type:t,argument:arg});
   map[p.name]=arg;
  });
  const result=X.subst(sig.result,map);
  addFact(label,result,{kind:"full-application",endpoint});
  calls.push({category,label,endpoint,arity:params.length,arguments:actual,result});
  return result;
 }

 function natTerm(t){
  if(t.n!==undefined)return Number.isSafeInteger(t.n)&&t.n>=0;
  if(t.v)return ["U","N"].includes(t.v);
  if(t.op)return ["+","-","*","/","%"].includes(t.op)&&natTerm(t.a)&&natTerm(t.b);
  if(t.app){const a=t.app,fn=a[0]?.v;
   if(fn==="carry")return a.length===3&&Object.keys(E.aliases).includes(a[1]?.v)&&natTerm(a[2]);
   if(fn==="backCarry")return a.length===4&&Object.keys(E.aliases).includes(a[1]?.v)&&natTerm(a[2])&&natTerm(a[3]);
   if(Object.keys(E.aliases).includes(fn))return a.length===2&&natTerm(a[1]);
  }return false;
 }
 function destructure(term,expectedNames,type){
  const close="⟩ := "+term,end=proof.indexOf(close);
  if(end<0||proof.indexOf(close,end+close.length)>=0)throw Error("Unique destructuring "+term);
  const start=proof.lastIndexOf("obtain ⟨",end),raw=proof.slice(start+"obtain ⟨".length,end);
  const names=raw.split(",").map(x=>x.trim());
  must("destructuring",term+" exact names",names,expectedNames);
  const fields=chain(type);
  must("destructuring",term+" exact field count",fields.length,names.length);
  fields.forEach((t,n)=>given(names[n],t,{kind:"destructuring",source:term,index:n+1}));
  return fields;
 }
 const bind=(label,obj,key)=>{for(const f of["bytes","sha256","git_blob"])must("binding",label+" "+f,obj[f],files[key].pin[f]);};
 let inheritedArguments=[],outputRows=[],projected={},selected,fullNewPal;
 try{
  for(const[k,f]of Object.entries(files)){
   const p=U.pin(f.raw);for(const a of["bytes","sha256","git_blob"])must("whole-input",k+" "+a,p[a],f.pin[a]);
   must("whole-input",k+" whole-read custody",f.custody.whole_read,true);
  }
  const src=files.source.raw,aud=files.audit.raw,ps=files.parentSource.raw,pa=files.parentAudit.raw;
  const inv=JSON.parse(files.inverse.raw),ledger=JSON.parse(files.ledger.raw),metadata=JSON.parse(files.metadata.raw);
  const S=H.signature(src,E.endpoint),PS=H.signature(ps,E.parentEndpoint),A=auditUniversal(aud),PA=auditUniversal(pa);
  must("public-interface","original source24",H.binders(S.header,E.endpoint).map(x=>x.name),E.original24);
  must("public-interface","original expanded audit24",A.binders.map(x=>x.name),E.original24);
  must("public-interface","whole source caller domain literal",S.binders,PS.binders);
  must("public-interface","whole expanded audit caller domain literal",A.domain,PA.domain);
  const sb=H.binders(S.header,E.endpoint),ab=A.binders;
  for(let n=0;n<24;n++)typed("source/audit original operand "+(n+1),sb[n].type,ab[n].type);
  must("public-interface","exact imports",src.match(/^import .+$/gm),["import "+E.parentModule,"import "+E.supplierModule]);
  must("public-interface","one source endpoint",src.match(/^theorem \S+/gm),["theorem "+E.endpoint]);
  must("public-interface","no private proof copies",/^private\b/m.test(src),false);
  must("public-interface","explicit standard namespaces",src.includes("open DecimalDigits FoldedDecimal DecimalZeroGap "),true);
  must("public-interface","complete source namespace",src.includes("namespace "+E.module+"\n"),true);
  must("public-interface","explicit implicit control",src.includes("set_option autoImplicit false"),true);
  must("public-interface","no unchecked new proof escape",/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(inv.proof),false);
  for(const[k,p]of[["parentSource",inv.parentSource],["parentAudit",inv.parentAudit],["source",inv.source],["audit",inv.audit]])bind("inverse "+k,p,k);
  for(const[k,newType,oldType]of[["source",S.result,PS.result],["audit",A.result,PA.result]]){
   const newer=inv.palChange[k+"New"],older=inv.palChange[k+"Old"];
   must("whole-inverse",k+" unique selected palindrome",count(newType,newer),1);
   must("whole-inverse",k+" unique parent palindrome",count(oldType,older),1);
   must("whole-inverse",k+" whole inverse",newType.replace(newer,older),oldType);
   must("whole-inverse",k+" whole forward",oldType.replace(older,newer),newType);
  }
  const oldArrow=X.split(inv.palChange.sourceOld,"→"),newArrow=X.split(inv.palChange.sourceNew,"→"),join=X.split(newArrow[1],"∧");
  typed("same retained palindrome",oldArrow[0],"Palindrome (orbit 196 (t+7))");
  typed("same selected palindrome",newArrow[0],oldArrow[0]);
  must("whole-parent","complete parent first conjunct",X.strip(join[0]),X.strip(oldArrow[1]));
  parentPal=X.strip(oldArrow[1]);fullNewPal=X.strip(newArrow[1]);
  const con=prefix(join[1],8,"new consequent"),last=peel(con.result,4,"new branch");
  selected=last;
  last.hypotheses.forEach((t,n)=>typed("new branch "+n,t,E.conditions[n+8]));
  typed("complete new result",last.result,E.result);
  const aj=X.split(X.split(inv.palChange.auditNew,"→")[1],"∧");
  typed("complete applied audit consequence",aj[1],join[1]);
  must("whole-inverse","whole source header inverse",
   S.header.replace(E.endpoint,E.parentEndpoint).replace(inv.palChange.sourceNew,inv.palChange.sourceOld).trimEnd(),PS.header.trimEnd());
  proof=src.slice(src.indexOf(S.header)+S.header.length+2,src.indexOf("\n#print axioms",src.indexOf(S.header))).trim();
  must("whole-proof","complete proof bound literally",proof,inv.proof);
  must("whole-proof","inverse no helper changes",inv.noPrivateProofCopies,true);
  must("parent-call","all24 exact arguments",readCall(proof,E.parentEndpoint,24).args,E.original24);
  const parentProof=ps.slice(ps.indexOf(PS.header)+PS.header.length+2);
  must("same-witnesses","literal eight-witness and stop assembly",
   proof.slice(proof.indexOf("  refine ⟨hParent.1"),proof.indexOf("  have hExisting")),
   parentProof.slice(parentProof.indexOf("  refine ⟨hParent.1"),parentProof.indexOf("  have hExisting")));
  exactSnippet("whole parent kept","have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩");
  exactSnippet("same eight witnesses","refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,");
  exactSnippet("same matchedStop","refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,");
  const aliases=[...proof.matchAll(/^  let (\w+) := ([^\n]+)$/gm)].map(m=>[m[1],m[2]]);
  must("same-witnesses","complete exact column alias list",aliases,Object.entries(E.aliases));
  for(const[k,v]of aliases)exactSnippet("exact alias "+k,"  let "+k+" := "+v);
  must("metadata","all24",metadata.endpoints[0].arguments,E.original24);
  must("metadata","arity24",metadata.endpoints[0].arity,24);
  must("metadata","complete domain",metadata.endpoints[0].domain,S.binders.trim());
  must("metadata","complete source type",norm(metadata.endpoints[0].complete_type),norm("∀ "+S.binders.trim()+", "+S.result));
  must("metadata","complete audit type",norm(metadata.endpoints[0].expanded_audit_type),norm("∀ "+A.domain.trim()+", "+A.result));
  must("audit","one example",(aud.match(/^example\b/gm)||[]).length,1);
  const auditProof=aud.slice(aud.indexOf(":= by"),aud.indexOf("\n#print axioms"));
  must("audit","exact24 application",readCall(auditProof,E.module+"."+E.endpoint,24).args,E.original24);
  must("audit","one fully qualified query",aud.match(/^#print axioms .+$/gm),["#print axioms "+E.module+"."+E.endpoint]);
  must("audit","source query",src.match(/^#print axioms .+$/gm),["#print axioms "+E.endpoint]);
  must("ledger","unchanged original24",ledger.original24,E.original24);
  must("ledger","SAME8 and stop",ledger.sameWitnesses,[...E.witnesses,E.stop]);
  must("ledger","exact new paths",ledger.paths,E.paths);
  must("ledger","whole parent retained",ledger.wholeParent,true);
  must("ledger","no new caller premise",ledger.newCallerPremises,[]);
  must("ledger","no new guard premise",ledger.newGuardPremises,[]);
  must("ledger","actual guard indices",ledger.guardIndices,E.guardIndices);
  typed("ledger complete extra type",ledger.extra,join[1]);
  must("room","U=N+1 retained",S.result.includes("U=N+1"),true);
  typed("same internal width27",X.project(parentPal,E.paths.width27),"27≤N");
  exactSnippet("exact width projection","have hN27 : 27≤N := hExisting."+E.paths.width27.join("."));
  E.conditionNames.forEach((name,n)=>given(name,E.conditions[n],{kind:"inherited conclusion-side condition"}));
  for(const c of E.inheritedCalls){
   const raw=X.project(parentPal,c.path),a=prefix(raw,8,c.label),b=peel(a.result,c.args.length-8,c.label+" suffix");
   const types=[...a.hypotheses,...b.hypotheses],actual=readCall(localBlock(c.label),"hExisting."+c.path.join("."),c.args.length).args;
   must("inherited-calls",c.label+" exact arguments",actual,c.args);
   types.forEach((t,n)=>{checkProofTerm(c.label+" operand "+(n+1),actual[n],t);inheritedArguments.push({label:c.label,index:n+1,type:t,argument:actual[n]});});
   projected[c.label]=b.result;given(c.label,b.result,{kind:"exact parent projection",path:c.path});
  }
  must("inherited-calls","complete operand count",inheritedArguments.length,E.n===17?22:34);
  const frame=destructure("hInlet.1",E.inletNames,X.project(projected.hInlet,[1]));
  frame.forEach((t,n)=>typed("SAME frame field "+(n+1),t,E.inletTypes[n]));
  typed("inherited Q19",fieldType("hReturn.1"),"qq 19=14");
  typed("inherited S19",fieldType("hReturn.2.1"),"ss 19=6");
  if(E.n===17){
   const rowFields=destructure("hReturn.2.2",["_hQL20","_hQL21","_hQB19","_hSL20","_hSB19","hCases"],fieldType("hReturn.2.2"));
   must("row-selection","six complete returned objects",rowFields.length,6);
   const choicesBlock=localBlock("hChoices"),mat=/have hChoices\s*:\s*([\s\S]*?)\s*:= by/.exec(choicesBlock);
   if(!mat)throw Error("Missing hChoices explicit type");
   const choices=mat[1].trim();
   typed("complete three-way Q choices",choices,
    "(qq 20=9 ∧ (qq 21=1 ∨ qq 21=2)) ∨ (qq 20=17 ∧ qq 21=18) ∨ (qq 20=18 ∧ qq 21=9)");
   exactSnippet("complete three-row case split","rcases hCases with hSmall | hLarge | hNine");
   const rows=chain(fieldType("hCases"),"∨");
   must("row-selection","all three parent rows",rows.length,3);
   ["hSmall","hLarge","hNine"].forEach((name,n)=>given(name,rows[n],{kind:"distinct parent branch",branch:n}));
   const arms=[...choicesBlock.matchAll(/^    · exact ([^\n]+)$/gm)].map(m=>m[1]);
   must("row-selection","exact three tuple branches",arms,[
    "Or.inl ⟨hSmall.1,hSmall.2.1⟩",
    "Or.inr (Or.inl ⟨hLarge.1,hLarge.2.1⟩)",
    "Or.inr (Or.inr ⟨hNine.1,hNine.2.1⟩)"]);
   arms.forEach((term,n)=>checkProofTerm("Q choice branch "+n,term,choices));
   given("hChoices",choices,{kind:"checked disjunction projection"});
   const universal=fieldType("hInlet.2.2.2.2.2"),um=/^∀\s+(\w+)\s*,\s*([\s\S]+)$/.exec(X.strip(universal));
   if(!um)throw Error("Missing inherited all-column guard");
   const guardArrow=X.split(um[2],"→");
   typed("unchanged universal guard room",guardArrow[0],um[1]+"<(U+3)+1");
   for(const idx of[20,21]){
    const name="hGuard"+idx,actual=readCall(localBlock(name),"hInlet.2.2.2.2.2",2).args;
    must("guard-application",name+" operands",actual,[String(idx),"(by omega)"]);
    const subst={[um[1]]:String(idx)},roomType=X.subst(guardArrow[0],subst),guardType=X.subst(guardArrow[1],subst);
    room(name+" internal room",roomType);
    typed(name+" exact SAME auxiliary sums",guardType,
     "_root_.Direct196Nongrowth.DoubleLowGuard (ss "+idx+") (carry ss "+idx+"+backCarry ss ((U+3)+1) "+(idx+1)+") (carry vv "+idx+"+backCarry vv ((U+3)+1) "+(idx+1)+")");
    given(name,guardType,{kind:"same retained all-column guard",index:idx});
    guardRecords.push({name,index:idx,arguments:actual,room:roomType,result:guardType});
   }
  }else{
   const guardFields=destructure("hGuarded",["_hQL20","_hQL21","_hQB19","hSL20","hSB19","_hVAux20","hCases"],fieldType("hGuarded"));
   must("row-selection","complete six-common and disjunction",guardFields.length,7);
   typed("lower S20 preserved",fieldType("hSL20"),"carry ss 20=0");
   typed("reflected S19 preserved",fieldType("hSB19"),"backCarry ss ((U+3)+1) 19=0");
   const rb=localBlock("hRows"),mat=/have hRows\s*:\s*([\s\S]*?)\s*:= by/.exec(rb);
   if(!mat)throw Error("Missing hRows explicit type");
   const rowsType=mat[1].trim(),sourceRows=chain(fieldType("hCases"),"∨"),targetRows=chain(rowsType,"∨");
   must("row-selection","three complete guarded alternatives",sourceRows.length,3);
   must("row-selection","three complete selected alternatives",targetRows.length,3);
   const names=[
    ["_hQ20","_hQ21","_hQL22","_hQB20","_hQB21","hS20","hS21","hSL21","hSL22","hSB20","hSB21","_hAux21"],
    ["_hQ20","_hQ21","_hQL22","_hQB20","_hQB21","hS20","hS21","hSL21","hSL22","hSB20","hSB21","hSB22","hAux21"],
    ["_hQ20","_hQ21","_hQL22","_hQB20","_hQB21","_hQB22","hS20","hS21","hSL21","hSL22","hSB20","hSB21","hSB22"]];
   const terms=[
    "Or.inl ⟨hS20,hS21,hSL21,hSL22,hSB20,hSB21⟩",
    "Or.inr (Or.inl ⟨hS20,hS21,hSL21,hSL22,hSB20,hSB21,hSB22,hAux21⟩)",
    "Or.inr (Or.inr ⟨hS20,hS21,hSL21,hSL22,hSB20,hSB21,hSB22⟩)"];
   must("row-selection","all three exact row assembly terms",[...rb.matchAll(/^      exact ([^\n]+)$/gm)].map(m=>m[1]),terms);
   exactSnippet("all three retained guarded rows","rcases hCases with hEleven | hTwelve | hNine");
   ["hEleven","hTwelve","hNine"].forEach((branch,n)=>{
    given(branch,sourceRows[n],{kind:"distinct guarded branch",branch:n});
    const fields=destructure(branch,names[n],sourceRows[n]);
    must("row-selection","guarded branch field count "+n,fields.length,n===0?12:13);
    checkProofTerm("S row branch "+n,terms[n],rowsType);
    projectionRecords.push({label:"guarded branch "+n,source_fields:fields,target:targetRows[n],assembly:terms[n]});
   });
   must("row-selection","all six/eight/seven premise fields",targetRows.map(r=>chain(r).length),[6,8,7]);
   given("hRows",rowsType,{kind:"checked complete S disjunction"});
   must("free-port","S11 input adds no S-after equality",/backCarry ss.*22\s*=/.test(targetRows[0]),false);
   typed("S12 input exact free-V sum",chain(targetRows[1])[7],"carry vv 21+backCarry vv ((U+3)+1) 22≤1");
   typed("S9 retains exact derived S-after one",chain(targetRows[2])[6],"backCarry ss ((U+3)+1) 22=1");
  }
  const result=call("final",files.supplierSource.raw,E.supplierEndpoint,E.supplierArguments,"new full"+E.n+" application");
  typed("complete generic specialization equals whole added result",result,selected.result);
  must("calls","one complete new supplier",calls.length,1);
  must("calls","all new supplier operands",argumentRecords.length,E.n);
  must("calls","complete source ledger supplier arguments",ledger.calls[0].actualArguments,E.supplierArguments);
  must("calls","source ledger arity",ledger.calls[0].arity,E.n);
  must("calls","no new Foundation calls",ledger.foundationCalls,[]);
  must("calls","no new Foundation operands",ledger.newFoundationArguments,0);
  const changeStart=proof.indexOf("  change "),changeEnd=proof.indexOf("\n  intro hSFour",changeStart);
  typed("complete changed goal",proof.slice(changeStart+9,changeEnd),E.conditions.slice(8).join(" → ")+" → "+E.result);
  must("source-proof","only one displayed change",count(proof,"  change "),1);
  must("source-proof","all exact introductions",[...proof.matchAll(/^  intro ([^\n]+)$/gm)].map(m=>m[1]),
   ["hr6 hD5 hThird","hM11 hGroup hF6","hPal",E.conditionNames.slice(0,8).join(" "),E.conditionNames.slice(8).join(" ")]);
  must("source-proof","only room omega occurrences",count(proof,"by omega"),E.n===17?3:1);
  must("source-proof","one closed index decide",count(proof,"by decide"),1);
  must("source-proof","new generic final call is terminal",readCall(proof,E.supplierEndpoint,E.n).remaining.trim(),"");
  must("source-proof","no new arithmetic rewrites",/\b(?:by_cases|omega|simp|simpa|rw)\b/.test(proof.replace(/by omega/g,"by_room")),false);
  must("source-proof","new guard application count",guardRecords.length,E.n===17?2:0);
  must("source-proof","all arithmetic limited to room",certificates.length,0);
  must("room","all new room leaves",roomRecords.length,E.n===17?4:2);
  const out=chain(selected.result),commonCount=E.n===17?6:8;
  must("output","complete common part and alternatives",out.length,commonCount+1);
  outputRows=chain(out.at(-1),"∨");
  must("output","all three complete rows",outputRows.length,3);
  must("output","complete row field counts",outputRows.map(r=>chain(r).length),E.n===17?[12,13,13]:[6,5,6]);
  if(E.n===17){
   typed("previous SAME V auxiliary lower bound",out[5],"1≤carry vv 20+backCarry vv ((U+3)+1) 21");
   typed("Q1 row free S/V inequality",chain(outputRows[0])[11],
    "2*backCarry ss ((U+3)+1) 22+(carry vv 21+backCarry vv ((U+3)+1) 22)≤5");
   typed("Q2 row exact S-after zero",chain(outputRows[1])[11],"backCarry ss ((U+3)+1) 22=0");
   typed("Q2 row auxiliary bound",chain(outputRows[1])[12],"carry vv 21+backCarry vv ((U+3)+1) 22≤1");
   typed("Q9 row derived S-after one",chain(outputRows[2])[12],"backCarry ss ((U+3)+1) 22=1");
   must("free-port","Q1 row no selected V-after bit",/backCarry vv.*22\s*=\s*[01]/.test(outputRows[0]),false);
  }else{
   const common=["carry vv 20=1","carry vv 21=1","carry vv 22=0","backCarry vv ((U+3)+1) 19=1","backCarry vv ((U+3)+1) 20=0","backCarry vv ((U+3)+1) 21=0","vv 20=9","futureW 20=9"];
   common.forEach((t,n)=>typed("common V/W field "+n,out[n],t));
   typed("S11 both reflected-after bits preserved",chain(outputRows[0])[3],
    "futureW 21=5+2*backCarry ss ((U+3)+1) 22+backCarry vv ((U+3)+1) 22");
   typed("S12 derived V-after zero",chain(outputRows[1])[3],"backCarry vv ((U+3)+1) 22=0");
   typed("S9 free V-after retained",chain(outputRows[2])[3],"futureW 21=1+backCarry vv ((U+3)+1) 22");
   must("free-port","S11 no forced V-after bit",/backCarry vv.*22\s*=\s*[01]/.test(outputRows[0]),false);
   must("free-port","S9 no forced V-after bit",/backCarry vv.*22\s*=\s*[01]/.test(outputRows[2]),false);
   must("SAME-future-W","no added W admissibility",/Admissible[^\n]*futureW/.test(proof),false);
   must("SAME-future-W","no global low-word premise",/\b(?:lowWord|hSmall|hWSmall)\b/.test(proof),false);
  }
  const iface=JSON.parse(files.interface.raw),prevIface=JSON.parse(files.previousInterface.raw);
  bind("export selected source",iface.source,"source");bind("export selected audit",iface.audit,"audit");
  const newKey=E.n===17?"guardedReturn":"nongrowingReturn";
  must("export","one new path plus all previous paths",Object.keys(iface.paths),[newKey,...Object.keys(prevIface.paths)]);
  for(const[k,v]of Object.entries(iface.paths)){
   const expectedPath=k===newKey?[2]:[1,...prevIface.paths[k].path];
   must("export",k+" exact shifted path",v.path,expectedPath);
   typed("export "+k+" complete type",X.project(fullNewPal,v.path),v.exact_type);
   if(k!==newKey)typed("export "+k+" inherited type unchanged",v.exact_type,prevIface.paths[k].exact_type);
  }
  must("export","same eight original witnesses remain distinct",iface.futureRows.separate_from_earlier_witnesses,true);
  must("export","no execution claim",iface.native,0);
  const author=JSON.parse(files.authorRepro.raw),ar=JSON.parse(files.authorReport.raw),ae=JSON.parse(files.authorExecution.raw);
  bind("author selected source",author.source,"source");bind("author selected audit",author.audit,"audit");
  bind("author exact report",author.author.report,"authorReport");bind("author exact execution",author.author.execution,"authorExecution");
  must("author-history","selected author counts",[author.author.checks,author.author.findings],[E.authorChecks,12]);
  must("author-history","actual report counts",[ar.checks,ar.findings],[E.authorChecks,12]);
  must("author-history","whole selected reports identical",ae.whole_reports_equal,true);
  must("author-history","complete code/input saved first",ae.saved_before_execution,true);
  for(const k of["source_corrections","audit_corrections","native","host","old_suite_replay","new_enumeration"])must("author-history",k,ae[k],0);
  must("author-history","checker-only corrections",ae.checker_corrections,E.n===17?0:1);
  if(E.n===19){
   const correction=JSON.parse(files.authorCorrection.raw),failure=JSON.parse(files.authorFailure.raw);
   bind("author R0 checker",correction.before_checker,"authorR0");bind("author selected checker",correction.after_checker,"authorChecker");bind("author failed report",correction.failure,"authorFailure");
   must("author-history","R0 fail is checker-only",failure.source_audit_mutation,false);
   must("author-history","exact checker forward",files.authorR0.raw.replace(correction.exact_edit.before,correction.exact_edit.after),files.authorChecker.raw);
   must("author-history","exact checker inverse",files.authorChecker.raw.replace(correction.exact_edit.after,correction.exact_edit.before),files.authorR0.raw);
   typed("author correction exact auxiliary equality",correction.actual_retained_type,correction.actual_selected_type);
   must("author-history","one historical failed author invocation",ae.earlier_failed_invocations,1);
  }
  const gp=JSON.parse(files.supplierPeer.raw),gr=JSON.parse(files.supplierReport.raw);
  bind("closed supplier source",gp.source,"supplierSource");bind("closed supplier audit",gp.audit,"supplierAudit");bind("closed supplier report",gp.report,"supplierReport");
  must("closed-dependency","supplier scope counts",[gp.checks,gp.findings],E.n===17?[428,18]:[681,16]);
  must("closed-dependency","supplier status",gp.decision,"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED");
  must("closed-dependency","supplier report status",gr.decision,"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED");
  must("closed-dependency","supplier report exact counts",E.n===17?[gr.check_count,gr.finding_count]:[gr.checks,gr.findings],E.n===17?[428,18]:[681,16]);
  if(E.n===17){
   const pp=JSON.parse(files.parentPeer.raw),pr=JSON.parse(files.parentReport.raw);
   bind("closed parent selected source",pp.source,"parentSource");bind("closed parent selected audit",pp.audit,"parentAudit");bind("closed parent report",pp.report,"parentReport");
   must("closed-dependency","parent422 scope",[pp.checks,pp.findings],[422,18]);
   must("closed-dependency","parent report422 scope",[pr.check_count,pr.finding_count],[422,18]);
   must("closed-dependency","parent source-only status",pr.decision,"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED");
   must("historical-pending","immutable parent pending label retained",author.qualifications.parent851faa.includes("pending at freeze"),true);
  }else{
   must("incremental-parent","exact first endpoint becomes second parent",files.parentSource.pin.git_blob,"8f3811f29132ca47f17645fb37bedd667319ba57");
   must("incremental-parent","exact first audit becomes second parent",files.parentAudit.pin.git_blob,"32a1519430841363d031291f5800afbf0a6a6dd3");
   must("historical-pending","immutable prior pending label retained",author.qualifications.parent8f3811f.includes("pending at freeze"),true);
   must("historical-pending","immutable supplier pending label retained",author.qualifications.generic19.includes("pending at freeze"),true);
  }
  must("qualification","no actual native execution",metadata.native,0);
  must("qualification","no new ledger native claim",ledger.native,0);
  storeEvidence={original24:E.original24,witnesses:[...E.witnesses,E.stop],whole_parent_type:U.pin(parentPal),
   new_type:U.pin(selected.result),inheritedArguments,frameFields:frame,guardApplications:guardRecords,
   commonFields:out.slice(0,commonCount),correlatedRows:outputRows,all_prior_M_phases_retained:true,
   global_lowword_premise_added:false,sourceMutation:false};
 }catch(e){error={message:String(e.message||e),stack:String(e.stack||"")};}
 const failed=checks.filter(x=>!x.ok);
 const findings=[
  "The original24 domain and entire expanded imported-audit domain remain literal.",
  "Both whole source and audit forward/inverse checks recover the exact immediate parent.",
  "The complete parent remains the first conjunction under the unchanged palindrome condition.",
  "The same eight canonical witnesses and matchedStop are copied literally.",
  "All new branch conditions are conclusion-side; no public caller or guard premise is added.",
  "The retained U=N+1 and width27 justify all displayed room obligations internally.",
  "Every inherited consequence argument is checked against the complete parent projection.",
  "All nineteen frame fields preserve the same rows, admissibility and growth clocks.",
  E.n===17?"All three original Q choices are projected without strengthening before guard filtering.":"All three S input rows are selected from the exact guarded parent, including the auxiliary sum.",
  E.n===17?"Both actual guards use indices20/21 and the same future V auxiliary sums.":"The three S maps and two V maps use the same widthU+4 and exact indices19/20/21.",
  "The complete new supplier application is checked operand by operand and returns the entire new conclusion.",
  E.n===17?"The three guard-filtered Q/S rows retain their different reflected-after and auxiliary constraints.":"The S11 row retains both reflected-after bits; the S9 row retains the free V-after bit.",
  E.n===17?"No later guard is applied and all original M phases remain retained.":"FutureW is the same nextColumns of futureV, distinct from the earlier canonical w.",
  E.n===17?"The Q21nine row remains present with its exact derived reflected-one fields.":"No W admissibility, W growth or whole-lowword hypothesis is introduced.",
  "Every exported downstream projection and complete exact type agrees with the new source.",
  "The imported audit applies all24 arguments and includes its fully qualified axiom query.",
  "Closed parent and generic receipts are reused without proof or author suite replay.",
  E.n===17?"The immutable historical pending labels remain while the separate closed422/428 receipts are bound.":"The exact author-only parenthesis normalization and its real failed invocation are retained.",
  "No new scalar arithmetic proof, enumeration or unguarded implication is claimed.",
  "This is independent source composition review only; native compilation and current Double runtime authority are separate."
 ];
 return{schema:"p196-actual-guarded-nongrowing-return-independent-endpoint-v1",
  decision:error||failed.length?"FAIL":"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",reviewer:"verification387",endpoint:E.endpoint,module:E.module,
  checks:checks.length,findings:findings.length,error,source:files.source.pin,audit:files.audit.pin,
  new_supplier_arguments:E.n,new_guard_applications:guardRecords.length,existing_guard_operands:guardRecords.length*2,
  inherited_condition_arguments:inheritedArguments.length,original_arity:24,
  check_records:checks,typed_calls:calls,typed_arguments:argumentRecords,projections:projectionRecords,
  local_types:localTypes,room_certificates:roomRecords,preservation:storeEvidence,substantive_findings:findings,
  reuse:{supplier:{reproduction:files.supplierPeer.pin,report:files.supplierReport.pin},parent:E.n===17?{reproduction:files.parentPeer.pin,report:files.parentReport.pin}:{kind:"same combined review first endpoint",source:files.parentSource.pin,audit:files.parentAudit.pin}},
  activity:{native:0,host:0,source_edits:0,audit_edits:0,generic_scalar_reproof:0,old_suite_invocations:0,activation:false}};
}
function reviewActualReturnPair(I){
 const endpoints=[];
 for(const n of[17,19]){
  const f={};for(const[k,id]of Object.entries(I.routes[n]))f[k]=I.files[id];
  endpoints.push(reviewActualReturnEndpoint({files:f,expectations:I.expectations[n]}));
 }
 const ok=endpoints.every(x=>x.decision==="PASS_SOURCE_REVIEW_ONLY_UNCOMPILED");
 return {schema:"p196-actual17-actual19-combined-independent-review-v1",reviewer:"verification387",
 decision:ok?"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED":"FAIL",checks:endpoints.reduce((s,x)=>s+x.checks,0),
 findings:22,endpoints,source_order:[I.files.source17.pin,I.files.source19.pin],audit_order:[I.files.audit17.pin,I.files.audit19.pin],
 complete_input_identity:U.pin(JSON.stringify(I)+"\n"),separate_endpoint_status:true,
 qualifications:{unchanged_double_context:I.files.doubleContext.pin,current_Double_runtime_join:"Separately pending460/365 in the held bounded context; no new native authority asserted.",parent851:"Closed422/18 reused.",generic17:"Closed428/18 reused.",generic19:"Closed681/16 reused.",actual19Parent:"Exact actual17 endpoint reviewed first in this combined report."},
 activity:{native:0,host:0,actual_source_edits:0,old_suite_replay:0,generic_scalar_reproof:0,registry_mutation:0,activation:false},
 findings_detail:[
 "Original24 source domains are preserved separately for both incremental endpoints.",
 "Both expanded audit domains are preserved literally.",
 "Whole-parent source and audit inverses recover851faa then8f3811f.",
 "The original palindrome implication and whole prior consequence remain retained.",
 "All eight witnesses and the matched stop are unchanged.",
 "All historical M phases remain in the complete retained parent.",
 "Only the exact existing branch conditions are used conclusion-side.",
 "The same canonical column aliases and widths are retained.",
 "Width27 and U=N+1 discharge room without a new caller premise.",
 "All56 inherited condition operands are checked against actual parent types.",
 "All nineteen frame fields are checked in each endpoint.",
 "The actual17 branch selection preserves all three Q inlet cases.",
 "The same existing S20/S21 guards provide the two exact future-V auxiliary sums.",
 "All17 generic guard supplier operands are bound.",
 "All three complete guard-filtered rows are retained.",
 "The actual19 input projection retains all six/eight/seven fields in its three rows.",
 "All19 nongrowing supplier operands and five definitional maps are bound.",
 "The futureV/W common fields and three complete result rows match the generic specialization.",
 "Both unforced reflected-after bits remain in the S11 row and the V-after bit remains in the S9 row.",
 "FutureW is distinct from the old canonical w; no global lowword premise is assumed.",
 "Author-only parenthesis correction and immutable historical pending labels are preserved.",
 "No old mathematical suite, native execution, source mutation or current runtime admission is claimed."
 ]};
}
