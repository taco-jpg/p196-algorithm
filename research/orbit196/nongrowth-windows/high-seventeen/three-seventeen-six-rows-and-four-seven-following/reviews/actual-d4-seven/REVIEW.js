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
function reviewD4SevenFollowing(I) {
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
  for(const[k,v]of Object.entries(a.aliases))typed(label+" SAME alias "+k,v,E.inletAliases[k]);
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
 let error=null,sourceResult=null,proof=null,parentPal=null;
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
   else if(t==="Nat"){must("argument-type",label+"."+p.name,/^[()\d+\- U]+$/.test(arg),true);}
   else checkProofTerm(label+"."+p.name,arg,t);
   argumentRecords.push({category,label,index:n+1,parameter:p.name,expected_type:t,argument:arg});
   map[p.name]=arg;
  });
  const result=X.subst(sig.result,map);
  addFact(label,result,{kind:"full-application",endpoint});
  calls.push({category,label,endpoint,arity:params.length,arguments:actual,result});
  return result;
 }
 try {
  for(const[k,v]of Object.entries(files)){const p=U.pin(v.raw);for(const f of["bytes","sha256","git_blob"])must("custody",k+" "+f,p[f],v.pin[f]);must("custody",k+" whole-read",v.custody.whole_read,true);}
  const src=files.source.raw,aud=files.audit.raw,ps=files.parentSource.raw,pa=files.parentAudit.raw;
  const inv=JSON.parse(files.inverse.raw),ledger=JSON.parse(files.ledger.raw),metadata=JSON.parse(files.metadata.raw);
  const S=H.signature(src,E.endpoint),PS=H.signature(ps,E.parentEndpoint),A=auditUniversal(aud),PA=auditUniversal(pa);
  sourceResult=S.result;
  must("scope","selected source",files.source.pin.git_blob,"34f787e8055bf844deb68ace30dd5c84cd6b7b22");
  must("scope","selected audit",files.audit.pin.git_blob,"e71c2f227b9db3dc53c72b4de3687eefcb96ea46");
  must("scope","exact two imports",[...src.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]),[E.parentModule,"P196.Direct196Nongrowth.SevenFourSevenFollowing"]);
  must("scope","audit exact import",[...aud.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]),[E.module]);
  must("scope","source namespace visibility",src.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"),true);
  must("scope","source exact namespace",src.includes("namespace "+E.module),true);
  must("scope","no source holes",/\b(sorry|admit|axiom|unsafe)\b/.test(src.replace(/\/-[\s\S]*?-\//g,"")),false);
  must("scope","one public declaration",[...src.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),[E.endpoint]);
  must("scope","no new private proof copies",/^private theorem/m.test(src),false);
  must("scope","inverse no private proof copies",inv.noPrivateProofCopies,true);
  must("headers","source whole24 domain literal",S.binders,PS.binders);
  must("headers","source original24",H.binders(S.header,E.endpoint).map(x=>x.name),E.original24);
  must("headers","audit whole24 domain literal",A.domain,PA.domain);
  must("headers","audit original24",A.binders.map(x=>x.name),E.original24);
  must("headers","source and imported domain",H.binders(S.header,E.endpoint),A.binders);
  for(const[k,p]of[["parentSource",inv.parentSource],["parentAudit",inv.parentAudit],["source",inv.source],["audit",inv.audit]])
   for(const f of["bytes","sha256","git_blob"])must("inverse",k+" "+f,files[k].pin[f],p[f]);
  for(const [kind,newResult,oldResult] of [["source",S.result,PS.result],["audit",A.result,PA.result]]){
   const a=inv.palChange[kind+"New"],b=inv.palChange[kind+"Old"];
   must("inverse",kind+" single new clause",count(newResult,a),1);
   must("inverse",kind+" single old clause",count(oldResult,b),1);
   must("inverse",kind+" complete inverse",newResult.replace(a,b),oldResult);
   must("inverse",kind+" complete forward",oldResult.replace(b,a),newResult);
  }
  const oldArrow=X.split(inv.palChange.sourceOld,"→"),newArrow=X.split(inv.palChange.sourceNew,"→"),join=X.split(newArrow[1],"∧");
  typed("same palindrome guard",newArrow[0],oldArrow[0]);
  must("retained-parent","entire old output retained",X.strip(join[0]),X.strip(oldArrow[1]));
  parentPal=X.strip(oldArrow[1]);
  const added=prefix(join[1],8,"new consequence"),added1=peel(added.result,4,"new conclusion conditions");
  added1.hypotheses.forEach((x,n)=>typed("new condition "+n,x,["ss 16=4","ff 18=4","dd 19=4","ff 20=7"][n]));
  typed("new complete result",added1.result,E.result);
  const aj=X.split(X.split(inv.palChange.auditNew,"→")[1],"∧");
  typed("full applied audit exact new clause",join[1],aj[1]);
  must("metadata","original24",metadata.endpoints[0].arguments,E.original24);
  must("metadata","complete domain",metadata.endpoints[0].domain,S.binders.trim());
  must("metadata","entire source type",norm(metadata.endpoints[0].complete_type),norm("∀ "+S.binders.trim()+", "+S.result));
  must("metadata","entire imported audit type",norm(metadata.endpoints[0].expanded_audit_type),norm("∀ "+A.domain.trim()+", "+A.result));
  must("ledger","SAME eight plus stop",ledger.sameWitnesses,[...E.witnesses,E.stop]);
  must("ledger","all original24",ledger.original24,E.original24);
  must("ledger","whole parent retained",ledger.wholeParent,true);
  must("ledger","no new caller premises",ledger.noNewCallerPremises,[]);
  must("ledger","guard indices",ledger.guardIndices,[20]);
  must("ledger","all four parent paths",ledger.paths,E.paths);
  must("inverse","entire source header modulo terminal whitespace",S.header.replace(E.endpoint,E.parentEndpoint).replace(inv.palChange.sourceNew,inv.palChange.sourceOld).trimEnd(),PS.header.trimEnd());
  proof=src.slice(src.indexOf(S.header)+S.header.length+2,src.indexOf("\n#print axioms",src.indexOf(S.header))).trim()+"\n";
  must("inverse","whole new proof",proof,inv.proof);
  must("same-witnesses","complete24 parent application",readCall(proof,E.parentEndpoint,24).args,E.original24);
  const prefixStart=proof.indexOf("  refine ⟨hParent.1"),prefixEnd=proof.indexOf("  have hExisting");
  must("same-witnesses","literal eight witnesses and stop assembly",proof.slice(prefixStart,prefixEnd),ps.slice(ps.indexOf("  refine ⟨hParent.1"),ps.indexOf("  have hExisting")));
  exactSnippet("whole parent returned before extra","  have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩");
  exactSnippet("SAME eight witnesses returned","  refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,");
  exactSnippet("SAME stop returned","  refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,");
  for(const[k,v]of Object.entries(E.aliases))exactSnippet("SAME alias "+k,"  let "+k+" := "+v);
  must("audit","one imported example",[...aud.matchAll(/^example\b/gm)].length,1);
  must("audit","all original24 applied",readCall(aud.slice(aud.indexOf(":= by"),aud.indexOf("\n#print axioms")),E.module+"."+E.endpoint,24).args,E.original24);
  must("audit","full axiom query",[...aud.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[E.module+"."+E.endpoint]);
  must("audit","source axiom query",[...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[E.endpoint]);
  must("room","same inherited U=N+1 exists",/U=N\+1/.test(S.result),true);
  typed("retained width27",X.project(parentPal,E.paths.width27),"27≤N");
  exactSnippet("exact width27 projection","have hN27 : 27≤N := hExisting."+E.paths.width27.join("."));

  const projected={},inheritedArguments=[];
  const suppliedNames=["hF17","hF9","hF11One","hF12Four","hF13Five","hF14Two","hF15Ten","hF16Seven","hSFour","hF18Four","hDFour","hF20Seven"];
  const suppliedTypes=[...E.guardPrefixes,"ss 16=4","ff 18=4","dd 19=4","ff 20=7"];
  suppliedNames.forEach((n,i)=>given(n,suppliedTypes[i],{kind:"retained-conclusion-condition"}));
  given("hAdmF","Admissible U ff",{kind:"literal-retained-witness-admissibility"});
  must("retained-frame","actual F admissibility in full result",S.result.includes("Admissible U (columnSum f U)"),true);
  for(const c of E.inheritedCalls){
   const raw=X.project(parentPal,c.path),p=prefix(raw,8,c.label),suffix=peel(p.result,c.args.length-8,c.label+" selectors");
   const types=[...p.hypotheses,...suffix.hypotheses],actual=readCall(localBlock(c.label),"hExisting."+c.path.join("."),c.args.length).args;
   must("inherited-application",c.label+" exact arguments",actual,c.args);
   types.forEach((t,n)=>{typed(c.label+" condition "+(n+1),facts[actual[n]],t);inheritedArguments.push({label:c.label,index:n+1,argument:actual[n],type:t});});
   projected[c.label]=suffix.result;given(c.label,suffix.result,{kind:"exact-retained-application",path:c.path});
  }
  must("inherited-application","all31 parent-selector arguments",inheritedArguments.length,31);
  const upper=X.split(X.split(projected.hUpperPair,"∧")[1],"→");
  typed("Upper21 exact D4 selector",upper[0],facts.hDFour);
  const upperFields=chain(upper[1]),upperNames=["_hF20Low","hA20Eq","hE20Eq","hD20Eq","_hD20Hi","hFL21","hAL21","hEL21","hFB20","hAB20","hEB20","_hDL21","hDB20"];
  must("upper-profile","all thirteen retained fields",upperFields.length,13);
  upperFields.forEach((t,n)=>given(upperNames[n],t,{kind:"retained-D4-upper-field",index:n}));
  exactSnippet("same thirteen-field unpack","obtain ⟨_hF20Low,hA20Eq,hE20Eq,hD20Eq,_hD20Hi,\n    hFL21,hAL21,hEL21,hFB20,hAB20,hEB20,_hDL21,hDB20⟩ :=\n    hUpperPair.2 hDFour");
  cert("hD20Two","dd 20=2",[{fact:"hD20Eq"},{fact:"hF20Seven"}]);
  cert("hA20","aa 20=16",[{fact:"hA20Eq"},{fact:"hF20Seven"}]);
  cert("hE20","ee 20=11",[{fact:"hE20Eq"},{fact:"hF20Seven"}]);
  for(const n of["hD20Two","hA20","hE20"])exactSnippet("actual "+n+" local declaration","have "+n+" : "+facts[n]+" := by omega");
  const d4Fields=chain(projected.hD4),d4Names=["_hFLo","_hFHi","_hDLo","_hDHi","hU19","hR19","hQ19","_hS19","hUB19","hUB20","hRB20"];
  must("D4-inlet","all eleven retained D4 fields",d4Fields.length,11);
  d4Fields.forEach((t,n)=>given(d4Names[n],t,{kind:"retained-D4-field",index:n}));
  exactSnippet("same D4 unpack","obtain ⟨_hFLo,_hFHi,_hDLo,_hDHi,hU19,hR19,hQ19,_hS19,hUB19,hUB20,hRB20⟩ := hD4");
  typed("actual previous U19",facts.hU19,"uu 19=9");
  typed("actual previous R19",facts.hR19,"rr 19=18");
  typed("actual previous Q19",facts.hQ19,"qq 19=17");
  typed("actual reflectedD20",facts.hDB20,"backCarry dd (U+3) 20=0");
  typed("actual reflectedU20",facts.hUB20,"backCarry uu (U+3) 20=0");
  typed("actual reflectedR20",facts.hRB20,"backCarry rr (U+3) 20=1");
  const frame=chain(X.project(projected.hInlet,[1]));
  const frameNames=["_hIter","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG","hAA","hEA","hDA","hUA","hRA","hQA","hSA","_hVA","_hSNG","_hVNG","_hWNG"];
  const frameTypes=["iterPairs ff U 7=(U+4,ss)","carry ff U=1","carry aa (U+1)=1","carry ee (U+2)=1","carry dd (U+3)=0","carry uu (U+3)=0","carry rr (U+3)=0","carry qq (U+3)=1","Admissible (U+1) aa","Admissible (U+2) ee","Admissible (U+3) dd","Admissible (U+3) uu","Admissible (U+3) rr","Admissible (U+3) qq","Admissible (U+4) ss","Admissible (U+4) vv","carry ss (U+4)=0","carry vv (U+4)=0","carry (nextColumns vv (U+4)) (U+4)=0"];
  must("frame","complete nineteen fields",frame.length,19);
  frame.forEach((t,n)=>{typed("frame field "+n,t,frameTypes[n]);given(frameNames[n],t,{kind:"retained-SAME-frame",index:n});});
  exactSnippet("same19 frame destructuring","obtain ⟨_hIter,hFG,hAG,hEG,hDNG,hUNG,hRNG,hQG,\n    hAA,hEA,hDA,hUA,hRA,hQA,hSA,_hVA,_hSNG,_hVNG,_hWNG⟩ := hInlet.1");

  const guards=X.project(projected.hInlet,[2,2,2,2,2]);
  typed("inherited all-guards",guards,"∀ i, i<(U+3)+1 → _root_.Direct196Nongrowth.DoubleLowGuard (ss i) (carry ss i+backCarry ss ((U+3)+1) (i+1)) (carry vv i+backCarry vv ((U+3)+1) (i+1))");
  exactSnippet("all-guard exact parent projection","have hAllGuards := hInlet.2.2.2.2.2");
  const guardParts=X.split(guards.replace(/^∀\s+i\s*,/,""),"→"),guardRoom=X.subst(guardParts[0],{i:"20"}),guardType=X.subst(guardParts[1],{i:"20"});
  room("only S20 guard room",guardRoom);
  given("hGuard20",guardType,{kind:"same-actual-guard",index:20});
  guardRecords.push({index:20,domain:guardRoom,type:guardType});
  exactSnippet("S20 specialization","have hGuard20 := hAllGuards 20 (by omega)");
  const guardEndpoint="double_guard_excludes_three",gs=termSignature(files.guardSource.raw,guardEndpoint),gp=H.binders(gs.header,guardEndpoint),ga=readCall(localBlock("hResidue20"),guardEndpoint,4).args;
  const expectedGuardArgs=["(ss 20)","(carry ss 20+backCarry ss (U+4) 21)","(carry vv 20+backCarry vv (U+4) 21)","hGuard20"];
  must("guard-call","exact four arguments",ga,expectedGuardArgs);must("guard-call","full4 arity",gp.length,4);
  const gm={};
  gp.forEach((p,n)=>{const t=X.subst(p.type,gm);if(n<3){must("guard-call","Nat input "+p.name,t,"Nat");ast(ga[n]);}else typed("same S20 guard argument",facts.hGuard20,t);argumentRecords.push({category:"inherited guard",label:"hResidue20",index:n+1,parameter:p.name,expected_type:t,argument:ga[n]});gm[p.name]=ga[n];});
  given("hResidue20",X.subst(gs.result,gm),{kind:"inherited-guard-full4"});
  typed("guard20 excludes exactly residue3",facts.hResidue20,"ss 20%5≠3");
  const residueAst=P.rewrite(ast(facts.hResidue20),ast("ss 20"),ast("8"));
  must("guard-specialization","eight rewrite occurs",residueAst.hits,1);
  must("guard-specialization","closed 8mod5 is3",P.key(residueAst.term),P.key(ast("3≠3")));
  given("hNoEight20","ss 20≠8",{kind:"contradiction",from:"hResidue20",closed_residue:3});
  exactSnippet("eight excluded through the same guard","have hNoEight20 : ss 20≠8 := by\n    intro hEight\n    simp [hEight] at hResidue20");

  for(const c of E.foundationCalls){
   const out=call(c.label,files.foundation.raw,c.endpoint,c.args,"Foundation");
   must("Foundation-call","arity "+c.label,calls.at(-1).arity,c.arity);
  }
  room("exact U mirror index","(U+3)-1-19=(U+3)-20");
  exactSnippet("mirror rewrite proof","have hUIndex : (U+3)-1-19=(U+3)-20 := by omega\n  rw [hUIndex] at hU19Eq");
  const ng=P.rewrite(ast(facts.hU19Eq),ast("(U+3)-1-19"),ast("(U+3)-20"));
  must("same-NG-map","exact mirror rewrite occurs once",ng.hits,1);
  const uType="rr 19+10*(carry uu 20+backCarry uu (U+3) 19)=2*uu 19+carry uu 19+backCarry uu (U+3) 20";
  const toBack=t=>{
   if(t.app&&t.app.length===4&&t.app[0].v==="backCarry")return{app:[{v:"carry"},t.app[1],{op:"-",a:toBack(t.app[2]),b:toBack(t.app[3])}]};
   if(t.app)return{app:t.app.map(toBack)};if(t.op)return{op:t.op,a:toBack(t.a),b:toBack(t.b)};return t;
  };
  const rrMap={rr:ast("nextColumns uu (U+3)")};
  must("same-NG-map","complete U19 changed equation",P.key(expandApps(P.sub(ng.term,rrMap))),P.key(expandApps(P.sub(toBack(ast(uType)),rrMap))));
  given("hU19EqChanged",uType,{kind:"definitional-change",from:"hU19Eq"});
  exactSnippet("complete U19 change","change rr 19+10*(carry uu 20+backCarry uu (U+3) 19)=\n    2*uu 19+carry uu 19+backCarry uu (U+3) 20 at hU19Eq");
  cert("D20 lower carry multiplied upper","10*carry dd 20≤5",[{fact:"hD19Eq",mult:-1},{fact:"hDFour",mult:-1},{fact:"hD19Bit"},{nat:"output dd 19"}]);
  cert("U20 lower carry multiplied upper","10*carry uu 20≤1",[{fact:"hU19EqChanged",mult:-1},{fact:"hR19"},{fact:"hU19",mult:-2},{fact:"hUB19",mult:10},{fact:"hUB20",mult:-1},{fact:"hU19Bit"}]);
  function roundZero(name,term,bound,from){
   typed(name+" multiplied upper",facts[from],"10*"+term+"≤"+bound);
   must("Nat-rounding",name+" floor upper",Math.floor(bound/10),0);
   must("Nat-rounding",name+" nonnegative bound",bound>=0,true);
   given(name,term+"=0",{kind:"Nat-rounded-upper-and-nonnegative",from,factor:10,bound,floor:0});
   certificates.push({name,goal:term+"=0",kind:"exact-Nat-rounding",from,factor:10,bound,floor:0});
  }
  roundZero("hDL20","carry dd 20",5,"D20 lower carry multiplied upper");
  roundZero("hUL20","carry uu 20",1,"U20 lower carry multiplied upper");
  cert("R20 lower carry multiplied lower","9≤10*carry rr 20",[{fact:"hR19Eq"},{fact:"hR19"},{fact:"hR19Out"},{nat:"carry rr 19"}]);
  cert("Q20 lower carry multiplied lower","8≤10*carry qq 20",[{fact:"hQ19Eq"},{fact:"hQ19"},{fact:"hQ19Out"},{nat:"carry qq 19"}]);
  function roundOne(name,term,bound,from,bit){
   typed(name+" multiplied lower",facts[from],bound+"≤10*"+term);typed(name+" exact upper bit",facts[bit],term+"≤1");
   must("Nat-rounding",name+" ceiling lower",Math.ceil(bound/10),1);
   given(name,term+"=1",{kind:"Nat-rounded-lower-and-bit-upper",from,bit,factor:10,bound,ceil:1});
   certificates.push({name,goal:term+"=1",kind:"exact-Nat-rounding",from,upper:bit,factor:10,bound,ceil:1});
  }
  roundOne("hRL20","carry rr 20",9,"R20 lower carry multiplied lower","hR20Bit");
  roundOne("hQL20","carry qq 20",8,"Q20 lower carry multiplied lower","hQ20Bit");
  for(const n of["hDL20","hUL20","hRL20","hQL20"])exactSnippet("derived actual lower "+n,"have "+n+" : "+facts[n]+" := by omega");

  for(const c of E.calls){
   must("supplier-interface",c.endpoint+" full arity",H.binders(termSignature(files.supplierSource.raw,c.endpoint).header,c.endpoint).length,c.arity);
   const got=call(c.label,files.supplierSource.raw,c.endpoint,c.args,"new generic interface (peer pending)");
   typed("whole "+c.label+" return",got,c.label==="hNext"?E.result1:E.result2);
  }
  typed("D21 lower bound exact projection",fieldType("hNext.2.1"),"9≤dd 21");
  const nextFields=chain(facts.hNext);must("supplier-return","all8 exact current fields",nextFields.length,8);
  nextFields.forEach((x,n)=>typed("current25 return field "+n,x,chain(E.result1)[n]));
  const growth=chain(facts.hGrowing),rows=chain(growth[4],"∨");
  must("supplier-return","four common growing ports plus rows",growth.length,5);
  growth.slice(0,4).forEach((x,n)=>typed("growing common port "+n,x,chain(E.result2)[n]));
  must("supplier-return","all four correlated following rows",rows.length,4);
  rows.forEach((r,n)=>{const fields=chain(r),ef=chain(E.rows[n]);must("supplier-return","row"+n+" field count",fields.length,6);fields.forEach((f,j)=>typed("row"+n+" field"+j,f,ef[j]));});
  exactSnippet("entire new result returned","  exact ⟨hNext,hGrowing⟩");
  must("arguments","45 supplier arguments",argumentRecords.filter(r=>r.category.startsWith("new generic")).length,45);
  must("arguments","36 Foundation arguments",argumentRecords.filter(r=>r.category==="Foundation").length,36);
  must("arguments","four existing guard arguments",argumentRecords.filter(r=>r.category==="inherited guard").length,4);
  must("scope","only SAME S20 guard applied",[...proof.matchAll(/have hGuard(\d+)\s*:=/g)].map(m=>+m[1]),[20]);
  must("scope","no S21 guard or phase selection",/hGuard21|hAllGuards 21|by_cases.*columnSum m|rcases hM/.test(proof),false);
  must("free-ports","U and R reflected21 remain actual variables",["backCarry uu (U+3) 21","backCarry rr (U+3) 21"].every(t=>E.result1.includes(t)),true);
  must("free-ports","future F/A/E reflected22 not fixed",/backCarry (?:ff U|aa \(U\+1\)|ee \(U\+2\)) 22/.test(E.result2),false);

  const supplierExamples=files.supplierAudit.raw.split(/^example\b/m).slice(1);
  must("supplier-interface","two complete imported examples",supplierExamples.length,2);
  for(let n=0;n<E.calls.length;n++){
   const c=E.calls[n],s=termSignature(files.supplierSource.raw,c.endpoint),a=H.signature("example"+supplierExamples[n],"",true);
   must("supplier-interface","audit"+n+" domain",H.binders(s.header,c.endpoint),H.binders(a.header,"example"));
   typed("supplier audit"+n+" exact conclusion",s.result,a.result);
   const params=H.binders(s.header,c.endpoint).map(p=>p.name),body=("example"+supplierExamples[n]).split("\n#print axioms")[0];
   must("supplier-interface","audit"+n+" all applied arguments",readCall(body,c.endpoint,params.length).args,params);
  }
  must("supplier-interface","two exact imported axiom queries",[...files.supplierAudit.raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),E.calls.map(c=>"P196.Direct196Nongrowth.SevenFourSevenFollowing."+c.endpoint));
  const dep=JSON.parse(files.dependencyStatus.raw),hist=JSON.parse(files.history.raw),author=JSON.parse(files.authorReport.raw);
  must("authority","parent exact closed report",files.parentReport.pin.git_blob,E.authority.parentReport);
  must("authority","parent exact closed reproduction",files.parentPeer.pin.git_blob,E.authority.parentPeer);
  must("authority","parent322 source review reused",JSON.parse(files.parentReport.raw).checks,322);
  must("authority","parent source-only",JSON.parse(files.parentReport.raw).decision,"PASS_SOURCE_ONLY_UNCOMPILED");
  must("authority","supplier interfaces exact source",files.supplierSource.pin.git_blob,dep.currentGeneric.source.git_blob);
  must("authority","supplier imported audit exact",files.supplierAudit.pin.git_blob,dep.currentGeneric.audit.git_blob);
  must("authority","generic historical peer pending retained",dep.currentGeneric.independentPeer,"PENDING");
  must("authority","author historical parent pending retained",dep.parent.authority.independentActualPeer,"PENDING");
  must("authority","new review has separate late parent authority",E.authority.parentPeer,files.parentPeer.pin.git_blob);
  must("history","zero source corrections",hist.sourceCorrections,0);must("history","zero audit corrections",hist.auditCorrections,0);
  must("history","preparation-only serialization failure kept",hist.events[0].error.includes("serialization recursion limit"),true);
  must("history","failure preceded source/checker/build execution",hist.events[0].error.includes("no source/checker/build execution occurred"),true);
  must("author-custody","author report retained without replay",author.checks,231);
  must("author-custody","author report source-only",author.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  localTypes.push({name:"inheritedConditionArguments",type:inheritedArguments,origin:"31 exact typed parent applications; one additional D4 implication selector separately checked"});
 }catch(e){error={name:e.name,message:e.message};}
 const failed=checks.filter(c=>!c.ok);
 const findings=[
  "The exact original24 domain, SAME eight canonical witnesses and matchedStop are retained, and the whole parent result has an exact forward/inverse correspondence.",
  "The source and universally applied imported audit add only the conclusion-side D19=4/F20=7 consequence, preserving all preceding clauses and phases.",
  "All31 parent-selector arguments and the additional D4 implication selector are checked against their exact retained projections.",
  "F20=7 derives D20=2,A20=16,E20=11 by three exact new affine certificates.",
  "The actual current D/U/R/Q lower carries0011 are derived from the retained D19/U19/R19/Q19 values and exact Foundation equations, including the actual U19 nongrowing map.",
  "All36 Foundation arguments and the U mirror-index equality are checked with internal room from27<=N and U=N+1.",
  "The SAME S20 guard is the only newly specialized guard; its full4 residue theorem excludes exactly S20=8 through8mod5=3.",
  "The full25 call binds the actual reflected001 frame at20 and gives reflectedD21=1,D21>=9 plus all eight correlated current fields.",
  "The full20 call uses the SAME growing chain at21, previous7/16/11, incoming lower011 and previous reflected011.",
  "All45 supplier arguments and four definitional nongrowing plus three definitional growing maps match the exact public interfaces.",
  "The return preserves four following F/A/E/D rows2/9/7/9,3/10/8/10,11/9/7/9,12/10/8/10 and all actual carry fields.",
  "Both U/R reflected21 bits remain variables, and no future F/A/E reflected22 bit, M phase, S21 guard or new caller room is selected.",
  "Both generic imported examples apply all45 parameters and query both public axiom sets; the actual imported example applies all original24.",
  "The closed parent322/14 receipt is bound separately from the immutable historical pending label; no parent suite is rerun.",
  "The new generic25/20 mathematical proof remains peer-pending in this report; this review checks its interfaces and actual transport without promoting that dependency.",
  "The author preparation-only serialization failure is retained, with zero source/audit edits and no native/compiler/activation or old-suite execution."
 ];
 return{schema:"p196-D4-seven-following-independent-actual24-review-v1",decision:error||failed.length?"FAIL_REVIEW":"PASS_SOURCE_ONLY_DEPENDENCY_PEER_PENDING",checks:checks.length,findings:findings.length,error,failed_checks:failed.length,source:files.source.pin,audit:files.audit.pin,check_records:checks,findings_detail:findings,argument_records:argumentRecords,calls,projection_records:projectionRecords,local_types:localTypes,new_local_certificates:certificates,room_records:roomRecords,guard_records:guardRecords,reused:E.authority,activity:{source_edits:0,audit_edits:0,native:0,old_suites:0,generic_scalar_reproof:0}};
}
