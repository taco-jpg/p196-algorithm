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
function reviewActualLowerS20(I) {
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
  must("scope","selected source",files.source.pin.git_blob,"666401dd9c76a7f468128e35cf8bd96a53692d8a");
  must("scope","selected audit",files.audit.pin.git_blob,"32ffea5e565dc7ac9d81a74375237dc266d2f2a5");
  must("scope","exact source imports",[...src.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]),[E.parentModule,E.supplierModule]);
  must("scope","exact audit import",[...aud.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]),[E.module]);
  for(const[k,v]of [["source",src],["audit",aud]])must("namespace",k+" Foundation visibility",v.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"),true);
  must("namespace","actual namespace",src.includes("namespace "+E.module),true);
  must("scope","no new private proof copies",/^private theorem/m.test(src),false);
  must("scope","one public theorem",[...src.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),[E.endpoint]);
  must("scope","no proof holes or new axioms",/\b(sorry|admit|axiom|unsafe)\b/.test(src.replace(/\/-[\s\S]*?-\//g,"")),false);
  must("scope","source-only label",src.includes("SOURCE_ONLY_UNCOMPILED"),true);
  must("headers","literal original24 source domain",S.binders,PS.binders);
  must("headers","literal original24 imported domain",A.domain,PA.domain);
  must("headers","source complete24 names",H.binders(S.header,E.endpoint).map(x=>x.name),E.original24);
  must("headers","audit complete24 names",A.binders.map(x=>x.name),E.original24);
  must("headers","source/audit parameter types",H.binders(S.header,E.endpoint),A.binders);
  for(const[k,p]of[["parentSource",inv.parentSource],["parentAudit",inv.parentAudit],["source",inv.source],["audit",inv.audit]])
   for(const f of["bytes","sha256","git_blob"])must("inverse",k+" "+f,files[k].pin[f],p[f]);
  for(const[k,newType,oldType]of[["source",S.result,PS.result],["audit",A.result,PA.result]]){
   const newer=inv.palChange[k+"New"],older=inv.palChange[k+"Old"];
   must("inverse",k+" unique new clause",count(newType,newer),1);
   must("inverse",k+" unique old clause",count(oldType,older),1);
   must("inverse",k+" whole inverse",newType.replace(newer,older),oldType);
   must("inverse",k+" whole forward",oldType.replace(older,newer),newType);
  }
  const oldArrow=X.split(inv.palChange.sourceOld,"→"),newArrow=X.split(inv.palChange.sourceNew,"→"),join=X.split(newArrow[1],"∧");
  typed("unchanged palindrome",oldArrow[0],"Palindrome (orbit 196 (t+7))");
  typed("same palindrome application",newArrow[0],oldArrow[0]);
  must("retained-parent","whole parent is first conjunct",X.strip(join[0]),X.strip(oldArrow[1]));
  parentPal=X.strip(oldArrow[1]);
  const consequence=prefix(join[1],8,"new consequence"),selected=peel(consequence.result,3,"branch conditions");
  selected.hypotheses.forEach((t,n)=>typed("branch condition "+n,t,E.conditions[n+8]));
  typed("complete added result",selected.result,E.result);
  const aj=X.split(X.split(inv.palChange.auditNew,"→")[1],"∧");
  typed("applied audit complete new clause",aj[1],join[1]);
  must("metadata","all24 arguments",metadata.endpoints[0].arguments,E.original24);
  must("metadata","arity24",metadata.endpoints[0].arity,24);
  must("metadata","complete source domain",metadata.endpoints[0].domain,S.binders.trim());
  must("metadata","complete source type",norm(metadata.endpoints[0].complete_type),norm("∀ "+S.binders.trim()+", "+S.result));
  must("metadata","complete expanded audit type",norm(metadata.endpoints[0].expanded_audit_type),norm("∀ "+A.domain.trim()+", "+A.result));
  must("ledger","whole original24",ledger.original24,E.original24);
  must("ledger","SAME eight witnesses and stop",ledger.sameWitnesses,[...E.witnesses,E.stop]);
  must("ledger","exact projection paths",ledger.paths,E.paths);
  must("ledger","no new caller",ledger.newCallerPremises,[]);
  must("ledger","no new guard",ledger.newGuardPremises,[]);
  must("ledger","only SAME guard20",ledger.guardIndices,[20]);
  must("ledger","whole parent",ledger.wholeParent,true);
  typed("ledger complete consequence",ledger.extra,join[1]);
  must("inverse","entire source header restored",S.header.replace(E.endpoint,E.parentEndpoint).replace(inv.palChange.sourceNew,inv.palChange.sourceOld).trimEnd(),PS.header.trimEnd());
  proof=src.slice(src.indexOf(S.header)+S.header.length+2,src.indexOf("\n#print axioms",src.indexOf(S.header))).trim();
  must("inverse","complete new proof literal",proof,inv.proof);
  must("inverse","no private copies",inv.noPrivateProofCopies,true);
  must("parent-call","all24 caller arguments",readCall(proof,E.parentEndpoint,24).args,E.original24);
  const psig=H.signature(ps,E.parentEndpoint),parentProof=ps.slice(ps.indexOf(psig.header)+psig.header.length+2);
  must("same-witnesses","literal witness/stop assembly",proof.slice(proof.indexOf("  refine ⟨hParent.1"),proof.indexOf("  have hExisting")),parentProof.slice(parentProof.indexOf("  refine ⟨hParent.1"),parentProof.indexOf("  have hExisting")));
  exactSnippet("whole parent reused","have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩");
  exactSnippet("same eight objects","refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,");
  exactSnippet("same selected stop","refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,");
  for(const[k,v]of Object.entries(E.aliases))exactSnippet("same column "+k,"  let "+k+" := "+v);
  must("same-witnesses","exact local aliases",[...proof.matchAll(/^  let (\w+) := ([^\n]+)$/gm)].map(m=>[m[1],m[2]]),Object.entries(E.aliases));
  must("audit","one expanded example",[...aud.matchAll(/^example\b/gm)].length,1);
  must("audit","all24 applied",readCall(aud.slice(aud.indexOf(":= by"),aud.indexOf("\n#print axioms")),E.module+"."+E.endpoint,24).args,E.original24);
  must("audit","qualified axiom query",[...aud.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[E.module+"."+E.endpoint]);
  must("audit","source query",[...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[E.endpoint]);
  must("room","retained U=N+1",S.result.includes("U=N+1"),true);
  typed("retained width27",X.project(parentPal,E.paths.width27),"27≤N");
  exactSnippet("exact width projection","have hN27 : 27≤N := hExisting."+E.paths.width27.join("."));
  room("column19 SAME width","19<U+3");
  room("S20 SAME width","20<U+4");
  E.conditionNames.forEach((n,j)=>given(n,E.conditions[j],{kind:"conclusion-side condition"}));
  given("hF20Seven","ff 20=7",{kind:"retained conditional conclusion",public_caller:false});
  const projected={},inheritedArguments=[];
  for(const c of E.inheritedCalls){
   const raw=X.project(parentPal,c.path),p=prefix(raw,8,c.label),z=peel(p.result,c.args.length-8,c.label+" suffix");
   const types=[...p.hypotheses,...z.hypotheses],got=readCall(localBlock(c.label),"hExisting."+c.path.join("."),c.args.length).args;
   must("inherited-application",c.label+" complete order",got,c.args);
   types.forEach((t,j)=>{checkProofTerm(c.label+" condition "+(j+1),got[j],t);inheritedArguments.push({label:c.label,index:j+1,argument:got[j],type:t});});
   projected[c.label]=z.result;given(c.label,z.result,{kind:"exact-parent-projection",path:c.path});
  }
  must("inherited-application","59 first-level operands",inheritedArguments.length,59);

  const d4=chain(projected.hD4),d4Names=["_hFLo","_hFHi","_hDLo","_hDHi","_hU19","hR19","_hQ19","hS19","hUB19","_hUB20","_hRB20"];
  const d4Types=["7≤ff 20","ff 20≤9","2≤dd 20","dd 20≤4","uu 19=9","rr 19=18","qq 19=17","ss 19=9","backCarry uu (U+3) 19=0","backCarry uu (U+3) 20=0","backCarry rr (U+3) 20=1"];
  must("D4-inlet","eleven complete fields",d4.length,11);
  d4.forEach((t,n)=>{typed("D4 field "+n,t,d4Types[n]);given(d4Names[n],t,{kind:"same D4 parent",index:n});});
  exactSnippet("D4 full unpack","obtain ⟨_hFLo,_hFHi,_hDLo,_hDHi,_hU19,hR19,_hQ19,hS19,\n    hUB19,_hUB20,_hRB20⟩ := hD4");
  const frame=chain(X.project(projected.hInlet,[1]));
  const frameNames=["_hIter","_hFG","_hAG","_hEG","hDNG","hUNG","hRNG","hQG","_hAA","_hEA","hDA","hUA","hRA","hQA","hSA","_hVA","_hSNG","_hVNG","_hWNG"];
  const frameTypes=["iterPairs ff U 7=(U+4,ss)","carry ff U=1","carry aa (U+1)=1","carry ee (U+2)=1","carry dd (U+3)=0","carry uu (U+3)=0","carry rr (U+3)=0","carry qq (U+3)=1","Admissible (U+1) aa","Admissible (U+2) ee","Admissible (U+3) dd","Admissible (U+3) uu","Admissible (U+3) rr","Admissible (U+3) qq","Admissible (U+4) ss","Admissible (U+4) vv","carry ss (U+4)=0","carry vv (U+4)=0","carry (nextColumns vv (U+4)) (U+4)=0"];
  must("frame","complete19 retained fields",frame.length,19);
  frame.forEach((t,n)=>{typed("SAME frame field "+n,t,frameTypes[n]);given(frameNames[n],t,{kind:"same physical frame",index:n});});
  exactSnippet("frame exact unpack","obtain ⟨_hIter,_hFG,_hAG,_hEG,hDNG,hUNG,hRNG,hQG,\n    _hAA,_hEA,hDA,hUA,hRA,hQA,hSA,_hVA,_hSNG,_hVNG,_hWNG⟩ := hInlet.1");
  const rows18=chain(X.project(projected.hRows18,[2]),"∨");
  must("F18-selection","exact three prior alternatives",rows18.length,3);
  const f18Values=[12,4,13],d18Values=[10,11,11];
  rows18.forEach((t,n)=>{typed("prior F18 row "+n,X.project(t,[1]),"ff 18="+f18Values[n]);typed("prior D18 row "+n,X.project(t,[2,2,2,1]),"dd 18="+d18Values[n]);});
  cert("F18twelve inconsistent with actual four","1≤0",[{fact:"rowTwelve"},{fact:"hF18Four",mult:-1},{constant:7}],{rowTwelve:X.project(rows18[0],[1])});
  cert("F18thirteen inconsistent with actual four","1≤0",[{fact:"rowThirteen"},{fact:"hF18Four",mult:-1},{constant:8}],{rowThirteen:X.project(rows18[2],[1])});
  given("hD18","dd 18=11",{kind:"three-case parent selection",selected_row:1});
  exactSnippet("actual D18 row selection","rcases hRows18.2 with hTwelve | hFour | hThirteen");
  exactSnippet("selected D18 exact projection","exact hFour.2.2.2.1");
  const low0=X.split(X.project(projected.hSeventh,[2,2]),"→"),low1=X.split(low0[1],"→");
  typed("seven selector",low0[0],facts.hF16Seven);typed("S4 selector",low1[0],facts.hSFour);
  const low=chain(low1[1]),lowNames=["_hD17","_hU17","_hR17","hDL18","hUL18","hRL18","_hDB18","_hUB18","_hQ17Cases"];
  const lowTypes=["dd 17=9","uu 17=9","rr 17=18","carry dd 18=0","carry uu 18=0","carry rr 18=1","backCarry dd (U+3) 18=1","backCarry uu (U+3) 18=0","(qq 17=17 ∧ backCarry rr (U+3) 18=0) ∨ (qq 17=18 ∧ backCarry rr (U+3) 18=1)"];
  must("previous-low","complete nine fields",low.length,9);
  low.forEach((t,n)=>{typed("previous low field "+n,t,lowTypes[n]);given(lowNames[n],t,{kind:"retained previous low",index:n});});
  exactSnippet("exact low18 unpack","obtain ⟨_hD17,_hU17,_hR17,hDL18,hUL18,hRL18,_hDB18,_hUB18,_hQ17Cases⟩ :=\n    hSeventh.2.2 hF16Seven hSFour");
  const clock=chain(projected.hClock),clockNames=["hQ17","hS17","_hRBack18","_hSL17","_hVL17"],clockTypes=["qq 17=17","ss 17=11","backCarry rr (U+3) 18=0","carry ss 17=0","carry vv 17=1"];
  must("previous-clock","complete five fields",clock.length,5);
  clock.forEach((t,n)=>{typed("previous clock field "+n,t,clockTypes[n]);given(clockNames[n],t,{kind:"retained exact clock",index:n});});
  exactSnippet("clock unpack","obtain ⟨hQ17,hS17,_hRBack18,_hSL17,_hVL17⟩ := hClock");
  for(const c of E.calls){
   const s=termSignature(files.supplierSource.raw,c.endpoint);
   must("supplier","full arity "+c.endpoint,H.binders(s.header,c.endpoint).length,c.arity);
   exactSnippet("qualified exact supplier "+c.endpoint,E.qualifiedPrefix+c.endpoint);
   const got=call(c.label,files.supplierSource.raw,c.endpoint,c.args,"closed generic34 interface");
   typed("whole result "+c.label,got,c.label==="hPrevious"?E.resultPrevious:E.resultLower);
   chain(got).forEach((t,n)=>typed(c.label+" complete field "+n,t,chain(c.label==="hPrevious"?E.resultPrevious:E.resultLower)[n]));
  }
  typed("Q18ten supplied to lower profile",fieldType("hPrevious.2.2.1"),"qq 18=10");
  projection("hSL20",facts.hLower,[2,2,2],"carry ss 20=1");
  exactSnippet("exact lower20 projection","have hSL20 : carry ss 20=1 := hLower.2.2.2");
  const guards=X.project(projected.hInlet,[2,2,2,2,2]);
  typed("SAME all-guards",guards,"∀ i, i<(U+3)+1 → _root_.Direct196Nongrowth.DoubleLowGuard (ss i) (carry ss i+backCarry ss ((U+3)+1) (i+1)) (carry vv i+backCarry vv ((U+3)+1) (i+1))");
  const gparts=X.split(guards.replace(/^∀\s+i\s*,/,""),"→"),guardRoom=X.subst(gparts[0],{i:"20"}),guardType=X.subst(gparts[1],{i:"20"});
  room("only S20 guard room",guardRoom);
  given("hGuard20",guardType,{kind:"same inherited universal guard",index:20});
  guardRecords.push({index:20,domain:guardRoom,type:guardType});
  exactSnippet("SAME all-guard projection","have hAllGuards := hInlet.2.2.2.2.2");
  exactSnippet("SAME guard20 specialization","have hGuard20 := hAllGuards 20 (by omega)");
  const guardBody=files.guardSource.raw.split("def DoubleLowGuard (a s t : Nat) : Prop :=")[1].split("\n\n")[0].trim();
  typed("exact guarded definition",guardBody,E.guardDefinition);
  const map={a:"(ss 20)",s:"(carry ss 20+backCarry ss (U+4) 21)",t:"(carry vv 20+backCarry vv (U+4) 21)"};
  const expanded=X.subst(guardBody,map),branches=chain(expanded,"∨");
  must("guard-expansion","all four branches",branches.length,4);
  exactSnippet("source unfolds exact root guard","simp only [_root_.Direct196Nongrowth.DoubleLowGuard] at hG");
  exactSnippet("source retains four alternatives","rcases hG with hZero | hOne | hTwo | hFour <;> omega");
  const residueValues=[0,1,2,4];
  branches.forEach((t,n)=>typed("guard residue branch "+n,n===0?t:X.project(t,[1]),"ss 20%5="+residueValues[n]));
  const sumZero=X.project(branches[2],[2,1]);
  typed("residue-two exact inlet zero",sumZero,"carry ss 20+backCarry ss (U+4) 21=0");
  cert("guard residue0 rejects residue2","1≤0",[{fact:"assumedTwo"},{fact:"branchZero",mult:-1},{constant:1}],{assumedTwo:"rho=2",branchZero:"rho=0"});
  cert("guard residue1 rejects residue2","1≤0",[{fact:"assumedTwo"},{fact:"branchOne",mult:-1}],{assumedTwo:"rho=2",branchOne:"rho=1"});
  cert("guard residue4 rejects residue2","1≤0",[{fact:"branchFour"},{fact:"assumedTwo",mult:-1},{constant:1}],{assumedTwo:"rho=2",branchFour:"rho=4"});
  cert("guard residue2 contradicts actual lower1","1≤0",[{fact:"sumZero",mult:-1},{fact:"hSL20"},{nat:"backCarry ss (U+4) 21"}],{sumZero});
  given("hNoTwo","ss 20%5≠2",{kind:"four exact guard branches",residue_atom:"rho=ss20%5",required_lower:"hSL20",no_extra_guard:true});
  exactSnippet("actual residue statement","have hNoTwo : ss 20 % 5 ≠ 2 := by\n    intro hRemainder");

  const seven=chain(X.project(projected.hSeven,[1])),sevenNames=["_hDB21","_hD21Lo","_hU20","_hR20","_hQ20","hS20Affine","_hQL21","_hQB20"];
  const sevenTypes=["backCarry dd (U+3) 21=1","9≤dd 21","uu 20=5","rr 20=10+backCarry uu (U+3) 21","qq 20=1+2*backCarry uu (U+3) 21+backCarry rr (U+3) 21","ss 20=9+2*backCarry uu (U+3) 21+backCarry rr (U+3) 21","carry qq 21=0","backCarry qq (U+3) 20=0"];
  must("F20seven","all eight current fields",seven.length,8);
  seven.forEach((t,n)=>{typed("F20seven field "+n,t,sevenTypes[n]);given(sevenNames[n],t,{kind:"retained F20seven profile",conditional:"hF20Seven",index:n});});
  exactSnippet("F20seven full unpack","obtain ⟨_hDB21,_hD21Lo,_hU20,_hR20,_hQ20,hS20Affine,_hQL21,_hQB20⟩ := hSeven.1");
  must("Foundation-definition","exact backCarry definition",files.foundation.raw.includes("def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)"),true);
  const toBack=t=>{
   if(t.app&&t.app.length===4&&t.app[0].v==="backCarry")return{app:[{v:"carry"},t.app[1],{op:"-",a:toBack(t.app[2]),b:toBack(t.app[3])}]};
   if(t.app)return{app:t.app.map(toBack)};if(t.op)return{op:t.op,a:toBack(t.a),b:toBack(t.b)};return t;
  };
  for(const c of E.foundationCalls){
   const out=call(c.label,files.foundation.raw,c.endpoint,c.args,"Foundation bit bounds");
   must("Foundation-call","complete five operands "+c.label,calls.at(-1).arity,5);
   const q=c.label==="hUB21"?"uu":"rr",changed="backCarry "+q+" (U+3) 21≤1";
   must("Foundation-change","same reflected index "+c.label,P.key(ast(out)),P.key(P.norm(toBack(ast(changed)))));
   exactSnippet("reflected bit change "+c.label,"change "+changed+" at "+c.label);
   given(c.label,changed,{kind:"exact definition change",from:out});
  }
  const hEitherType=/^  have hEither : ([^\n]+) := by/m.exec(proof)[1];
  typed("only zero-pair disjunction",hEitherType,"backCarry uu (U+3) 21=0 ∨ backCarry rr (U+3) 21=0");
  const bits=["backCarry uu (U+3) 21","backCarry rr (U+3) 21"];
  ["hUB21","hRB21"].forEach((n,i)=>typed("bit bound "+i,facts[n],bits[i]+"≤1"));
  certificates.push({kind:"Nat-bit-nonzero",domain:bits.map(b=>b+":Nat"),premises:bits.map(b=>b+"≤1"),rule:"For a Nat bit b≤1, the b≠0 branch implies b=1.",temporary_only:true});
  exactSnippet("first exhaustive bit split","by_cases hUZero : backCarry uu (U+3) 21=0");
  exactSnippet("second exhaustive bit split","by_cases hRZero : backCarry rr (U+3) 21=0");
  exactSnippet("zero-left retained","exact Or.inl hUZero");
  exactSnippet("zero-right retained","exact Or.inr hRZero");
  cert("joint ones force S20twelve","ss 20=12",[{fact:"hS20Affine"},{fact:"uOne",mult:2},{fact:"rOne"}],{uOne:bits[0]+"=1",rOne:bits[1]+"=1"});
  exactSnippet("same twelve contradiction","have hTwelve : ss 20=12 := by omega\n        exact False.elim (hNoTwo (by simp [hTwelve]))");
  const residueRewrite=P.rewrite(ast(facts.hNoTwo),ast("ss 20"),ast("12"));
  must("closed-residue","exact S20 rewrite",residueRewrite.hits,1);
  must("closed-residue","twelve modfive is two",P.key(residueRewrite.term),P.key(ast("2≠2")));
  given("hEither",hEitherType,{kind:"Nat bit disjunction",only_excluded_pair:[1,1],free_pairs_retained:[[0,0],[0,1],[1,0]]});
  cert("bound in Uback-zero branch","ss 20≤11",[{fact:"hS20Affine",mult:-1},{fact:"hRB21"},{fact:"uZero",mult:-2},{constant:1}],{uZero:bits[0]+"=0"});
  cert("bound in Rback-zero branch","ss 20≤11",[{fact:"hS20Affine",mult:-1},{fact:"hUB21",mult:2},{fact:"rZero",mult:-1}],{rZero:bits[1]+"=0"});
  given("hBound","ss 20≤11",{kind:"two exact affine branches",from:"hEither"});
  exactSnippet("actual bound uses both alternatives","have hBound : ss 20≤11 := by\n    rcases hEither with hUZero | hRZero <;> omega");
  const newFields=[];let finalRemainder=selected.result;
  for(let n=0;n<3;n++){const p=X.split(finalRemainder,"∧");newFields.push(p[0]);finalRemainder=p[1];}
  newFields.push(finalRemainder);
  must("final-result","four conjuncts",newFields.length,4);
  typed("whole previous result retained",newFields[0],facts.hPrevious);
  typed("whole lower result retained",newFields[1],facts.hLower);
  typed("current residue result",newFields[2],facts.hNoTwo);
  const last=X.split(newFields[3],"→");
  typed("F20seven conclusion-side condition",last[0],facts.hF20Seven);
  const finalPair=chain(last[1]);must("final-result","conditional pair",finalPair.length,2);
  typed("exact S20 bound",finalPair[0],facts.hBound);
  typed("exact carry disjunction",finalPair[1],facts.hEither);
  exactSnippet("complete initial tuple","refine ⟨hPrevious,hLower,hNoTwo,?_⟩\n  intro hF20Seven");
  exactSnippet("complete final tuple","exact ⟨hBound,hEither⟩");
  must("arguments","34 supplier operands",argumentRecords.filter(r=>r.category==="closed generic34 interface").length,34);
  must("arguments","10 Foundation operands",argumentRecords.filter(r=>r.category==="Foundation bit bounds").length,10);
  must("scope","only guard20",[...proof.matchAll(/have hGuard(\d+)\s*:=/g)].map(m=>+m[1]),[20]);
  must("scope","no later guard interval",/hGuard21|hAllGuards 21/.test(proof),false);
  must("scope","no new phase selector",/by_cases.*columnSum m|rcases hM/.test(proof),false);
  typed("complete result with no added free-port choice",selected.result,E.result);
  const examples=files.supplierAudit.raw.split(/^example\b/m).slice(1);
  must("supplier-audit","two complete examples",examples.length,2);
  E.calls.forEach((c,n)=>{
   const s=H.signature(files.supplierSource.raw,c.endpoint),a=H.signature("example"+examples[n],"",true),params=H.binders(s.header,c.endpoint);
   must("supplier-audit","full domain "+c.arity,H.binders(a.header,"example"),params);
   typed("supplier audit exact return "+n,a.result,s.result);
   must("supplier-audit","complete caller order "+n,readCall(("example"+examples[n]).split("\n#print axioms")[0],c.endpoint,c.arity).args,params.map(p=>p.name));
  });
  must("supplier-audit","two qualified axiom queries",[...files.supplierAudit.raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),E.calls.map(c=>"Direct196Nongrowth.ElevenFourPreviousTenLower."+c.endpoint));
  const reuse=JSON.parse(files.rootReuse.raw);
  for(const n of reuse.privateNames)must("typed-reuse","literal inherited helper "+n,H.block(reuse.helpers,n),H.block(ps,n));
  must("typed-reuse","literal inherited canonical setup",ps.includes(reuse.setup),true);
  for(const[k,row]of Object.entries(reuse.typedProjectionLedger)){
   const actual=X.project(newArrow[1],row.path);typed("reuse exact whole projection "+k,actual,row.exact_type);
   must("typed-reuse","recorded path "+k,row.path,reuse.pathsFromNewConsequent[k]);
  }
  must("typed-reuse","same new source",reuse.source.git_blob,files.source.pin.git_blob);
  must("typed-reuse","same parent source",reuse.parentSource.git_blob,files.parentSource.pin.git_blob);
  const author=JSON.parse(files.authorExecution.raw),sr=JSON.parse(files.supplierReport.raw);
  must("author-custody","author224",author.checks,224);must("author-custody","author10 findings",author.findings,10);
  for(const k of["source_corrections","audit_corrections","checker_corrections","native","host","old_suite_replay"])must("author-custody",k,author[k],0);
  must("supplier-authority","closed510 checks",sr.checks,510);must("supplier-authority","closed16 findings",sr.findings,16);
  must("supplier-authority","exact source binding",JSON.stringify(sr).includes(files.supplierSource.pin.git_blob),true);
  must("supplier-authority","exact audit binding",JSON.stringify(sr).includes(files.supplierAudit.pin.git_blob),true);
  must("supplier-authority","source-only",sr.scope.native,0);
  must("parent-qualification","exact pending parent",E.parentQualification.source,files.parentSource.pin.git_blob);
  must("parent-qualification","closed independent owner",E.parentQualification.independent,"CLOSED_SUPPORT388_419_18");
  const parentReport=JSON.parse(files.parentReport.raw);
  must("parent-qualification","closed419 checks",parentReport.checks,419);
  must("parent-qualification","closed18 findings",parentReport.findings,18);
  must("parent-qualification","exact closed source",JSON.stringify(parentReport).includes(files.parentSource.pin.git_blob),true);
  must("parent-qualification","exact closed audit",JSON.stringify(parentReport).includes(files.parentAudit.pin.git_blob),true);
  must("parent-qualification","source-only status",parentReport.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  must("scope","no native claim",metadata.native,0);must("scope","ledger no native",ledger.native,0);
  must("ledger","new34 supplier arguments",ledger.primarySupplierArguments,34);
  must("ledger","new10 carry-bound arguments",ledger.newCarryBoundArguments,10);
  E.calls.forEach((c,n)=>must("ledger","exact supplier argument row "+n,ledger.calls[n].actualArguments,c.args));
  storeEvidence={inheritedArguments,original24:E.original24,sameWitnesses:[...E.witnesses,E.stop],whole_parent_identity:U.pin(parentPal),whole_added_result:U.pin(selected.result),guard_indices:[20],guard_expansion:expanded,closed_joint_pair:[1,1],free_bit_pairs:[[0,0],[0,1],[1,0]],root_reuse_metadata:files.rootReuse.pin};
 } catch(e) {error={message:String(e.message||e),stack:String(e.stack||"")};}

 const findings=[
  "The complete original24 source and expanded imported-audit caller domains are literal parent copies.",
  "Whole source and audit type inverses recover the frozen307c parent exactly.",
  "The full parent is retained under the same palindrome, with the same eight witnesses and matchedStop.",
  "All nine local column functions and their widths retain their inherited identities.",
  "Width27 and U=N+1 discharge all room conditions at19 and20 internally.",
  "The59 inherited condition arguments and two subsequent seven/S4 selectors match exact source projections.",
  "The D4 branch supplies R19eighteen, S19nine and reflected U19zero without a new premise.",
  "The inherited F18 alternatives select D18eleven on the same F18four branch.",
  "The previous lower D/U/R pattern is exactly001 at18; Q17seventeen and S17eleven come from the same clock.",
  "All21 previous-column supplier arguments and all13 lower-profile arguments are fully bound.",
  "Every field of both supplier returns is retained, including S18nine and lower S18/S19/S20one.",
  "Only the inherited S20 guard is applied; the current lower S20one is derived before residue2 is excluded.",
  "All four exact DoubleLowGuard branches are preserved; no blanket residue2 exclusion is assumed.",
  "Both reflected21 bit bounds use exact accepted Foundation interfaces, with all10 operands checked.",
  "Under F20seven, the exact inherited affine relation is S20=9+2*Uback21+Rback21.",
  "Only the joint reflected pair(1,1) is excluded through S20twelve and residue2; all other bit pairs remain unassigned.",
  "Both zero-bit cases imply S20≤11 through exact signed affine certificates.",
  "The complete new result adds no next coefficient, M phase or later guard condition.",
  "The imported audit fully applies original24 and includes the exact qualified axiom query.",
  "The supplied Root reuse ledger has literal inherited helpers/setup and exact complete current-result projections.",
  "Generic34 peer510/16 and exact307c parent419/18 are reused without proof replay; the original author pending label remains preserved.",
  "Source, audit and author checker correction counts are0; this review makes no native claim."
 ];
 const fail=checks.filter(c=>!c.ok);
 return {schema:"p196-actual-d4-lower-s20-independent-review-v1",decision:error||fail.length?"FAIL":"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,error,source:files.source.pin,audit:files.audit.pin,original_arity:24,new_supplier_arguments:34,new_Foundation_arguments:10,inherited_condition_arguments:61,guard_specialization_arguments:2,check_records:checks,typed_calls:calls,arguments:argumentRecords,projections:projectionRecords,local_types:localTypes,room_certificates:roomRecords,fresh_affine_certificates:certificates,guard_records:guardRecords,new_logical_consequences:storeEvidence||null,substantive_findings:findings,reused:{parent:E.parentQualification,supplier:{source:files.supplierSource.pin,audit:files.supplierAudit.pin,checks:510,findings:16,reproduction:"780f5d846cbdf93dc64ad44bf819991933f30d7a",report:"dd094e20bf96991b9869ac8b1cef337660a6301b",source_only:true},Foundation:files.foundation.pin,guard_definition:files.guardSource.pin},activity:{native:0,host:0,source_edits:0,audit_edits:0,old_suite_invocations:0,actual_mutations:0,generic_scalar_reproof:0},input_identity:U.pin(JSON.stringify(I))};
}
