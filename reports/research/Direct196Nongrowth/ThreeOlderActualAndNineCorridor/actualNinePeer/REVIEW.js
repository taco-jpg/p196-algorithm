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
function reviewActualFollowingNine(I) {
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
  must("scope","selected source",files.source.pin.git_blob,"64ade71fab7873a047eaf72515919ae18dc6b7f5");
  must("scope","selected audit",files.audit.pin.git_blob,"1c441d178791e1f44fa988f04046f33df0e9cdde");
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
  const consequence=prefix(join[1],8,"new consequence"),selected=peel(consequence.result,4,"branch conditions");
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
  must("ledger","no guard applications",ledger.guardIndices,[]);
  must("ledger","whole parent",ledger.wholeParent,true);
  typed("ledger complete consequence",ledger.extra,join[1]);
  must("inverse","entire source header restored",S.header.replace(E.endpoint,E.parentEndpoint).replace(inv.palChange.sourceNew,inv.palChange.sourceOld).trimEnd(),PS.header.trimEnd());
  proof=src.slice(src.indexOf(S.header)+S.header.length+2,src.indexOf("\n#print axioms",src.indexOf(S.header))).trim()+"\n";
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
  room("column21 SAME width","21<U+3");
  E.conditionNames.forEach((n,j)=>given(n,E.conditions[j],{kind:"conclusion-side condition"}));
  const projected={},inheritedArguments=[];
  for(const c of E.inheritedCalls){
   const raw=X.project(parentPal,c.path),p=prefix(raw,8,c.label),z=peel(p.result,c.args.length-8,c.label+" suffix");
   const types=[...p.hypotheses,...z.hypotheses],got=readCall(localBlock(c.label),"hExisting."+c.path.join("."),c.args.length).args;
   must("inherited-application",c.label+" complete order",got,c.args);
   types.forEach((t,j)=>{typed(c.label+" condition "+(j+1),facts[got[j]],t);inheritedArguments.push({label:c.label,index:j+1,argument:got[j],type:t});});
   projected[c.label]=z.result;given(c.label,z.result,{kind:"exact-parent-projection",path:c.path});
  }
  must("inherited-application","33 first-level operands",inheritedArguments.length,33);

  const boundArrow=X.split(X.project(projected.hNextBound,[2,2]),"→");
  typed("D20seventeen selector",boundArrow[0],facts.hDSeventeen);
  const boundFields=chain(boundArrow[1]),boundNames=["hDB21","_hU20","hDL21","hUL21","_hUB20","_hRB20","_hRAffine","_hRLower","hBackSum","_hRLo","_hRHi"];
  const boundExpected=["backCarry dd (U+3) 21=0","uu 20=14","carry dd 21=1","carry uu 21=1","backCarry uu (U+3) 20=1","backCarry rr (U+3) 20=0","rr 20=8+backCarry uu (U+3) 21","carry rr 21=backCarry uu (U+3) 21","backCarry uu (U+3) 21+backCarry rr (U+3) 21≤1","8≤rr 20","rr 20≤9"];
  must("retained-next-ports","all eleven fields",boundFields.length,11);
  boundFields.forEach((t,n)=>{typed("retained next field "+(n+1),t,boundExpected[n]);given(boundNames[n],t,{kind:"retained-next-ports",index:n+1});});
  exactSnippet("next-port tuple unpack","obtain ⟨hDB21,_hU20,hDL21,hUL21,_hUB20,_hRB20,_hRAffine,\n    _hRLower,hBackSum,_hRLo,_hRHi⟩ := hNextBound.2.2 hDSeventeen");
  const frame=chain(X.project(projected.hInlet,[1]));
  const frameNames=["_hIter","_hFG","_hAG","_hEG","hDNG","hUNG","_hRNG","_hQG","_hAA","_hEA","hDA","hUA","hRA","_hQA","_hSA","_hVA","_hSNG","_hVNG","_hWNG"];
  const frameTypes=["iterPairs ff U 7=(U+4,ss)","carry ff U=1","carry aa (U+1)=1","carry ee (U+2)=1","carry dd (U+3)=0","carry uu (U+3)=0","carry rr (U+3)=0","carry qq (U+3)=1","Admissible (U+1) aa","Admissible (U+2) ee","Admissible (U+3) dd","Admissible (U+3) uu","Admissible (U+3) rr","Admissible (U+3) qq","Admissible (U+4) ss","Admissible (U+4) vv","carry ss (U+4)=0","carry vv (U+4)=0","carry (nextColumns vv (U+4)) (U+4)=0"];
  must("retained-frame","complete19 fields",frame.length,19);
  frame.forEach((t,n)=>{typed("SAME frame field "+(n+1),t,frameTypes[n]);given(frameNames[n],t,{kind:"retained-frame",index:n+1});});
  exactSnippet("SAME frame destructuring","obtain ⟨_hIter,_hFG,_hAG,_hEG,hDNG,hUNG,_hRNG,_hQG,\n    _hAA,_hEA,hDA,hUA,hRA,_hQA,_hSA,_hVA,_hSNG,_hVNG,_hWNG⟩ := hInlet.1");
  const supplier=H.signature(files.supplierSource.raw,E.supplierEndpoint),sp=H.binders(supplier.header,E.supplierEndpoint);
  must("supplier-interface","full17 parameter order",sp.map(x=>x.name),"d u r L i hd hu hr hi hDNG hUNG hDU hUR hDLow hULow hDBack hBackSum".split(" "));
  must("supplier-interface","full17 arity",sp.length,17);
  must("supplier-interface","no R-lower or R-nongrowth premise",sp.some(p=>/hRLow|hRNG|carry r i|carry r L/.test(p.name+" "+p.type)),false);
  must("supplier-interface","qualified supplier call",proof.includes(E.supplierQualified),true);
  const noEight=call("hNoEight",files.supplierSource.raw,E.supplierEndpoint,E.supplierArgs,"new17");
  typed("full17 exact conclusion",noEight,"dd 21≠8");
  const sa=H.signature(files.supplierAudit.raw,"",true);
  must("supplier-interface","literal generic audit domain",norm(sa.binders),norm(supplier.binders));
  must("supplier-interface","literal generic audit result",norm(sa.result),norm(supplier.result));
  must("supplier-interface","fully applied generic audit",readCall(files.supplierAudit.raw.slice(files.supplierAudit.raw.indexOf(":= by"),files.supplierAudit.raw.indexOf("\n#print axioms")),E.supplierEndpoint,17).args,sp.map(x=>x.name));
  const current=[];let currentRemainder=projected.hCurrent;
  for(let n=0;n<4;n++){const p=X.split(currentRemainder,"∧");current.push(p[0]);currentRemainder=p[1];}
  current.push(currentRemainder);
  must("current-profile","four facts plus profile",current.length,5);
  ["ff 20=3","aa 20=12","ee 20=7","carry ee 21=0"].forEach((t,n)=>typed("retained current fact "+n,current[n],t));
  const profile=chain(current[4]),profileNames=["_hFL21","_hAL21","_hEL21Again","_hAB21","hDLo","hDHi","hRows"];
  const profileTypes=["carry ff 21=0","carry aa 21=1","carry ee 21=0","backCarry aa (U+1) 21=0","8≤dd 21","dd 21≤9","("+E.rows.seven+") ∨ ("+E.rows.eight+") ∨ ("+E.rows.nine+")"];
  must("current-profile","seven following fields",profile.length,7);
  profile.forEach((t,n)=>{typed("following profile field "+n,t,profileTypes[n]);given(profileNames[n],t,{kind:"retained-following-profile",index:n+1});});
  exactSnippet("exact profile unpack","obtain ⟨_hF20,_hA20,_hE20,_hEL21,hProfile⟩ := hCurrent\n  obtain ⟨_hFL21,_hAL21,_hEL21Again,_hAB21,hDLo,hDHi,hRows⟩ := hProfile");
  typed("unit interval lower",facts.hDLo,"8≤dd 21");
  typed("unit interval upper",facts.hDHi,"dd 21≤9");
  typed("excluded lower endpoint",facts.hNoEight,"dd 21≠8");
  must("new-logical-consequence","Nat unit interval adjacent endpoints",9-8,1);
  given("hD21Nine","dd 21=9",{kind:"Nat unit interval",premises:["hDLo","hDHi","hNoEight"],rule:"For n:Nat, 8≤n≤9 and n≠8 imply n=9."});
  exactSnippet("actual interval proof","have hD21Nine : dd 21=9 := by omega");
  const rows=chain(facts.hRows,"∨");
  must("row-preservation","three old groups",rows.length,3);
  rows.forEach((t,n)=>typed("whole old group "+n,t,[E.rows.seven,E.rows.eight,E.rows.nine][n]));
  const survivingType=/^  have hSurviving : ([\s\S]+?) := by/m.exec(proof)[1];
  const survivingRows=chain(survivingType,"∨");
  must("row-preservation","two surviving groups",survivingRows.length,2);
  survivingRows.forEach((t,n)=>{typed("literal retained group "+n,t,rows[n+1]);chain(t).forEach((f,j)=>typed("surviving group "+n+" field "+j,f,chain(rows[n+1])[j]));});
  typed("dropped row D21",X.project(rows[0],[2,2,1]),"dd 21=8");
  exactSnippet("same D21 contradiction","exact False.elim (hNoEight hSeven.2.2.1)");
  exactSnippet("whole A8 group","· exact Or.inl hEight");
  exactSnippet("whole A9 group","· exact Or.inr hNine");
  const targetFields=chain(selected.result);
  must("final-result","three conjuncts",targetFields.length,3);
  typed("final D21",targetFields[0],facts.hD21Nine);
  typed("final surviving groups",targetFields[2],survivingType);
  const choiceType=/^  have hFChoices : ([^\n]+) := by/m.exec(proof)[1];
  typed("final four F values",targetFields[1],choiceType);
  const targetChoices=chain(choiceType,"∨");
  must("F-choice","ordered candidates",targetChoices.map(norm),["ff 21=5","ff 21=6","ff 21=14","ff 21=15"].map(norm));
  const selectorPaths=[[...Array(7).fill(2)],[...Array(8).fill(2)]],choiceProofs=[
    ["hFive",[1],0,"exact Or.inl hFive.1"],
    ["hFourteen",[1],2,"exact Or.inr (Or.inr (Or.inl hFourteen.1))"],
    ["hSix",[1],1,"exact Or.inr (Or.inl hSix.1)"],
    ["hFifteen",[1],3,"exact Or.inr (Or.inr (Or.inr hFifteen.1))"]
  ],rowChoiceRecords=[];
  for(let g=0;g<2;g++){
    const type=X.project(survivingRows[g],selectorPaths[g]),choices=chain(type,"∨");
    must("F-choice","row "+g+" two phases",choices.length,2);
    exactSnippet("row "+g+" phase selector","rcases "+(g===0?"hEight":"hNine")+"."+selectorPaths[g].join(".")+" with "+(g===0?"hFive | hFourteen":"hSix | hFifteen"));
    choices.forEach((t,c)=>{const item=choiceProofs[g*2+c],f=X.project(t,item[1]);typed(item[0]+" first field",f,targetChoices[item[2]]);exactSnippet(item[0]+" correct injection",item[3]);rowChoiceRecords.push({old_group:g+1,phase:c,full_phase:t,selected_F:f,output_disjunction_position:item[2]});});
  }
  given("hFChoices",choiceType,{kind:"retained-row-disjunction"});given("hSurviving",survivingType,{kind:"whole-parent-row-retention"});
  exactSnippet("final tuple","exact ⟨hD21Nine,hFChoices,hSurviving⟩");
  [facts.hD21Nine,facts.hFChoices,facts.hSurviving].forEach((t,n)=>typed("final tuple "+n,t,targetFields[n]));
  typed("no extra reflected-after assignment",selected.result,"dd 21=9 ∧ ("+choiceType+") ∧ ("+survivingType+")");
  must("no-strengthening","no guard function in proof",/DoubleLowGuard|actual_high_seventeen_zero_all_guards|double_guard/.test(proof),false);
  const hist=JSON.parse(files.history.raw),pr=JSON.parse(files.parentReport.raw),sr=JSON.parse(files.supplierReport.raw);
  must("history","source corrections",hist.source_changes,0);must("history","audit corrections",hist.audit_changes,0);
  must("history","one author checker-only correction",hist.checker_failures.length,1);
  must("authority","closed parent340",pr.checks,340);must("authority","closed parent18 findings",pr.findings,18);
  for(const[k,p]of[["parent-source",files.parentSource.pin],["parent-audit",files.parentAudit.pin]])must("authority",k+" exact binding",JSON.stringify(pr).includes(p.git_blob),true);
  must("authority","supplier224",sr.checks,224);must("authority","supplier12 findings",sr.findings,12);
  for(const[k,p]of[["supplier-source",files.supplierSource.pin],["supplier-audit",files.supplierAudit.pin]])must("authority",k+" exact binding",JSON.stringify(sr).includes(p.git_blob),true);
  must("authority","parent source-only",pr.native,0);
  must("scope","metadata no native",metadata.native,0);must("scope","ledger no native",ledger.native,0);
  must("ledger","new17 arguments",ledger.primarySupplierArguments,17);
  must("ledger","exact supplier args",ledger.calls[0].actualArguments,E.supplierArgs);
  storeEvidence={inheritedArguments,rowChoiceRecords,original24:E.original24,sameWitnesses:[...E.witnesses,E.stop],whole_parent_identity:U.pin(parentPal),whole_added_result:U.pin(selected.result),unit_interval:{lower:facts.hDLo,upper:facts.hDHi,excluded:facts.hNoEight,conclusion:facts.hD21Nine}};
 } catch(e) {error={message:String(e.message||e),stack:String(e.stack||"")};}

 const findings=[
  "The original24 public caller domain and expanded imported-audit domain are literal parent copies.",
  "The complete parent conclusion remains the first conjunct under the same future palindrome.",
  "Both complete source and audit type inverses recover their frozen parents exactly.",
  "The same eight witnesses and matchedStop are returned using the literal parent assembly.",
  "All nine local column aliases retain their inherited identities and widths.",
  "Inherited width27 and U=N+1 discharge column21 room internally.",
  "All33 inherited condition operands and the D20seventeen selector use exact same-row hypotheses.",
  "All eleven next-port fields are read at their exact parent conjunction positions.",
  "The nineteen-field physical frame supplies the same D/U/R admissibility and nongrowth facts.",
  "All17 supplier arguments match the closed interface, including both definitional SAME maps.",
  "The bound is Uback21+Rback21≤1; no R lower-carry or R nongrowth premise is introduced.",
  "The Nat interval 8≤D21≤9 plus D21≠8 yields D21=9.",
  "Only the A21seven/D21eight group is removed; the A21eight and A21nine groups are retained whole.",
  "F21=5,6,14,15 retains both low/reflected phases and every correlated A/E/D field.",
  "No new guard, room caller, older-phase restriction or free reflected-after assignment is added.",
  "The imported audit fully applies24 arguments and includes its fully qualified axiom query.",
  "Parent340/18 and supplier224/12 are bound separately without replay; the historical pending labels remain preserved.",
  "The author audit-forall checker correction is retained; source/audit correction counts remain0.",
  "This is source/math/API review only, without Lean execution or native promotion."
 ];
 const fail=checks.filter(c=>!c.ok);
 return {schema:"p196-actual-following-nine-independent-review-v1",decision:error||fail.length?"FAIL":"PASS",checks:checks.length,findings:findings.length,error,source:files.source.pin,audit:files.audit.pin,original_arity:24,new_supplier_arguments:17,inherited_condition_arguments:34,check_records:checks,typed_calls:calls,arguments:argumentRecords,projections:projectionRecords,local_types:localTypes,room_certificates:roomRecords,new_logical_consequences:storeEvidence||null,substantive_findings:findings,reused:{parent:{checks:340,findings:18,reproduction:"dd25e01ebd8342a8ba0ecc36e62f56d5ac910ba2",report:"96c44e0295033e9ab6ed7570cd4de24a5179b7de",scope:"Unchanged parent source/API; SOURCE_ONLY_UNCOMPILED"},supplier:{checks:224,findings:12,reproduction:"5e66e84e025b051854e5fe9476ad0f8bb99e69a6",report:"b0b3ca7c809c99481f3c569cb69fad9316ab7f22",scope:"Full17 source/math/API; no native claim"}},activity:{native:0,host:0,source_edits:0,audit_edits:0,old_suite_invocations:0,actual_mutations:0},input_identity:U.pin(JSON.stringify(I))};
}
