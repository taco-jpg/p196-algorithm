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

function reviewBDF8(I) {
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
  const block=localBlock(label),actual=readCall(block,endpoint,params.length).args;
  must("argument-order",label,actual,expectedArgs);
  const map={};
  params.forEach((p,n)=>{
   const t=X.subst(p.type,map),arg=actual[n];
   if(t==="Nat → Nat"){must("argument-type",label+"."+p.name,Object.keys(E.aliases).includes(arg),true);}
   else if(t==="Nat"){must("argument-type",label+"."+p.name,/^[()\d+ U]+$/.test(arg),true);}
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
  const inv=JSON.parse(files.inverse.raw),ledger=JSON.parse(files.ledger.raw);
  const S=H.signature(src,E.endpoint),PS=H.signature(ps,E.parentEndpoint),A=auditUniversal(aud),PA=auditUniversal(pa);
  sourceResult=S.result;
  must("scope","selected source",files.source.pin.git_blob,"bdf8d26b1bdd8fdcf458d04ca9b44a658ec44e4f");
  must("scope","selected audit",files.audit.pin.git_blob,"2ce00c7026ee58eb05dc112540ac0a602fcd6550");
  must("scope","three exact imports",[...src.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]),[E.parentModule,"P196.Direct196Nongrowth.ElevenThreeEighteenFuture","P196.Direct196Nongrowth.Double"]);
  must("scope","audit exact import",[...aud.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]),[E.module]);
  must("scope","source namespace visibility",src.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"),true);
  must("scope","source exact namespace",src.includes("namespace "+E.module),true);
  must("scope","no source holes",/\b(sorry|admit|axiom|unsafe)\b/.test(src.replace(/\/-[\s\S]*?-\//g,"")),false);
  must("scope","one public declaration",[...src.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),[E.endpoint]);
  must("scope","no new private proof copies",/^private theorem/m.test(src),false);
  must("scope","ledger no-private-proofs",inv.noPrivateProofCopies,true);
  must("headers","source whole24 domain literal",S.binders,PS.binders);
  must("headers","source original24",H.binders(S.header,E.endpoint).map(x=>x.name),E.original24);
  must("headers","audit domain literal",A.domain,PA.domain);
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
  const added=prefix(join[1],8,"new consequence");
  const added1=peel(added.result,3,"new conclusion conditions");
  added1.hypotheses.forEach((x,n)=>typed("new condition "+n,x,["ss 16=4","ff 18=4","dd 19=3"][n]));
  typed("new result",added1.result,E.result);
  const aj=X.split(X.split(inv.palChange.auditNew,"→")[1],"∧");
  typed("full applied audit exact extra",join[1],aj[1]);
  must("ledger","original24",ledger.original24,E.original24);
  must("ledger","same8 plus stop",ledger.sameWitnesses,[...E.witnesses,E.stop]);
  must("ledger","path table",ledger.paths,E.paths);
  must("ledger","new supplier args",ledger.primarySupplierArguments,37);
  must("ledger","only inherited guard indices",ledger.guardIndices,[18,19]);
  must("ledger","no new caller",ledger.noNewCallerPremises,[]);
  proof=src.slice(src.indexOf(":=",src.indexOf(S.header))+2,src.indexOf("\n#print axioms",src.indexOf(S.header))).trim()+"\n";
  must("inverse","whole new proof",proof,inv.proof);
  const parentCall=readCall(proof,E.parentEndpoint,24);
  must("same-witnesses","complete parent application",parentCall.args,E.original24);
  const prefixStart=proof.indexOf("  refine ⟨hParent.1"),prefixEnd=proof.indexOf("  have hExisting");
  const pp=ps.slice(ps.indexOf("  refine ⟨hParent.1"),ps.indexOf("  have hExisting"));
  must("same-witnesses","literal eight witnesses and stop assembly",proof.slice(prefixStart,prefixEnd),pp);
  exactSnippet("retain whole parent before extra","  have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩");
  exactSnippet("same8 returned","  refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,");
  exactSnippet("same stop returned","  refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,");
  for(const[k,v]of Object.entries(E.aliases))exactSnippet("SAME local "+k,"  let "+k+" := "+v);
  must("audit","one imported example",[...aud.matchAll(/^example\b/gm)].length,1);
  const auditCall=readCall(aud.slice(aud.indexOf(":= by"),aud.indexOf("\n#print axioms")),E.module+"."+E.endpoint,24);
  must("audit","all original24 applied",auditCall.args,E.original24);
  must("audit","complete axiom query",[...aud.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[E.module+"."+E.endpoint]);
  must("audit","source axiom query",[...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[E.endpoint]);
  must("room","same inherited U=N+1 exists",/U=N\+1/.test(S.result),true);
  typed("width27 parent projection",X.project(parentPal,E.paths.width27),"27≤N");
  exactSnippet("exact width27 proof","have hN27 : 27≤N := hExisting."+E.paths.width27.join("."));

  const projected={};
  for(const key of Object.keys(E.paths).filter(x=>x!=="width27")){
   const raw=X.project(parentPal,E.paths[key]);projected[key]=prefix(raw,8,key);
   exactSnippet("projection "+key,"hExisting."+E.paths[key].join("."));
  }
  const small=peel(projected.small.result,2,"small branch"),ports=peel(projected.ports.result,2,"ports branch"),inlet=peel(projected.inlet.result,2,"inlet branch"),noThree=peel(projected.noThree.result,1,"no-three branch");
  for(const p of[small,ports,inlet])p.hypotheses.forEach((x,n)=>typed("branch condition "+n,x,["ss 16=4","ff 18=4"][n]));
  typed("no-three condition",noThree.hypotheses[0],"ss 16=4");
  const sm=chain(small.result);
  must("projection","small9 fields",sm.length,9);
  const smallNames=["_hNoFive","_hFB19","_hA19","hE19","_hFL21","hA20Eq","_hAL21","hE20Eq","hTwo"];
  const smallExpected=["dd 19≠5","backCarry ff U 19=0","aa 19=13","ee 19=9","carry ff 21=0","aa 20=ff 20+9","carry aa 21=1","ee 20=ff 20+3+backCarry aa (U+1) 20"];
  sm.forEach((t,n)=>{addFact(smallNames[n],t,{kind:"parent-field",source:"small",index:n});if(n<8)typed("small field "+n,t,smallExpected[n]);});
  exactSnippet("small source destructuring","obtain ⟨_hNoFive,_hFB19,_hA19,hE19,_hFL21,hA20Eq,_hAL21,hE20Eq,hTwo⟩ := hSmall");
  const choices=X.split(sm[8],"∨"),three=chain(choices[0]),four=chain(choices[1]);
  ["dd 19=3","backCarry ee (U+2) 19=0","backCarry ee (U+2) 20=0","ff 20≤5"].forEach((t,n)=>typed("D3 small choice "+n,three[n],t));
  typed("D4 opposite branch",four[0],"dd 19=4");
  given("hDThree","dd 19=3",{kind:"conclusion-side premise"});
  given("hF18Four","ff 18=4",{kind:"conclusion-side premise"});
  cert("D4 branch impossible","0<0",[{fact:"hDThree",mult:-1},{fact:"D4"}],{D4:four[0]});
  ["hEB19","hEB20","hF20Bound"].forEach((n,i)=>given(n,three[i+1],{kind:"selected-D3-parent-branch",otherBranchExcluded:true}));
  exactSnippet("zero-frame uses complete D3 tail","    · exact hThree.2");
  const portPair=X.split(ports.result,"∧"),d3port=X.split(portPair[0],"→");
  typed("D3 port premise",d3port[0],"dd 19=3");
  projection("hD20Lo",d3port[1],[2],"9≤dd 20");
  exactSnippet("conditional nextD lower bound","have hD20Lo : 9≤dd 20 := (hPorts.1 hDThree).2");
  const inletFields=chain(inlet.result),frame=chain(inletFields[0]);
  must("inlet","six complete fields",inletFields.length,6);
  must("inlet","nineteen SAME frame fields",frame.length,19);
  const frameNames=["_hIter","_hFG","_hAG","hEG","hDNG","hUNG","hRNG","hQG","hAA","hEA","hDA","hUA","hRA","hQA","hSA","_hVA","_hSNG","_hVNG","_hWNG"];
  const frameExpected=["iterPairs ff U 7=(U+4,ss)","carry ff U=1","carry aa (U+1)=1","carry ee (U+2)=1","carry dd (U+3)=0","carry uu (U+3)=0","carry rr (U+3)=0","carry qq (U+3)=1","Admissible (U+1) aa","Admissible (U+2) ee","Admissible (U+3) dd","Admissible (U+3) uu","Admissible (U+3) rr","Admissible (U+3) qq","Admissible (U+4) ss","Admissible (U+4) vv","carry ss (U+4)=0","carry vv (U+4)=0","carry (nextColumns vv (U+4)) (U+4)=0"];
  frame.forEach((t,n)=>{typed("SAME frame field "+n,t,frameExpected[n]);given(frameNames[n],t,{kind:"inlet-frame",index:n});});
  exactSnippet("nineteen exact source names","obtain ⟨_hIter,_hFG,_hAG,hEG,hDNG,hUNG,hRNG,hQG,\n    hAA,hEA,hDA,hUA,hRA,hQA,hSA,_hVA,_hSNG,_hVNG,_hWNG⟩ := hInlet.1");
  projection("hEL20",inlet.result,[2,2,1,2,2,2,1],"carry ee 20=1");
  exactSnippet("literal E-low20 projection","have hEL20 : carry ee 20=1 := hInlet.2.2.1.2.2.2.1");
  const guards=X.project(inlet.result,[2,2,2,2,2]);
  typed("same all-guards",guards,"∀ i, i<(U+3)+1 → _root_.Direct196Nongrowth.DoubleLowGuard (ss i) (carry ss i+backCarry ss ((U+3)+1) (i+1)) (carry vv i+backCarry vv ((U+3)+1) (i+1))");
  exactSnippet("same all-guards source path","have hAllGuards := hInlet.2.2.2.2.2");
  for(const i of[18,19]){
   const [domain,guard]=X.split(guards.replace(/^∀\s+i\s*,/,""),"→");
   room("SAME guard "+i+" room",X.subst(domain,{i:String(i)}));
   const gt=X.subst(guard,{i:String(i)});
   given("hGuard"+i,gt,{kind:"same-actual-guard",index:i});
   guardRecords.push({index:i,domain:X.subst(domain,{i:String(i)}),type:gt});
   exactSnippet("same guard specialization "+i,"have hGuard"+i+" := hAllGuards "+i+" (by omega)");
  }
  const ng=X.split(noThree.result,"∧"),rows=chain(ng[1],"∨");
  must("inherited-rows","three F18 alternatives",rows.length,3);
  const rowExpect=[12,4,13];
  rows.forEach((r,n)=>typed("F18 alternative "+n,chain(r)[0],"ff 18="+rowExpect[n]));
  cert("F18 twelve branch incompatible","0<0",[{fact:"hF18Four",mult:-1},{fact:"hBranch"},{constant:7}],{hBranch:chain(rows[0])[0]});
  cert("F18 thirteen branch incompatible","0<0",[{fact:"hF18Four",mult:-1},{fact:"hBranch"},{constant:8}],{hBranch:chain(rows[2])[0]});
  projection("hD18",rows[1],[2,2,2,1],"dd 18=11");
  exactSnippet("same four-row D18 projection","    · exact hFour.2.2.2.1");
  const lower=X.project(projected.low18.result,[2,2]),lowBranch=peel(lower,2,"low18 selected seven/four");
  typed("low18 seven selector",lowBranch.hypotheses[0],"ff 16=7");
  typed("low18 four selector",lowBranch.hypotheses[1],"ss 16=4");
  const lowFields=chain(lowBranch.result),lowNames=["_hD17","_hU17","_hR17","hDL18","hUL18","hRL18","_hDB18","_hUB18","hQ17"];
  must("low18","nine exact fields",lowFields.length,9);
  lowFields.forEach((t,n)=>given(lowNames[n],t,{kind:"retained-low18",index:n}));
  ["carry dd 18=0","carry uu 18=0","carry rr 18=1"].forEach((x,n)=>typed("actual previous low "+n,lowFields[n+3],x));
  exactSnippet("low18 source unpack","obtain ⟨_hD17,_hU17,_hR17,hDL18,hUL18,hRL18,_hDB18,_hUB18,hQ17⟩ := hAt17");
  exactSnippet("seven chosen only by existing conclusion guard","hF14Two hF15Ten (Or.inr hF16Seven)");
  const qChoices=X.split(lowFields[8],"∨");
  [17,18].forEach((v,n)=>typed("free Q17 alternative "+n,X.project(qChoices[n],[1]),"qq 17="+v));
  cert("Q17 first branch lower bound","17≤qq 17",[{fact:"q17"}],{q17:X.project(qChoices[0],[1])});
  cert("Q17 second branch lower bound","17≤qq 17",[{fact:"q17"},{constant:1}],{q17:X.project(qChoices[1],[1])});
  given("hQ17Large","17≤qq 17",{kind:"both-retained-alternatives"});
  must("local-premises","only S18/S19 guards are taken",[...proof.matchAll(/have hGuard(\d+) := hAllGuards (\d+)/g)].map(m=>[+m[1],+m[2]]),[[18,18],[19,19]]);
  exactSnippet("preserve bound and assume only F20four in contradiction","  refine ⟨hF20Bound,?_⟩\n  intro hF20Four");
  given("hF20Four","ff 20=4",{kind:"temporary-negated-conclusion"});
  for(const endpoint of["backCarry_bounded","back_column_equation","output_bounded","next_column_overflow_interior","column_equation"]){
   const sig=termSignature(files.foundation.raw,endpoint);
   must("foundation-interface",endpoint+" has proof",sig.result.length>0,true);
  }
  const admStart=files.foundation.raw.indexOf("def Admissible ");
  must("foundation-interface","exact Admissible conjunction",admStart>=0,true);
  const admTail=files.foundation.raw.slice(admStart,admStart+550);
  must("foundation-interface","boundedness is third field",/0\s*<\s*L\s*∧[\s\S]*0\s*<\s*q\s+0\s*∧[\s\S]*∀\s+i,\s*i\s*<\s*L\s*→\s*q\s+i\s*≤\s*18/.test(admTail),true);
  cert("hA20","aa 20=13",[{fact:"hA20Eq"},{fact:"hF20Four"}]);
  exactSnippet("conditional A20 result","have hA20 : aa 20=13 := by omega");
  for(const c of E.foundationCalls.slice(0,3)){
   must("foundation-arity",c.label,H.binders(termSignature(files.foundation.raw,c.endpoint).header,c.endpoint).length,c.arity);
   call(c.label,files.foundation.raw,c.endpoint,c.args,"Foundation");
  }
  const aOutDeclared="backOutput aa (U+1) 20≤9";
  const unfoldOutput=t=>{
   if(t.app&&t.app.length===4&&t.app[0].v==="backOutput")return{app:[{v:"output"},t.app[1],{op:"-",a:{op:"-",a:t.app[2],b:{n:1}},b:t.app[3]}]};
   if(t.app)return{app:t.app.map(unfoldOutput)};if(t.op)return{op:t.op,a:unfoldOutput(t.a),b:unfoldOutput(t.b)};return t;
  };
  must("definition","A backward output exactly same underlying output",P.key(unfoldOutput(ast(aOutDeclared))),P.key(ast(facts.hAOut)));
  exactSnippet("A output local declared type","have hAOut : "+aOutDeclared);
  addFact("hAOut",aOutDeclared,{kind:"definitional-output-annotation"});
  cert("A reflected20 cannot be zero","0<0",[{fact:"hAHigh"},{fact:"hA20"},{fact:"zero",mult:-10},{fact:"hAOut"},{nat:"backCarry aa (U+1) (20+1)"},{constant:3}],{zero:"backCarry aa (U+1) 20=0"});
  given("hAB20","backCarry aa (U+1) 20=1",{kind:"Nat-bit",upper:"hAB20Bound",zeroExcluded:"A reflected20 cannot be zero"});
  typed("actual A reflected bit bound",facts.hAB20Bound,"backCarry aa (U+1) 20≤1");
  exactSnippet("conditional reflected A20 declaration","have hAB20 : backCarry aa (U+1) 20=1 := by omega");
  cert("hE20","ee 20=8",[{fact:"hE20Eq"},{fact:"hF20Four"},{fact:"hAB20"}]);
  exactSnippet("conditional E20 declaration","have hE20 : ee 20=8 := by omega");
  const g=E.foundationCalls[3];
  call(g.label,files.foundation.raw,g.endpoint,g.args,"Foundation");
  room("reflected growing E index","(U+2)-20+1=(U+2)-19");
  exactSnippet("exact E mirror rewrite","have hBackIndex : (U+2)-20+1=(U+2)-19 := by omega\n  rw [hBackIndex] at hGrowing");
  const growingType="dd 20+10*(carry ee 21+backCarry ee (U+2) 19)=ee 20+ee 19+carry ee 20+backCarry ee (U+2) 20";
  const gr=P.rewrite(ast(facts.hGrowing),ast("(U+2)-20+1"),ast("(U+2)-19"));
  must("growing-transport","mirror rewrite occurs",gr.hits,1);
  const toBack=t=>{
   if(t.app&&t.app.length===4&&t.app[0].v==="backCarry")return{app:[{v:"carry"},t.app[1],{op:"-",a:toBack(t.app[2]),b:toBack(t.app[3])}]};
   if(t.app)return{app:t.app.map(toBack)};if(t.op)return{op:t.op,a:toBack(t.a),b:toBack(t.b)};return t;
  };
  const desired=toBack(ast(growingType)),actual=gr.term;
  const ddMap={dd:ast("nextColumns ee (U+2)")};
  must("growing-transport","complete change result type",P.key(expandApps(P.sub(actual,ddMap))),P.key(expandApps(P.sub(desired,ddMap))));
  addFact("hGrowingChanged",growingType,{kind:"definitional-change",from:"hGrowing"});
  exactSnippet("complete E growing change","change "+growingType.split("=").join("=\n    ")+" at hGrowing");
  exactSnippet("all five actual E rewrites","rw [hE20,hE19,hEL20,hEB19,hEB20] at hGrowing");
  let gt=ast(growingType);
  for(const n of["hE20","hE19","hEL20","hEB19","hEB20"]){const e=ast(facts[n]),r=P.rewrite(gt,e.a,e.b);must("growing-transport","rewrite "+n,r.hits>0,true);gt=r.term;}
  astEqual("reduced E20 balance",P.show(gt),"dd 20+10*carry ee 21=18");
  addFact("hD20Balance",P.show(gt),{kind:"five-literal-rewrites"});
  cert("positive E21 carry contradicts D20 lower bound","0<0",[{fact:"hD20Balance",mult:-1},{fact:"hD20Lo"},{fact:"positive",mult:10}],{positive:"1≤carry ee 21"});
  given("hEL21Zero","carry ee 21=0",{kind:"Nat-zero",positiveExcluded:"positive E21 carry contradicts D20 lower bound"});
  cert("hD20","dd 20=18",[{fact:"hD20Balance"},{fact:"hEL21Zero",mult:-10}]);
  exactSnippet("conditional D20eighteen declaration","have hD20 : dd 20=18 := by omega");

  for(const c of E.calls){
   must("supplier-arity",c.label,H.binders(termSignature(files[c.file].raw,c.endpoint).header,c.endpoint).length,c.arity);
   call(c.label,files[c.file].raw,c.endpoint,c.args,"reviewed full27/full10");
   if(c.label==="hForward"){
    const fields=chain(facts.hForward),names=["_hU18","_hU19","_hUNLo","_hUNHi","_hR18","_hR19","_hRNLo","_hRNHi","hQ18","_hQ19","hS19"];
    must("supplier-result","complete full27 eleven-field return",fields.length,11);
    fields.forEach((t,n)=>addFact(names[n],t,{kind:"full27-result",index:n}));
    typed("supplier Q predecessor at18",facts.hQ18,"qq 18=10");
    typed("supplier S at19",facts.hS19,"ss 19=7");
    exactSnippet("complete full27 return unpack","obtain ⟨_hU18,_hU19,_hUNLo,_hUNHi,_hR18,_hR19,\n    _hRNLo,_hRNHi,hQ18,_hQ19,hS19⟩ := hForward");
   }else typed("full10 exact previous S18 lower bound",facts.hS18Lo,"9≤ss 18");
  }
  const guardMatch=/def DoubleLowGuard \(a s t : Nat\) : Prop :=\s*([\s\S]*?)(?=\n\/--)/.exec(files.guardSource.raw);
  must("guard","literal guard definition found",!!guardMatch,true);
  const guardBody=ast(guardMatch[1].trim());
  function simplify(t){
   t=P.norm(t);if(!t.op)return t;
   const a=simplify(t.a),b=simplify(t.b),op=t.op;
   if(op==="∧"){if(a.bool===false||b.bool===false)return{bool:false};if(a.bool===true)return b;if(b.bool===true)return a;}
   if(op==="∨"){if(a.bool===true||b.bool===true)return{bool:true};if(a.bool===false)return b;if(b.bool===false)return a;}
   if(a.n!==undefined&&b.n!==undefined&&["=","≠","<","≤",">","≥"].includes(op))
    return{bool:op==="="?a.n===b.n:op==="≠"?a.n!==b.n:op==="<"?a.n<b.n:op==="≤"?a.n<=b.n:op===">"?a.n>b.n:a.n>=b.n};
   return{op,a,b};
  }
  const g7=simplify(P.sub(guardBody,{a:{n:7},s:{v:"currentSum"},t:{v:"nextSum"}}));
  must("guard","seven specialization is exact sum-zero and nextsum upper",P.key(g7),P.key(ast("currentSum=0 ∧ nextSum≤1")));
  const sumType="carry ss 19+backCarry ss (U+4) 20=0 ∧ carry vv 19+backCarry vv (U+4) 20≤1";
  typed("actual guard19 instantiation",facts.hGuard19,"Direct196Nongrowth.DoubleLowGuard (ss 19) (carry ss 19+backCarry ss (U+4) 20) (carry vv 19+backCarry vv (U+4) 20)");
  exactSnippet("source exact guard7 reduction","simpa [_root_.Direct196Nongrowth.DoubleLowGuard,hS19] using hGuard19");
  given("hGuardSeven",sumType,{kind:"literal-DoubleLowGuard7",guardIndex:19});
  projection("hS19SumZero",sumType,[1],"carry ss 19+backCarry ss (U+4) 20=0");
  cert("S19 lower at most zero","carry ss 19≤0",[{fact:"hS19SumZero",mult:-1},{nat:"backCarry ss (U+4) 20"}]);
  given("hSL19","carry ss 19=0",{kind:"Nat-zero-from-nonpositive",certificate:"S19 lower at most zero"});
  exactSnippet("local S19 lower zero","have hSL19 : carry ss 19=0 := by");
  for(const c of E.foundationCalls.slice(4))call(c.label,files.foundation.raw,c.endpoint,c.args,"Foundation");
  cert("S19 reflected bit cannot be positive","0<0",[{fact:"hSHigh",mult:-1},{fact:"hS19",mult:-1},{nat:"backOutput ss (U+4) 19"},{fact:"hSB20Bound"},{fact:"positive",mult:10},{constant:1}],{positive:"1≤backCarry ss (U+4) 19"});
  given("hSB19","backCarry ss (U+4) 19=0",{kind:"Nat-zero",positiveExcluded:"S19 reflected bit cannot be positive"});
  exactSnippet("local S19 reflected zero","have hSB19 : backCarry ss (U+4) 19=0 := by omega");
  cert("S18 upper nine","ss 18≤9",[{fact:"hSLow"},{fact:"hSL19",mult:-10},{fact:"hSOut"},{nat:"carry ss 18"}]);
  typed("exact inherited S18 lower",facts.hS18Lo,"9≤ss 18");
  given("hS18","ss 18=9",{kind:"Nat-antisymmetry",lower:"hS18Lo",upper:"S18 upper nine"});
  cert("S18 lower at most zero","carry ss 18≤0",[{fact:"hSLow"},{fact:"hSL19",mult:-10},{fact:"hS18"},{fact:"hSOut"}]);
  given("hSL18","carry ss 18=0",{kind:"Nat-zero-from-nonpositive",certificate:"S18 lower at most zero"});
  exactSnippet("source S18 and carry18 declarations","have hS18 : ss 18=9 := by omega\n  have hSL18 : carry ss 18=0 := by omega");
  const g9=simplify(P.sub(guardBody,{a:{n:9},s:{n:0},t:{v:"arbitraryNextSum"}}));
  must("guard","nine with zero actual incoming sum is false independently of V bits",g9,{bool:false});
  typed("actual guard18 exact two sums",facts.hGuard18,"Direct196Nongrowth.DoubleLowGuard (ss 18) (carry ss 18+backCarry ss (U+4) 19) (carry vv 18+backCarry vv (U+4) 19)");
  exactSnippet("final guard18 contradiction uses exact S18 and both actual zero inputs","simp [_root_.Direct196Nongrowth.DoubleLowGuard,hS18,hSL18,hSB19] at hGuard18");
  guardRecords.push({index:19,specialization:P.show(g7),input_sum:sumType,source:"literal DoubleLowGuard"});
  guardRecords.push({index:18,specialization:g9,remaining_v_sum:"unrestricted",source:"literal DoubleLowGuard"});
  must("argument-totals","new supplier37",argumentRecords.filter(x=>x.category==="reviewed full27/full10").length,37);
  must("argument-totals","Foundation31",argumentRecords.filter(x=>x.category==="Foundation").length,31);
  must("argument-totals","all new scoped calls",calls.length,10);
  must("guard-scope","no guard20 or later call",/hAllGuards\s+(?:20|21|22|23)/.test(proof),false);
  must("guard-scope","no M/K phase split added",/rcases hM|by_cases.*backCarry \(columnSum m/.test(proof),false);
  must("guard-scope","no new private axiom",/^axiom\s/m.test(src),false);
  const inherited=JSON.parse(files.parentReport.raw),d4=JSON.parse(files.d4BindingReport.raw),generic=JSON.parse(files.supplierReport.raw);
  must("prior-authority","parent470 unchanged",inherited.checks,470);
  must("prior-authority","parent original pending qualification preserved",inherited.decision,"PASS_SOURCE_ONLY_TRANSPORT_WITH_PENDING_SUPPLIER");
  must("prior-authority","separate D4 binding63 unchanged",d4.checks,63);
  must("prior-authority","generic581 unchanged",generic.checks,581);
  must("prior-authority","generic source-only status",generic.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  for(const [k,pin]of Object.entries(E.authority))must("prior-authority",k+" pin",files[k].pin.git_blob,pin);
  must("prior-authority","historical author pending labels remain literal",JSON.parse(files.ledger.raw).supplierQualifications.generic,"AUTHOR127+12 source/structural checks, independent/native pending.");
  const d4selected=d4.selected_supplier;
  must("prior-authority","D4 repair binding references selected4700",JSON.stringify(d4selected).includes("4700c958049c3935280600aa27e518f243ef116c"),true);
 } catch(e){error={name:e.name,message:e.message};}
 const failures=checks.filter(c=>!c.ok);
 const findings=[
  "Complete source and imported-audit types restore the exact d72 parent by one palindrome-consequence inverse; original24 arguments remain literal.",
  "The exact same eight witnesses, canonical rows, matchedStop, original guard and every prior output remain retained.",
  "The new implication takes S16=4, F18=4 and D19=3 only on the conclusion side; no caller, width, carry or guard premise is added.",
  "All six inherited conjunction paths are checked against the actual retained parent type, including the 19-field canonical frame.",
  "Retained 27<=N and U=N+1 discharge every new E20, D/U/R/Q19/20 and S18/S19 room obligation.",
  "The D19=3 small branch retains E19=9, both E reflected bits zero and F20<=5; the D19=4 branch is excluded only by the existing D19=3 condition.",
  "Under the temporary F20=4 contradiction, A20=13 and the actual reflected column equation force A-back20=1, hence E20=8.",
  "The exact growing E20 equation, inherited lowerE20=1 and both zero E-back bits give D20+10*lowerE21=18; retained D20>=9 forces D20=18.",
  "All27 arguments of eleven_three_eighteen_forces_seven bind the same D/U/R/Q maps, exact previous lower001 and D18/19/20=11/3/18.",
  "All10 arguments of ten_after_large_growing_previous_ge_nine bind Q18=10 and Q17>=17 at i=19; its conclusion is the required S18>=9.",
  "All31 new Foundation arguments, actual Admissible projections, arithmetic index equalities and output-definition annotations are checked explicitly.",
  "S19=7 is not itself declared impossible: the exact SAME guard19 gives the zero incoming sum and therefore lowerS19=0.",
  "The actual reflected equation at S19 then forces backS19=0; the actual lower equation at S18 and S18>=9 force S18=9 and lowerS18=0.",
  "The SAME guard18 at coefficient9 with both actual incoming carries zero is false independently of every remaining V carry.",
  "Only S18 and S19 are specialized from the inherited all-guards theorem. No S20 guard or new tail restriction is used.",
  "The inherited F20<=5 bound remains in the returned result; the only added restriction is F20!=4 on the same conditional branch.",
  "No current or next M/K reflected phase is selected, and the free Q17 alternatives17/18 are both handled without strengthening.",
  "The exact imported example applies every original24 argument and has a fully qualified axiom query.",
  "Completed d72470, generic37581 and separate D4 binding63 receipts are reused without execution or status rewriting.",
  "This is a new static mathematical/API transport review only. No source or audit mutation, native compilation, object creation, activation or old suite replay is performed."
 ];
 return {
  schema:"p196-bdf8-independent-actual24-review-v1",
  decision:error||failures.length?"FAIL_REVIEW":"PASS_SOURCE_ONLY_UNCOMPILED",
  module:E.module,endpoint:E.endpoint,source:files.source.pin,audit:files.audit.pin,
  checks:checks.length,findings:findings.length,failed_checks:failures.length,error,
  original_arguments:24,new_supplier_arguments:argumentRecords.filter(x=>x.category==="reviewed full27/full10").length,
  new_foundation_arguments:argumentRecords.filter(x=>x.category==="Foundation").length,
  guard_specialization_arguments:4,check_records:checks,findings_detail:findings,
  argument_records:argumentRecords,calls,projection_records:projectionRecords,
  local_types:localTypes,new_affine_certificates:certificates,room_records:roomRecords,guard_records:guardRecords,
  reused:E.authority,candidate_history:{source_corrections:0,audit_corrections:0,author_report:files.authorReport.pin,immutable_author_qualifications:files.dependencyStatus.pin},
  activity:{old_peer_runs:0,old_author_runs:0,old_scalar_runs:0,native:0,source_edits:0,audit_edits:0},
  qualification:"Source-only exact transport and new local affine/guard inspection. Existing dependency peers are bound separately; native elaboration, objects and theorem admission are not asserted."
 };
}
