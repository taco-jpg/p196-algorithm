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

function reviewFreeA21(I) {
 const E=I.expectations,F=I.files,P=e3Parser(),checks=[],typedCalls=[],typedArguments=[],projections=[],certificates=[],models=[],candidates=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(group,label,actual,expected){const ok=same(actual,expected);checks.push({group,label,ok,actual,expected});if(!ok)throw Error(group+": "+label);}
 const pin3=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 function bind(label,p,k){ck("identity",label,pin3(p),pin3(F[k].pin));}
 const ws=s=>s.replace(/\s+/g,"");
 function chain(s,op="∧"){const a=[];for(;;){try{const p=X.split(s,op);a.push(X.strip(p[0]));s=p[1];}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;a.push(X.strip(s));return a;}}}
 function ast(s){return P.parse(s.replace(/_root_\./g,""));}
 function typed(label,a,b){ck("typed",label,P.key(ast(a)),P.key(ast(b)));}
 function declaration(raw,name){
  const m=new RegExp("^(?:private )?theorem "+name+"\\b","m").exec(raw);if(!m)throw Error("Missing declaration "+name);
  const tail=raw.slice(m.index),end=/\n(?:private theorem |theorem |#print axioms|end )/.exec(tail);
  return tail.slice(0,end?end.index:tail.length).trimEnd();
 }
 function signature(raw,name){return X.signature(declaration(raw,name).replace(/^private /,""),name);}
 function readArgs(s,name,n){
  const at=s.indexOf(name);if(at<0||s.indexOf(name,at+name.length)>=0)throw Error("Unique call "+name);
  let pos=at+name.length;const args=[],cl={")":"(","]":"[","}":"{","⟩":"⟨"};
  while(args.length<n){while(pos<s.length&&/\s/.test(s[pos]))pos++;const st=pos,stack=[];
   while(pos<s.length){const c=s[pos];if(!stack.length&&(/\s/.test(c)||")]}⟩".includes(c)))break;if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==cl[c])throw Error("Call delimiter");pos++;}
   if(pos===st||stack.length)throw Error("Incomplete call");args.push(s.slice(st,pos));
  }
  return{args,rest:s.slice(pos)};
 }
 const facts={};
 function factType(name){const m=/^(\w+)((?:\.[12])*)$/.exec(name);if(!m||!facts[m[1]])throw Error("Unbound "+name);return X.project(facts[m[1]],m[2].split(".").filter(Boolean).map(Number));}
 let error=null,conclusion=null,proof=null,scalarConstraints=[],scalarResult=null,localGoals=[],modelCounts={};
 function value(t,m){
  if(t.n!==undefined)return t.n;
  if(t.v){if(!(t.v in m))throw Error("Unassigned "+t.v);return m[t.v];}
  if(t.app)throw Error("Residual function term "+P.show(t));
  const a=value(t.a,m),b=value(t.b,m);
  switch(t.op){
   case"+":return a+b;case"-":return Math.max(0,a-b);case"*":return a*b;case"/":if(!b)throw Error("Division zero");return Math.floor(a/b);case"%":if(!b)throw Error("Modulo zero");return a%b;
   case"=":return a===b;case"≠":return a!==b;case"≤":return a<=b;case"<":return a<b;case"≥":return a>=b;case">":return a>b;case"∧":return a&&b;case"∨":return a||b;case"→":return !a||b;default:throw Error("Unknown op "+t.op);
  }
 }
 const findings=[];
 function haveType(text,name,ordinal=0){
  const re=new RegExp("\\bhave "+name+"\\s*:\\s*","g");let m;for(let k=0;k<=ordinal;k++){m=re.exec(text);if(!m)throw Error("Missing typed have "+name);}
  let p=re.lastIndex,start=p,stack=[],cl={")":"(","]":"[","}":"{","⟩":"⟨"};
  for(;p<text.length;p++){const c=text[p];if(!stack.length&&text.slice(p,p+2)===":=")return text.slice(start,p).trim();if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==cl[c])throw Error("have delimiter "+name);}
  throw Error("Missing typed assignment "+name);
 }
 function firstArgs(text,name,n){
  const at=text.indexOf(name);if(at<0)throw Error("Missing call "+name);
  let p=at+name.length;const args=[],cl={")":"(","]":"[","}":"{","⟩":"⟨"};
  while(args.length<n){while(/\s/.test(text[p]||""))p++;const st=p,stack=[];while(p<text.length){const c=text[p];if(!stack.length&&(/\s/.test(c)||")]}⟩".includes(c)))break;if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==cl[c])throw Error("call delimiter");p++;}if(p===st||stack.length)throw Error("call incomplete");args.push(text.slice(st,p));}
  return{args,rest:text.slice(p)};
 }
 function rewriteType(type,from,to){const r=P.rewrite(ast(type),ast(from),ast(to));if(!r.hits)throw Error("Rewrite absent "+from);return P.show(r.term);}
 function room(type,label){
  const t=P.sub(ast(type),{i:ast("z+1"),N:ast("z+2+slack")}),r=e3Linear(P).relation(t);
  ck("index",label,Object.values(r.vector).every(v=>v>=0),true);certificates.push({kind:"arbitrary-index affine room",type,substitution:"i=z+1,N=z+2+slack, z/slack arbitrary Nat",normalized:r});
 }
 const privateReviews=[],stageModels=[],substitutions=[];
 function scalar(t){for(const[a,b]of substitutions)if(P.key(t)===P.key(a))return b;if(t.app)return P.norm({app:t.app.map(scalar)});if(t.op)return P.norm({op:t.op,a:scalar(t.a),b:scalar(t.b)});return t;}
 function scalarText(s){return scalar(ast(s));}
 function addSub(a,b){substitutions.push([ast(a),ast(b)]);}
 function enumerate(bounds,fn){const entries=Object.entries(bounds);let count=0;function go(n,m){if(n===entries.length){count++;fn({...m});return;}const[k,[lo,hi]]=entries[n];for(let x=lo;x<=hi;x++){m[k]=x;go(n+1,m);}}go(0,{});return count;}
 try{
  for(const[k,f]of Object.entries(F)){const p=U.pin(f.raw);for(const v of["bytes","sha256","git_blob"])ck("custody",k+" "+v,p[v],f.pin[v]);ck("custody",k+" whole read",f.custody.whole_read,true);}
  ck("identity","source",F.source.pin.git_blob,"1f826e025f18c75094acf192b43d23efed975579");ck("identity","audit",F.audit.pin.git_blob,"85cdde89c20898010417a8e02b690356bfd9ace5");
  ck("identity","Foundation",F.foundation.pin.git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  const src=F.source.raw,aud=F.audit.raw,S=signature(src,E.endpoint),A=signature(aud,"audit_"+E.endpoint),sb=H.binders(S.header,E.endpoint),ab=H.binders(A.header,"audit_"+E.endpoint);
  ck("interface","exact21 arguments",sb.map(x=>x.name),E.arguments);ck("interface","complete audit21",ab.map(x=>x.name),E.arguments);
  sb.forEach((b,n)=>{if(n<20)typed("formal"+(n+1),b.type,E.binderTypes[n]);typed("audit formal"+(n+1),ab[n].type,b.type);facts[b.name]=b.type;});
  ck("interface","whole audit conclusion",ws(A.result),ws(S.result));
  ck("imports","Foundation only",[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]);
  ck("imports","audit exact module",[...aud.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[E.module]);
  ck("lexical","standard namespaces open",src.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),true);
  ck("lexical","autoImplicit false",src.includes("set_option autoImplicit false"),true);
  ck("lexical","no unchecked proof escape",/\b(sorry|admit|unsafe|native_decide|by_contra)\b/.test(src),false);
  ck("lexical","only new21 public",[...src.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[E.endpoint]);
  ck("reuse","four old and three new privates",[...src.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),[...E.helpers,...E.scalars]);
  for(const name of E.helpers){const a=declaration(src,name),b=declaration(F.donor.raw,name);ck("reuse",name+" literal entire declaration",a,b);projections.push({name,identity:U.pin(a),reused_from:F.donor.pin});}
  const dp=JSON.parse(F.donorPeer.raw),dr=JSON.parse(F.donorReport.raw);ck("reuse","donor549/16",[dp.checks,dp.findings],[549,16]);bind("donor exact source",dp.source,"donor");bind("donor report",dp.report,"donorReport");ck("reuse","donor source-only",dr.decision,"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED");
  const old=signature(F.conditionalSource.raw,"growing_one_with_zero_future_backs_ports"),oldbs=H.binders(old.header,"growing_one_with_zero_future_backs_ports");
  ck("domain","same original21 names",oldbs.map(b=>b.name),E.arguments);
  for(let n=0;n<sb.length;n++){if(n!==19)typed("unchanged old formal"+n,sb[n].type,oldbs[n].type);}
  const oldback=chain(oldbs[19].type),newback=chain(sb[19].type);
  ck("domain","old four reflected conditions",oldback.length,4);ck("domain","new two reflected conditions",newback.length,2);
  typed("retained previous Q back",newback[0],oldback[0]);typed("retained current W back",newback[1],oldback[3]);
  typed("removed S current back only",oldback[1],"backCarry s (N+1) i=0");typed("removed V current back only",oldback[2],"backCarry v (N+1) i=0");
  proof=declaration(src,E.endpoint).split(":=").slice(1).join(":=").trim();conclusion=S.result;
  for(const [name,type]of[["hQLow",chain(facts.hLow)[0]],["hSLow",chain(facts.hLow)[1]],["hVLow",chain(facts.hLow)[2]],["hQBackPrevious",newback[0]],["hWBack",newback[1]]])facts[name]=type;
  ck("proof","exact incoming lower obtain",proof.includes("obtain ⟨hQLow,hSLow,hVLow⟩ := hLow"),true);ck("proof","exact incoming back obtain",proof.includes("obtain ⟨hQBackPrevious,hWBack⟩ := hBack"),true);
  const helperResults={};
  for(const c of E.calls){
   const callSource=proof.slice(proof.indexOf("have "+c.local+" :=")),sig=signature(c.foundation?F.foundation.raw:src,c.endpoint),bs=H.binders(sig.header,c.endpoint),call=firstArgs(callSource,c.endpoint,bs.length);
   ck("call",c.local+" exact arguments",call.args,c.args);
   const sub={},records=[];
   bs.forEach((b,n)=>{const arg=call.args[n],type=X.subst(b.type,sub);let ev;
    if(type==="Nat → Nat"){ck("call",c.local+" declared function"+n,facts[arg],type);ev="Exact public function binder";} else if(type==="Nat"){const t=ast(arg);function nat(x){return x.n!==undefined||(x.v&&facts[x.v]==="Nat")||(x.op&&["+","-","*"].includes(x.op)&&nat(x.a)&&nat(x.b));}ck("call",c.local+" Nat expression"+n,!!nat(t),true);ev="Nat expression over original N/i binders";}
    else if(arg==="(by omega)"){room(type,c.local+" room");ev="Derived from original0<i and i<N";}
    else{typed(c.local+" premise"+n,factType(arg),type);ev="Exact original premise/projection";}
    const rec={call:c.local,index:n+1,formal:b.name,argument:arg,type,evidence:ev};records.push(rec);typedArguments.push(rec);sub[b.name]=arg;
   });
   const result=X.subst(sig.result,sub);facts[c.local]=result;helperResults[c.local]=result;typedCalls.push({local:c.local,endpoint:c.endpoint,records,result});
  }
  ck("call","old helpers plus exact Foundation two",typedCalls.length,9);ck("call","all43 old-context call operands",typedArguments.length,43);
  for(const [name,rules]of[["hQBalance",["hQS","hQPrevious","hQLow","hQBackPrevious"]],["hQColumn",["hQLow"]],["hQC",["hQLow"]],["hSC",["hSLow"]],["hVC",["hVLow"]],["hWC",["hWBack"]],["eSV",["hSV","hSLow"]],["eVW",["hVW","hVLow"]]]){
   for(const r of rules){const e=ast(factType(r));facts[name]=rewriteType(facts[name],P.show(e.a),P.show(e.b));}
   projections.push({kind:"actual exact rewrites",name,rules,result:facts[name]});
  }
  for(const snippet of["rw [hQS,hQPrevious,hQLow,hQBackPrevious] at hQBalance","rw [hQLow] at hQColumn hQC","rw [hSLow] at hSC","rw [hVLow] at hVC","rw [hWBack] at hWC","rw [hSV,hSLow] at eSV","rw [hVW,hVLow] at eVW"])ck("rewrites",snippet,proof.includes(snippet),true);
  for(const[name,type]of Object.entries(E.scalarGoalDefinitions)){typed("public local type "+name,haveType(proof,name),type);facts[name]=haveType(proof,name);}
  facts.hQShape=haveType(proof,"hQShape");facts.hFuture=haveType(proof,"hFuture");facts.hEleven="s i=11";facts.hSmall="s i≤10";
  function normGuard(s){let t=ast(s);for(const n of["hSLow","hVLow"]){const e=ast(factType(n));t=P.rewrite(t,e.a,e.b).term;}return P.show(t);}
  for(const c of E.scalarCalls){
   const sig=signature(src,c.endpoint),bs=H.binders(sig.header,c.endpoint),call=firstArgs(proof,c.endpoint,bs.length);ck("new-call",c.local+" exact args",call.args,c.args);
   const sub={},records=[];
   bs.forEach((b,n)=>{const arg=call.args[n],type=X.subst(b.type,sub);let ev;
    if(type==="Nat"){const t=ast(arg);ck("new-call",c.local+" Nat expression"+n,!!t,true);ev={kind:"application of Nat-valued original function/carry"};}
    else if(arg==="⟨hSRange.1,hSmall⟩"){const fs=chain(type);typed(c.local+" lower S",factType("hSRange.1"),fs[0]);typed(c.local+" upper S",facts.hSmall,fs[1]);ev={kind:"exact conjunction"};}
    else if(arg.includes("using hGuard")){typed(c.local+" exact guard normalization",normGuard(facts.hGuard),type);ev={kind:"only displayed low S1/V0 substitutions"};}
    else if(arg.includes("using hQEq")){const e=ast(facts.hEleven),t=P.rewrite(ast(facts.hQEq),e.a,e.b).term;typed(c.local+" exact eleven normalization",P.show(t),type);ev={kind:"only S-eleven substitution"};}
    else{typed(c.local+" exact premise"+n,factType(arg),type);ev={kind:"typed projection or exact local fact"};}
    const rec={call:c.local,index:n+1,formal:b.name,argument:arg,type,evidence:ev};records.push(rec);typedArguments.push(rec);sub[b.name]=arg;
   });
   const result=X.subst(sig.result,sub);facts[c.local]=result;typedCalls.push({local:c.local,endpoint:c.endpoint,records,result});
  }
  ck("new-call","all12 helper/primitive/scalar calls",typedCalls.length,12);ck("new-call","all74 actual arguments",typedArguments.length,74);
  typed("guard scalar complete result",facts.hSChoices,E.scalarGoalDefinitions.hSChoices);
  const sf=chain(conclusion);ck("result","seven top fields",sf.length,7);
  typed("S lower result",sf[0],"1≤s i");typed("S upper result",sf[1],"s i≤11");typed("W bound",sf[2],facts.hWUpper);typed("Q alternatives",sf[3],facts.hQChoices);typed("conditional room",sf[4],facts.hNextRoom);typed("complete Q shape assembly",sf[5],facts.hQShape);typed("complete future assembly",sf[6],facts.hFuture);
  const shapes=chain(facts.hQShape,"∨");typed("small branch exact helper plus S bound",shapes[0],"s i≤10 ∧ "+facts.hPortsSmall);typed("eleven branch exact helper plus S equality",shapes[1],"s i=11 ∧ "+facts.hPortsEleven);
  ck("proof","exact final seven tuple",proof.includes("exact ⟨hSRange.1,hSRange.2,hWUpper,hQChoices,hNextRoom,hQShape,hFuture⟩"),true);
  ck("proof","exact eleven packaging",proof.includes("exact Or.inr ⟨hEleven,hPorts⟩"),true);ck("proof","exact small packaging",proof.includes("exact Or.inl ⟨hSmall,hPorts⟩"),true);
  const domains=[
   ["guarded_one_to_eleven_values",{a:[1,11],x:[0,1],y:[0,1]},44],
   ["growing_one_small_profile",{a:[0,18],s:[1,10],n:[0,1],b:[0,1],d:[0,1]},1520],
   ["growing_one_eleven_profile",{a:[0,18],n:[0,1],b:[0,1],d:[0,1]},152]
  ];
  for(const[name,bounds,total]of domains){
   const sig=signature(src,name),bs=H.binders(sig.header,name),prem=bs.filter(b=>b.type!=="Nat").map(b=>ast(b.type)),out=ast(sig.result),valid=[];
   for(const[k,[lo,hi]]of Object.entries(bounds)){const req=lo>0?[lo+"≤"+k,k+"≤"+hi]:[k+"≤"+hi],flat=prem.flatMap(P.chain).map(P.key);req.forEach(t=>ck("private-completeness",name+" explicit bound "+t,flat.includes(P.key(ast(t))),true));}
   const count=enumerate(bounds,m=>{if(!prem.every(t=>value(t,m)))return;ck("new-private-contract",name+" "+Object.values(m).join(","),value(out,m),true);valid.push(m);});
   ck("private-completeness",name+" complete bounded Nat choices",count,total);ck("private-completeness",name+" nonempty premise domain",valid.length>0,true);
   privateReviews.push({name,complete_domain:bounds,parameter_cases:count,retained_models:valid,whole_contract:sig.type,conclusion:sig.result,proof:declaration(src,name).slice(declaration(src,name).indexOf(":=")+2),scope:"Only this new private contract; old helpers not executed."});
  }
  for(const[q,width,low,back]of[["q","N",0,null],["s","(N+1)",1,null],["v","(N+1)",0,null],["w","(N+1)",null,0]]){
   addSub(q+" i",q+"0");addSub("carry "+q+" i",low===null?q+"l":String(low));addSub("carry "+q+" (i+1)",q+"n");
   addSub("backCarry "+q+" "+width+" i",back===null?q+"b":String(back));addSub("backCarry "+q+" "+width+" (i+1)",q+"a");
  }
  addSub("q (i-1)","1");addSub("backCarry q N (i-1)","0");addSub("nextColumns q N i","s0");addSub("nextColumns s (N+1) i","v0");addSub("nextColumns v (N+1) i","w0");addSub("output q i","qo");
  for(const name of["hQC","hSC","hVC","hWC"]){const fs=chain(facts[name]);ck("constraints",name+" all9",fs.length,9);fs.forEach((t,n)=>scalarConstraints.push({id:name+"."+n,origin:t,ast:scalarText(t)}));}
  for(const name of["hQBalance","eSV","eVW","hGuard"]){scalarConstraints.push({id:name,origin:facts[name],ast:scalarText(facts[name])});}
  const keyset=new Set(scalarConstraints.map(x=>P.key(x.ast)));
  for(const b of["q0≤18","qa≤1","sa≤1","va≤1","wl≤1","wa≤1"])ck("completeness","explicit parameter bound "+b,keyset.has(P.key(ast(b))),true);
  E.parameterization.quotients.forEach(t=>ck("completeness","quotient interval "+t,keyset.has(P.key(ast(t))),true));
  E.parameterization.equations.forEach(t=>ck("completeness","unique affine balance "+t,keyset.has(P.key(ast(t))),true));
  typed("nine future families literal scalar result",P.show(scalarText(sf[6])),E.scalarExpectedFuture);
  typed("full growing shape literal scalar result",P.show(scalarText(sf[5])),E.scalarExpectedShape);
  const fieldAsts=sf.map(scalarText),qCommon=["hSRange","hQEq","hQLowBounds","hQBackBounds"].map(n=>({name:n,ast:scalarText(facts[n])}));
  const qStage=[];
  for(let q0=0;q0<=18;q0++)for(let qa=0;qa<=1;qa++){
   const qn=Math.floor(q0/10),qb=Math.floor((q0+qa)/10),s0=q0+1+qb-10*qn,m={q0,qa,qn,qb,s0,qo:q0-10*qn};
   qCommon.forEach(g=>ck("new-Q-local",g.name+" "+q0+","+qa,value(g.ast,m),true));qStage.push(m);
  }
  certificates.push({kind:"complete Q-stage necessary constraints",parameter_count:38,models:qStage,no_future_maps_or_guard_used:true,unique_solution:"qn=floor(q/10);qb=floor((q+qa)/10);s=q+1+qb-10qn;qa∈0..1."});
  const futureAsts=scalarConstraints.filter(x=>/^h[SVW]C\./.test(x.id)||["eSV","eVW","hGuard"].includes(x.id));
  const futureModels=[],familyCount={},futureCandidateCount=enumerate({s0:[1,11],sa:[0,1],va:[0,1],wl:[0,1],wa:[0,1]},p=>{
   const {s0,sa,va,wl,wa}=p,sn=Math.floor((s0+1)/10),sb=Math.floor((s0+sa)/10),v0=2*s0+1+sa-10*(sn+sb),vn=Math.floor(v0/10),vb=Math.floor((v0+va)/10),w0=2*v0+va-10*(vn+vb),wn=Math.floor((w0+wl)/10),m={...p,sn,sb,v0,vn,vb,w0,wn};
   if(!Object.values(m).every(x=>Number.isInteger(x)&&x>=0)||!futureAsts.every(x=>value(x.ast,m)))return;
   ck("new-future-domain","full conclusion "+Object.values(p).join(","),value(fieldAsts[6],m),true);
   const family=sb+","+vb+":"+s0+(sb===0&&vb===1&&s0===4?":"+sa:"");
   familyCount[family]=(familyCount[family]||0)+1;futureModels.push(m);
  });
  ck("completeness","all176 future-stage parameter tuples",futureCandidateCount,176);
  ck("completeness","all nine nonempty future families",Object.keys(familyCount).sort(),["0,0:1","0,1:4:0","0,1:4:1","0,1:5","0,1:6","0,1:9","1,0:9","1,0:10","1,0:11"].sort());
  const stageObligations=[
   {id:"00.VSmall",when:m=>m.sb===0&&m.vb===0,goal:m=>m.v0<=9},
   {id:"00.VNext",when:m=>m.sb===0&&m.vb===0,goal:m=>m.vn===0},
   {id:"00.VFour",when:m=>m.sb===0&&m.vb===0,goal:m=>m.v0<=4},
   {id:"00.SNext",when:m=>m.sb===0&&m.vb===0,goal:m=>m.sn===0},
   {id:"00.SOne",when:m=>m.sb===0&&m.vb===0,goal:m=>m.s0===1},
   {id:"X1.SNext",when:m=>m.sb===1,goal:m=>m.sn===1},
   {id:"X1.VFour",when:m=>m.sb===1,goal:m=>m.v0<=4},
   {id:"X1.VBackZero",when:m=>m.sb===1,goal:m=>m.vb===0},
   {id:"X1.VNext",when:m=>m.sb===1,goal:m=>m.vn===0}
  ];
  for(const g of stageObligations){const eligible=futureModels.filter(g.when);ck("local-branch",g.id+" nonempty",eligible.length>0,true);ck("local-branch",g.id+" every complete necessary-constraint model",eligible.every(g.goal),true);stageModels.push({id:g.id,eligible:eligible.length,passed:eligible.length});}
  for(const[backPair,excluded]of[[[0,1],[1,10,11]],[[1,0],[1,4,5,6]]])for(const s of excluded)
   ck("closed-future-contradiction",backPair+" withS"+s,futureModels.filter(m=>m.sb===backPair[0]&&m.vb===backPair[1]&&m.s0===s).length,0);
  ck("closed-future-contradiction","current reflected pair11",futureModels.filter(m=>m.sb===1&&m.vb===1).length,0);
  const modelCount=enumerate(E.parameterization.parameters,p=>{
   const{q0,qa,sa,va,wl,wa}=p,qn=Math.floor(q0/10),qb=Math.floor((q0+qa)/10),s0=q0+1+qb-10*qn,sn=Math.floor((s0+1)/10),sb=Math.floor((s0+sa)/10),v0=2*s0+1+sa-10*(sn+sb),vn=Math.floor(v0/10),vb=Math.floor((v0+va)/10),w0=2*v0+va-10*(vn+vb),wn=Math.floor((w0+wl)/10),m={...p,qn,qb,s0,sn,sb,v0,vn,vb,w0,wn,qo:q0-10*qn};
   const key=Object.values(p).join(",");if(!Object.values(m).every(x=>Number.isInteger(x)&&x>=0)){candidates.push({key,status:"NO_NAT_SOLUTION"});return;}
   const bad=scalarConstraints.find(x=>!value(x.ast,m));if(bad){candidates.push({key,status:"EXCLUDED_BY_EXACT_CONSTRAINT",first:bad.id});return;}
   fieldAsts.forEach((t,n)=>{if(n!==4)ck("whole-new-result",key+" field"+n,value(t,m),true);});
   for(const name of["hSChoices","hQChoices"])ck("new-choice",key+" "+name,value(scalarText(facts[name]),m),true);
   candidates.push({key,status:"RETAINED"});models.push(m);
  });
  ck("completeness","all608 bounded parameter tuples",modelCount,608);ck("completeness","no omitted tuple",candidates.length,608);ck("completeness","nonempty full local models",models.length>0,true);
  const seenQ=[...new Set(models.map(m=>m.q0))].sort((a,b)=>a-b),expectedQ=[0,3,4,5,8,9,12,13,14,17,18];
  ck("free-port","every stated Q alternative is locally represented",seenQ,expectedQ);
  for(const name of["qb","qa","sa","va","sb","vb"]){ck("free-port",name+" both values preserved somewhere",models.some(m=>m[name]===0)&&models.some(m=>m[name]===1),true);certificates.push({kind:"local necessary-constraint free-bit witnesses",variable:name,zero:models.find(m=>m[name]===0),one:models.find(m=>m[name]===1),actual_array_realization:false});}
  const roomProof=proof.slice(proof.indexOf("  have hNextRoom"),proof.indexOf("  have eSV"));
  ck("index","exact next-room boundary proof",roomProof.includes("by_cases hEq : i+1=N")&&roomProof.includes("have hTerminal : carry q N=0 := by simpa only [hEq] using hZero"),true);
  typed("growth terminal exact premise",facts.hQGrow,"carry q N=1");typed("conditional next room type",facts.hNextRoom,"carry q (i+1)=0 → i+1<N");
  certificates.push({kind:"universal conditional boundary contradiction",premises:["i<N","carry q N=1","carry q(i+1)=0"],partition:["i+1=N","i+1≠N"],equality_case:"Substitution gives carry q N=0, contradicting1.",unequal_case:"i<N gives i+1≤N; inequality gives i+1<N.",added_caller_room:false});
  certificates.push({kind:"complete finite parameterization",parameters:E.parameterization,old_helpers_reproved:false,full_constraints:scalarConstraints.map(x=>({id:x.id,origin:x.origin,scalar:P.show(x.ast)})),future_stage_parameter_count:176,future_models:futureModels,future_family_counts:familyCount,full_model_count:models.length,all_domains_bounded_by_exact_source_hypotheses:true,quotient_justification:"Each two-sided interval10n≤a≤10n+9 uniquely fixes n=floor(a/10). Each subsequent map is affine with output coefficient1; negative integer outputs are rejected, never truncated."});
  const ap=aud.slice(aud.indexOf(":= by"),aud.indexOf("\n#print axioms"));ck("audit","all21 operands",readArgs(ap,E.module+"."+E.endpoint,21).args,E.arguments);
  ck("audit","exact fully qualified source query",src.match(/^#print axioms .+$/gm),["#print axioms "+E.module+"."+E.endpoint]);ck("audit","exact fully qualified audit query",aud.match(/^#print axioms .+$/gm),["#print axioms "+E.module+"."+E.endpoint]);
  const meta=JSON.parse(F.metadata.raw),ledger=JSON.parse(F.ledger.raw),ar=JSON.parse(F.authorReport.raw),ae=JSON.parse(F.authorExecution.raw),hist=JSON.parse(F.history.raw),br=JSON.parse(F.buildReceipt.raw),repro=JSON.parse(F.reproduction.raw);
  bind("metadata source",meta.source,"source");bind("metadata audit",meta.audit,"audit");ck("metadata","full21 type",ws(meta.complete_type),ws(S.type));ck("ledger","full21 type",ws(ledger.complete_type),ws(S.type));ck("ledger","exact callers",ledger.arguments,E.arguments);
  ck("author","216/16",[ar.checks,ar.findings],[216,16]);ck("author","one successful and three failed comparisons",[ae.selected_comparisons,ae.failed_comparisons],[1,3]);ck("history","source/audit unchanged",[hist.source_corrections,hist.audit_corrections],[0,0]);
  ck("history","three author-only failure records",hist.author_failed_executions.length,3);ck("history","three author-only corrections",hist.author_only_corrections.length,3);
  hist.author_failed_executions.forEach((p,n)=>bind("author failure"+n,p,"authorFailure"+n));hist.author_only_corrections.forEach((p,n)=>bind("author correction"+n,p,"authorCorrection"+(n+1)));
  ck("history","new arithmetic successes/failures",[ae.arithmetic.successful_executions,ae.arithmetic.failed_executions],[1,2]);ck("history","author arithmetic only not rerun",[ae.arithmetic.checks,ae.arithmetic.implications],[599,36]);
  ck("build","one source build",br.builds,1);bind("build selected source",br.outputs.source,"source");bind("build selected audit",br.outputs.audit,"audit");
  ck("native","all admission/execution slots null",Object.values(meta.native).every(v=>v===null),true);
  findings.push(
   "The source and applied audit retain21 exact public arguments. Only the old current Sback0/Vback0 conjuncts are removed; previousQback0 and currentWback0 remain explicit.",
   "All three maps, four admissible functions, common clocks and the original0<i<i<N room are retained; no future guard or actual196 occurrence is added.",
   "The four primitive helper declarations are literal to donor4d074 peer549. Their proofs are reused, not executed.",
   "All12 helper/primitive/scalar calls and74 arguments are checked, including exact carry projections and displayed normalization rewrites.",
   "Each of the three new private scalar contracts is verified over its complete bounded Nat domain, with bounds taken from its actual header.",
   "The current guard retains the original four residue branches; S-lower1 removes the residue2 branch only through its explicit guard inequality.",
   "A separate38-case Q-stage check uses only the Q constraints and growing equation, validating S1..11 and the exact growing identity without future-map assumptions.",
   "The conditional next-room proof uses terminal Q-growth1: equality i+1=N would contradict next-Q-lower0. No unconditional stronger room is asserted.",
   "The complete growing shape has the small S≤10 alternative plus the distinct S11/Q9 boundary with outgoing Qback1; both current Q phases remain.",
   "The future-stage review retains both current reflected S/V bits. All176 finite parameter choices are covered, and all nine correlated future families are nonempty.",
   "The current reflected pair11 is impossible under the actual displayed constraints; the00,01,10 alternatives retain their full correlated formulas.",
   "Every final non-index conclusion is independently checked on a complete608-parameter representation of the extracted Nat constraints, including all36 column bounds and three balances.",
   "All11 Q alternatives occur in local necessary-constraint models. Current/future reflected bits remain free except the specifically forced boundary cases.",
   "The public Q-shape/future types match the locally proved types and final seven-field assembly; the audit applies all21 arguments and includes its qualified axiom query.",
   "All three author checker failures, two arithmetic-certificate failures and exact corrections remain historical artifacts; the selected source and audit never changed.",
   "This is source/API and complete local-constraint verification. Local models are not admissible-array or orbit existence, native compilation, activation or a global closure."
  );
 }catch(e){error=String(e.stack||e);}
 return{schema:"verification387-growing-one-free21-independent-review-v1",reviewer:387,decision:error?"FAILED_SOURCE_REVIEW":"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",error,checks:checks.length,findings:findings.length,source:F.source.pin,audit:F.audit.pin,module:E.module,endpoint:E.endpoint,check_records:checks,typed_calls:typedCalls,typed_arguments:typedArguments,reused_projections:projections,private_scalar_reviews:privateReviews,mathematical_certificates:certificates,local_branch_obligations:stageModels,complete_parameter_cases:candidates,retained_local_models:models,exact_public_type:conclusion,substantive_findings:findings,complete_input_identity:U.pin(JSON.stringify(I,null,2)+"\n"),reused:{donor:F.donor.pin,donor_peer:F.donorPeer.pin,donor_report:F.donorReport.pin},qualification:{source_only:true,native:0,host:0,old_suite_replay:0,author_suite_replay:0,actual_source_edits:0,local_models_only:true}};
}
