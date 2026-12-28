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

function reviewFreeRange13(I) {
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
 try{
  for(const[k,f]of Object.entries(F)){const p=U.pin(f.raw);for(const v of["bytes","sha256","git_blob"])ck("custody",k+" "+v,p[v],f.pin[v]);ck("custody",k+" whole read",f.custody.whole_read,true);}
  ck("scope","source-only",I.scope.source_only,true);ck("scope","no native",I.scope.no_native,true);ck("scope","no old replay",I.scope.no_old_suite_replay,true);
  ck("identity","source",F.source.pin.git_blob,"fb5b2551b58bc4cc03ec2b657bface99e0c61a59");ck("identity","audit",F.audit.pin.git_blob,"f669d9119193a079b5a492dc4e521fc6b7d68cf7");
  ck("identity","donor",F.donor.pin.git_blob,"4d074a92bc0ef718e8a1d958c028fbea37d5e43c");
  const src=F.source.raw,aud=F.audit.raw,S=signature(src,E.endpoint),A=signature(aud,"audit_"+E.endpoint);
  const sb=H.binders(S.header,E.endpoint),ab=H.binders(A.header,"audit_"+E.endpoint);
  ck("interface","full13 names",sb.map(b=>b.name),E.arguments);ck("interface","full13 count",sb.length,13);
  ck("interface","audit full13",ab.map(b=>b.name),E.arguments);
  sb.forEach((b,n)=>{ck("interface","formal"+(n+1),ws(b.type),ws(E.binderTypes[n]));ck("interface","audit formal"+(n+1),ws(ab[n].type),ws(b.type));facts[b.name]=b.type;});
  ck("interface","complete audit result",ws(A.result),ws(S.result));
  ck("imports","Foundation only",[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]);
  ck("imports","audit exact module",[...aud.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[E.module]);
  ck("lexical","namespaces open",src.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),true);
  ck("lexical","implicit disabled",src.includes("set_option autoImplicit false"),true);
  ck("lexical","correct namespace",src.includes("namespace "+E.module+"\n"),true);
  ck("lexical","no unchecked escape",/\b(sorry|admit|unsafe|native_decide|by_contra)\b/.test(src),false);
  ck("literal-reuse","exact private helper names",[...src.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),E.helpers);
  for(const name of E.helpers){
   const a=declaration(src,name),b=declaration(F.donor.raw,name);
   ck("literal-reuse",name+" whole literal declaration",a,b);
   projections.push({kind:"literal reused helper",name,source_identity:U.pin(a),donor_identity:U.pin(b)});
  }
  ck("literal-reuse","no growing balance copied",/^private theorem growing_balance\b/m.test(src),false);
  const donorPeer=JSON.parse(F.donorPeer.raw),donorReport=JSON.parse(F.donorReport.raw);
  ck("authority","donor549/16",[donorPeer.checks,donorPeer.findings],[549,16]);bind("donor reviewed source",donorPeer.source,"donor");bind("donor full report",donorPeer.report,"donorReport");
  ck("authority","donor source decision",donorReport.decision,"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED");
  const decl=declaration(src,E.endpoint);proof=decl.slice(decl.indexOf(":=")+2).trim();conclusion=S.result;
  const fields=chain(conclusion),rows=chain(fields[6],"∨");
  ck("result","six common fields plus cases",fields.length,7);ck("result","four correlated rows",rows.length,4);
  E.common.forEach((t,n)=>typed("common"+(n+1),fields[n],t));
  rows.forEach((row,n)=>{const fs=chain(row);ck("result","row"+n+" field count",fs.length,E.rows[n].length);fs.forEach((t,j)=>typed("row"+n+" field"+j,t,E.rows[n][j]));});
  ck("no-strengthening","no Q/S/V/W public premise",/\b(?:q|s|v|w|Q|S|V|W|hGuard)\b/.test(S.binders),false);
  ck("no-strengthening","only room i<L",sb[8].type.replace(/\s/g,""),"i<L");
  ck("no-strengthening","no outgoing R reflected equation",/backCarry r L \(i\+1\)/.test(conclusion),false);
  ck("no-strengthening","no added R nongrowth",/carry r L/.test(S.binders),false);
  const helperResults={};
  for(const c of E.calls){
   const m=new RegExp("^  have "+c.local+" := ([^\\n]+)$","m").exec(proof);if(!m)throw Error("Missing "+c.local);
   const sig=signature(src,c.endpoint),bs=H.binders(sig.header,c.endpoint),call=readArgs(m[1],c.endpoint,bs.length);
   ck("typed-call",c.local+" exact args",call.args,c.args);ck("typed-call",c.local+" fully applied",call.rest.trim(),"");
   const subst={},argRecords=[];
   for(let n=0;n<bs.length;n++){
    const b=bs[n],term=call.args[n],type=X.subst(b.type,subst);
    if(type==="Nat → Nat"||type==="Nat"){ck("typed-call",c.local+" operand"+n+" exact declared type",facts[term],type);}
    else typed(c.local+" operand"+n,factType(term),type);
    const record={call:c.local,ordinal:n+1,formal:b.name,argument:term,type};typedArguments.push(record);argRecords.push(record);subst[b.name]=term;
   }
   const result=X.subst(sig.result,subst);facts[c.local]=result;helperResults[c.local]=result;typedCalls.push({label:c.local,endpoint:c.endpoint,arguments:argRecords,result});
  }
  ck("typed-call","five helper calls",typedCalls.length,5);ck("typed-call","all27 helper arguments",typedArguments.length,27);
  ck("proof-rewrite","D map and ports",proof.includes("rw [hMaps.1,hLow.1,hBack.1] at hDU"),true);
  ck("proof-rewrite","U map and ports",proof.includes("rw [hMaps.2,hLow.2.1,hBack.2.1] at hUR"),true);
  const substitutions=[];
  for(const[f,low,back]of[["d",1,0],["u",1,1],["r",0,0]]){
   substitutions.push([ast(f+" i"),{v:f+"0"}],[ast("carry "+f+" i"),{n:low}],[ast("carry "+f+" (i+1)"),{v:f+"n"}],[ast("backCarry "+f+" L i"),{n:back}],[ast("backCarry "+f+" L (i+1)"),{v:f+"b"}]);
  }
  substitutions.push([ast("nextColumns d L i"),{v:"u0"}],[ast("nextColumns u L i"),{v:"r0"}]);
  function scalar(t){
   for(const[a,b]of substitutions)if(P.key(t)===P.key(a))return b;
   if(t.app)return P.norm({app:t.app.map(scalar)});if(t.op)return P.norm({op:t.op,a:scalar(t.a),b:scalar(t.b)});return t;
  }
  function scalarText(s){return scalar(ast(s));}
  for(const name of["hD","hU","hR"]){
   const fs=chain(helperResults[name]);ck("constraints",name+" all9",fs.length,9);
   fs.forEach((type,n)=>{const t=scalarText(type);scalarConstraints.push({id:name+"."+n,origin:type,scalar:P.show(t),ast:t});});
  }
  for(const name of["hDU","hUR"]){const t=scalarText(helperResults[name]);scalarConstraints.push({id:name,origin:helperResults[name],scalar:P.show(t),ast:t});}
  ck("constraints","all27 column constraints plus2 balances",scalarConstraints.length,29);
  const constraintKeys=new Set(scalarConstraints.map(x=>P.key(x.ast)));
  for(const bound of["d0≤18","db≤1","ub≤1","rb≤1"]){ck("completeness","explicit finite-domain bound "+bound,constraintKeys.has(P.key(ast(bound))),true);}
  for(const q of E.completeness.quotient_uniqueness){
   ck("completeness",q.carry+" lower bound occurs",constraintKeys.has(P.key(ast(q.lower))),true);
   ck("completeness",q.carry+" upper bound occurs",constraintKeys.has(P.key(ast(q.upper))),true);
   certificates.push({kind:"universal quotient uniqueness",carry:q.carry,input:q.input,lower:q.lower,upper:q.upper,identity:"If 10*n <= a <= 10*n+9 for Nat a,n, a=10*n+remainder with0<=remainder<10; therefore n=a/10.",no_enumeration_of_unbounded_carry:true});
  }
  E.completeness.affine_equations.forEach((type,n)=>{ck("completeness","unique affine equality "+n,constraintKeys.has(P.key(ast(type))),true);certificates.push({kind:"unique integer affine solution",equation:type,solution:E.completeness.exact_inversion[n],natural_domain:"The solution must be nonnegative; negative integer candidates are rejected, never truncated into a model."});});
  const scalarHave=[];
  for(const[name,expected]of E.localMath){
   const m=new RegExp("^  have "+name+"\\s*:\\s*([^\\n]+?)\\s*:= by omega$","m").exec(proof);if(!m)throw Error("Missing exact local omega "+name);
   typed("new local "+name,m[1],expected);
   scalarHave.push({name,type:m[1],ast:scalarText(m[1])});
  }
  localGoals=scalarHave.map(x=>({name:x.name,type:x.type,scalar:P.show(x.ast)}));
  scalarResult=scalarText(conclusion);
  ck("proof-assembly","common exact tuple",proof.includes("refine ⟨hULower,hUUpper,hRSmall,hULow,hRLow,hURExact,?_⟩"),true);
  ck("proof-assembly","all four exact case names",proof.includes("rcases hDCases with hFour | hFive | hSix | hNine"),true);
  const arms=[...proof.matchAll(/^  · exact (.+)$/gm)].map(m=>m[1]);
  ck("proof-assembly","four precise branch constructors",arms,[
   "Or.inl ⟨hFour,by omega,by omega,by omega⟩",
   "Or.inr (Or.inl ⟨hFive,by omega,by omega,by omega⟩)",
   "Or.inr (Or.inr (Or.inl ⟨hSix,by omega,by omega,by omega⟩))",
   "Or.inr (Or.inr (Or.inr ⟨hNine,by omega,by omega,by omega,by omega,by omega⟩))"
  ]);
  ck("proof-assembly","seven local and fourteen branch arithmetic leaves",(proof.match(/\bomega\b/g)||[]).length,21);
  const perGoal=Object.fromEntries(scalarHave.map(x=>[x.name,{eligible:0,passed:0}]));
  const branchGoalCounts=E.rows.map(r=>r.map(()=>({eligible:0,passed:0})));
  for(let d0=0;d0<=18;d0++)for(let db=0;db<=1;db++)for(let ub=0;ub<=1;ub++)for(let rb=0;rb<=1;rb++){
   const dn=Math.floor((d0+1)/10),u0=2*d0+1+db-10*dn,un=Math.floor((u0+1)/10),r0=2*u0+1+ub-10*(un+1),rn=Math.floor(r0/10);
   const m={d0,u0,r0,dn,un,rn,db,ub,rb},key=[d0,db,ub,rb].join(",");
   const nonnegative=Object.values(m).every(n=>Number.isSafeInteger(n)&&n>=0);
   if(!nonnegative){candidates.push({parameters:key,status:"REJECTED_NO_NAT_SOLUTION",model:m});continue;}
   const bad=scalarConstraints.filter(x=>value(x.ast,m)!==true);
   if(bad.length){candidates.push({parameters:key,status:"REJECTED_LOCAL_CONSTRAINT",first:bad[0].id});continue;}
   ck("new-complete-model",key+" conclusion",value(scalarResult,m),true);
   for(const g of scalarHave){perGoal[g.name].eligible++;const ok=value(g.ast,m)===true;perGoal[g.name].passed+=Number(ok);ck("new-local-obligation",key+" "+g.name,ok,true);}
   const branch=[4,5,6,9].indexOf(d0);ck("new-complete-model",key+" branch retained",branch>=0,true);
   for(let k=0;k<E.rows[branch].length;k++){const ok=value(scalarText(E.rows[branch][k]),m)===true;branchGoalCounts[branch][k].eligible++;branchGoalCounts[branch][k].passed+=Number(ok);ck("new-branch-obligation",key+" branchfield"+k,ok,true);}
   const actualBranches=rows.map(row=>value(scalarText(row),m));
   ck("new-complete-model",key+" unique correlated branch",actualBranches.filter(Boolean).length,1);
   candidates.push({parameters:key,status:"RETAINED",model:m,branch});models.push(m);modelCounts[d0]=(modelCounts[d0]||0)+1;
  }
  ck("completeness","all152 parameter tuples",candidates.length,E.completeness.parameter_cases);
  ck("completeness","all parameter tuples distinct",new Set(candidates.map(x=>x.parameters)).size,152);
  ck("completeness","four nonempty D branches",Object.keys(modelCounts).sort((a,b)=>+a-+b),["4","5","6","9"]);
  for(const[name,count]of Object.entries(perGoal)){ck("universal-local",name+" every eligible model",count.passed,count.eligible);ck("universal-local",name+" no empty validation",count.eligible>0,true);}
  certificates.push({kind:"complete finite parameterization of all Nat constraints",parameter_bound_source:"Exact hD/hU/hR next-back bounds and hD coefficient bound",domain:E.completeness.parameter_domain,parameter_count:152,retained_models:models.length,branch_counts:modelCounts,full_constraints:scalarConstraints.map(x=>({id:x.id,scalar:x.scalar})),per_local_goal:perGoal,per_branch_goal:branchGoalCounts});
  const witness=E.d5Witness;ck("D5-retention","local witness included",models.some(m=>same(m,witness)),true);
  ck("D5-retention","D5 contradicts zero-only D4/D9 conclusion",[4,9].includes(witness.d0),false);
  ck("D5-retention","D5 genuine all extracted constraints",scalarConstraints.every(c=>value(c.ast,witness)===true),true);
  ck("free-port","both future Dback values occur",models.some(m=>m.db===0)&&models.some(m=>m.db===1),true);
  ck("free-port","both future Uback values occur",models.some(m=>m.ub===0)&&models.some(m=>m.ub===1),true);
  ck("free-port","both future Rback values occur",models.some(m=>m.rb===0)&&models.some(m=>m.rb===1),true);
  for(const field of["db","ub","rb"])certificates.push({kind:"local free-bit evidence",field,zero_witness:models.find(m=>m[field]===0),one_witness:models.find(m=>m[field]===1),scope:"Scalar necessary-constraint witnesses only; no array realization asserted."});
  const ap=aud.slice(aud.indexOf(":= by"),aud.indexOf("\n#print axioms"));
  ck("audit","full13 actual argument order",readArgs(ap,E.module+"."+E.endpoint,13).args,E.arguments);
  ck("audit","single fully qualified query",aud.match(/^#print axioms .+$/gm),["#print axioms "+E.module+"."+E.endpoint]);
  ck("audit","source query",src.match(/^#print axioms .+$/gm),["#print axioms "+E.module+"."+E.endpoint]);
  const meta=JSON.parse(F.metadata.raw),first=JSON.parse(F.firstPair.raw),history=JSON.parse(F.history.raw),build=JSON.parse(F.buildExecution.raw);
  bind("metadata source",meta.source,"source");bind("metadata audit",meta.audit,"audit");bind("metadata donor",meta.donor,"donor");
  ck("metadata","all13 names",meta.arguments,E.arguments);ck("metadata","complete public type",ws(meta.complete_type),ws(S.type));
  bind("first pair source",first.source,"source");bind("first pair audit",first.audit,"audit");
  ck("history","unexecuted superseded direction",history.root_proposed_Qzero_source_call,"ABORTED_BEFORE_DISPATCH");
  ck("history","no invalid output or comparison",[history.actual_source_constructions,history.actual_source_files,history.comparisons,history.native],[0,0,0,0]);
  ck("history","explicit upstream free reflected condition",history.status,"CONDITIONAL_ZERO_BACK_SUBCASE_ONLY");
  ck("author-at-intake","firstpair remains pending",first.status,"SOURCE_ONLY_UNCOMPILED_AUTHOR_REVIEW_PENDING");
  ck("author-at-intake","one source construction",build.count,1);
  ck("author-at-intake","source/audit unchanged",[first.source_corrections,first.audit_corrections],[0,0]);
  findings.push(
   "The source and imported audit expose exactly the original13 arguments, with one pointwise pair of nongrowing maps and three admissible rows.",
   "The only room is i<L. No following-column room, R nongrowth, Q, S, V, W or guard premise is introduced.",
   "All three private helper declarations are literal to the exact closed donor4d074 peer549/16; none of its arithmetic is replayed.",
   "All five helper calls and27 actual arguments specialize to the SAME D/U/R functions, common width and column.",
   "The source's two rewrites use exactly the displayed maps, current lower110 and reflected010 tuple.",
   "All27 extracted column constraints and both balances are retained for the new local mathematical verification.",
   "The parameterization is complete for the necessary Nat constraints: D<=18 and three reflected-after bits bound152 parameter tuples; quotient intervals and affine equalities uniquely determine every other local variable.",
   "Every retained local model satisfies each of the seven new local goals and every applicable branch goal, with no partial or empty branch credited.",
   "All four D4/D5/D6/D9 families are nonempty, including the explicit D5/U11/R3 local witness.",
   "The six common conclusions, U/R next lower1/0 and all exact D/U/R branch equations match the public type.",
   "Future D and U reflected bits remain in the equations; both values occur across local models. The future R reflected bit is not fixed by the result.",
   "The D9 family alone returns the stated forced Dback0/Uback1, U9/R0 and outgoing Dlower1.",
   "The four source branch constructors preserve every correlated field and match the advertised disjunction order.",
   "The complete audit applies all13 arguments and contains the fully qualified axiom query.",
   "The earlier zero-only direction is recorded as aborted before dispatch with no source/comparison/native output. Its extra zero-reflected premises are not silently reused here.",
   "This is a source and local-constraint review. The finite local witnesses are not proofs of admissible-array realization, actual196 occurrence, native compilation or a global branch closure."
  );
 }catch(e){error=String(e.stack||e);}
 return{
  schema:"verification387-one-one-free-range13-independent-review-v1",reviewer:387,
  decision:error?"FAILED_SOURCE_REVIEW":"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",
  error,checks:checks.length,findings:findings.length,source:F.source.pin,audit:F.audit.pin,module:E.module,endpoint:E.endpoint,
  check_records:checks,typed_calls:typedCalls,typed_arguments:typedArguments,reused_projections:projections,
  exact_public_type:conclusion,new_local_goals:localGoals,mathematical_certificates:certificates,
  complete_parameter_cases:candidates,retained_local_models:models,retained_D_counts:modelCounts,
  counts:{public_arguments:13,audit_arguments:13,new_helper_calls:5,new_helper_arguments:27,new_local_omega_obligations:21,parameter_cases:candidates.length,retained_models:models.length},
  substantive_findings:findings,
  complete_input_identity:U.pin(JSON.stringify(I,null,2)+"\n"),
  reused:{donor:F.donor.pin,donor_peer:F.donorPeer.pin,donor_report:F.donorReport.pin},
  history:F.history.pin,
  qualification:{author_pending_at_initial_input:true,local_scalar_witnesses_only:true,native:0,host:0,old_suite_replay:0,actual_source_edits:0}
 };
}
