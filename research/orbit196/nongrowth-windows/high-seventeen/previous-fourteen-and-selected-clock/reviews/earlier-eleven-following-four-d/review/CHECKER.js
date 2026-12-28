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
function reviewEarlier29(I) {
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
 const findings=[]; function haveType(text,name,ordinal=0){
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
  const t=P.sub(ast(type),{i:ast("z+1"),N:ast("z+2+slack")}),r=e3Linear(P).relation(t,"substitution");
  ck("index",label,Object.values(r.vector).every(v=>v>=0),true);certificates.push({kind:"arbitrary-index affine room",type,substitution:"i=z+1,N=z+2+slack, z/slack arbitrary Nat",normalized:r});
 }
 const privateReviews=[],stageModels=[],substitutions=[];
 function scalar(t){for(const[a,b]of substitutions)if(P.key(t)===P.key(a))return b;if(t.app)return P.norm({app:t.app.map(scalar)});if(t.op)return P.norm({op:t.op,a:scalar(t.a),b:scalar(t.b)});return t;}
 function scalarText(s){return scalar(ast(s));}
 function addSub(a,b){substitutions.push([ast(a),ast(b)]);}
 function enumerate(bounds,fn){const entries=Object.entries(bounds);let count=0;function go(n,m){if(n===entries.length){count++;fn({...m});return;}const[k,[lo,hi]]=entries[n];for(let x=lo;x<=hi;x++){m[k]=x;go(n+1,m);}}go(0,{});return count;}

 try{
  for(const[k,f]of Object.entries(F)){const p=U.pin(f.raw);for(const v of["bytes","sha256","git_blob"])ck("custody",k+" "+v,p[v],f.pin[v]);ck("custody",k+" whole read",f.custody.whole_read,true);}
  ck("identity","selected full29 source",F.source.pin.git_blob,"ac5d9f45472490a0a6b1b197e1ab874bab7392ff");
  ck("identity","selected full29 audit",F.audit.pin.git_blob,"7efc19c23c64adcb7b5ede16003296801428d18c");
  const src=F.source.raw,aud=F.audit.raw,S=signature(src,E.endpoint),A=signature(aud,"audit_"+E.endpoint),sb=H.binders(S.header,E.endpoint),ab=H.binders(A.header,"audit_"+E.endpoint);
  ck("interface","all29 ordered arguments",sb.map(b=>b.name),E.arguments);ck("interface","all29 audit arguments",ab.map(b=>b.name),E.arguments);
  sb.forEach((b,n)=>{typed("exact public formal"+n,b.type,E.binderTypes[n]);typed("exact audit formal"+n,ab[n].type,b.type);facts[b.name]=b.type;});
  ck("audit","whole source/audit result",ws(S.result),ws(A.result));
  ck("imports","one exact parent15 import",[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[E.parentModule]);ck("imports","one exact audit import",[...aud.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[E.module]);
  for(const[label,s]of[["source",src],["audit",aud]]){ck("lexical",label+" full namespaces",s.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),true);ck("lexical",label+" implicit disabled",s.includes("set_option autoImplicit false"),true);ck("lexical",label+" no escape",/\b(sorry|admit|unsafe|native_decide|by_contra)\b/.test(s),false);}
  ck("public","sole full29 endpoint",[...src.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[E.endpoint]);ck("private","four old helpers",[...src.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),E.helpers);
  for(const name of E.helpers){const a=declaration(src,name),b=declaration(F.donor.raw,name);ck("reuse",name+" literal entire declaration",a,b);projections.push({name,identity:U.pin(a),donor:F.donor.pin,proof_replayed:false});}
  const dp=JSON.parse(F.donorPeer.raw),dr=JSON.parse(F.donorReport.raw),gp=JSON.parse(F.growingPeer.raw),gr=JSON.parse(F.growingReport.raw);
  ck("reuse","donor549/16",[dp.checks,dp.findings],[549,16]);bind("donor selected source",dp.source,"donor");bind("donor selected report",dp.report,"donorReport");
  ck("reuse","closed full15 2397/16",[gp.checks,gp.findings],[2397,16]);bind("parent15 source",gp.source,"growingSource");bind("parent15 audit",gp.audit,"growingAudit");bind("parent15 report",gp.report,"growingReport");
  ck("reuse","parent15 source-only",gr.decision,"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED");
  proof=declaration(src,E.endpoint).split(":=").slice(1).join(":=").trim();conclusion=S.result;
  for(const[n,t]of Object.entries(E.localTypes)){typed("new local exact type "+n,haveType(proof,n),t);facts[n]=t;}
  for(const c of E.calls){
   const pos=proof.indexOf("have "+c.local+" :=");if(pos<0)throw Error("Missing typed helper call "+c.local);
   const sig=signature(c.parent?F.growingSource.raw:src,c.endpoint),bs=H.binders(sig.header,c.endpoint),call=firstArgs(proof.slice(pos),c.qualified||c.endpoint,bs.length),sub={},records=[];
   ck("call",c.local+" exact operands",call.args,c.args);
   bs.forEach((b,n)=>{const arg=call.args[n],type=X.subst(b.type,sub);let evidence;
    if(type==="Nat → Nat"){ck("call",c.local+" original function"+n,facts[arg],type);evidence="Original function parameter";}
    else if(type==="Nat"){const t=ast(arg);function nat(x){return x.n!==undefined||(x.v&&facts[x.v]==="Nat")||(x.op&&["+","-","*"].includes(x.op)&&nat(x.a)&&nat(x.b));}ck("call",c.local+" Nat expression"+n,!!nat(t),true);evidence="Nat expression over original N/i";}
    else if(arg==="(by omega)"){room(type,c.local+" original room"+n);evidence="Exact affine consequence of0<i<N";}
    else if(arg==="⟨hRoom.1,by omega⟩"){const fs=chain(type);ck("call",c.local+" two room components",fs.length,2);typed(c.local+" positive index",factType("hRoom.1"),fs[0]);room(fs[1],c.local+" shifted parent room");evidence="Original positive index and derived i<N+1";}
    else{typed(c.local+" exact premise"+n,factType(arg),type);evidence="Exact original hypothesis or conjunction projection";}
    const r={call:c.local,index:n+1,formal:b.name,argument:arg,type,evidence};records.push(r);typedArguments.push(r);sub[b.name]=arg;
   });
   facts[c.local]=X.subst(sig.result,sub);typedCalls.push({local:c.local,endpoint:c.endpoint,records,result:facts[c.local]});
  }
  ck("call","twelve exact supplier calls",typedCalls.length,12);ck("call","all76 dependent operands",typedArguments.length,76);
  for(const[name,rules]of[
   ["hMPC",["hMPrevious.1"]],["hMK",["hMaps.1","hMPrevious.1","hMPrevious.2","hMPBack"]],["hMC",["hMPrevious.2"]],
   ["hKJ",["hMaps.2.1","hLow.1"]],["hJCeq",["hMaps.2.2.1","hLow.2.1"]],["hCB",["hMaps.2.2.2.1","hLow.2.2.1"]],["hBF",["hMaps.2.2.2.2.1","hLow.2.2.2"]],
   ["hKC",["hLow.1"]],["hJC",["hLow.2.1"]],["hCC",["hLow.2.2.1"]],["hBC",["hLow.2.2.2"]]]){
   for(const r of rules){const e=ast(factType(r));facts[name]=rewriteType(facts[name],P.show(e.a),P.show(e.b));}
   ck("rewrite",name+" literal rewrite",proof.includes("rw ["+rules.join(",")+"] at "+name),true);projections.push({name,rules,result:facts[name]});
  }
  const resultFields=chain(conclusion);ck("result","complete parent and new rows",resultFields.length,2);typed("whole parent15 result preserved",resultFields[0],facts.hThree);
  const parentFields=chain(facts.hThree),parentRows=chain(parentFields[2],"∨"),rows=chain(resultFields[1],"∨");
  ck("reuse","thirteen parent rows retained",parentRows.length,13);ck("result","eleven new correlated rows",rows.length,11);
  ck("proof","retain whole parent before cases",proof.includes("refine ⟨hThree,?_⟩\n  rcases hThree with ⟨hELowNext,hEBack,hRows⟩"),true);
  const tupleNames=["f (i-1)","m i","k i","j i","c i","b i","f i","a i","e i","d i","carry f (i+1)","backCarry f (N+1) i","carry a (i+1)","backCarry a (N+2) i","carry m (i+1)","backCarry m N i","carry k (i+1)","carry j (i+1)","carry c (i+1)","carry b (i+1)","backCarry k (N+1) (i+1)","backCarry j (N+1) (i+1)","backCarry c (N+1) (i+1)","backCarry b (N+1) (i+1)"];
  E.rows.forEach((r,n)=>{let goal=r.tuple.map((v,j)=>tupleNames[j]+"="+v).join(" ∧ ");if(r.mAfter!==undefined)goal+=" ∧ backCarry m N (i+1)="+r.mAfter;if(r.fAfter!==undefined)goal+=" ∧ backCarry f (N+1) (i+1)="+r.fAfter;typed("new row"+n+" all24 fields and exact ports",rows[n],goal);ck("free-port","row"+n+" no following A/E assignment",!rows[n].includes("backCarry a (N+2) (i+1)")&&!rows[n].includes("backCarry e (N+3) (i+1)"),true);});
  const phaseMarkers=["  · rcases hFive","  · rcases hSix","  · rcases hFourteen","  · rcases hFifteen"],phaseParts=phaseMarkers.map((m,n)=>{const a=proof.indexOf(m),b=n<3?proof.indexOf(phaseMarkers[n+1]):proof.length;if(a<0||b<a)throw Error("Phase order");return proof.slice(a,b);});
  for(const[k,n]of[["five",0],["six",1],["fourteen",2]])for(const[name,type]of Object.entries(E.phaseGoals[k]))typed("phase "+k+" local "+name,haveType(phaseParts[n],name),type);
  ck("proof","four exact incoming back cases",proof.includes("rcases hBackPhases with hFive | hSix | hFourteen | hFifteen"),true);
  for(const part of phaseParts)for(const s of["⟨hFPrevious,hKBack,hJBack,hCBack,hBBack⟩","rw [hKBack] at hKC hKJ","rw [hJBack] at hJC hJCeq","rw [hCBack] at hCC hCB","rw [hBBack] at hBC hBF"])ck("proof","phase inlet "+s,part.includes(s),true);
  ck("proof","phase15 direct contradiction",phaseParts[3].includes("    exfalso\n    omega"),true);
  for(const[q,w]of[["m","N"],["k","(N+1)"],["j","(N+1)"],["c","(N+1)"],["b","(N+1)"],["f","(N+1)"],["a","(N+2)"],["e","(N+3)"]]){
   addSub(q+" i",q+"0");addSub(q+" (i-1)",q+"p");addSub("carry "+q+" i",q+"l");addSub("carry "+q+" (i+1)",q+"n");addSub("backCarry "+q+" "+w+" i",q+"b");addSub("backCarry "+q+" "+w+" (i+1)",q+"x");addSub("backCarry "+q+" "+w+" (i-1)",q+"bp");
  }
  addSub("d i","d0");
  for(const name of["hMC","hKC","hJC","hCC","hBC"]){const fs=chain(facts[name]);ck("constraints",name+" all9 fields",fs.length,9);fs.forEach((t,n)=>scalarConstraints.push({id:name+"."+n,origin:t,ast:scalarText(t)}));}
  for(const name of["hMK","hKJ","hJCeq","hCB","hBF","hKBounds","hBackPhases"])scalarConstraints.push({id:name,origin:facts[name],ast:scalarText(facts[name])});
  const byId=Object.fromEntries(scalarConstraints.map(c=>[c.id,c.ast])),keys=new Set(scalarConstraints.map(c=>P.key(c.ast)));
  for(const t of["m0≤18","mx≤1","kx≤1","jx≤1","cx≤1","bx≤1","10*mn≤m0+1","m0+1≤10*mn+9","10*mb≤m0+mx","m0+mx≤10*mb+9"])ck("completeness","actual finite parameter bound "+t,keys.has(P.key(ast(t))),true);
  for(const[q,low]of[["k",0],["j",0],["c",0],["b",1]])for(const t of["10*"+q+"n≤"+q+"0"+(low?"+1":""),q+"0"+(low?"+1":"")+"≤10*"+q+"n+9"])ck("completeness","actual quotient interval "+t,keys.has(P.key(ast(t))),true);
  const LR=e3Linear(P),eq=(a,b,label)=>ck("affine",label,LR.relation(ast(a)).vector,LR.relation(ast(b)).vector);
  eq(P.show(byId.hMK),"k0+10*mn=m0+2+mb","exact growing M balance");
  for(const[id,t]of[["hKJ","j0+10*(kn+kb)=2*k0+kx"],["hJCeq","c0+10*(jn+jb)=2*j0+jx"],["hCB","b0+10*(cn+cb)=2*c0+cx"],["hBF","f0+10*(bn+bb)=2*b0+1+bx"]])eq(P.show(byId[id]),t,"exact NG "+id);
  const lower=LR.certificate(ast("1≤k0"),[{fact:"hMK"},{fact:"hMC.5"},{nat:"mb"}],id=>byId[id]);
  const upper=LR.certificate(ast("k0≤11"),[{fact:"hMK",mult:-1},{fact:"hMC.6"},{fact:"hMC.3"}],id=>byId[id]);
  ck("new-universal-affine","K lower1",lower.ok,true);ck("new-universal-affine","K upper11",upper.ok,true);certificates.push({kind:"universal exact K bound",lower,upper});

  addSub("backCarry m N ((i-1)+1)","mpx");
  const prevFields=chain(facts.hMPC),prev=[
   scalarText(prevFields[3]),scalarText(prevFields[4]),scalarText(prevFields[7]),scalarText(prevFields[8])
  ];
  ["mbp≤1","mpx≤1","10*mbp≤11+mpx","11+mpx≤10*mbp+9"].forEach((s,n)=>typed("previous M reflected contract"+n,P.show(prev[n]),s));
  const prevModels=[];
  for(let mbp=0;mbp<=1;mbp++)for(let mpx=0;mpx<=1;mpx++){const m={mbp,mpx};if(prev.every(t=>value(t,m))){ck("new-previous-M","Mprevious11 forces back1 for"+mpx,mbp,1);prevModels.push(m);}}
  ck("new-previous-M","both otherwise free following previous bits",prevModels.map(m=>m.mpx),[0,1]);certificates.push({kind:"exact previous M column at i-1",premises:prev.map(P.show),complete_bit_domain:4,models:prevModels,no_index_alias_assumed:true});
  const mStage=[];
  for(let m0=0;m0<=18;m0++)for(let mx=0;mx<=1;mx++){
   const mn=Math.floor((m0+1)/10),mb=Math.floor((m0+mx)/10),k0=m0+2+mb-10*mn,m={m0,mx,mn,mb,k0};
   ck("new-M-stage",m0+","+mx+" exact M interval",scalarConstraints.filter(c=>/^hMC\./.test(c.id)).every(c=>value(c.ast,m)),true);
   ck("new-M-stage",m0+","+mx+" original K range",k0>=1&&k0<=11,true);
   if(k0===1)ck("new-M-stage","K1 exact M9 ports "+m0+","+mx,[m0,mn,mb,mx],[9,1,0,0]);
   if(k0===11)ck("new-M-stage","K11 exact M18 ports "+m0+","+mx,[m0,mn,mb],[18,1,1]);
   mStage.push(m);
  }
  certificates.push({kind:"complete new M-to-K stage",choices:38,models:mStage,following_M_free_when_M18:true});
  const phaseBacks={5:[0,0,0,0],6:[0,0,0,1],14:[1,0,0,1],15:[1,0,1,0]},upstream=[],upstreamCases=[];
  for(const fp of E.phases)for(let m0=0;m0<=18;m0++)for(let mx=0;mx<=1;mx++)for(let kx=0;kx<=1;kx++)for(let jx=0;jx<=1;jx++)for(let cx=0;cx<=1;cx++)for(let bx=0;bx<=1;bx++){
   const [kb,jb,cb,bb]=phaseBacks[fp],mn=Math.floor((m0+1)/10),mb=Math.floor((m0+mx)/10),k0=m0+2+mb-10*mn,kn=Math.floor(k0/10),j0=2*k0+kx-10*(kn+kb),jn=Math.floor(j0/10),c0=2*j0+jx-10*(jn+jb),cn=Math.floor(c0/10),b0=2*c0+cx-10*(cn+cb),bn=Math.floor((b0+1)/10),f0=2*b0+1+bx-10*(bn+bb),m={fp,m0,mx,mn,mb,k0,kx,kb,kn,j0,jx,jb,jn,c0,cx,cb,cn,b0,bx,bb,bn,f0},key=[fp,m0,mx,kx,jx,cx,bx].join(",");
   if(Object.values(m).some(x=>!Number.isInteger(x)||x<0)){upstreamCases.push({key,status:"NO_NAT_SOLUTION"});continue;}
   const bad=scalarConstraints.find(c=>!value(c.ast,m));if(bad){upstreamCases.push({key,status:"EXCLUDED_BY_EXACT_CONSTRAINT",first:bad.id});continue;}
   upstreamCases.push({key,status:"RETAINED"});upstream.push(m);
  }
  ck("complete-domain","2432 complete new earlier-chain parameters",upstreamCases.length,2432);
  ck("phase-obstruction","phase15 impossible before parent row use",upstream.filter(m=>m.fp===15).length,0);
  for(const[key,phase]of[["five",5],["six",6],["fourteen",14]]){
   const eligible=upstream.filter(m=>m.fp===phase&&(phase!==6||m.f0===0));
   ck("new-phase-local",key+" nonempty domain",eligible.length>0,true);
   for(const[name,t]of Object.entries(E.phaseGoals[key])){
    if(name==="hFZero")continue;const goal=scalarText(t);
    ck("new-phase-local",key+" "+name+" all exact upstream models",eligible.every(m=>value(goal,m)),true);
   }
   certificates.push({kind:"new phase local goals before parent-row case split",phase,extra_Fzero:phase===6,eligible:eligible.length,goals:E.phaseGoals[key]});
  }
  const rowAsts=rows.map(scalarText),parentAsts=parentRows.map(scalarText),parentAssignments=[];
  parentAsts.forEach((t,n)=>{
   const assign={};for(const f of P.chain(t)){if(f.op==="="&&f.a.v&&f.b.n!==undefined&&!["fp","fx"].includes(f.a.v))assign[f.a.v]=f.b.n;}
   ck("parent-interface","row"+n+" complete eight determined scalar fields",Object.keys(assign).sort(),["f0","a0","e0","d0","fn","fb","an","ab"].sort());
   parentAssignments.push(assign);
  });
  const sixParent=[];
  parentAsts.forEach((t,n)=>{for(let fx=0;fx<=1;fx++){const m={...parentAssignments[n],fp:6,fx};if(value(t,m)){ck("parent-phase","previousF6 only permits F0 row"+n,m.f0,0);sixParent.push(n);}}});
  ck("parent-phase","phase6 exact retained parent alternative",[...new Set(sixParent)],[11]);
  for(const u of upstream)parentAsts.forEach((t,parent)=>{
   const a=parentAssignments[parent];if(a.f0!==u.f0)return;
   for(let fx=0;fx<=1;fx++){
    const m={...u,...a,fx,en:1,eb:1};if(!value(t,m))continue;
    const matching=rowAsts.map((q,n)=>value(q,m)?n:-1).filter(n=>n>=0);
    const key=[u.fp,u.m0,u.mx,u.kx,u.jx,u.cx,u.bx,parent,fx].join(",");
    ck("new-result",key+" exact one new correlated row",matching.length,1);
    ck("new-result",key+" whole retained parent and new result",value(scalarText(conclusion),m),true);
    candidates.push({key,parent,row:matching[0],status:"RETAINED_NEW_COMPOSITION"});models.push({...m,parent,row:matching[0]});
   }
  });
  ck("complete-result","all11 correlated rows represented",[...new Set(models.map(m=>m.row))].sort((a,b)=>a-b),Array.from({length:11},(_,n)=>n));
  for(let n=0;n<11;n++){
   const ms=models.filter(m=>m.row===n),r=E.rows[n],ports=[...new Set(ms.map(m=>[m.mx,m.fx].join(",")))].sort();
   const expected=[];for(const mx of r.mAfter===undefined?[0,1]:[r.mAfter])for(const fx of r.fAfter===undefined?[0,1]:[r.fAfter])expected.push([mx,fx].join(","));
   ck("free-port","new row"+n+" all exact M/F following combinations",ports,expected.sort());ck("correlation","new row"+n+" exact parent row",[...new Set(ms.map(m=>m.parent))],[r.parent]);
  }
  const branchRecords=[];
  for(let n=0;n<3;n++){
   const phase=E.phases[n],part=phaseParts[n],partitions=[...part.matchAll(/^    rcases hRows with (.+)$/gm)];
   ck("proof-branches","phase"+phase+" single outer parent split",partitions.length,1);
   const p=partitions[0];ck("proof-branches","phase"+phase+" all13 parent alternatives",p[1].split(" | "),Array.from({length:13},(_,j)=>"h"+j));
   const segment=part.slice(p.index+p[0].length),bs=[...segment.matchAll(/^    · (.+)$/gm)];
   ck("proof-branches","phase"+phase+" all13 proof leaves",bs.length,13);
   bs.forEach((b,j)=>{
    const eligible=models.filter(m=>m.fp===phase&&m.parent===j),head=b[1];
    if(head==="exfalso; omega"){ck("new-leaf-contradiction",phase+"/"+j+" no local join",eligible.length,0);branchRecords.push({phase,parent:j,kind:"impossible",source:head});return;}
    ck("new-leaf-result",phase+"/"+j+" exact constructor",head.startsWith("exact "),true);
    const target=(head.match(/Or\.inr/g)||[]).length;ck("new-leaf-result",phase+"/"+j+" row bounds",target>=0&&target<11,true);
    ck("new-leaf-result",phase+"/"+j+" correct terminal constructor",head.includes("Or.inl"),target<10);
    ck("new-leaf-result",phase+"/"+j+" nonempty",eligible.length>0,true);
    ck("new-leaf-result",phase+"/"+j+" all models prove literal row",eligible.every(m=>value(rowAsts[target],m)),true);
    branchRecords.push({phase,parent:j,kind:"exact-row",row:target,models:eligible.length,source:head});
   });
  }
  ck("proof-branches","all39 parent-row leaves",branchRecords.length,39);
  certificates.push({kind:"complete new earlier-chain constraints",finite_parameters:{previous_F:E.phases,current_M:[0,18],following_M:[0,1],following_KJCB:"all16 four-bit assignments"},parameter_count:2432,upstream_retained:upstream.length,complete_cases:upstreamCases,upstream_models:upstream,source_constraints:scalarConstraints.map(c=>({id:c.id,origin:c.origin,scalar:P.show(c.ast)})),justification:"M and following reflected bits have explicit bounds. Exact two-sided decimal intervals uniquely determine every outgoing ordinary carry. The growing M balance and four nongrowing balances each determine the next coefficient with affine coefficient1. Negative integer outputs are rejected, never truncated.",parent15_proof_reexecuted:false});
  certificates.push({kind:"new composition with exact retained full15 alternatives",parent_statement_only:true,parent_models_replayed:false,retained_local_models:models.length,parent_alternatives:13,earlier_phase_contradiction:15,source_branch_records:branchRecords});
  const ap=aud.slice(aud.indexOf(":= by"),aud.indexOf("\n#print axioms"));ck("audit","fully applied all29 operands",readArgs(ap,E.module+"."+E.endpoint,29).args,E.arguments);
  for(const[label,s]of[["source",src],["audit",aud]])ck("audit",label+" qualified axiom query",s.match(/^#print axioms .+$/gm),["#print axioms "+E.module+"."+E.endpoint]);
  const meta=JSON.parse(F.metadata.raw),ar=JSON.parse(F.authorReport.raw),ae=JSON.parse(F.authorExecution.raw),build=JSON.parse(F.buildExecution.raw),rep=JSON.parse(F.reproduction.raw),corr=JSON.parse(F.authorPreexecutionCorrection.raw);
  bind("metadata source",meta.source,"source");bind("metadata audit",meta.audit,"audit");bind("metadata parent",meta.parent,"growingSource");bind("metadata donor",meta.donor,"donor");ck("metadata","full29 type",ws(meta.complete_type),ws(S.type));ck("metadata","all29 argument names",meta.arguments,E.arguments);ck("metadata","exact11 scalar tuples",meta.groups.map(g=>g.tuple),E.rows.map(r=>r.tuple));
  ck("author","95/12 historical comparison",[ar.check_count,ar.manual_count],[95,12]);ck("author","one comparison no failed execution",[ae.executions,ae.failed_comparisons],[1,0]);bind("author full report",ae.report,"authorReport");
  ck("history","one preexecution checker correction only",[ae.preexecution_checker_corrections,ae.original_checker_executed,ae.source_audit_corrections],[1,false,0]);bind("unexecuted checker",corr.original,"unexecutedAuthorChecker");bind("selected author checker",corr.selected,"authorChecker");
  const oldAnchor="/    rcases hRows with /g",newAnchor="/^    rcases hRows with /gm";
  ck("history","single old checker anchor",F.unexecutedAuthorChecker.raw.split(oldAnchor).length-1,1);ck("history","exact checker-only anchored replacement",F.unexecutedAuthorChecker.raw.replace(oldAnchor,newAnchor),F.authorChecker.raw);
  ck("history","zero source/audit changes",corr.source_audit_changes,0);ck("history","original checker not executed",corr.original_checker_executed,false);
  ck("build","one actual build and zero aborted execution",[build.construction_executions,build.aborted_dispatch_executions],[1,0]);bind("build source",build.source,"source");bind("build audit",build.audit,"audit");
  ck("reproduction","17 original whole-read files",[rep.member_count,rep.files.every(f=>f.whole_readback===true)],[17,true]);
  ck("native","all original native fields null",[meta.native,ae.native,build.native,rep.native],[null,null,null,null]);
  findings.push(
   "The theorem and imported audit retain29 exact public arguments and matching complete source/audit types.",
   "The sole import is the reviewed full15 supplier. Its entire result is retained as the first conjunction with all width shifts and phase correlations intact.",
   "All four old helpers are literal donor4d074 declarations, reused with its549/16 source review rather than reproved.",
   "All12 supplier applications and76 dependent operands are checked, including the full15 call, eight SAME maps, strict room and exact conjunction paths.",
   "The prior M column at i-1 forces its reflected carry1 from Mprevious11 without relying on an unstated following-index alias.",
   "Two independent exact affine certificates derive1<=K<=11 from the actual growing M equation and ordinary/reflected M bounds.",
   "A separate complete38-choice M stage verifies K1 implies M9 with following Mback0, while K11 implies M18 and leaves its following reflected bit free.",
   "The new earlier-chain proof is checked over2432 complete parameters bounded by its own source constraints; the parent15 enumeration and proof are not executed.",
   "The zero reflected five-phase chain gives K1/J2/C4 before using a parent output row. Its surviving parent rows yield exactly F9/17/18.",
   "PreviousF6 permits only the parent F0 row; joining it with the earlier chain yields M9/K1/J2/C4/B9.",
   "The fourteen-phase chain gives K11/M18 with its complete outgoing ports, preserving both following M reflected alternatives.",
   "The fifteen-phase inlet is inconsistent with the earlier-chain column constraints even before the parent rows are consumed.",
   "All39 explicit parent-row branches are matched to their actual Lean disjunction constructors or their exact empty necessary-constraint domains.",
   "All11 final rows retain their complete24 scalar fields. Every permitted following M/F bit pair is represented, with no following A/E bit assignment.",
   "The sole author correction was an unexecuted checker anchor fix; original/selected checker bodies and zero source/audit changes remain preserved.",
   "This is incremental source/API and new necessary-constraint verification. It does not claim Lean tactic execution, native admission, array/orbit existence or an actual196 closure."
  );
 }catch(e){error=String(e.stack||e);}
 return{schema:"verification387-earlier-eleven29-independent-review-v1",reviewer:387,decision:error?"FAILED_SOURCE_REVIEW":"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",error,checks:checks.length,findings:findings.length,source:F.source.pin,audit:F.audit.pin,module:E.module,endpoint:E.endpoint,check_records:checks,typed_calls:typedCalls,typed_arguments:typedArguments,reused_projections:projections,mathematical_certificates:certificates,retained_new_composition_models:models,complete_input_identity:U.pin(JSON.stringify(I,null,2)+"\n"),exact_public_type:conclusion,substantive_findings:findings,reused:{donor:F.donor.pin,donor_peer:F.donorPeer.pin,parent15:F.growingSource.pin,parent15_peer:F.growingPeer.pin,parent15_report:F.growingReport.pin},qualification:{source_only:true,native:0,host:0,parent15_replay:0,old_suite_replay:0,author_program_replay:0,local_models_only:true}};
}
