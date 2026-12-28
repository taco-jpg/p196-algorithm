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
function reviewM9(I) {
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
  ck("identity","selected full17 source",F.source.pin.git_blob,"851afd1f45eb83a3a334ac9a015816b4e78236cc");
  ck("identity","selected full17 audit",F.audit.pin.git_blob,"07cd6adb2a5ab685869fa2793d8c59488cf74887");
  const src=F.source.raw,aud=F.audit.raw,S=signature(src,E.endpoint),A=H.signature(aud,"",true),sb=H.binders(S.header,E.endpoint),ab=H.binders(A.header,"example");
  ck("interface","all17 source names",sb.map(b=>b.name),E.arguments);ck("interface","all17 audit names",ab.map(b=>b.name),E.arguments);
  sb.forEach((b,n)=>{typed("public formal "+n,b.type,E.binderTypes[n]);typed("audit formal "+n,ab[n].type,b.type);facts[b.name]=b.type;});
  ck("result","source and imported audit False",[S.result,A.result],["False","False"]);conclusion=S.type;
  ck("imports","Foundation only",[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]);
  ck("imports","exact imported audit",[...aud.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[E.module]);
  for(const[label,s]of[["source",src],["audit",aud]]){
   ck("lexical",label+" namespaces",s.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),true);
   ck("lexical",label+" implicit disabled",s.includes("set_option autoImplicit false"),true);
   ck("lexical",label+" no proof escape",/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(s),false);
  }
  ck("source","exact sole public endpoint",[...src.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[E.endpoint]);
  ck("source","all six private declarations",[...src.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),E.helpers.concat(E.newPrivate));
  ck("domain","strict room and only two clocks",[facts.hRoom,facts.hMGrow,facts.hKNG],["0<i ∧ i<N","carry m N=1","carry k (N+1)=0"]);
  ck("domain","two current maps only",[facts.hMK,facts.hKJ],["nextColumns m N i=k i","nextColumns k (N+1) i=j i"]);
  ck("domain","no quantified map or guard",/∀|DoubleLowGuard|Palindrome/.test(S.type),false);
  for(const name of E.helpers){
   const a=declaration(src,name),b=declaration(F.donor.raw,name);
   ck("reuse",name+" complete literal declaration",a,b);
   projections.push({helper:name,donor:F.donor.pin,identity:U.pin(a),proof_replayed:false});
  }
  const dp=JSON.parse(F.donorPeer.raw);
  ck("reuse","closed donor549/16",[dp.checks,dp.findings],[549,16]);bind("donor source",dp.source,"donor");bind("donor report",dp.report,"donorReport");
  proof=declaration(src,E.endpoint).split(":=").slice(1).join(":=").trim();
  const wantedProof = [
   "by",
   "  have hWide : i<N+1 := by omega",
   "  rcases column_constraints m N i hm hRoom.2 with",
   "    ⟨hMValueBound, hMLowBound, hMNextBound, hMBackBound, hMBackNextBound,",
   "      hMLower, hMUpper, hMBackLower, hMBackUpper⟩",
   "  rcases column_constraints k (N+1) i hk hWide with",
   "    ⟨hKValueBound, hKLowBound, hKNextBound, hKBackBound, hKBackNextBound,",
   "      hKLower, hKUpper, hKBackLower, hKBackUpper⟩",
   "  rcases column_constraints j (N+1) i hj hWide with",
   "    ⟨hJValueBound, hJLowBound, hJNextBound, hJBackBound, hJBackNextBound,",
   "      hJLower, hJUpper, hJBackLower, hJBackUpper⟩",
   "  have hMOrdinary : 10*carry m (i+1)≤m i+1 := by",
   "    simpa only [hLow.1] using hMLower",
   "  have hKReflectedUpper : k i+backCarry k (N+1) (i+1)≤9 := by",
   "    simpa only [hBack.1, Nat.mul_zero, Nat.zero_add] using hKBackUpper",
   "  have hJReflectedUpper : j i+backCarry j (N+1) (i+1)≤9 := by",
   "    simpa only [hBack.2, Nat.mul_zero, Nat.zero_add] using hJBackUpper",
   "  have hMG := growing_balance m N i hm hRoom.1 hRoom.2 hMGrow",
   "  rw [hMK, hPrevious, hLow.1, hBackPrevious] at hMG",
   "  have hMGEquation :",
   "      k i+10*carry m (i+1)=m i+10+backCarry m N i := by omega",
   "  have hKNineLower : 9≤k i :=",
   "    previous_nine_output_lower (m i) (carry m (i+1)) (backCarry m N i) (k i)",
   "      hMOrdinary hMGEquation",
   "  have hKNine : k i=9 := by omega",
   "  have hKOrdinary : 10*carry k (i+1)≤9 := by",
   "    simpa only [hLow.2, hKNine, Nat.add_zero] using hKLower",
   "  have hKReflected : 9+backCarry k (N+1) (i+1)≤9 := by",
   "    simpa only [hKNine] using hKReflectedUpper",
   "  have hKPorts : carry k (i+1)=0 ∧ backCarry k (N+1) (i+1)=0 :=",
   "    nine_zero_ports (carry k (i+1)) (backCarry k (N+1) (i+1))",
   "      hKOrdinary hKReflected",
   "  have hKG := nongrowing_balance k (N+1) i hk hWide hKNG",
   "  rw [hKJ, hLow.2, hBack.1, hKNine, hKPorts.1, hKPorts.2] at hKG",
   "  have hJEighteen : j i=18 := by omega",
   "  omega"
  ].join("\n");
  ck("proof","complete new public body",proof,wantedProof);
  for(const[n,t]of Object.entries(E.localTypes)){typed("exact local "+n,haveType(proof,n),t);facts[n]=t;}
  room(facts.hWide,"hWide from original0<i<N");
  for(const c of E.scalarContracts){
   const d=declaration(src,c.name),s=signature(src,c.name),bs=H.binders(s.header,c.name);
   ck("scalar",c.name+" ordered formals",bs.map(b=>b.name),c.args);
   bs.forEach((b,n)=>typed(c.name+" formal "+n,b.type,c.types[n]));
   typed(c.name+" complete result",s.result,c.result);
   ck("scalar",c.name+" literal new proof",d.slice(d.indexOf(":=")+2).trim(),c.body);
   privateReviews.push({name:c.name,type:s.type,arbitrary_Nat:true});
  }
  function nthCall(text,name,nth,n){
   const re=new RegExp("\\b"+name+"\\b","g");let m;for(let z=0;z<=nth;z++){m=re.exec(text);if(!m)throw Error("Missing call "+name+"#"+nth);}
   return firstArgs(text.slice(m.index),name,n);
  }
  function isNat(t){
   if(t.n!==undefined)return true;
   if(t.v)return facts[t.v]==="Nat";
   if(t.op&&["+","-","*"].includes(t.op))return isNat(t.a)&&isNat(t.b);
   if(t.app){const f=t.app[0];if(!f.v)return false;const a=t.app.slice(1);
    if(facts[f.v]==="Nat → Nat")return a.length===1&&isNat(a[0]);
    if(f.v==="carry")return a.length===2&&a[0].v&&facts[a[0].v]==="Nat → Nat"&&isNat(a[1]);
    if(f.v==="backCarry")return a.length===3&&a[0].v&&facts[a[0].v]==="Nat → Nat"&&isNat(a[1])&&isNat(a[2]);
   }
   return false;
  }
  for(const c of E.calls){
   const sig=signature(src,c.endpoint),bs=H.binders(sig.header,c.endpoint),call=nthCall(proof,c.endpoint,c.ordinal,bs.length),sub={},records=[];
   ck("call",c.local+" exact operands",call.args,c.args);
   bs.forEach((b,n)=>{const arg=call.args[n],type=X.subst(b.type,sub);let evidence;
    if(type==="Nat → Nat"){ck("call",c.local+" SAME function "+n,facts[arg],type);evidence="Original same function";}
    else if(type==="Nat"){ck("call",c.local+" Nat expression "+n,isNat(ast(arg)),true);evidence="Nat expression at the original index and widths";}
    else{typed(c.local+" premise "+n,factType(arg),type);evidence="Exact caller hypothesis or previously established result";}
    const rec={call:c.local,index:n+1,formal:b.name,argument:arg,type,evidence};records.push(rec);typedArguments.push(rec);sub[b.name]=arg;
   });
   const result=X.subst(sig.result,sub);typedCalls.push({local:c.local,endpoint:c.endpoint,records,result});
   if(c.fields){
    const fields=chain(result);ck("projection",c.local+" nine fields",fields.length,9);
    const re=new RegExp("rcases "+c.endpoint+"[\\s\\S]*? with\\s*⟨([^⟩]+)⟩","g");let found;for(let z=0;z<=c.ordinal;z++){found=re.exec(proof);if(!found)throw Error("rcases "+c.local);}
    ck("projection",c.local+" exact destructuring",found[1].split(",").map(s=>s.trim()),c.fields);
    c.fields.forEach((name,n)=>{facts[name]=fields[n];projections.push({local:name,type:fields[n],supplier:c.endpoint,field:n+1});});
   }else{
    if(facts[c.local])typed(c.local+" declared return",facts[c.local],result);
    facts[c.local]=result;
   }
  }
  ck("call","all seven new applications",typedCalls.length,7);ck("call","all38 operands",typedArguments.length,38);
  for(const r of E.rewrites){
   let t=facts[r.from];for(const id of r.rules){const eq=ast(factType(id));ck("rewrite",r.target+" equality "+id,eq.op,"=");t=rewriteType(t,P.show(eq.a),P.show(eq.b));}
   typed(r.target+" exact normalized simpa",t,facts[r.target]);
   const from="simpa only ["+r.simp.join(", ")+"] using "+r.from;
   ck("rewrite",r.target+" exact simpa tokens",ws(proof).includes(ws(from)),true);
   certificates.push({kind:"definition and exact equality substitution",target:r.target,from:r.from,rules:r.rules,result:t});
  }
  function rewriteFacts(type,rules){for(const id of rules){const eq=ast(factType(id));if(eq.op!=="=")throw Error("Not equality "+id);type=rewriteType(type,P.show(eq.a),P.show(eq.b));}return type;}
  const mg=rewriteFacts(facts.hMG,["hMK","hPrevious","hLow.1","hBackPrevious"]);
  typed("growing normalization",mg,facts.hMGEquation);
  const kg=rewriteFacts(facts.hKG,["hKJ","hLow.2","hBack.1","hKNine","hKPorts.1","hKPorts.2"]);
  typed("nongrowing normalization",kg,facts.hJEighteen);
  certificates.push({kind:"growing current-only normalization",from:facts.hMG,after:mg,goal:facts.hMGEquation});
  certificates.push({kind:"nongrowing current-only normalization",from:facts.hKG,after:kg,goal:facts.hJEighteen});

  function cert(label,goal,terms,context){
   const c=e3Linear(P).certificate(ast(goal),terms,id=>ast(context[id]));
   ck("affine",label,c.ok,true);certificates.push({label,kind:"exact universal Nat affine certificate",goal,context,certificate:c});return c;
  }
  const lowerCtx={low:"10*n≤m+1",eq:"k+10*n=m+10+b"};
  cert("new previous_nine_output_lower universal contract","9≤k",[{fact:"eq"},{fact:"low"},{nat:"b"}],lowerCtx);
  const portsContext={low:"10*n≤9",notZeroN:"1≤n",back:"9+b≤9",notZeroB:"1≤b"};
  cert("new nine_zero_ports n-positive alternative impossible","0<0",[{fact:"low"},{fact:"notZeroN",mult:10}],portsContext);
  cert("new nine_zero_ports b-positive alternative impossible","0<0",[{fact:"back"},{fact:"notZeroB"}],portsContext);
  certificates.push({kind:"Nat zero-or-positive elimination",variables:["n","b"],assumptions:["10*n≤9","9+b≤9"],dichotomy:"Every natural n is zero or satisfies1<=n; each positive alternative has an exact contradiction certificate.",conclusion:"n=0 ∧ b=0",finite_enumeration:false,binary_bound_assumed:false});
  cert("physical K lower from SAME M balance","9≤k i",[{fact:"hMGEquation"},{fact:"hMOrdinary"},{nat:"backCarry m N i"}],facts);
  cert("physical K upper with free reflected-after bit","k i≤9",[{fact:"hKReflectedUpper"},{nat:"backCarry k (N+1) (i+1)"}],facts);
  certificates.push({kind:"Nat order antisymmetry",lower:facts.hKNineLower,upper:"k i≤9",conclusion:facts.hKNine,following_K_reflected_bit_not_premised:true});
  cert("physical J18 contradicts actual reflected-zero upper","0<0",[{fact:"hJReflectedUpper"},{fact:"hJEighteen"},{nat:"backCarry j (N+1) (i+1)"},{constant:8}],facts);
  ck("arithmetic","six newly generated universal affine certificates",certificates.filter(c=>c.kind==="exact universal Nat affine certificate").length,6);
  ck("arithmetic","no bounded enumeration",models.length,0);
  const auditBody=aud.slice(aud.indexOf(":= by")+5,aud.indexOf("\n#print axioms")).trim();
  ck("audit","complete all17 exact application",firstArgs(auditBody,E.module+"."+E.endpoint,17).args,E.arguments);
  ck("audit","no additional audit proof",auditBody,"exact "+E.module+"."+E.endpoint+"\n    "+E.arguments.join(" "));
  ck("audit","one fully qualified axiom query",aud.match(/^#print axioms .+$/gm),["#print axioms "+E.module+"."+E.endpoint]);
  const meta=JSON.parse(F.metadata.raw),ledger=JSON.parse(F.ledger.raw),rep=JSON.parse(F.reproduction.raw),ar=JSON.parse(F.authorReport.raw),ae=JSON.parse(F.authorExecution.raw),build=JSON.parse(F.buildExecution.raw),hist=JSON.parse(F.history.raw),math=JSON.parse(F.arithmeticReport.raw),mathExec=JSON.parse(F.arithmeticExecution.raw);
  for(const[id,j]of[["metadata",meta],["author report",ar],["author execution",ae],["history",hist]]){bind(id+" source",j.source,"source");bind(id+" audit",j.audit,"audit");}
  ck("metadata","exact public complete type",ws(meta.complete_type),ws(S.type));ck("ledger","all17 names",ledger.arguments,E.arguments);
  ck("ledger","source/audit/supplier arities",[ledger.public_arguments,ledger.audit_arguments,ledger.supplier_arguments],[17,17,38]);
  ck("author","historical161/12",[ar.checks,ar.findings],[161,12]);ck("author","exact original comparisons and failures",[ae.selected_comparisons,ae.failed_attempts,ae.checker_corrections],[1,3,3]);bind("author report binding",ae.report,"authorReport");
  bind("author selected checker binding",ae.selected_checker,"authorChecker");
  ck("history","zero source and audit corrections",[hist.source_corrections,hist.audit_corrections,ae.source_corrections,ae.audit_corrections],[0,0,0,0]);
  const steps=[["checkerR0","checkerR1","correction1","failure1"],["checkerR1","checkerR2","correction2","failure2"],["checkerR2","authorChecker","correction3","failure3"]];
  for(let n=0;n<steps.length;n++){
   const[from,to,cid,fid]=steps[n],c=JSON.parse(F[cid].raw),fail=JSON.parse(F[fid].raw);bind(cid+" original",c.original,from);bind(cid+" selected",c.selected,to);bind(cid+" failure",c.failure,fid);
   ck("history",cid+" exact failure attempt",fail.attempt,n+1);bind(fid+" failed checker",fail.code,from);
   let forward,inverse;
   if(n===0){const remove=c.forward.remove_terminal_bytes;ck("history",cid+" exact terminal removal",F[from].raw.endsWith(remove),true);forward=F[from].raw.slice(0,-remove.length);inverse=F[to].raw+remove;}
   else{ck("history",cid+" unique forward span",F[from].raw.split(c.forward.from).length-1,1);ck("history",cid+" unique inverse span",F[to].raw.split(c.forward.to).length-1,1);forward=F[from].raw.replace(c.forward.from,c.forward.to);inverse=F[to].raw.replace(c.forward.to,c.forward.from);}
   ck("history",cid+" whole exact forward",forward,F[to].raw);ck("history",cid+" whole exact inverse",inverse,F[from].raw);
   bind(cid+" unchanged source",c.source,"source");bind(cid+" unchanged audit",c.audit,"audit");
  }
  ck("build","one source build",build.builds,1);bind("build source",build.outputs.source,"source");bind("build audit",build.outputs.audit,"audit");bind("build metadata",build.outputs.metadata,"metadata");bind("build ledger",build.outputs.ledger,"ledger");
  ck("author arithmetic","historical13/6 once",[mathExec.checks,mathExec.implications,mathExec.executions,mathExec.failures],[13,6,1,0]);bind("author arithmetic report",mathExec.report,"arithmeticReport");
  ck("author arithmetic","old cases not replayed",math.old_cases_executed,false);
  ck("reproduction","complete37 genuine original member claims",[rep.member_count,rep.files.length,rep.files.every(f=>f.status==="GENUINE_WHOLE_READBACK")],[37,37,true]);
  for(const[k,f]of Object.entries(F)){const match=rep.files.find(x=>x.git_blob===f.pin.git_blob);if(match)ck("reproduction","exact held member "+k,pin3(match),pin3(f.pin));}
  ck("native","no source admission",Object.values(meta.native).every(x=>x===null),true);
  ck("native","no author execution admission",Object.values(ae.native).every(x=>x===null),true);
  ck("native","no compilation or proof replay",[build.native,math.native,ae.old_math_or_native_replayed],[null,0,false]);
  findings.push(
   "The source and imported audit have the same complete17 ordered arguments and conclusion False.",
   "The only module dependency is the accepted exact Foundation source; all required DecimalDigits/FoldedDecimal/DecimalZeroGap namespaces are opened.",
   "All four old helper declarations are literal donor4d074 copies with the closed549/16 source receipt, and none of their proofs is rerun.",
   "The original room remains0<i<N, while i<N+1 is derived for the same K/J width; no following-column or boundary premise is added.",
   "The sole growing M-to-K map and nongrowing K-to-J map are both current-column equalities; there is no quantified map, ray, palindrome or DoubleLowGuard premise.",
   "All seven new helper applications and38 dependent operands are checked against their exact source types.",
   "All27 fields from three column_constraints destructurings are bound to their original M/K/J functions and widths.",
   "All eleven typed local propositions and five simpa substitutions match the literal proof, including both reflected-upper projections.",
   "The new previous-nine lower lemma is verified for arbitrary Nat m/n/b/k by an exact affine certificate, without assuming a binary reflected bit.",
   "The new nine-zero ports lemma follows by Nat zero-or-positive dichotomy and two exact affine contradictions, without a finite census or binary n premise.",
   "The growing equation and ordinary M bound force K>=9, while reflectedK0 forces K<=9, preserving the initially free current M reflected bit.",
   "After K9 is derived, lowerK0 and reflectedK0 force both next K carries zero; nongrowing K-to-J then gives J18.",
   "J18 contradicts its actual reflected-zero upper bound using only nonnegativity of the still-free following J reflected bit.",
   "The fully applied imported audit supplies all17 arguments and includes one qualified public axiom query.",
   "All three author checker-only failures, original/selected checker bodies and exact forward/inverse corrections are retained, with zero Lean source or audit change.",
   "This is independent source/API and new universal arithmetic review only. It does not claim Lean tactic execution, native admission, actual-array existence, an actual24 application or Root's separate31 composition."
  );
 }catch(e){error=String(e.stack||e);}
 return{schema:"verification387-current-only-previous-nine17-independent-review-v1",reviewer:387,decision:error?"FAILED_SOURCE_REVIEW":"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",error,checks:checks.length,findings:findings.length,source:F.source.pin,audit:F.audit.pin,module:E.module,endpoint:E.endpoint,check_records:checks,typed_calls:typedCalls,typed_arguments:typedArguments,projections,mathematical_certificates:certificates,private_scalar_reviews:privateReviews,complete_input_identity:U.pin(JSON.stringify(I,null,2)+"\n"),exact_public_type:conclusion,substantive_findings:findings,reused:{donor:F.donor.pin,donor_peer:F.donorPeer.pin,donor_report:F.donorReport.pin,foundation:F.foundation.pin},qualification:{source_only:true,native:0,host:0,old_suite_replay:0,author_program_replay:0,finite_enumeration:0,actual24_changes:0,root31_composition_review:0}};
}
