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
function reviewGrowing15(I) {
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
  ck("identity","selected source",F.source.pin.git_blob,"b840c3c9660d445e8727e1b9c9d664677d220847");
  ck("identity","selected audit",F.audit.pin.git_blob,"cd04b9360d829ae91e15d20837f3fd5fe08ac53f");
  const src=F.source.raw,aud=F.audit.raw,S=signature(src,E.endpoint),A=signature(aud,"audit_"+E.endpoint),sb=H.binders(S.header,E.endpoint),ab=H.binders(A.header,"audit_"+E.endpoint);
  ck("interface","all15 original arguments",sb.map(x=>x.name),E.arguments);ck("interface","all15 audit arguments",ab.map(x=>x.name),E.arguments);
  sb.forEach((b,n)=>{typed("formal"+(n+1),b.type,E.binderTypes[n]);typed("audit formal"+(n+1),ab[n].type,b.type);facts[b.name]=b.type;});
  ck("interface","whole audit conclusion",ws(A.result),ws(S.result));
  ck("imports","Foundation sole dependency",[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]);
  ck("imports","audit exact selected module",[...aud.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[E.module]);
  for(const [label,s]of[["source",src],["audit",aud]]){
   ck("lexical",label+" exact open namespaces",s.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),true);
   ck("lexical",label+" autoImplicit false",s.includes("set_option autoImplicit false"),true);
   ck("lexical",label+" no unchecked escape",/\b(sorry|admit|unsafe|native_decide|by_contra)\b/.test(s),false);
  }
  ck("interface","sole public theorem",[...src.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[E.endpoint]);
  ck("reuse","exact three private helpers",[...src.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),E.helpers);
  for(const name of E.helpers){const a=declaration(src,name),b=declaration(F.donor.raw,name);ck("reuse",name+" full literal declaration",a,b);projections.push({name,identity:U.pin(a),reused_from:F.donor.pin,proof_reexecuted:false});}
  const dp=JSON.parse(F.donorPeer.raw),dr=JSON.parse(F.donorReport.raw);
  ck("reuse","donor549/16",[dp.checks,dp.findings],[549,16]);bind("donor exact source",dp.source,"donor");bind("donor full report",dp.report,"donorReport");ck("reuse","donor source-only scope",dr.decision,"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED");
  proof=declaration(src,E.endpoint).split(":=").slice(1).join(":=").trim();conclusion=S.result;
  for(const c of E.calls){
   const start=proof.indexOf("have "+c.local+" :=");if(start<0)throw Error("Missing helper assignment "+c.local);
   const sig=signature(src,c.endpoint),bs=H.binders(sig.header,c.endpoint),call=firstArgs(proof.slice(start),c.endpoint,bs.length);
   ck("call",c.local+" exact arguments",call.args,c.args);const sub={},records=[];
   bs.forEach((b,n)=>{const arg=call.args[n],type=X.subst(b.type,sub);let evidence;
    if(type==="Nat → Nat"){ck("call",c.local+" function"+n,facts[arg],type);evidence="Original function parameter";}
    else if(type==="Nat"){const t=ast(arg);function isNat(x){return x.n!==undefined||(x.v&&facts[x.v]==="Nat")||(x.op&&["+","-","*"].includes(x.op)&&isNat(x.a)&&isNat(x.b));}ck("call",c.local+" Nat"+n,!!isNat(t),true);evidence="Nat expression over original N/i";}
    else if(arg==="(by omega)"){room(type,c.local+" exact room"+n);evidence="Universal affine consequence of original0<i<N";}
    else{typed(c.local+" premise"+n,factType(arg),type);evidence="Exact original hypothesis/projection";}
    const r={call:c.local,index:n+1,formal:b.name,argument:arg,type,evidence};records.push(r);typedArguments.push(r);sub[b.name]=arg;
   });
   const result=X.subst(sig.result,sub);facts[c.local]=result;typedCalls.push({local:c.local,endpoint:c.endpoint,records,result});
  }
  ck("call","six helper calls",typedCalls.length,6);ck("call","all36 helper arguments",typedArguments.length,36);
  for(const [name,rules]of[["hFA",["hMaps.1"]],["hAE",["hMaps.2.1","hPreviousBackA"]],["hED",["hMaps.2.2"]]]){
   for(const r of rules){const e=ast(factType(r));facts[name]=rewriteType(facts[name],P.show(e.a),P.show(e.b));}
   ck("rewrites",name+" actual source command",proof.includes("rw ["+rules.join(",")+"] at "+name),true);projections.push({name,rules,result:facts[name]});
  }
  const fields=chain(conclusion);ck("result","two common ports and exact row disjunction",fields.length,3);
  typed("common E next lower",fields[0],"carry e (i+1)=1");typed("common E current reflected",fields[1],"backCarry e (N+2) i=1");
  const rows=chain(fields[2],"∨");ck("result","all thirteen correlated rows",rows.length,13);
  const lhs=["f i","a i","e i","d i","carry f (i+1)","backCarry f N i","carry a (i+1)","backCarry a (N+1) i"];
  E.rows.forEach((r,n)=>{
   let goal=r.tuple.map((v,j)=>lhs[j]+"="+v).join(" ∧ ")+" ∧ ("+r.phases.map(p=>"f (i-1)="+p).join(" ∨ ")+")";
   if(r.followingF!==undefined)goal+=" ∧ backCarry f N (i+1)="+r.followingF;
   typed("complete correlated row"+n,rows[n],goal);
   ck("free-port","row"+n+" outgoing A/E backs unassigned",!rows[n].includes("backCarry a (N+1) (i+1)")&&!rows[n].includes("backCarry e (N+2) (i+1)"),true);
  });
  typed("local whole hRows equals public disjunction",haveType(proof,"hRows"),fields[2]);
  ck("proof","complete final tuple",proof.includes("exact ⟨hELowNext,hEBack,hRows⟩"),true);
  typed("D lower type",haveType(proof,"hDLower"),"4≤d i");typed("D upper type",haveType(proof,"hDUpper"),"d i≤9");
  const firstStart=proof.indexOf("    · rcases hFirst"),secondStart=proof.indexOf("    · rcases hSecond"),endRows=proof.indexOf("  have hELower");
  ck("proof","ordered family branches",firstStart>=0&&secondStart>firstStart&&endRows>secondStart,true);
  const first=proof.slice(firstStart,secondStart),second=proof.slice(secondStart,endRows);
  for(const[n,t]of Object.entries(E.firstGoals))typed("first-family local "+n,haveType(first,n),t);
  for(const[n,t]of Object.entries(E.secondGoals))typed("second-family local "+n,haveType(second,n),t);
  typed("first phase5 F normalization",haveType(first,"hFRel",0),E.firstFRelation);
  typed("first phase14 F normalization",haveType(first,"hFRel",1),E.firstFRelation);
  typed("second family F normalization",haveType(second,"hFRel"),E.secondFRelation);
  typed("second family D9",haveType(second,"hDNine"),"d i=9");typed("second family A6",haveType(second,"hASix"),"a i=6");
  typed("final E lower",haveType(proof,"hELower"),"11≤e i");
  for(const snippet of[
   "rcases hPrevious with hFirst | hSecond",
   "rcases hFirst with ⟨hFPhase,hAPrev,hEPrev,hALow,hELow,hEBackPrev⟩",
   "rcases hSecond with ⟨hFPhase,hAPrev,hEPrev,hALow,hELow,hEBackPrev,hABack⟩",
   "rw [hAPrev,hALow] at hAE","rw [hAPrev,hALow,hABack] at hAE",
   "rw [hEPrev,hELow,hEBackPrev] at hED",
   "rcases hFNextBack with hFNextBack | hFNextBack"])ck("proof",snippet,proof.includes(snippet),true);
  ck("proof","exact two family-specific phase splits",(proof.match(/rcases hFPhase with hPhaseFirst \| hPhaseSecond/g)||[]).length,2);
  const fCases=Array.from({length:19},(_,n)=>"f i="+n).join(" ∨ ");
  for(let n=0;n<4;n++)typed("complete F0..18 partition"+n,haveType(proof,"hFValues",n),fCases);
  typed("single outgoing F bit split",haveType(proof,"hFNextBack"),"backCarry f N (i+1)=0 ∨ backCarry f N (i+1)=1");
  const previous=chain(facts.hPrevious,"∨");ck("inlet","exact two families",previous.length,2);
  ck("inlet","first family six components",chain(previous[0]).length,6);ck("inlet","second family seven components",chain(previous[1]).length,7);
  for(const[q,w]of[["f","N"],["a","(N+1)"],["e","(N+2)"]]){
   addSub(q+" i",q+"0");addSub(q+" (i-1)",q+"p");addSub("carry "+q+" i",q+"l");addSub("carry "+q+" (i+1)",q+"n");
   addSub("backCarry "+q+" "+w+" i",q+"b");addSub("backCarry "+q+" "+w+" (i+1)",q+"x");addSub("backCarry "+q+" "+w+" (i-1)",q+"bp");
  }
  addSub("d i","d0");
  for(const name of["hFC","hAC","hEC"]){const fs=chain(facts[name]);ck("constraints",name+" complete9",fs.length,9);fs.forEach((t,n)=>scalarConstraints.push({id:name+"."+n,origin:t,ast:scalarText(t)}));}
  for(const name of["hFA","hAE","hED","hDOptions","hPrevious","hPreviousBackA"])scalarConstraints.push({id:name,origin:facts[name],ast:scalarText(facts[name])});
  const keyset=new Set(scalarConstraints.map(x=>P.key(x.ast)));
  for(const q of["f","a","e"]){
   for(const t of[q+"0≤18",q+"x≤1","10*"+q+"n≤"+q+"0+"+q+"l",q+"0+"+q+"l≤10*"+q+"n+9","10*"+q+"b≤"+q+"0+"+q+"x",q+"0+"+q+"x≤10*"+q+"b+9"])ck("completeness","exact interval "+t,keyset.has(P.key(ast(t))),true);
  }
  for(const[n,t]of[["hFA","a0+10*(fn+fbp)=f0+fp+fl+fb"],["hAE","e0+10*an=a0+ap+al+ab"],["hED","d0+10*(en+ebp)=e0+ep+el+eb"]])typed("exact scalar growing equation "+n,P.show(scalarText(facts[n])),t);
  for(let z=0;z<=19;z++)for(let n=0;n<=1;n++)ck("Nat-quotient","two-sided decimal interval "+z+","+n,10*n<=z&&z<=10*n+9,n===Math.floor(z/10));

  function phaseData(fp){const first=fp===5||fp===14;return{fp,fl:fp>=10?1:0,fbp:fp>=10?1:0,ap:first?8:9,ep:first?11:2,al:first?0:1,el:first?1:0,abp:0,ebp:first?1:0};}
  const stageConstraints=scalarConstraints.filter(x=>/^h[AE]C\./.test(x.id)||["hAE","hED","hDOptions"].includes(x.id));
  const stageResults=[];
  for(const family of["first","second"]){
   const goals=family==="first"?E.firstGoals:E.secondGoals,modelsAE=[],data=phaseData(family==="first"?5:6);
   let choices=0;
   for(let a0=0;a0<=18;a0++)for(let ax=0;ax<=1;ax++)for(let ex=0;ex<=1;ex++){
    choices++;const an=Math.floor((a0+data.al)/10),ab=Math.floor((a0+ax)/10),e0=a0+data.ap+data.al+ab-10*an,en=Math.floor((e0+data.el)/10),eb=Math.floor((e0+ex)/10),d0=e0+data.ep+data.el+eb-10*(en+data.ebp),m={...data,a0,ax,ex,an,ab,e0,en,eb,d0};
    if(Object.values(m).some(x=>!Number.isInteger(x)||x<0)||family==="second"&&ab!==0||!stageConstraints.every(c=>value(c.ast,m)))continue;
    for(const[name,g]of Object.entries(goals))ck("new-AE-local",family+" "+a0+","+ax+","+ex+" "+name,value(scalarText(g),m),true);
    modelsAE.push(m);
   }
   ck("stage-completeness",family+" all76 A/E-only parameter choices",choices,76);
   ck("stage-completeness",family+" nonempty necessary-constraint domain",modelsAE.length>0,true);
   stageResults.push({family,parameter_count:choices,models:modelsAE,goals,no_F_balance_used:true,extra_current_A_back_zero:family==="second"});
  }
  const outputAst=scalarText(conclusion),rowAsts=rows.map(scalarText),previousAst=scalarText(facts.hPrevious);
  for(const fp of E.phases)for(let f0=0;f0<=18;f0++)for(let fx=0;fx<=1;fx++)for(let ax=0;ax<=1;ax++)for(let ex=0;ex<=1;ex++){
   const data=phaseData(fp),fn=Math.floor((f0+data.fl)/10),fb=Math.floor((f0+fx)/10),a0=f0+data.fp+data.fl+fb-10*(fn+data.fbp),an=Math.floor((a0+data.al)/10),ab=Math.floor((a0+ax)/10),e0=a0+data.ap+data.al+ab-10*an,en=Math.floor((e0+data.el)/10),eb=Math.floor((e0+ex)/10),d0=e0+data.ep+data.el+eb-10*(en+data.ebp),m={...data,f0,fx,ax,ex,fn,fb,a0,an,ab,e0,en,eb,d0},key=[fp,f0,fx,ax,ex].join(",");
   if(Object.values(m).some(x=>!Number.isInteger(x)||x<0)){candidates.push({key,status:"NO_NAT_SOLUTION"});continue;}
   const bad=scalarConstraints.find(c=>!value(c.ast,m));if(bad){candidates.push({key,status:"EXCLUDED_BY_EXACT_CONSTRAINT",first:bad.id});continue;}
   ck("new-complete-result",key+" exact public conclusion",value(outputAst,m),true);
   const matching=rowAsts.map((r,n)=>value(r,m)?n:-1).filter(n=>n>=0);
   ck("new-complete-result",key+" unique correlated row",matching.length,1);
   const goals=(fp===5||fp===14)?E.firstGoals:E.secondGoals;
   for(const[name,g]of Object.entries(goals))ck("new-local-type",key+" "+name,value(scalarText(g),m),true);
   const fRel=(fp===5||fp===14)?E.firstFRelation:E.secondFRelation;
   ck("new-local-type",key+" correct F balance",value(scalarText(fRel),m),true);
   if(fp===6||fp===15){ck("new-local-type",key+" D9",d0,9);ck("new-local-type",key+" A6",a0,6);}
   ck("new-final-ports",key+" E>=11",e0>=11,true);
   ck("new-final-ports",key+" common E ports",[en,eb],[1,1]);
   candidates.push({key,status:"RETAINED",row:matching[0]});models.push({...m,row:matching[0]});
  }
  ck("complete-domain","all4*19*8 independent parameter tuples",candidates.length,608);
  ck("complete-domain","every stated row has necessary-constraint models",[...new Set(models.map(m=>m.row))].sort((a,b)=>a-b),Array.from({length:13},(_,n)=>n));
  const partitions=[...proof.matchAll(/^        rcases hFValues with (.+)$/gm)];
  ck("proof-partitions","four exact F splits",partitions.length,4);
  const branchRecords=[];
  partitions.forEach((p,n)=>{
   ck("proof-partitions","phase"+E.phases[n]+" all19 binder labels",p[1].split(" | "),Array.from({length:19},(_,j)=>"hF"+j));
   const after=p.index+p[0].length,stop=n<3?partitions[n+1].index:endRows,segment=proof.slice(after,stop),bs=[...segment.matchAll(/^        · (.+)$/gm)];
   ck("proof-partitions","phase"+E.phases[n]+" nineteen leaf heads",bs.length,19);
   bs.forEach((b,j)=>{
    const phase=E.phases[n],local=models.filter(m=>m.fp===phase&&m.f0===j),text=segment.slice(b.index,j<18?bs[j+1].index:segment.length),head=b[1];
    if(head==="exfalso; omega"){ck("new-branch-contradiction",phase+"/"+j+" no necessary model",local.length,0);branchRecords.push({phase,f:j,kind:"contradiction",eligible:0,source:head});return;}
    if(head.startsWith("exact ")){
     ck("new-branch-result",phase+"/"+j+" nonempty",local.length>0,true);
     const target=(head.match(/Or\.inr/g)||[]).length;
     ck("new-branch-result",phase+"/"+j+" row index in0..12",target>=0&&target<13,true);
     ck("new-branch-result",phase+"/"+j+" every model proves actual injected row",local.every(m=>value(rowAsts[target],m)),true);
     ck("new-branch-result",phase+"/"+j+" final constructor",head.includes("Or.inl"),target<12);
     branchRecords.push({phase,f:j,kind:"exact-row",row:target,eligible:local.length,source:head});return;
    }
    ck("new-branch-split","only phase14/F9 needs outgoing bit",phase===14&&j===9&&head.startsWith("have hFNextBack"),true);
    const children=[...text.matchAll(/^          · exact (.+)$/gm)];
    ck("new-branch-split","two explicit outgoing bit leaves",children.length,2);
    children.forEach((c,k)=>{
     const eligible=local.filter(m=>m.fx===k),target=(c[1].match(/Or\.inr/g)||[]).length;
     ck("new-branch-split","Fafter"+k+" nonempty",eligible.length>0,true);
     ck("new-branch-split","Fafter"+k+" literal row",target,k===0?9:10);
     ck("new-branch-split","Fafter"+k+" every model",eligible.every(m=>value(rowAsts[target],m)),true);
     branchRecords.push({phase,f:j,following_F:k,kind:"exact-row",row:target,eligible:eligible.length,source:c[0]});
    });
   });
  });
  ck("proof-partitions","76 alternatives with one additional split leaf",branchRecords.length,77);
  for(let n=0;n<13;n++){
   const ms=models.filter(m=>m.row===n),expected=E.rows[n];
   ck("free-port","row"+n+" exact previous phases",[...new Set(ms.map(m=>m.fp))].sort((a,b)=>a-b),[...expected.phases].sort((a,b)=>a-b));
   const groups=new Map();for(const m of ms){const k=[m.fp,m.fx].join(",");if(!groups.has(k))groups.set(k,[]);groups.get(k).push(m);}
   for(const[k,group]of groups)ck("free-port","row"+n+" phase/Fafter "+k+" all4 A/E following backs",[...new Set(group.map(m=>[m.ax,m.ex].join(",")))].sort(),["0,0","0,1","1,0","1,1"]);
   if(expected.followingF!==undefined)ck("free-port","row"+n+" exact exceptional Fafter",[...new Set(ms.map(m=>m.fx))],[expected.followingF]);
   else ck("free-port","row"+n+" both following F bits",[...new Set(ms.map(m=>m.fx))].sort(),[0,1]);
  }
  certificates.push({kind:"complete new scalar parameterization",parameters:{phase:E.phases,F:[0,18],following_F:[0,1],following_A:[0,1],following_E:[0,1]},parameter_count:candidates.length,retained_models:models.length,rows:13,justification:"All current F values are bounded by the reused F column contract. All three reflected-after bits are bounded by the reused three column contracts. Each ordinary/reflected carry is uniquely fixed by its two-sided decimal interval; successive growing equations have output coefficient1. Negative integer values are rejected, never replaced by truncated subtraction.",exact_source_constraints:scalarConstraints.map(c=>({id:c.id,origin:c.origin,scalar:P.show(c.ast)})),author_program_replayed:false,old_helper_proofs_executed:false});
  certificates.push({kind:"separate A/E-only local steps",stages:stageResults,source_order_preserved:true,F_relation_used:false});
  certificates.push({kind:"all explicit Lean arithmetic branch targets",branches:branchRecords,omega_success_claim:false});
  const ap=aud.slice(aud.indexOf(":= by"),aud.indexOf("\n#print axioms"));
  ck("audit","all15 fully applied caller arguments",readArgs(ap,E.module+"."+E.endpoint,15).args,E.arguments);
  ck("audit","source exact qualified axiom query",src.match(/^#print axioms .+$/gm),["#print axioms "+E.module+"."+E.endpoint]);
  ck("audit","imported exact qualified axiom query",aud.match(/^#print axioms .+$/gm),["#print axioms "+E.module+"."+E.endpoint]);
  const meta=JSON.parse(F.metadata.raw),ar=JSON.parse(F.authorReport.raw),ae=JSON.parse(F.authorExecution.raw),build=JSON.parse(F.buildExecution.raw),rep=JSON.parse(F.reproduction.raw);
  bind("metadata source",meta.source,"source");bind("metadata audit",meta.audit,"audit");bind("metadata donor",meta.donor,"donor");
  ck("metadata","complete literal public type",ws(meta.complete_type),ws(S.type));ck("metadata","all15 argument names",meta.arguments,E.arguments);
  ck("metadata","thirteen exact tuples",meta.groups.map(g=>g.tuple),E.rows.map(r=>[...r.tuple,1,1]));
  ck("metadata","76 source alternatives and2 exceptional leaves",[meta.construction_cases,meta.following_F_reflected_branches],[76,2]);
  ck("author","saved author88/12",[ar.check_count,ar.manual_count],[88,12]);
  ck("author","one completed comparison and0 failures",[ae.comparison_invocations,ae.failed_comparisons],[1,0]);
  bind("author report identity",ae.report,"authorReport");ck("history","zero source/audit corrections",ae.source_audit_corrections,0);
  ck("build","one actual source construction",build.construction_executions,1);ck("history","aborted dispatch had0 executions",build.aborted_dispatch_executions,0);
  bind("build source",build.outputs.source,"source");bind("build audit",build.outputs.audit,"audit");bind("build metadata",build.outputs.metadata,"metadata");
  ck("reproduction","14 genuine author members",rep.member_count,14);ck("reproduction","all author members whole-read",rep.files.every(f=>f.whole_readback===true),true);
  ck("native","no native compilation claimed",[meta.native,ae.native,build.native,rep.native],[null,null,null,null]);
  findings.push(
   "The public theorem and fully applied imported audit have exactly15 original arguments with matching complete types.",
   "Only Foundation is imported. The three old helpers are literal donor4d074 declarations with its existing549/16 review reused, not executed.",
   "All six new helper applications and36 operands are checked against exact dependent types, including every room and conjunction projection.",
   "The original strict interior0<i<N is sufficient at widthsN,N+1,N+2; no stronger public room or D admissibility is added.",
   "The two incoming families retain all four previous-F phases5,14,6,15 with their exact lower and reflected carries.",
   "The three reused column contracts contribute all27 inequalities. The three growing balances and inlet restrictions are extracted from the actual source.",
   "The local A/E conclusions are independently verified before any F-balance restriction, using two complete76-parameter stage domains.",
   "The whole theorem is independently verified over608 complete finite parameters derived from the exact Nat constraints; no author enumerator or earlier suite is executed.",
   "All76 explicit F alternatives plus the two leaves of the sole exceptional split are matched to their literal Lean disjunction constructors.",
   "All13 correlated current F/A/E/D rows occur in necessary-constraint models, and each retained model satisfies one exact output row.",
   "The phase14/currentF9 case keeps separate outgoing Fback0 and1 rows; the phase5/currentF9 and phase15/currentF9 restrictions remain exact.",
   "Every row preserves all four combinations of following A/E reflected bits for each retained previous phase and following F bit.",
   "The common outgoing lower E1 and current reflected E1 follow from the exact column bounds; no Q/S/V/W guard is assumed.",
   "The local hRows type is identical to the complete public disjunction, and final tuple assembly and both qualified axiom queries are exact.",
   "The genuine one-build/one-author-comparison record and zero-execution aborted dispatch remain distinct; no candidate or review-source correction is hidden.",
   "This is source/API and complete new local-constraint verification, not Lean elaboration, tactic execution, native admission, admissible-array existence or an actual196 closure."
  );
 }catch(e){error=String(e.stack||e);}
 return{schema:"verification387-three-growing-four-D-full15-independent-review-v1",reviewer:387,decision:error?"FAILED_SOURCE_REVIEW":"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",error,checks:checks.length,findings:findings.length,source:F.source.pin,audit:F.audit.pin,module:E.module,endpoint:E.endpoint,check_records:checks,typed_calls:typedCalls,typed_arguments:typedArguments,reused_projections:projections,mathematical_certificates:certificates,complete_parameter_cases:candidates,retained_local_models:models,exact_public_type:conclusion,substantive_findings:findings,complete_input_identity:U.pin(JSON.stringify(I,null,2)+"\n"),reused:{donor:F.donor.pin,donor_peer:F.donorPeer.pin,donor_report:F.donorReport.pin},qualification:{source_only:true,native:0,host:0,old_suite_replay:0,author_suite_replay:0,actual_source_edits:0,local_models_only:true}};
}
