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


function reviewElevenFourPreviousTen(I){
 const F=I.files,E=I.expectations,P=e3Parser(),L=e3Linear(P),checks=[],calls=[],arguments=[],projections=[],certificates=[],quotients=[],contexts=[],findings=[];
 let error=null;
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=v=>typeof v==="string"&&v.length>1600?{pin:U.pin(v),preview:v.slice(0,70)+" ... "+v.slice(-70)}:v;
 function ck(group,label,a,b){const ok=equal(a,b);checks.push({group,label,ok,actual:compact(a),expected:compact(b)});if(!ok)throw Error(group+": "+label);}
 function type(label,a,b){let x,y;try{x=P.key(P.parse(a));y=P.key(P.parse(b));}catch(_){x=a.replace(/\s/g,"");y=b.replace(/\s/g,"");}ck("type",label,x,y);}
 function chain(t){const out=[];for(;;){let z;try{z=X.split(t,"∧");}catch(e){if(!e.message.startsWith("Missing top-level"))throw e;out.push(X.strip(t));return out;}out.push(X.strip(z[0]));t=z[1];}}
 function Context(target,index,source,audit){
  this.target=target;this.index=index;this.name=target.name;this.facts={};this.physicalTypes={};
  this.sig=H.signature(source,target.name);const b=H.block(source,target.name);this.proof=b.slice(b.indexOf(this.sig.header)+this.sig.header.length+2).trim()+"\n";
  this.audit=H.signature(audit,"",true);this.auditRaw=audit;this.derivations=[];
 }
 Context.prototype.abstract=function(t){let a=P.parse(t);for(const[v,s]of Object.entries(this.target.physical).sort((x,y)=>y[1].length-x[1].length))a=P.rewrite(a,P.parse(s),{v}).term;return P.show(a);};
 Context.prototype.add=function(n,t,origin){this.facts[n]=t;this.derivations.push({name:n,type:t,origin});};
 Context.prototype.lin=function(n,t,terms){
  const c=L.certificate(P.parse(t),terms,k=>{if(!this.facts[k])throw Error(this.name+" unknown fact "+k);return P.parse(this.facts[k]);});
  ck("new-universal-affine",this.name+" / "+n,c.ok,true);certificates.push({scope:this.name,name:n,goal:t,...c});this.add(n,t,"exact affine certificate");
 };
 Context.prototype.quot=function(n,q,sum,lo,hi,colLo,colHi,loTerms,hiTerms){
  type(this.name+" "+n+" column lower",this.facts[colLo],"10*"+q+"≤"+sum);
  type(this.name+" "+n+" column upper",this.facts[colHi],sum+"≤10*"+q+"+9");
  this.lin(n+" interval lower",lo+"≤"+sum,loTerms);this.lin(n+" interval upper",sum+"≤"+hi,hiTerms);
  const a=Math.max(0,Math.ceil((lo-9)/10)),b=Math.floor(hi/10);
  ck("new-universal-quotient",this.name+" "+n+" valid interval",lo>=0&&lo<=hi,true);
  ck("new-universal-quotient",this.name+" "+n+" unique quotient",a,b);
  quotients.push({scope:this.name,name:n,q,numerator:sum,proved_bounds:[lo,hi],integer_quotient_bounds:[a,b],source_intervals:[this.facts[colLo],this.facts[colHi]],universal:true});
  this.add(n,q+"="+a,"unique integer quotient");
 };
 Context.prototype.room=function(label,t){
  const n=this.index===0?1:2,term=P.sub(P.parse(t),{i:P.parse("roomIndex+"+n),L:P.parse("roomIndex+"+(n+1)+"+roomSlack")}),r=L.relation(term,"symbolic");
  const valid=r.kind==="eq"?Object.values(r.vector).every(x=>x===0):Object.values(r.vector).every(x=>x>=0);
  ck("symbolic-room",this.name+" "+label,valid,true);
  certificates.push({scope:this.name,name:label,kind:"symbolic-index",goal:t,substitution:"i=roomIndex+"+n+", L=roomIndex+"+(n+1)+"+roomSlack; arbitrary Nat roomIndex,roomSlack",normalized:r});
 };
 Context.prototype.local=function(n,t){const snippet="have "+n+" : "+t+" := by omega";ck("source-goal",this.name+" "+n,this.proof.includes(snippet),true);type(this.name+" derived "+n,this.abstract(t),this.facts[n]);};
 const fact=(f,m)=>m===undefined?{fact:f}:{fact:f,mult:m},nat=n=>({nat:n});
 try{
  for(const[n,v]of Object.entries(F)){const p=U.pin(v.raw);for(const k of["bytes","sha256","git_blob"])ck("custody",n+" "+k,p[k],v.pin[k]);ck("custody",n+" whole read",v.custody.whole_read,true);}
  const src=F.source.raw,aud=F.audit.raw,md=JSON.parse(F.metadata.raw),ledger=JSON.parse(F.ledger.raw),donor=JSON.parse(F.donorPeer.raw),dr=JSON.parse(F.donorReport.raw);
  ck("scope","exact source",F.source.pin.git_blob,"abdb0117ff468e9b304f48c376273baa4346410c");ck("scope","exact audit",F.audit.pin.git_blob,"5fcbc854686ffded3f97e35b7db441c6ebfb7bcc");
  ck("scope","Foundation-only source",[...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]);
  ck("scope","selected source module audit",[...aud.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[E.module]);
  ck("scope","exact public names",[...src.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),E.targets.map(t=>t.name));
  ck("scope","exact source namespace",src.includes("namespace "+E.namespace+"\n")&&src.includes("end "+E.namespace+"\n"),true);
  for(const[n,t]of[["source",src],["audit",aud]]){ck("scope",n+" explicit namespaces",t.includes("open DecimalDigits FoldedDecimal DecimalZeroGap\n"),true);ck("scope",n+" no holes/fresh axioms",/\b(sorry|admit|axiom|unsafe)\b/.test(t.replace(/\/-[\s\S]*?-\//g,"")),false);}
  ck("helpers","four literal private names",[...src.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),E.helpers);ck("helpers","metadata names",md.helpers,E.helpers);
  for(const n of E.helpers)ck("helpers",n+" complete literal donor",H.block(src,n),H.block(F.donorSource.raw,n));
  ck("helpers","selected4700 donor",F.donorSource.pin.git_blob,"4700c958049c3935280600aa27e518f243ef116c");
  ck("helpers","823 peer source",donor.source.git_blob,F.donorSource.pin.git_blob);ck("helpers","823 report source",dr.selected_source.git_blob,F.donorSource.pin.git_blob);
  ck("helpers","donor count",[donor.checks,donor.findings],[823,18]);ck("helpers","donor report locator",donor.report.git_blob,F.donorReport.pin.git_blob);
  ck("metadata","public arities",[...md.endpoints.map(x=>x.arity)], [21,13]);ck("ledger","public arities",ledger.public_arities,[21,13]);
  const examples=[...aud.matchAll(/^example\b/gm)];ck("audit","two examples",examples.length,2);
  ck("audit","two qualified axiom queries",[...aud.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),E.targets.map(t=>E.namespace+"."+t.name));
  ck("audit","exact source namespace open",aud.includes("open "+E.namespace+"\n"),true);
  const rewrites={step:["i-1+1","i"],before:["i-2+1","i-1"],prevprev:["i-1-1","i-2"]};
  for(let ti=0;ti<E.targets.length;ti++){
   const target=E.targets[ti],at=examples[ti].index,next=ti+1<examples.length?examples[ti+1].index:aud.length,C=new Context(target,ti,src,aud.slice(at,next));
   const params=H.binders(C.sig.header,target.name);ck("API",target.name+" full arguments",params.map(p=>p.name),target.args);
   params.forEach((p,n)=>{type(target.name+" public "+p.name,p.type,target.types[n]);C.physicalTypes[p.name]=p.type;});
   ck("API",target.name+" full arity",params.length,target.arity);
   ck("API",target.name+" no guard/palindrome premise",params.some(p=>/\b(Guard|DoubleLowGuard|Palindrome|orbit)\b/.test(p.type)),false);
   ck("audit",target.name+" literal domain",C.audit.binders,C.sig.binders);type(target.name+" full imported result",C.audit.result,C.sig.result);
   const ae=/^\s*exact ([^\n]+)/m.exec(C.auditRaw.slice(C.auditRaw.indexOf(C.audit.header)+C.audit.header.length+2)),aw=H.words(ae[1]);
   ck("audit",target.name+" exact endpoint",aw[0],target.name);ck("audit",target.name+" all operands",aw.slice(1),target.args);
   C.room("predecessor successor","i-1+1=i");
   if(ti===1){C.room("earlier successor","i-2+1=i-1");C.room("previous predecessor","i-1-1=i-2");}
   for(const[label,endpoint,expectedArgs,indexRewrites]of target.calls){
    const m=new RegExp("have "+label+" := ([^\\n]+)").exec(C.proof);ck("call",target.name+" "+label+" exists",!!m,true);
    const words=H.words(m[1]),actual=words.slice(1),sig=H.signature(H.block(src,endpoint).replace(/^private /,""),endpoint),ps=H.binders(sig.header,endpoint),sub={};
    ck("call",label+" endpoint",words[0],endpoint);ck("call",label+" exact arguments",actual,expectedArgs);ck("call",label+" full arity",actual.length,ps.length);
    ps.forEach((p,j)=>{const t=X.subst(p.type,sub),arg=actual[j];let actualType;
     if(arg==="(by omega)")C.room(label+" "+p.name,t);
     else{const pp=/^([A-Za-z][A-Za-z0-9_]*)(\.[12])+$/.exec(arg);actualType=pp?X.project(C.physicalTypes[pp[1]],arg.split(".").slice(1).map(Number)):C.physicalTypes[arg];if(actualType===undefined&&t==="Nat"){const isNat=z=>z.n!==undefined||(z.v&&C.physicalTypes[z.v]==="Nat")||(z.op&&["+","-","*"].includes(z.op)&&isNat(z.a)&&isNat(z.b));ck("call-Nat-expression",label+" "+p.name,isNat(P.parse(arg)),true);actualType="Nat";}type(label+" argument "+p.name,actualType,t);}
     arguments.push({scope:target.name,call:label,index:j+1,parameter:p.name,type:t,argument:arg});sub[p.name]=arg;
    });
    let result=X.subst(sig.result,sub);
    for(const index of indexRewrites){const [from,to]=rewrites[index],r=P.rewrite(P.parse(result),P.parse(from),P.parse(to));ck("source-index",label+" "+index+" hits",r.hits>0,true);result=P.show(r.term);}
    C.physicalTypes[label]=result;calls.push({scope:target.name,label,endpoint,arguments:actual,result,indexRewrites});
    if(endpoint==="column_constraints"){const fs=chain(result);ck("projections",label+" nine complete fields",fs.length,9);fs.forEach((t,j)=>{C.add(label+"_"+j,C.abstract(t),"literal helper field");projections.push({scope:target.name,call:label,index:j,type:t,scalar:C.abstract(t)});});}
   }
   contexts.push(C);
  }
  ck("calls","fourteen helper calls",calls.length,14);ck("calls","all75 dependent arguments",arguments.length,75);ck("projections","all90 fields",projections.length,90);
  const A=contexts[0],B=contexts[1];
  ck("source-index","first exact rewrite list",A.proof.includes("rw [hStep] at hDP hUP hRP hDU hUR hRQ"),true);
  ck("source-index","second earlier rewrite list",B.proof.includes("rw [hBeforeStep] at hQB hSB"),true);
  ck("source-index","second previous rewrite list",B.proof.includes("rw [hStep] at hQP hSP"),true);
  ck("source-index","growing exact rewrite order",B.proof.includes("rw [hStep,hPrevPrev,hMap] at hGrow"),true);
  ck("source-indices","first explicit step",A.proof.includes("have hStep : i-1+1=i := by omega"),true);
  for(const[n,t]of[["hStep","i-1+1=i"],["hBeforeStep","i-2+1=i-1"],["hPrevPrev","i-1-1=i-2"]])ck("source-indices","second "+n,B.proof.includes("have "+n+" : "+t+" := by omega"),true);
  const preLow=chain(A.physicalTypes.hPreviousLow);
  ck("source-projection","three previous lower fields",preLow.length,3);ck("source-projection","exact named lower destructure",A.proof.includes("obtain ⟨hDLow,hULow,hRLow⟩ := hPreviousLow"),true);
  for(let j=0;j<3;j++){const n=["hDLow","hULow","hRLow"][j];A.physicalTypes[n]=preLow[j];type(n+" exact lower",A.abstract(preLow[j]),["dlp=0","ulp=0","rlp=1"][j]);A.add(n,A.abstract(preLow[j]),"public conjunction projection");}
  for(const[n,t]of[["hDPrevious","Dp=11"],["hDCurrent","D=4"],["hUBack","ub=0"],["hRCurrent","R=18"]]){type("first "+n,A.abstract(A.physicalTypes[n]),t);A.add(n,t,"public premise");}
  for(const[n,map]of[["hDU","hDUP"],["hUR","hURP"],["hRQ","hRQP"]]){
   const e=P.parse(A.physicalTypes[map]),r=P.rewrite(P.parse(A.physicalTypes[n]),e.a,e.b);ck("map",n+" SAME local substitution",r.hits,1);ck("source-proof",n+" map rewrite",A.proof.includes("rw ["+map+"] at "+n),true);A.add(n,A.abstract(P.show(r.term)),"literal mapped balance");
  }
  for(const[n,t]of[["hQBefore","QB=17"],["hQPrevious","QP=10"],["hSBefore","SB=11"],["hSCurrent","SC=9"]]){type("second "+n,B.abstract(B.physicalTypes[n]),t);B.add(n,t,"public premise");}
  {const e=P.parse(B.physicalTypes.hMap),r=P.rewrite(P.parse(B.physicalTypes.hGrow),e.a,e.b);ck("map","growing SAME map substitution",r.hits,1);B.add("hGrow",B.abstract(P.show(r.term)),"literal mapped growing balance");}
  type("DU previous equation",A.facts.hDU,"Up+10*(dl+dbp)=2*Dp+dlp+db");
  type("UR previous equation",A.facts.hUR,"Rp+10*(ul+ubp)=2*Up+ulp+ub");
  type("RQ previous equation",A.facts.hRQ,"Qp+10*(rl+rbp)=2*Rp+rlp+rb");
  type("QS previous growing equation",B.facts.hGrow,"SP+10*(qlc+qbb)=QP+QB+qlp+qbp");

  A.quot("hDLowCurrent","dl","Dp+dlp",11,11,"hDP_5","hDP_6",
    [fact("hDPrevious"),fact("hDLow")],[fact("hDPrevious",-1),fact("hDLow",-1)]);
  A.quot("hDBackPrevious","dbp","Dp+db",11,12,"hDP_7","hDP_8",
    [fact("hDPrevious"),nat("db")],[fact("hDPrevious",-1),fact("hDP_4")]);
  A.quot("hDBackCurrent","db","D+dt",4,5,"hDC_7","hDC_8",
    [fact("hDCurrent"),nat("dt")],[fact("hDCurrent",-1),fact("hDC_4")]);
  A.lin("hUPrevious","Up=2",[fact("hDU"),fact("hDPrevious",2),fact("hDLow"),
    fact("hDBackCurrent"),fact("hDLowCurrent",-10),fact("hDBackPrevious",-10)]);
  A.quot("hULowCurrent","ul","Up+ulp",2,2,"hUP_5","hUP_6",
    [fact("hUPrevious"),fact("hULow")],[fact("hUPrevious",-1),fact("hULow",-1)]);
  A.quot("hUBackPrevious","ubp","Up+ub",2,2,"hUP_7","hUP_8",
    [fact("hUPrevious"),fact("hUBack")],[fact("hUPrevious",-1),fact("hUBack",-1)]);
  A.lin("hRPrevious","Rp=4",[fact("hUR"),fact("hUPrevious",2),fact("hULow"),fact("hUBack"),
    fact("hULowCurrent",-10),fact("hUBackPrevious",-10)]);
  A.quot("hRLowCurrent","rl","Rp+rlp",5,5,"hRP_5","hRP_6",
    [fact("hRPrevious"),fact("hRLow")],[fact("hRPrevious",-1),fact("hRLow",-1)]);
  A.quot("hRBackPrevious","rbp","Rp+rb",4,5,"hRP_7","hRP_8",
    [fact("hRPrevious"),nat("rb")],[fact("hRPrevious",-1),fact("hRP_4")]);
  A.quot("hRBackCurrent","rb","R+rt",18,19,"hRC_7","hRC_8",
    [fact("hRCurrent"),nat("rt")],[fact("hRCurrent",-1),fact("hRC_4")]);
  A.lin("hQPrevious","Qp=10",[fact("hRQ"),fact("hRPrevious",2),fact("hRLow"),fact("hRBackCurrent"),
    fact("hRLowCurrent",-10),fact("hRBackPrevious",-10)]);
  for(const[n,t]of[
    ["hDLowCurrent","carry d i=1"],["hDBackPrevious","backCarry d L (i-1)=1"],
    ["hDBackCurrent","backCarry d L i=0"],["hUPrevious","u (i-1)=2"],
    ["hULowCurrent","carry u i=0"],["hUBackPrevious","backCarry u L (i-1)=0"],
    ["hRPrevious","r (i-1)=4"],["hRLowCurrent","carry r i=0"],
    ["hRBackPrevious","backCarry r L (i-1)=0"],["hRBackCurrent","backCarry r L i=1"],
    ["hQPrevious","q (i-1)=10"]])A.local(n,t);

  B.quot("hQLowPrevious","qlp","QB+qlb",17,18,"hQB_5","hQB_6",
    [fact("hQBefore"),nat("qlb")],[fact("hQBefore",-1),fact("hQB_1")]);
  B.quot("hQLowCurrent","qlc","QP+qlp",11,11,"hQP_5","hQP_6",
    [fact("hQPrevious"),fact("hQLowPrevious")],[fact("hQPrevious",-1),fact("hQLowPrevious",-1)]);
  B.quot("hQBackBefore","qbb","QB+qbp",17,18,"hQB_7","hQB_8",
    [fact("hQBefore"),nat("qbp")],[fact("hQBefore",-1),fact("hQB_4")]);
  B.quot("hQBackPrevious","qbp","QP+qbc",10,11,"hQP_7","hQP_8",
    [fact("hQPrevious"),nat("qbc")],[fact("hQPrevious",-1),fact("hQP_4")]);
  B.lin("hSPrevious","SP=9",[fact("hGrow"),fact("hQPrevious"),fact("hQBefore"),
    fact("hQLowPrevious"),fact("hQBackPrevious"),fact("hQLowCurrent",-10),fact("hQBackBefore",-10)]);
  B.quot("hSLowPrevious","slp","SB+slb",11,12,"hSB_5","hSB_6",
    [fact("hSBefore"),nat("slb")],[fact("hSBefore",-1),fact("hSB_1")]);
  B.quot("hSLowCurrent","slc","SP+slp",10,10,"hSP_5","hSP_6",
    [fact("hSPrevious"),fact("hSLowPrevious")],[fact("hSPrevious",-1),fact("hSLowPrevious",-1)]);
  B.quot("hSLowNext","sln","SC+slc",10,10,"hSC_5","hSC_6",
    [fact("hSCurrent"),fact("hSLowCurrent")],[fact("hSCurrent",-1),fact("hSLowCurrent",-1)]);
  for(const[n,t]of[
    ["hQLowPrevious","carry q (i-1)=1"],["hQLowCurrent","carry q i=1"],
    ["hQBackBefore","backCarry q L (i-2)=1"],["hQBackPrevious","backCarry q L (i-1)=1"],
    ["hSPrevious","s (i-1)=9"],["hSLowPrevious","carry s (i-1)=1"],
    ["hSLowCurrent","carry s i=1"],["hSLowNext","carry s (i+1)=1"]])B.local(n,t);

  for(const C of contexts){
   const values=chain(C.sig.result);ck("conclusion",C.name+" number of fields",values.length,C.target.outputFacts.length);
   values.forEach((v,j)=>type(C.name+" result field "+(j+1),C.abstract(v),C.facts[C.target.outputFacts[j]]));
   const tuple=/exact ⟨([\s\S]*?)⟩\s*$/.exec(C.proof);
   ck("conclusion",C.name+" terminal tuple exists",!!tuple,true);
   ck("conclusion",C.name+" exact proof projections",tuple[1].replace(/\s/g,"").split(","),C.target.outputFacts);
   const typed=[...C.proof.matchAll(/\bhave (\w+) :(?!=)/g)].map(x=>x[1]);
   const expected=C.index===0?["hStep","hDLowCurrent","hDBackPrevious","hDBackCurrent","hUPrevious","hULowCurrent","hUBackPrevious","hRPrevious","hRLowCurrent","hRBackPrevious","hRBackCurrent","hQPrevious"]:["hStep","hBeforeStep","hPrevPrev","hQLowPrevious","hQLowCurrent","hQBackBefore","hQBackPrevious","hSPrevious","hSLowPrevious","hSLowCurrent","hSLowNext"];
   ck("coverage",C.name+" every source arithmetic goal",typed,expected);
   ck("coverage",C.name+" no unaccounted branching",/\b(rcases|by_cases|by_contra|native_decide|decide|simp_all)\b/.test(C.proof),false);
   ck("coverage",C.name+" local proof omega count",[...C.proof.matchAll(/\bomega\b/g)].length,typed.length+C.target.calls.reduce((z,c)=>z+c[2].filter(a=>a==="(by omega)").length,0));
  }
  ck("certificate-total","fifteen unbounded quotient proofs",quotients.length,15);
  ck("certificate-total","thirty-four exact affine certificates",certificates.filter(c=>c.kind!=="symbolic-index").length,34);
  const firstResult=A.abstract(A.sig.result),secondResult=B.abstract(B.sig.result);
  ck("free-ports","first following reflected bits remain absent",/\b(dt|rt)\b/.test(firstResult),false);
  ck("free-ports","second following reflected bits remain absent",/\b(qbc|sbb|sbp|sbc|sbn)\b/.test(secondResult),false);
  ck("API","first no Q admissibility",A.target.types.some(t=>t==="Admissible L q"),false);
  ck("API","second exact room only",B.target.types.filter(t=>/≤i|i<L/.test(t)),["2≤i ∧ i<L"]);
  ck("API","neither endpoint assumes any following coefficient",E.targets.some(t=>t.types.some(x=>/\b[durqs]\s*\(i\+1\)/.test(x))),false);
  const ar=JSON.parse(F.authorReport.raw),ae=JSON.parse(F.authorExecution.raw),as=JSON.parse(F.authorScalarReport.raw),ds=JSON.parse(F.dependencyStatus.raw);
  ck("passive-author-binding","121/6",[ar.checks,ar.findings],[121,6]);
  ck("passive-author-binding","new author's38/1954",[as.universal_implications,as.derived_integer_inequalities],[38,1954]);
  ck("passive-author-binding","author source",ar.source.git_blob,F.source.pin.git_blob);
  ck("passive-author-binding","author audit",ar.audit.git_blob,F.audit.pin.git_blob);
  ck("passive-author-binding","scalar source",as.source.git_blob,F.source.pin.git_blob);
  ck("passive-author-binding","source/audit/checker zero corrections",[ae.source_corrections,ae.audit_corrections,ae.checker_corrections],[0,0,0]);
  ck("passive-author-binding","two claimed whole constructions/reports",[ae.builds,ae.whole_build_outputs_identical,ae.author_reports,ae.whole_author_reports_identical,ae.scalar_reports,ae.whole_scalar_reports_identical],[2,true,2,true,2,true]);
  ck("scope","author native/old-suite0",[ae.native,ae.old_suite_replay],[0,0]);
  ck("scope","dependency historical pending preserved",ds.generic_peer,"PENDING");
  ck("scope","selected status",md.status,"SOURCE_ONLY_UNCOMPILED");
  ck("scope","first intended at19 rows",ledger.first_at19.rows,"SAME dd/uu/rr/qq");
  ck("scope","second intended coefficients",ledger.second_at19.coefficients,"qq17=17,qq18=10 from first theorem,ss17=11,ss19=9");
  ck("scope","actual join absent",ledger.actual_chain_mutated,false);
  findings.push(
   "Exact immutable source/audit and all thirteen complete review inputs match their recorded byte, SHA256 and Git identities.",
   "Both public domains and complete imported-audit results retain all21/13 parameters and all34 applied operands in order, with two fully qualified axiom queries.",
   "Source and audit open DecimalDigits, FoldedDecimal and DecimalZeroGap. The import path P196.Direct196Nongrowth and declared Direct196Nongrowth namespace are bound explicitly.",
   "Four complete private helpers are literal copies of selected4700 covered by the existing823/18 peer; those proofs and prior suites were not rerun.",
   "Every one of fourteen new helper applications is instantiated dependently:75 arguments and90 complete column-constraint fields are recorded.",
   "All predecessor rewrites and every room obligation are established symbolically for arbitrary natural indices under precisely the displayed room; no stronger width is used.",
   "At the previous column, D11 and lowerD0 force lowerDcurrent1/reflectedDprevious1; currentD4 forces reflectedDcurrent0.",
   "The same DU map gives previousU2, then previousU lower0 and currentU reflected0 force previousU reflected0 and currentU lower0.",
   "The same UR map gives previousR4. CurrentR18 forces currentR reflected1, and the same RQ map then gives previousQ10.",
   "The full21 result preserves all ten returned identities and does not require admissibility of Q, a palindrome guard, or a following coefficient.",
   "The full13 growing equation is evaluated at i-1 using Q(i-2)=17 and Q(i-1)=10; its exact four incoming carries give S(i-1)=9.",
   "S(i-2)=11 first gives lowerS(i-1)=1. The derived S(i-1)=9 and stipulated S(i)=9 propagate lowerS(i)=lowerS(i+1)=1.",
   "All nineteen fresh source arithmetic goals are covered by34 exact affine combinations and15 universal integer-quotient arguments; no bounded enumeration or author scalar replay was used.",
   "The first result leaves future D/R reflected bits unassigned. The second leaves the later Q reflected bit and S reflected bits unassigned.",
   "The intended application at i19 yields U18/R18/Q18=2/4/10 and S18=9 with lowerS18/19/20=1. This review supplies no actual24 application or new actual caller.",
   "This is independent mathematical/API/source review only. No Lean compilation, object, native admission, runtime, session, registry or actual-source change is asserted."
  );
 }catch(e){error={name:e.name,message:e.message,stack:String(e.stack||"")};}
 const failures=checks.filter(c=>!c.ok);
 return{
  schema:"p196-eleven-four-previous-ten-independent-review-v1",
  reviewer:"verification_route / original387; no active Serotine session",
  decision:error||failures.length?"FAIL_REVIEW_CHECKER":"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",
  source:F.source.pin,audit:F.audit.pin,checks:checks.length,findings:findings.length,error,
  counters:{public_arities:[21,13],audit_arguments:34,helper_calls:calls.length,helper_arguments:arguments.length,
   projections:projections.length,universal_affine_certificates:certificates.filter(c=>c.kind!=="symbolic-index").length,
   universal_quotient_certificates:quotients.length,symbolic_room_certificates:certificates.filter(c=>c.kind==="symbolic-index").length},
  check_results:checks,typed_calls:calls,typed_arguments:arguments,projection_records:projections,
  fresh_affine_and_room_certificates:certificates,fresh_quotient_certificates:quotients,
  contexts:contexts.map(C=>({endpoint:C.name,physical_types:C.physicalTypes,scalar_facts:C.facts,derivations:C.derivations})),
  finding_results:findings,
  reused_authorities:{selected4700:F.donorSource.pin,peer823:F.donorPeer.pin,report823:F.donorReport.pin,
    author_reproduction:F.repro.pin,author_report:F.authorReport.pin,author_scalar_report:F.authorScalarReport.pin},
  scope:{source_only:true,native:0,host:0,source_edits:0,audit_edits:0,old_suite_replay:0,helper_reproof:0,
    author_checker_replay:0,author_scalar_replay:0,enumeration:0,actual24_claim:0}
 };
}
