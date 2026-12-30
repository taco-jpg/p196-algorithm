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


function reviewOneOneSmallBack(I){
 const F=I.files,E=I.expectations,P=e3Parser(),L=e3Linear(P),checks=[],calls=[],arguments=[],projections=[],certificates=[],quotients=[],findings=[],facts={},physicalTypes={};
 let error=null;
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=x=>typeof x==="string"&&x.length>1600?{pin:U.pin(x),preview:x.slice(0,70)+" ... "+x.slice(-70)}:x;
 function ck(group,label,a,b){const ok=same(a,b);checks.push({group,label,ok,actual:compact(a),expected:compact(b)});if(!ok)throw Error(group+": "+label);}
 function type(label,a,b){let x,y;try{x=P.key(P.parse(a));y=P.key(P.parse(b));}catch(_){x=a.replace(/\s/g,"");y=b.replace(/\s/g,"");}ck("type",label,x,y);}
 function chain(t){const out=[];for(;;){let z;try{z=X.split(t,"∧");}catch(e){if(!e.message.startsWith("Missing top-level"))throw e;out.push(X.strip(t));return out;}out.push(X.strip(z[0]));t=z[1];}}
 const atom={};
 for(const q of["d","u","r"]){atom[q.toUpperCase()]=q+" i";atom[q+"l"]="carry "+q+" i";atom[q+"n"]="carry "+q+" (i+1)";atom[q+"b"]="backCarry "+q+" L i";atom[q+"t"]="backCarry "+q+" L (i+1)";}
 function abstract(t){let z=P.parse(t);for(const[v,s]of Object.entries(atom).sort((a,b)=>b[1].length-a[1].length))z=P.rewrite(z,P.parse(s),{v}).term;return P.show(z);}
 function put(n,t,origin){facts[n]=t;return{label:n,type:t,origin};}
 const f=(fact,mult)=>mult===undefined?{fact}:{fact,mult},nat=n=>({nat:n});
 function affine(name,goal,terms){
  const r=L.certificate(P.parse(goal),terms,k=>{if(!facts[k])throw Error("Missing fact "+k);return P.parse(facts[k]);});
  ck("new-universal-affine",name,r.ok,true);certificates.push({name,goal,...r});put(name,goal,"universal affine certificate");
 }
 function quotient(name,q,sum,lo,hi,lowFact,highFact,loTerms,hiTerms){
  type(name+" column lower",facts[lowFact],"10*"+q+"≤"+sum);type(name+" column upper",facts[highFact],sum+"≤10*"+q+"+9");
  affine(name+" numerator lower",lo+"≤"+sum,loTerms);affine(name+" numerator upper",sum+"≤"+hi,hiTerms);
  const low=Math.max(0,Math.ceil((lo-9)/10)),high=Math.floor(hi/10);
  ck("new-universal-quotient",name+" ordered nonnegative interval",0<=lo&&lo<=hi,true);ck("new-universal-quotient",name+" unique integer",low,high);
  quotients.push({name,q,sum,numerator_interval:[lo,hi],quotient_interval:[low,high],source_constraints:[facts[lowFact],facts[highFact]],universal:true});
  put(name,q+"="+low,"unique integer quotient");
 }
 try{
  for(const[n,v]of Object.entries(F)){const p=U.pin(v.raw);for(const k of["bytes","sha256","git_blob"])ck("custody",n+" "+k,p[k],v.pin[k]);ck("custody",n+" whole read",v.custody.whole_read,true);}
  const src=F.source.raw,aud=F.audit.raw,S=H.signature(src,E.endpoint),A=H.signature(aud,"",true),bs=H.binders(S.header,E.endpoint);
  const md=JSON.parse(F.metadata.raw),ledger=JSON.parse(F.ledger.raw),donor=JSON.parse(F.donorPeer.raw),dr=JSON.parse(F.donorReport.raw);
  ck("scope","source exact",F.source.pin.git_blob,"da549e5a3d4ddb022d47de33ba056d8906183bc2");ck("scope","audit exact",F.audit.pin.git_blob,"85b9f96fa23b221153ba1bdc56adaae9c5ed75a3");
  ck("scope","only Foundation import",[...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]);
  ck("scope","audit selected module",[...aud.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[E.module]);
  ck("scope","source namespace",src.includes("namespace "+E.namespace+"\n")&&src.includes("end "+E.namespace+"\n"),true);
  for(const[k,s]of[["source",src],["audit",aud]]){ck("scope",k+" explicit namespaces",s.includes("open DecimalDigits FoldedDecimal DecimalZeroGap\n"),true);ck("scope",k+" no holes or fresh axioms",/\b(sorry|admit|axiom|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"")),false);}
  ck("API","full17 binder order",bs.map(b=>b.name),E.args);bs.forEach((b,n)=>{type("public "+b.name,b.type,E.types[n]);physicalTypes[b.name]=b.type;});
  type("public exact exclusion",S.result,"d i≠8");ck("API","no R lower premise",bs.some(b=>/^carry r i\s*=/.test(b.type)),false);
  ck("API","no R nongrowth premise",bs.some(b=>/^carry r L\s*=/.test(b.type)),false);
  ck("API","no S guard/palindrome/actual orbit premise",bs.some(b=>/\b(Guard|DoubleLowGuard|Palindrome|orbit)\b/.test(b.type)),false);
  ck("API","no extra next-column room",bs.some(b=>b.type.includes("i+1<L")),false);
  ck("audit","literal public domain",A.binders,S.binders);type("audit complete result",A.result,S.result);
  ck("audit","one imported example",[...aud.matchAll(/^example\b/gm)].length,1);
  const at=aud.indexOf("  exact ",aud.indexOf(A.header)+A.header.length),end=aud.indexOf("\n",at),auditWords=H.words(aud.slice(at+8,end).trim());
  ck("audit","selected endpoint",auditWords[0],E.endpoint);ck("audit","all17 operands",auditWords.slice(1),E.args);
  ck("audit","endpoint namespace opened",aud.includes("open "+E.namespace+"\n"),true);
  ck("audit","one qualified axiom query",[...aud.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[E.namespace+"."+E.endpoint]);
  ck("metadata","arity17",md.arity,17);ck("metadata","endpoint exact",md.endpoint,E.endpoint);
  ck("metadata","ledger arguments17",ledger.arguments,E.args);ck("metadata","ledger current-index interface",ledger.arity,17);
  ck("literal-reuse","only three helpers",[...src.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),E.helpers);
  ck("literal-reuse","metadata helper-name list",md.helper_names,E.helpers);
  for(const n of E.helpers)ck("literal-reuse","unchanged complete "+n,H.block(src,n),H.block(F.donorSource.raw,n));
  ck("literal-reuse","exact4700 donor",F.donorSource.pin.git_blob,"4700c958049c3935280600aa27e518f243ef116c");
  ck("literal-reuse","donor peer source",donor.source.git_blob,F.donorSource.pin.git_blob);
  ck("literal-reuse","donor report source",dr.selected_source.git_blob,F.donorSource.pin.git_blob);
  ck("literal-reuse","donor823 checks",donor.checks,823);ck("literal-reuse","donor18 findings",donor.findings,18);
  ck("literal-reuse","donor source-only",donor.decision,"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED");
  ck("literal-reuse","donor report identity",donor.report.git_blob,F.donorReport.pin.git_blob);
  const proof=src.slice(src.indexOf(S.header)+S.header.length+2,src.lastIndexOf("\nend ")).trim()+"\n";
  ck("source-proof","negative goal introduced",proof.startsWith("by\n  intro hEight\n"),true);
  physicalTypes.hEight="d i=8";
  const obtains=[...proof.matchAll(/obtain\s+⟨([\s\S]*?)⟩\s*:=\s*(column_constraints[^\n]*)/g)];
  ck("source-proof","three obtain tuples",obtains.length,3);
  for(let n=0;n<E.calls.length;n++){
   const c=E.calls[n],sig=H.signature(H.block(src,c.endpoint).replace(/^private /,""),c.endpoint),params=H.binders(sig.header,c.endpoint);let textCall,names=null;
   if(c.fields){textCall=obtains[n][2];names=obtains[n][1].replace(/\s/g,"").split(",");ck("source-projection",c.label+" exact tuple names",names,c.fields);}
   else{const m=new RegExp("have "+c.label+" := ([^\\n]+)").exec(proof);ck("source-proof",c.label+" exists",!!m,true);textCall=m[1];}
   const words=H.words(textCall),args=words.slice(1),sub={};
   ck("helper-call",c.label+" endpoint",words[0],c.endpoint);ck("helper-call",c.label+" exact operands",args,c.args);ck("helper-call",c.label+" complete arity",args.length,params.length);
   params.forEach((p,j)=>{const typ=X.subst(p.type,sub),arg=args[j];
    if(typ==="Nat → Nat")type(c.label+" row "+p.name,physicalTypes[arg],typ);
    else if(typ==="Nat")type(c.label+" index "+p.name,physicalTypes[arg],typ);
    else type(c.label+" premise "+p.name,physicalTypes[arg],typ);
    arguments.push({call:c.label,index:j+1,parameter:p.name,type:typ,argument:arg});sub[p.name]=arg;
   });
   const result=X.subst(sig.result,sub);calls.push({label:c.label,endpoint:c.endpoint,arguments:args,result});physicalTypes[c.label]=result;
   if(c.fields){const fields=chain(result);ck("source-projection",c.label+" complete nine fields",fields.length,9);
    fields.forEach((t,j)=>{physicalTypes[c.fields[j]]=t;put(c.fields[j],abstract(t),"literal helper projection");
     projections.push({call:c.label,index:j,label:c.fields[j],type:t,scalar:abstract(t)});});}
  }
  ck("helper-call","five exact calls",calls.length,5);ck("helper-call","all27 helper arguments",arguments.length,27);
  for(const[n,expected]of[["hDLow","dl=1"],["hULow","ul=1"],["hDBack","db=0"],["hBackSum","ub+rb≤1"],["hEight","D=8"]]){type("abstract premise "+n,abstract(physicalTypes[n]),expected);put(n,expected,"exact header or negated conclusion premise");}
  for(const[n,map]of[["hDUEq","hDU"],["hUREq","hUR"]]){
   const eq=P.parse(physicalTypes[map]),r=P.rewrite(P.parse(physicalTypes[n]),eq.a,eq.b);
   ck("source-proof",n+" one SAME-map rewrite",r.hits,1);ck("source-proof",n+" rewrite present",proof.includes("rw ["+map+"] at "+n),true);
   put(n,abstract(P.show(r.term)),"literal nongrowing balance after exact local map");
  }
  type("D/U balance",facts.hDUEq,"U+10*(dn+db)=2*D+dl+dt");
  type("U/R balance",facts.hUREq,"R+10*(un+ub)=2*U+ul+ut");
  const indexGoals=["i≤L","i+1≤L"];
  for(const t of indexGoals){
   const z=P.sub(P.parse(t),{L:P.parse("i+1+roomSlack")}),r=L.relation(z);
   ck("room",t,Object.values(r.vector).every(v=>v>=0),true);
   certificates.push({name:t,kind:"symbolic-room",substitution:"L=i+1+roomSlack; arbitrary Nat i,roomSlack",goal:t,normalized:r});
  }
  quotient("hDNextLow","dn","D+dl",9,9,"hDLowMin","hDLowMax",
   [f("hEight"),f("hDLow")],[f("hEight",-1),f("hDLow",-1)]);
  affine("hUValue","U=17+dt",[f("hDUEq"),f("hDNextLow",-10),f("hDBack",-10),f("hEight",2),f("hDLow")]);
  affine("hULower","17≤U",[f("hUValue"),nat("dt")]);
  affine("hUUpper","U≤18",[f("hUValue",-1),f("hDNextBackBound")]);
  quotient("hUBack","ub","U+ut",17,19,"hUBackMin","hUBackMax",
   [f("hULower"),nat("ut")],[f("hUUpper"),f("hUNextBackBound")]);
  quotient("hUNextLow","un","U+ul",18,19,"hULowMin","hULowMax",
   [f("hULower"),f("hULow")],[f("hUUpper"),f("hULow",-1)]);
  affine("hRBackUpper","rb≤0",[f("hBackSum"),f("hUBack")]);
  type("R reflected zero upper",facts.hRBackUpper,"rb≤0");put("hRBack","rb=0","Nat nonnegative plus upper0");
  certificates.push({name:"hRBack",kind:"Nat-zero",premise:facts.hRBackUpper,goal:"rb=0"});
  affine("hRBalance","R+20=2*U+1+ut",[f("hUREq"),f("hUNextLow",-10),f("hUBack",-10),f("hULow")]);
  affine("hRLarge","15≤R",[f("hRBalance"),f("hULower",2),nat("ut")]);
  affine("hRSmall","R≤9",[f("hRBackMax"),f("hRBack",-10),nat("rt")]);
  affine("contradiction","0<0",[f("hRLarge"),f("hRSmall"),{constant:5}]);
  const expectedGoals=[
   ["hDNextLow","carry d (i+1)=0"],["hUValue","u i=17+backCarry d L (i+1)"],
   ["hUBack","backCarry u L i=1"],["hUNextLow","carry u (i+1)=1"],
   ["hRBack","backCarry r L i=0"],["hRLarge","15≤r i"]];
  let cursor=0;
  expectedGoals.forEach(([n,t])=>{const exact="have "+n+" : "+t+" := by omega",at=proof.indexOf(exact,cursor);
   ck("source-goal",n+" exact typed goal and order",at>=cursor,true);cursor=at+exact.length;type(n+" independent proof",abstract(t),facts[n]);});
  ck("source-proof","all six typed local arithmetic goals",[...proof.matchAll(/\bhave \w+ :(?!\=)/g)].length,6);
  ck("source-proof","final contradiction step",proof.trimEnd().endsWith("\n  omega"),true);
  ck("source-proof","no hidden local assumption",/\b(by_cases|classical|assume|sorry|admit|clear|revert)\b/.test(proof),false);
  ck("source-proof","only hEight intro",[...proof.matchAll(/\bintro ([^\n]+)/g)].map(m=>m[1]),["hEight"]);
  const used=certificates.flatMap(c=>(c.terms||[]).filter(t=>t.fact).map(t=>t.fact));
  ck("free-R","no R lower-field use in fresh mathematics",used.some(s=>/^hR(?:Low|NextLow)/.test(s)),false);
  ck("free-after","no next reflectedD equality introduced",Object.values(facts).some(t=>/^\s*dt\s*=/.test(t)),false);
  ck("free-after","no next reflectedU equality introduced",Object.values(facts).some(t=>/^\s*ut\s*=/.test(t)),false);
  ck("free-after","no next reflectedR equality introduced",Object.values(facts).some(t=>/^\s*rt\s*=/.test(t)),false);
  const history=JSON.parse(F.authorHistory.raw),ae=JSON.parse(F.authorExecution.raw),ar=JSON.parse(F.authorReport.raw);
  ck("history","author source corrections0",history.candidate_source_changes,0);ck("history","author audit corrections0",history.candidate_audit_changes,0);
  ck("history","both author parser failures preserved",history.author_checker_failures.length,2);
  ck("history","unused preparation explicitly unexecuted",history.preparation.issue.includes("never executed"),true);
  ck("history","author76/4",[ar.checks,ar.findings],[76,4]);
  ck("history","two author reports exact",ae.whole_author_reports_identical,true);ck("history","two builds exact",ae.whole_build_outputs_identical,true);
  findings.push(
   "The full17 interface preserves exactly d/u/r,L/i, three admissibilities, current room, two nongrowth clocks, two local maps, lowerD/Uone, reflectedDzero and the reflectedU/R sum<=1.",
   "No R lower carry, R nongrowth clock, previous/current S guard, palindrome or actual-orbit premise is present.",
   "The current room i<L includes i=0 and i=L-1. No stricter following-column room is required.",
   "All17 imported-audit arguments and the qualified axiom query match the complete source statement and namespace.",
   "Three private helpers are literal selected4700 copies covered by823/18. The metadata helper_names list is exact; its donor prose says four despite the source containing three. This wording discrepancy changes no proof or interface.",
   "Five helper calls,27 dependent arguments and27 complete tuple projections are checked without rerunning the reused helper proofs.",
   "Under the temporary D=8 equality, lowerD1 gives following lowerD0. The first SAME nongrowing map gives U=17+reflectedD_after.",
   "The free reflectedD_after bit bounds U to17..18. The U quotient equations force current reflectedU1 and following lowerU1.",
   "The stated reflected sum then forces reflectedR0. The second SAME map gives R+20=2U+1+reflectedU_after, hence R>=15.",
   "The reflectedRzero column gives R<=9, independently of every lowerR field. Exact universal affine and integer quotient certificates close the contradiction.",
   "Following reflectedD/U/R remain arbitrary natural bits throughout the needed argument; no optional port, S guard or actual caller is silently chosen.",
   "The two author parser-only corrections and unused saved-input preparation remain explicit. No source/audit correction, author/old-suite replay, native elaboration, accepted object or actual24 edit is claimed."
  );
 }catch(e){error={message:e.message,stack:e.stack};}
 return{
  schema:"p196-one-one-small-back-independent-report-v1",decision:error?"FAIL_INDEPENDENT_REVIEW":"PASS_SOURCE_ONLY_UNCOMPILED",
  reviewer:"verification_route",checks:checks.length,findings:findings.length,source:F.source.pin,audit:F.audit.pin,
  full_arity:17,helper_calls:calls.length,helper_arguments:arguments.length,projection_fields:projections.length,
  new_universal_affine_certificates:certificates.filter(c=>c.target).length,new_universal_quotient_certificates:quotients.length,
  new_symbolic_room_certificates:certificates.filter(c=>c.kind==="symbolic-room").length,
  check_records:checks,typed_calls:calls,arguments,projections,certificates,quotients,derived_scalar_facts:facts,
  substantive_findings:findings,error,
  reused:{source:F.donorSource.pin,peer:F.donorPeer.pin,report:F.donorReport.pin,replayed:false},
  activity:{source_edits:0,audit_edits:0,old_suites:0,author_math_replays:0,helper_proof_replays:0,native:0,host:0,activation:false,actual24_edits:0}
 };
}
