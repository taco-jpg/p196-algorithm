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



function reviewNineOneOneCorridor(I){
 const F=I.files,E=I.expectations,P=e3Parser(),L=e3Linear(P);
 const checks=[],calls=[],arguments=[],projections=[],certificates=[],quotients=[],logical=[],branches=[],goals=[],findings=[];
 const physicalTypes={};let facts={},scope="common",error=null;
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const compact=x=>typeof x==="string"&&x.length>1500?{pin:U.pin(x),preview:x.slice(0,60)+" ... "+x.slice(-60)}:x;
 function ck(group,label,actual,expected){const ok=same(actual,expected);checks.push({group,label,ok,actual:compact(actual),expected:compact(expected)});if(!ok)throw Error(group+": "+label);}
 function type(label,a,b){let x,y;try{x=P.key(P.parse(a));y=P.key(P.parse(b));}catch(_){x=a.replace(/\s/g,"");y=b.replace(/\s/g,"");}ck("type",label,x,y);}
 const atoms={Q:"q i"};
 for(const q of ["d","u","r"]){atoms[q.toUpperCase()]=q+" i";atoms[q+"l"]="carry "+q+" i";atoms[q+"n"]="carry "+q+" (i+1)";atoms[q+"b"]="backCarry "+q+" L i";atoms[q+"t"]="backCarry "+q+" L (i+1)";}
 function abstract(t){let z=P.parse(t);for(const[v,s]of Object.entries(atoms).sort((a,b)=>b[1].length-a[1].length))z=P.rewrite(z,P.parse(s),{v}).term;return P.show(z);}
 const f=(fact,mult)=>mult===undefined?{fact}:{fact,mult},nat=x=>({nat:x});
 function put(name,t,origin){facts[name]=t;return{scope,name,type:t,origin};}
 function affine(name,goal,terms){
  const r=L.certificate(P.parse(goal),terms,k=>{if(!facts[k])throw Error("Missing fact "+scope+":"+k);return P.parse(facts[k]);});
  ck("new-affine",scope+":"+name,r.ok,true);certificates.push({scope,name,goal,...r});put(name,goal,"exact signed affine certificate");
 }
 function quotient(name,q,sum,lo,hi,lowFact,highFact,loTerms,hiTerms){
  type(scope+":"+name+" lower column",facts[lowFact],"10*"+q+"≤"+sum);
  type(scope+":"+name+" upper column",facts[highFact],sum+"≤10*"+q+"+9");
  affine(name+"LowerNumerator",lo+"≤"+sum,loTerms);
  affine(name+"UpperNumerator",sum+"≤"+hi,hiTerms);
  const lower=Math.max(0,Math.ceil((lo-9)/10)),upper=Math.floor(hi/10);
  ck("new-integer-rounding",scope+":"+name+" nonnegative ordered interval",0<=lo&&lo<=hi,true);
  ck("new-integer-rounding",scope+":"+name+" unique Nat quotient",lower,upper);
  quotients.push({scope,name,variable:q,numerator:sum,interval:[lo,hi],quotient_interval:[lower,upper],premises:[facts[lowFact],facts[highFact]],universal:true});
  put(name,q+"="+lower,"integer quotient interval");
 }
 function natZero(name,v,upper){type(scope+":"+name+" upper",facts[upper],v+"≤0");logical.push({scope,name,rule:"Nat nonnegativity and upper zero",premise:facts[upper],conclusion:v+"=0"});put(name,v+"=0","Nat-zero");}
 function antisymm(name,v,n,lower,upper){type(scope+":"+name+" lower",facts[lower],n+"≤"+v);type(scope+":"+name+" upper",facts[upper],v+"≤"+n);logical.push({scope,name,rule:"Nat.le_antisymm",premises:[facts[lower],facts[upper]],conclusion:v+"="+n});put(name,v+"="+n,"antisymmetry");}
 function bitOther(name,v,bound,excluded,other){
  type(scope+":"+name+" bit bound",facts[bound],v+"≤1");type(scope+":"+name+" excluded case",facts[excluded],v+"≠"+(1-other));
  ck("Nat-bit",scope+":"+name+" selected complementary bit",[0,1].includes(other),true);
  logical.push({scope,name,rule:"Natural bit complement",premises:[facts[bound],facts[excluded]],conclusion:v+"="+other});
  put(name,v+"="+other,"Nat bit complement");
 }
 function proved(name,t){if(!facts[name])throw Error("Unproved source goal "+scope+":"+name);type(scope+":"+name+" independent conclusion",abstract(t),facts[name]);goals.push({scope,name,physical:t,scalar:facts[name]});}
 function chooseScope(name,base,assumptions){scope=name;facts={...base};for(const[n,t]of Object.entries(assumptions))put(n,t,"exact source case branch");}
 try{
  for(const[n,v]of Object.entries(F)){const pin=U.pin(v.raw);for(const k of ["bytes","sha256","git_blob"])ck("custody",n+" "+k,pin[k],v.pin[k]);ck("custody",n+" whole read",v.custody.whole_read,true);}
  const src=F.source.raw,aud=F.audit.raw,S=H.signature(src,E.endpoint),A=H.signature(aud,"",true),bs=H.binders(S.header,E.endpoint);
  ck("scope","selected exact source",F.source.pin.git_blob,"461a43d5e86cdf9f9051e92a3fbf1e34509bf2aa");
  ck("scope","selected exact audit",F.audit.pin.git_blob,"13d42ebd0a8a5150619f21ccb481b3706cc2411d");
  ck("scope","only Foundation import",[...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]);
  ck("scope","audit selected module",[...aud.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[E.module]);
  ck("scope","public namespace",src.includes("namespace "+E.namespace+"\n")&&src.includes("end "+E.namespace+"\n"),true);
  for(const[name,raw]of [["source",src],["audit",aud]]){
   ck("lexical",name+" all required namespaces",raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap\n"),true);
   ck("lexical",name+" explicit binders",raw.includes("set_option autoImplicit false"),true);
   ck("lexical",name+" no holes/fresh axioms",/\b(sorry|admit|axiom|unsafe)\b/.test(raw.replace(/\/-[\s\S]*?-\//g,"")),false);
  }
  ck("API","one public theorem",[...src.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[E.endpoint]);
  ck("API","all21 binders",bs.map(b=>b.name),E.args);
  bs.forEach((b,n)=>{type("public "+b.name,b.type,E.types[n]);physicalTypes[b.name]=b.type;});
  type("full three-row public conclusion",S.result,E.result);
  ck("API","no removed sum premise",bs.some(b=>b.name==="hBackSum"),false);
  ck("API","no guard or actual premise",/\b(DoubleLowGuard|Palindrome|orbit)\b/.test(S.binders),false);
  ck("API","only current room",bs.filter(b=>/[<>≤≥]/.test(b.type)).map(b=>[b.name,b.type.replace(/\s/g,"")]),[["hi","i<L"]]);
  ck("API","no q admissibility or growth condition",bs.some(b=>b.type==="Admissible L q"||/^carry q L/.test(b.type)),false);
  ck("audit","literal full domain",A.binders,S.binders);
  type("audit complete result",A.result,S.result);
  ck("audit","one example",[...aud.matchAll(/^example\b/gm)].length,1);
  const auditExact=aud.slice(aud.indexOf("  exact ",aud.indexOf(A.header)+A.header.length)+8).split("\n")[0].trim(),aw=H.words(auditExact);
  ck("audit","selected endpoint",aw[0],E.endpoint);ck("audit","all21 explicit operands",aw.slice(1),E.args);
  ck("audit","endpoint namespace opened",aud.includes("open "+E.namespace+"\n"),true);
  ck("audit","one qualified axiom query",[...aud.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[E.namespace+"."+E.endpoint]);
  const md=JSON.parse(F.metadata.raw),dr=JSON.parse(F.donorReport.raw),dp=JSON.parse(F.donorPeer.raw);
  ck("metadata","one full21 endpoint",md.endpoints,[{name:E.endpoint,arity:21}]);
  ck("metadata","selected source",md.source.git_blob,F.source.pin.git_blob);ck("metadata","selected audit",md.audit.git_blob,F.audit.pin.git_blob);
  ck("literal-reuse","three helpers",[...src.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),E.helpers);
  for(const n of E.helpers)ck("literal-reuse","complete "+n,H.block(src,n),H.block(F.donorSource.raw,n));
  ck("literal-reuse","exact donor",F.donorSource.pin.git_blob,"da549e5a3d4ddb022d47de33ba056d8906183bc2");
  ck("literal-reuse","donor peer source",dp.source.git_blob,F.donorSource.pin.git_blob);
  ck("literal-reuse","donor report source",dr.source.git_blob,F.donorSource.pin.git_blob);
  ck("literal-reuse","donor peer224/12",[dp.checks,dp.findings],[224,12]);
  ck("literal-reuse","donor report224/12",[dr.checks,dr.findings],[224,12]);
  ck("literal-reuse","source-only donor",dp.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  const proof=src.slice(src.indexOf(S.header)+S.header.length+2,src.lastIndexOf("\nend ")).trim()+"\n";
  const obtains=[...proof.matchAll(/obtain\s+⟨([\s\S]*?)⟩\s*:=\s*(column_constraints[^\n]*)/g)];
  ck("calls","three complete column tuples",obtains.length,3);
  for(let n=0;n<E.calls.length;n++){
   const c=E.calls[n],sig=H.signature(H.block(src,c.endpoint).replace(/^private /,""),c.endpoint),params=H.binders(sig.header,c.endpoint);
   let rawCall,names=null;
   if(c.fields){rawCall=obtains[n][2];names=obtains[n][1].replace(/\s/g,"").split(",");ck("projections",c.label+" exact names",names,c.fields);}
   else{const m=new RegExp("have "+c.label+" := ([^\\n]+)").exec(proof);ck("calls",c.label+" found",!!m,true);rawCall=m[1];}
   const words=H.words(rawCall),args=words.slice(1),sub={};
   ck("calls",c.label+" endpoint",words[0],c.endpoint);ck("calls",c.label+" ordered operands",args,c.args);ck("calls",c.label+" full arity",args.length,params.length);
   params.forEach((p,j)=>{const typ=X.subst(p.type,sub),arg=args[j];type(c.label+" argument "+(j+1)+" "+p.name,physicalTypes[arg],typ);arguments.push({call:c.label,index:j+1,parameter:p.name,type:typ,argument:arg});sub[p.name]=arg;});
   const result=X.subst(sig.result,sub);calls.push({label:c.label,endpoint:c.endpoint,arguments:args,result});physicalTypes[c.label]=result;
   if(c.fields){const fields=P.chain(P.parse(result));ck("projections",c.label+" nine fields",fields.length,9);fields.forEach((t,j)=>{const text=P.show(t);physicalTypes[c.fields[j]]=text;put(c.fields[j],abstract(text),"literal helper projection");projections.push({call:c.label,index:j+1,label:c.fields[j],type:text,scalar:abstract(text)});});}
  }
  ck("calls","six helper calls",calls.length,6);ck("calls","all33 helper operands",arguments.length,33);ck("projections","all27 fields",projections.length,27);
  for(const[n,t]of [["hNine","D=9"],["hDLow","dl=1"],["hULow","ul=1"],["hDBack","db=0"],["hRLow","rl=ub"]]){type("scalar premise "+n,abstract(physicalTypes[n]),t);put(n,t,"exact public hypothesis");}
  for(const[n,map]of [["hDUEq","hDU"],["hUREq","hUR"],["hRQEq","hRQ"]]){
   const eq=P.parse(physicalTypes[map]),z=P.rewrite(P.parse(physicalTypes[n]),eq.a,eq.b);
   ck("maps",n+" one exact rewrite",z.hits,1);ck("maps",n+" source rewrite",proof.includes("rw ["+map+"] at "+n),true);put(n,abstract(P.show(z.term)),"same-row nongrowing balance");
  }
  type("D balance",facts.hDUEq,"U+10*(dn+db)=2*D+dl+dt");
  type("U balance",facts.hUREq,"R+10*(un+ub)=2*U+ul+ut");
  type("R balance",facts.hRQEq,"Q+10*(rn+rb)=2*R+rl+rt");
  const goalSource=[...proof.matchAll(/\bhave (\w+) :(?!=) ([^\n]+?) := by omega/g)].map(m=>[m[1],m[2]]);
  ck("source-goals","all21 exact typed goals",goalSource,E.goals.map(g=>g.slice(1)));
  ck("source-cases","exact complete case partition",[...proof.matchAll(/\bby_cases (\w+) : ([^\n]+)/g)].map(m=>[m[1],m[2]]),[["hUOne","backCarry u L i=1"],["hRZero","backCarry r L i=0"]]);
  ck("source-cases","no added local assumptions",/\b(intro|assume|sorry|admit|clear|revert)\b/.test(proof),false);
  ck("source-proof","all public omega goals accounted",[...proof.matchAll(/\bomega\b/g)].length,21);

  quotient("hDNextLow","dn","D+dl",10,10,"hDLowMin","hDLowMax",
   [f("hNine"),f("hDLow")],[f("hNine",-1),f("hDLow",-1)]);
  affine("hDNextBackUpper","dt≤0",[f("hDBackMax"),f("hNine"),f("hDBack",-10)]);
  natZero("hDNextBack","dt","hDNextBackUpper");
  affine("hUValue","U=9",[f("hDUEq"),f("hDNextLow",-10),f("hDBack",-10),f("hNine",2),f("hDLow"),f("hDNextBack")]);
  quotient("hUNextLow","un","U+ul",10,10,"hULowMin","hULowMax",
   [f("hUValue"),f("hULow")],[f("hUValue",-1),f("hULow",-1)]);
  E.goals.filter(g=>g[0]==="common").forEach(g=>proved(g[1],g[2]));
  const common={...facts},out=P.chain(P.parse(S.result)),rootFields=out.slice(0,4);
  ck("result","four common fields and one disjunction",out.length,5);
  ["hUValue","hDNextLow","hDNextBack","hUNextLow"].forEach((n,j)=>type("common tuple field "+(j+1),abstract(P.show(rootFields[j])),common[n]));
  ck("source-result","explicit common tuple",proof.includes("refine ⟨hUValue,hDNextLow,hDNextBack,hUNextLow,?_⟩"),true);
  const alternatives=[];let tail=out[4];while(tail.op==="∨"){alternatives.push(tail.a);tail=tail.b;}alternatives.push(tail);
  ck("result","three whole alternatives",alternatives.length,3);
  function finishBranch(index,names,injection){
   const fields=P.chain(alternatives[index]);ck("result",scope+" eight fields",fields.length,8);
   names.forEach((n,j)=>{if(!facts[n])throw Error("Missing final field "+scope+":"+n);type(scope+" tuple field "+(j+1),abstract(P.show(fields[j])),facts[n]);});
   ck("source-result",scope+" exact Or injection and tuple",proof.replace(/\s/g,"").includes(injection.replace(/\s/g,"")),true);
   branches.push({scope,index,fields:fields.map(P.show),names,scalar_facts:{...facts}});
  }
  chooseScope("Uone",common,{hUOne:"ub=1"});
  affine("hUNextBackLower","1≤ut",[f("hUBackMin"),f("hUValue",-1),f("hUOne",10)]);
  antisymm("hUNextBack","ut",1,"hUNextBackLower","hUNextBackBound");
  affine("hRValue","R=0",[f("hUREq"),f("hUNextLow",-10),f("hUOne",-10),f("hUValue",2),f("hULow"),f("hUNextBack")]);
  affine("hRLowOne","rl=1",[f("hRLow"),f("hUOne")]);
  quotient("hRNextLow","rn","R+rl",1,1,"hRLowMin","hRLowMax",
   [f("hRValue"),f("hRLowOne")],[f("hRValue",-1),f("hRLowOne",-1)]);
  quotient("hRBack","rb","R+rt",0,1,"hRBackMin","hRBackMax",
   [nat("R"),nat("rt")],[f("hRValue",-1),f("hRNextBackBound")]);
  affine("hQValue","Q=1+rt",[f("hRQEq"),f("hRNextLow",-10),f("hRBack",-10),f("hRValue",2),f("hRLowOne")]);
  const qCases=[];
  for(const n of [0,1]){
   const branchFacts={...facts,hRFollowingCase:"rt="+n};
   const cert=L.certificate(P.parse("Q="+(1+n)),[f("hQValue"),f("hRFollowingCase")],k=>P.parse(branchFacts[k]));
   ck("new-affine","Uone Q alternative "+n,cert.ok,true);
   certificates.push({scope:"Uone",name:"hQChoices_case_"+n,goal:"Q="+(1+n),case_assumption:"rt="+n,...cert});qCases.push({case:"rt="+n,conclusion:"Q="+(1+n)});
  }
  type("Uone Q split reflected-next bound",facts.hRNextBackBound,"rt≤1");
  logical.push({scope,name:"hQChoices",rule:"Natural bit exhaustive split",bound:facts.hRNextBackBound,cases:qCases,conclusion:"Q=1 ∨ Q=2",neither_case_assumed_globally:true});
  put("hQChoices","Q=1 ∨ Q=2","complete Nat bit disjunction");
  E.goals.filter(g=>g[0]==="Uone").forEach(g=>proved(g[1],g[2]));
  finishBranch(0,["hUOne","hUNextBack","hRValue","hRLowOne","hRNextLow","hRBack","hQValue","hQChoices"],
   "exact Or.inl ⟨hUOne,hUNextBack,hRValue,hRLowOne,hRNextLow,hRBack,hQValue,hQChoices⟩");
  ck("free-reflected","Uone following reflectedR not fixed in branch facts",Object.values(facts).some(t=>/^rt\s*=/.test(t)),false);

  chooseScope("Uzero",common,{hNotUOne:"ub≠1"});
  bitOther("hUZero","ub","hUBackBound","hNotUOne",0);
  affine("hUNextBackUpper","ut≤0",[f("hUBackMax"),f("hUValue"),f("hUZero",-10)]);
  natZero("hUNextBack","ut","hUNextBackUpper");
  affine("hRValue","R=9",[f("hUREq"),f("hUNextLow",-10),f("hUZero",-10),f("hUValue",2),f("hULow"),f("hUNextBack")]);
  affine("hRLowZero","rl=0",[f("hRLow"),f("hUZero")]);
  quotient("hRNextLow","rn","R+rl",9,9,"hRLowMin","hRLowMax",
   [f("hRValue"),f("hRLowZero")],[f("hRValue",-1),f("hRLowZero",-1)]);
  E.goals.filter(g=>g[0]==="Uzero").forEach(g=>proved(g[1],g[2]));
  const zeroFacts={...facts};
  chooseScope("Rzero",zeroFacts,{hRZero:"rb=0"});
  affine("hRNextBackUpper","rt≤0",[f("hRBackMax"),f("hRValue"),f("hRZero",-10)]);
  natZero("hRNextBack","rt","hRNextBackUpper");
  affine("hQValue","Q=18",[f("hRQEq"),f("hRNextLow",-10),f("hRZero",-10),f("hRValue",2),f("hRLowZero"),f("hRNextBack")]);
  E.goals.filter(g=>g[0]==="Rzero").forEach(g=>proved(g[1],g[2]));
  finishBranch(1,["hUZero","hUNextBack","hRValue","hRLowZero","hRNextLow","hRZero","hRNextBack","hQValue"],
   "exact Or.inr (Or.inl ⟨hUZero,hUNextBack,hRValue,hRLowZero,hRNextLow,hRZero,hRNextBack,hQValue⟩)");

  chooseScope("Rone",zeroFacts,{hNotRZero:"rb≠0"});
  bitOther("hROne","rb","hRBackBound","hNotRZero",1);
  affine("hRNextBackLower","1≤rt",[f("hRBackMin"),f("hRValue",-1),f("hROne",10)]);
  antisymm("hRNextBack","rt",1,"hRNextBackLower","hRNextBackBound");
  affine("hQValue","Q=9",[f("hRQEq"),f("hRNextLow",-10),f("hROne",-10),f("hRValue",2),f("hRLowZero"),f("hRNextBack")]);
  E.goals.filter(g=>g[0]==="Rone").forEach(g=>proved(g[1],g[2]));
  finishBranch(2,["hUZero","hUNextBack","hRValue","hRLowZero","hRNextLow","hROne","hRNextBack","hQValue"],
   "exact Or.inr (Or.inr ⟨hUZero,hUNextBack,hRValue,hRLowZero,hRNextLow,hROne,hRNextBack,hQValue⟩)");
  ck("goal-coverage","every exact source goal certified",goals.map(g=>[g.scope,g.name,g.physical]),E.goals);
  ck("goal-coverage","all three result tuples checked",branches.length,3);
  ck("free-reflected","Uone conclusion keeps Q1 or2",P.key(P.parse(branches[0].fields[7])),P.key(P.parse("q i=1 ∨ q i=2")));
  ck("free-reflected","Uone exact free-bit equation",P.key(P.parse(branches[0].fields[6])),P.key(P.parse("q i=1+backCarry r L (i+1)")));
  ck("source-proof","only three final exact branches",[...proof.matchAll(/\bexact Or\./g)].length,3);
  const current=JSON.parse(F.buildInput.raw),prior=JSON.parse(F.preparedInput.raw),ce=current.endpoints[0],oe=prior.endpoints[0],hist=JSON.parse(F.prebuildHistory.raw);
  ck("history","removed only domain premise",oe.domain,ce.domain+"\n    (hBackSum : backCarry u L i+backCarry r L i≤1)");
  ck("history","removed only audit operand",oe.args,ce.args+" hBackSum");
  ck("history","previous arity22/current21",[oe.arity,ce.arity],[22,21]);
  ck("history","whole public result unchanged",oe.result,ce.result);
  ck("history","whole proof body unchanged",oe.body,ce.body);
  type("history selected source domain",S.binders,ce.domain);
  type("history selected source result",S.result,ce.result);
  ck("history","selected actual proof literal",proof.trim(),("by\n"+ce.body).trim());
  ck("history","preparation-only revision",[hist.source_corrections,hist.builds_before_revision,hist.checks_before_revision,hist.native],[0,0,0,0]);
  ck("history","prepared input identity",hist.original_input.git_blob,F.preparedInput.pin.git_blob);
  ck("history","selected input identity",hist.selected_input.git_blob,F.buildInput.pin.git_blob);
  const author=JSON.parse(F.authorReport.raw),receipt=JSON.parse(F.authorReceipt.raw),build=JSON.parse(F.buildReceipt.raw);
  ck("author-binding","unchanged source",receipt.source.git_blob,F.source.pin.git_blob);ck("author-binding","unchanged audit",receipt.audit.git_blob,F.audit.pin.git_blob);
  ck("author-binding","reported author128/8",[receipt.author.checks,receipt.author.findings],[128,8]);
  ck("author-binding","reported two whole reports",receipt.author.two_whole_reports_equal,true);
  ck("author-binding","source/audit/checker corrections0",[receipt.source_corrections,receipt.audit_corrections,receipt.checker_corrections],[0,0,0]);
  ck("author-binding","source remains uncompiled",receipt.native,0);
  findings.push(
   "The complete21 interface retains four SAME rows, one width/index, three admissibilities, the current room, three nongrowth clocks, three local maps and five exact inlet facts.",
   "The crucial lowerR=current reflectedU equality is explicit. There is no additional reflected-sum, S guard, next coefficient, Q admissibility or palindrome premise.",
   "The room is only i<L, including i=0 and i=L-1; no stronger following-column room is introduced.",
   "All21 imported-audit operands match the exact source binder order and full result, with the explicit namespace and qualified axiom query.",
   "The three helper bodies are literal da549 copies under the closed224/12 authority. Their arithmetic proofs were not replayed.",
   "Six new helper applications preserve all33 dependent operands and all27 column fields at the same symbolic L/i.",
   "D9/lowerD1 forces next lowerD1; current reflectedD0 forces next reflectedD0; the SAME D->U map gives U9.",
   "U9/lowerU1 forces next lowerU1. The proof then partitions the actual current reflectedU bit without choosing a branch globally.",
   "ReflectedU1 forces following reflectedU1 and R0. The explicit inlet gives lowerR1, then following lowerR0 and current reflectedR0.",
   "In that branch Q=1+following reflectedR, with Q1 or2 retained. The following reflectedR bit is never globally fixed.",
   "ReflectedU0 forces following reflectedU0 and R9; lowerR and following lowerR are both zero.",
   "The reflectedRzero subcase forces following reflectedRzero and Q18; the reflectedRone subcase forces following reflectedRone and Q9.",
   "Exact signed affine certificates, Nat interval rounding, bit complements and antisymmetry validate every21 new typed arithmetic goal over arbitrary natural atoms.",
   "The common four-field tuple and all three eight-field alternatives are checked against their exact source injections and certified local types.",
   "The prepared full22 domain lost only its unnecessary reflected-sum premise and audit operand before any source build; the whole result and proof body stayed literal.",
   "All author and preparation history is preserved. This is an independent source/API/mathematics review only, with no old author/helper/peer suite replay, native execution, actual24 edit or admission."
  );
 }catch(e){error={message:e.message,stack:e.stack};}
 return {schema:"p196-nine-one-one-corridor-independent-report-v1",decision:error?"FAIL_INDEPENDENT_REVIEW":"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"verification_route",
 checks:checks.length,findings:findings.length,source:F.source.pin,audit:F.audit.pin,full_arity:21,
 helper_calls:calls.length,helper_arguments:arguments.length,projection_fields:projections.length,new_source_arithmetic_goals:goals.length,
 new_affine_certificates:certificates.length,new_integer_quotients:quotients.length,new_logical_rules:logical.length,
 check_records:checks,typed_calls:calls,arguments,projections,certificates,quotients,logical,branches,goals,substantive_findings:findings,error,
 reused:{source:F.donorSource.pin,peer:F.donorPeer.pin,report:F.donorReport.pin,checks:224,findings:12,replayed:false},
 activity:{source_edits:0,audit_edits:0,author_math_replays:0,old_peer_replays:0,helper_proof_replays:0,native:0,host:0,actual24_edits:0,activation:false}};
}
