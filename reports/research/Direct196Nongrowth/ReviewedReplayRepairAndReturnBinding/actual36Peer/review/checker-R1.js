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

function reviewActualFuture36(I,E=I.target) {
 const F=Object.fromEntries(Object.entries(E.fileKeys).map(([k,v])=>[k,I.files[v]])),P=e3Parser(),L=e3Linear(P);
 const checks=[],typedArguments=[],callRecords=[],projectionRecords=[],canonicalTransports=[],timeCertificates=[],stateRecords=[],findings=[];
 let error=null;
 const ordered=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(ordered):Object.fromEntries(Object.keys(x).sort().map(k=>[k,ordered(x[k])]))):x;
 const equal=(a,b)=>JSON.stringify(ordered(a))===JSON.stringify(ordered(b));
 const brief=x=>{const s=typeof x==="string"?x:JSON.stringify(x);return s&&s.length>2500?{complete_serialized_identity:U.pin(s),first:s.slice(0,100),last:s.slice(-100)}:x;};
 function must(group,label,actual,expected){const ok=equal(actual,expected);checks.push({group,label,ok,actual:brief(actual),expected:brief(expected)});if(!ok)throw Error(group+": "+label);}
 const literal=(label,a,b)=>must("literal",label,a,b);
 const nf=s=>s.replace(/\s+/g,"");
 const pin3=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const count=(s,t)=>s.split(t).length-1;
 function chain(s,op="∧"){const out=[];for(;;){try{const z=X.split(s,op);out.push(X.strip(z[0]));s=z[1];}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(X.strip(s));return out;}}}
 function balancedEnd(s,start){const close={"(":")","[":"]","{":"}","⟨":"⟩"},stack=[];for(let p=start;p<s.length;p++){if(close[s[p]])stack.push(close[s[p]]);else if(")]}⟩".includes(s[p])){if(stack.pop()!==s[p])throw Error("Mismatched delimiter");if(!stack.length)return p;}}throw Error("Unclosed delimiter");}
 function topComma(s){const stack=[],close={"(":")","[":"]","{":"}","⟨":"⟩"};for(let p=0;p<s.length;p++){if(close[s[p]])stack.push(close[s[p]]);else if(")]}⟩".includes(s[p])){if(stack.pop()!==s[p])throw Error("Comma delimiter");}else if(s[p]===","&&!stack.length)return p;}return-1;}
 function splitComma(s){const a=[];for(;;){const p=topComma(s);if(p<0){a.push(s.trim());return a;}a.push(s.slice(0,p).trim());s=s.slice(p+1);}}
 function quantifier(s){s=X.strip(s);if(!/^[∀∃]/.test(s))throw Error("Expected quantifier");const kind=s[0],body=s.slice(1),at=topComma(body);if(at<0)throw Error("Quantifier comma");const domain=body.slice(0,at).trim(),result=body.slice(at+1).trim();const binders=domain.startsWith("(")?H.binders("theorem q "+domain+" : True","q"):domain.split(/\s+/).map(name=>({name,type:"Nat"}));return{kind,domain,result,binders};}
 function flatten(t){if(t.app){let a=t.app.map(flatten);if(a[0].app)a=[...a[0].app,...a.slice(1)];return P.norm({app:a});}if(t.op)return P.norm({op:t.op,a:flatten(t.a),b:flatten(t.b)});return t;}
 function special(s){
  let out="";
  for(let p=0;p<s.length;){
   if(s[p]==="("){const end=balancedEnd(s,p),inside=s.slice(p+1,end),comma=topComma(inside),pm=/^\s*\.([12])/.exec(s.slice(end+1));
    let value=comma<0?"("+special(inside)+")":"(pairValue ("+special(inside.slice(0,comma))+") ("+special(inside.slice(comma+1))+"))";
    if(pm){value="("+(pm[1]==="1"?"pairFirst":"pairSecond")+" "+value+")";p=end+1+pm[0].length;}else p=end+1;
    out+=value;
   }else if(s[p]==="["){const end=balancedEnd(s,p),items=splitComma(s.slice(p+1,end));const key=JSON.stringify(items.map(v=>form(v)));out+=" ListLiteral_"+U.pin(key).sha256;p=end+1;}
   else out+=s[p++];
  }
  return out;
 }
 let aliasMap={};
 function expand(s){for(const[k,v]of Object.entries(aliasMap))s=X.subst(s,{[k]:v});return s;}
 function form(s,depth=0){
  s=X.strip(s).replace(/_root_\./g,"");s=expand(s);
  if(/^[∀∃]/.test(s)){const q=quantifier(s),ren={},bs=[];q.binders.forEach((b,n)=>{const name="boundIndex"+depth+"_"+n;bs.push(form(X.subst(b.type,ren),depth));ren[b.name]=name;});return[q.kind,bs,form(X.subst(q.result,ren),depth+1)];}
  for(const op of["→","∨","∧"]){try{const z=X.split(s,op);return[op,form(z[0],depth),form(z[1],depth)];}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;}}
  return P.key(flatten(P.parse(special(s))));
 }
 function typed(label,a,b){must("typed-interface",label,form(a),form(b));}
 function declaration(raw,name,example=false){
  const sig=X.signature(raw,name,example),block=example?raw.slice(raw.indexOf("example")):H.block(raw,name);
  const at=block.indexOf(sig.header);if(at<0)throw Error("Declaration header mismatch "+name);
  let body=block.slice(at+sig.header.length).replace(/^\s*:=\s*/,"");
  if(!example)body=body.split("\n\nexample")[0];else body=body.split("\n#print axioms")[0].split("\nend ")[0];
  const binders=H.binders(sig.header,example?"example":name);
  return{...sig,body:body.trim(),parameters:binders,names:binders.map(b=>b.name),domain:sig.binders.trim()};
 }
 function auditUniversal(raw){const a=declaration(raw,"",true),q=quantifier(a.result);if(q.kind!=="∀")throw Error("Audit forall");return{...a,parameters:q.binders,names:q.binders.map(b=>b.name),domain:q.domain,result:q.result,prefix:"∀ "+q.domain+","};}
 function readCallAt(s,name,arity,start=0){
  const re=new RegExp("(^|[^A-Za-z0-9_'.])"+name.replace(/[.*+?^$(){}|[\]\\]/g,"\\$&")+"(?=\\s)","g");re.lastIndex=start;const m=re.exec(s);if(!m)throw Error("Missing call "+name);
  let p=m.index+m[1].length+name.length;const begin=p,args=[];
  while(args.length<arity){while(/\s/.test(s[p]||""))p++;const st=p;if("([{⟨".includes(s[p]))p=balancedEnd(s,p)+1;else{while(p<s.length&&!/\s/.test(s[p])&&!")]}⟩".includes(s[p]))p++;}
   if(st===p)throw Error("Incomplete argument "+name);args.push(s.slice(st,p));}
  return{args,start:m.index+m[1].length,end:p,argumentText:s.slice(begin,p)};
 }
 function namedHave(proof,name){
  const re=new RegExp("(^|\\n)  have "+name.replace(/[.*+?^$(){}|[\]\\]/g,"\\$&")+"\\b"),m=re.exec(proof);if(!m)throw Error("Missing have "+name);
  const st=m.index+(m[1]?1:0),tail=proof.slice(st),next=/\n  (?:have |obtain |rcases |exact |change |rw |refine |intro )/.exec(tail.slice(3));
  return tail.slice(0,next?next.index+3:tail.length).trimEnd();
 }
 function haveType(proof,name){const b=namedHave(proof,name),start=b.indexOf(name)+name.length,tail=b.slice(start),colon=tail.indexOf(":");if(colon<0||tail.slice(colon,colon+2)===":=")throw Error("Missing typed have "+name);const t=tail.slice(colon+1),stack=[];for(let p=0;p<t.length;p++){const c=t[p];if(!stack.length&&t.slice(p,p+2)===":=")return t.slice(0,p).trim();if("([{".includes(c))stack.push(c);else if(")]}".includes(c))stack.pop();}throw Error("Typed have assignment "+name);}
 function snippet(label,proof,text){must("proof-transport",label,nf(proof).includes(nf(text)),true);}
 const facts={},dataTypes={};
 function put(name,type,origin){facts[name]=type;projectionRecords.push({name,type,origin});return type;}
 function resolve(term){term=X.strip(term);if(facts[term])return facts[term];if(dataTypes[term])return dataTypes[term];const m=/^([A-Za-z_][A-Za-z0-9_']*)((?:\.[12])*)$/.exec(term);if(m&&facts[m[1]])return X.project(facts[m[1]],m[2].split(".").filter(Boolean).map(Number));throw Error("Unbound proof term "+term);}
 function inferData(term,type){
  term=X.strip(term);if(dataTypes[term])return dataTypes[term];if(/^\d+$/.test(term))return"Nat";
  const t=flatten(P.parse(special(term)));
  function nat(x){if(x.n!==undefined)return true;if(x.v)return dataTypes[x.v]==="Nat";if(x.op&&["+","-","*"].includes(x.op))return nat(x.a)&&nat(x.b);if(x.app&&x.app[0].v==="orbit"&&x.app.length===3)return nat(x.app[1])&&nat(x.app[2]);return false;}
  if(type==="Nat"&&nat(t))return"Nat";throw Error("Unbound data argument "+term+" expected "+type);
 }
 function checkApplication(label,proof,name,sig,expectedArgs,start=0){
  const got=readCallAt(proof,name,sig.parameters.length,start);must("application",label+" argument count",got.args.length,expectedArgs.length);
  must("application",label+" exact argument order",got.args.map(x=>nf(X.strip(x))),expectedArgs.map(x=>nf(X.strip(x))));
  const sub={};sig.parameters.forEach((b,n)=>{
   const arg=X.strip(got.args[n]),want=X.subst(b.type,sub);let have;
   if(want==="Nat"||nf(want)==="Nat→Nat")have=inferData(arg,want==="Nat"?"Nat":"Nat → Nat");
   else if(nf(arg)==="fun__=>rfl"){const q=quantifier(want),r=X.split(q.result,"→"),eqn=X.split(r[1],"=");typed(label+" lambda representation reflexivity",eqn[0],eqn[1]);have=want;}
   else if(arg==="rfl"){const z=X.split(want,"=");typed(label+" reflexive map operand "+(n+1),z[0],z[1]);have=want;}
   else if(nf(arg)==="⟨bydecide,byomega⟩"){const z=X.split(want,"∧");room(label+" positive room",z[0]);room(label+" strict room",z[1]);have=want;}
   else have=resolve(arg);
   typed(label+" operand "+(n+1)+" "+b.name,have,want);
   typedArguments.push({call:label,position:n+1,binder:b.name,argument:got.args[n],expected:want,supplied:have});sub[b.name]=got.args[n];
  });
  const result=X.subst(sig.result,sub);callRecords.push({label,theorem:name,arity:got.args.length,args:got.args,result:brief(result)});return{...got,result};
 }
 function clockCertificate(label,expression){
  const parsed=P.parse(expression),subst=P.sub(parsed,{T:P.parse("110+clockSlack")});
  function nonnegativeSub(t){if(t.op==="-"){const a=nonnegativeSub(t.a),b=nonnegativeSub(t.b),vec=L.lin({op:"-",a,b},true);if(Object.values(vec).some(x=>x<0))throw Error("Unjustified Nat subtraction "+P.show(t));timeCertificates.push({kind:"Nat-subtraction-domain",label,term:P.show(t),linear:vec});return{op:"-",a,b};}if(t.op)return{op:t.op,a:nonnegativeSub(t.a),b:nonnegativeSub(t.b)};if(t.app)return{app:t.app.map(nonnegativeSub)};return t;}
  const safe=nonnegativeSub(subst),r=L.relation(safe,true),ok=r.kind==="eq"?Object.keys(r.vector).length===0:Object.values(r.vector).every(x=>x>=0);
  must("clock-arithmetic",label,ok,true);timeCertificates.push({kind:"universal-affine",label,expression,substitution:"T=110+clockSlack; clockSlack:Nat",relation:r});
 }
 function peel(text,n,label){
  const conditions=[];for(let i=0;i<n;i++){const z=X.split(text,"→");conditions.push(X.strip(z[0]));text=z[1];}
  const aliases={};for(;;){const m=/^\s*let\s+(\w+)\s*:=\s*([^\n]+)\n/.exec(text);if(!m)break;aliases[m[1]]=m[2].trim();text=text.slice(m[0].length);}
  const result=X.strip(text);projectionRecords.push({label,conditions,aliases,result:brief(result)});return{conditions,aliases,result};
 }
 function obtainNames(proof,term){
  const re=new RegExp("⟩\\s*:=\\s*"+term.replace(/[.*+?^$(){}|[\]\\]/g,"\\$&")+"(?=\\s|$)"),m=re.exec(proof);
  if(!m)throw Error("Missing obtain "+term);
  const start=proof.lastIndexOf("obtain ⟨",m.index);if(start<0)throw Error("Obtain start "+term);
  return proof.slice(start+8,m.index).split(",").map(x=>x.trim());
 }
 function conjunctionPrefix(type,n){const a=[];for(let i=0;i<n;i++){if(i===n-1)a.push(X.strip(type));else{const z=X.split(type,"∧");a.push(X.strip(z[0]));type=z[1];}}return a;}
 function destructure(proof,label,term,type,names){
  literal(label+" exact obtain order",obtainNames(proof,term),names);
  const ts=conjunctionPrefix(type,names.length);
  ts.forEach((t,n)=>put(names[n],t,{kind:"conjunction projection",term,index:n+1}));
  return ts;
 }
 function room(label,type){
  const map={N:P.parse("27+widthSlack"),U:P.parse("28+widthSlack")},t=P.sub(P.parse(type),map),r=L.relation(t,true);
  const ok=r.kind==="eq"?Object.values(r.vector).every(v=>v===0):Object.values(r.vector).every(v=>v>=0);
  must("internal-room",label,ok,true);timeCertificates.push({label,type,substitution:"N=27+widthSlack, U=N+1; widthSlack is arbitrary Nat",normalized:r});
 }
 function boundPeer(label,record,source,audit,expectedChecks,expectedFindings){
  const p=JSON.parse(record.raw);
  literal(label+" exact source",p.source.git_blob,source.pin.git_blob);
  literal(label+" exact audit",p.audit.git_blob,audit.pin.git_blob);
  literal(label+" prior checks",p.checks,expectedChecks);
  literal(label+" prior findings",p.findings,expectedFindings);
  must("reused-authority",label+" source-only",/SOURCE_ONLY/.test(p.status),true);
  return p;
 }
 function splitProof(s,name){return declaration(s,name).body;}
 function expectedTuple(fields){return fields.map(s=>"("+s+")").join(" ∧ ");}
 function registerOriginalContext(parent,proof){
  const clockLeft=X.split(parent.result,"∧")[0],actualParts=X.split(clockLeft,"∧"),first=peel(actualParts[1],3,"original three selection conditions");
  const oldNames=["hr6","hD5","hThird"];
  first.conditions.forEach((t,n)=>put(oldNames[n],t,{kind:"retained original selection"}));
  const q=quantifier(first.result);
  literal("same existential witness names",q.binders.map(b=>b.name),E.witnesses);
  q.binders.forEach(b=>dataTypes[b.name]=b.type);
  const witnessFacts=["hj","hk","hm","hw","hJN","hKN","hCN","hBN","hUN","hLN","hFPrefix","hExtra"];
  literal("original witness obtain names",obtainNames(proof,"hParent.2"),[...E.witnesses,...witnessFacts]);
  conjunctionPrefix(q.result,witnessFacts.length).forEach((t,n)=>put(witnessFacts[n],t,{kind:"same canonical witness result",index:n+1}));
  typed("same M canonical clock",resolve("hm"),"Canonical (orbit 196 (t-8)) m N");
  typed("same K canonical clock",resolve("hk"),"Canonical (orbit 196 (t-7)) k K");
  typed("same J canonical clock",resolve("hj"),"Canonical (orbit 196 (t-6)) j J");
  for(const [n,t]of [["hJN","J=N+1"],["hKN","K=N+1"],["hCN","C=N+1"],["hBN","B=N+1"],["hUN","U=N+1"],["hLN","L=N+4"]])typed("retained width "+n,resolve(n),t);
  const pre=peel(resolve("hExtra"),3,"retained M11/group/F6 conditions"),qn=quantifier(pre.result);
  literal("same matchedStop existential",qn.binders.map(b=>b.name),["matchedStop"]);
  const stopNames=["hRich","hMid","hAdmF","hPrefixSix","hNine","hRoomF","hSelected","hCut"];
  literal("same matchedStop obtain order",obtainNames(proof,"hExtra"),["matchedStop",...stopNames]);
  conjunctionPrefix(qn.result,stopNames.length).forEach((t,n)=>put(stopNames[n],t,{kind:"same matchedStop result",index:n+1}));
  typed("same admissible F",resolve("hAdmF"),"Admissible U (columnSum f U)");
  return resolve("hCut");
 }
 function compareCanonicalSetup(src,proof,donor,inverse){
  const privateNames=["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"];
  for(const n of privateNames){
   literal("literal canonical helper "+n,H.block(src,n).trim(),H.block(donor,n).trim());
   must("reused-authority",n+" remains private",H.block(src,n).trim().startsWith("private theorem "),true);
  }
  const from=proof.indexOf("  obtain ⟨z,Z,hz,_hLower,hUpper⟩"),to=proof.indexOf("\n  have hInlet :=",from);
  if(from<0||to<from)throw Error("Canonical setup boundaries");
  const setup=proof.slice(from,to).trimEnd();
  literal("complete 134-operand setup literal donor",donor.includes(setup),true);
  literal("complete setup inverse ledger",setup,inverse.setup.trimEnd());
  const specs=[["DecimalWidthGrowth.numeric196_width_bounds",1,1],["DecimalPrefixObstruction.canonical_columns_agree",7,1],["NormalizationBridge.canonical_admissible",4,5],["same_actual_previous_step",4,5],["same_canonical_next_columns",7,5],["same_canonical_next_width",7,5],["growing_next_width_carry_one",4,1],["equal_next_width_carry_zero",3,4]];
  let total=0;
  for(const[name,arity,num]of specs){let pos=0;const calls=[];for(let j=0;j<num;j++){const c=readCallAt(setup,name,arity,pos);calls.push(c.args);pos=c.end;}literal("literal setup occurrence count "+name,count(setup,name),num);canonicalTransports.push({name,arity,occurrences:num,args:calls,authority:"69e1 peer470/18; whole exact setup retained"});total+=arity*num;}
  literal("literal setup complete argument total",total,134);
  for(const n of ["hmA","hkA","hjA","hcA","hbA","hMK","hKJ","hJC","hCB","hBF","hMGrow","hKNG","hJNG","hCNG","hBNG"])put(n,haveType(proof,n),{kind:"literal canonical donor transport"});
  typed("boundary-inclusive M map",resolve("hMK"),"∀ i, i<N+1 → nextColumns (columnSum m N) N i=(columnSum k K) i");
  typed("same nongrowing K map",resolve("hKJ"),"∀ i, i<N+1 → nextColumns (columnSum k K) (N+1) i=(columnSum j J) i");
 }

 try{
  for(const[k,v]of Object.entries(F)){must("custody",k+" exact whole bytes",U.pin(v.raw),pin3(v.pin));must("custody",k+" producer whole read",v.custody.whole_read,true);}
  for(const[k,sha]of Object.entries(E.fixed))literal("selected "+k,F[k].pin.git_blob,sha);
  const src=F.source.raw,aud=F.audit.raw,ps=F.parentSource.raw,pa=F.parentAudit.raw;
  const S=declaration(src,E.endpoint),PS=declaration(ps,E.parentEndpoint),A=auditUniversal(aud),PA=auditUniversal(pa);
  const inv=JSON.parse(F.inverse.raw),meta=JSON.parse(F.metadata.raw),ledger=JSON.parse(F.ledger.raw),proof=S.body;
  const supplier=declaration(F.supplierSource.raw,E.supplierEndpoint),supplierAudit=declaration(F.supplierAudit.raw,"",true);
  const joined=declaration(F.joinedSource.raw,E.joinedEndpoint),joinedAudit=declaration(F.joinedAudit.raw,"audit_"+E.joinedEndpoint);
  literal("one public declaration and no private proof additions",[...src.matchAll(/^(?:private )?theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]),[E.endpoint]);
  literal("exact imports",[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[E.parentModule,E.supplierModule]);
  literal("audit import",[...aud.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[E.module]);
  literal("public axiom query",[...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[E.endpoint]);
  literal("full imported axiom queries",[...aud.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.ActualElevenSelectedClockReturn.selected_seed_same_return",E.module+"."+E.endpoint]);
  for(const field of["header","body"])literal("retained core17 imported audit "+field,declaration(aud,"audit_selected_seed_same_return")[field],declaration(pa,"audit_selected_seed_same_return")[field]);
  for(const r of[src,aud]){snippet("namespace visibility",r,"open DecimalDigits FoldedDecimal DecimalZeroGap");snippet("explicit binders",r,"set_option autoImplicit false");}
  must("scope","no unchecked escape",/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(src.replace(/\/-[\s\S]*?-\//g,"")),false);
  literal("original24 source names",S.names,E.original24);literal("original24 parent names",PS.names,E.original24);literal("original24 audit names",A.names,E.original24);
  literal("whole source domain",S.domain,PS.domain);literal("whole expanded audit domain",A.domain,PA.domain);
  S.parameters.forEach((b,n)=>{literal("audit binder name "+n,b.name,A.parameters[n].name);literal("audit binder type "+n,nf(b.type),nf(A.parameters[n].type));if(n<14)dataTypes[b.name]=b.type;else put(b.name,b.type,{kind:"original24 caller"});});
  for(const[k,f]of[["source","source"],["audit","audit"],["parentSource","parentSource"],["parentAudit","parentAudit"]])must("inverse",k+" exact identity",pin3(inv[k]),pin3(F[f].pin));
  for(const[k,current,old]of[["source",S.result,PS.result],["audit",A.result,PA.result]]){
   const now=inv[k+"NewPal"],before=inv[k+"OldPal"];
   literal(k+" unique new clause",count(current,now),1);literal(k+" unique old clause",count(old,before),1);
   literal(k+" complete inverse",current.replace(now,before),old);literal(k+" complete forward",old.replace(before,now),current);
   const a=X.split(before,"→"),b=X.split(now,"→"),c=X.split(b[1],"∧");
   typed(k+" same palindrome clock",a[0],"Palindrome (orbit 196 (t+7))");typed(k+" same antecedent",a[0],b[0]);
   literal(k+" entire parent consequence",X.strip(c[0]),X.strip(a[1]));
  }
  literal("entire header inverse",S.header.replace(E.endpoint,E.parentEndpoint).replace(inv.sourceNewPal,inv.sourceOldPal).trimEnd(),PS.header.trimEnd());
  const lr=X.split(S.result,"∧"),plr=X.split(PS.result,"∧");
  literal("whole conditional clock right map",X.strip(lr[1]),X.strip(plr[1]));
  literal("inverse clock declaration",inv.wholeClockLiteral,true);
  literal("metadata original24",meta.arguments,E.original24);literal("metadata original arity",meta.arity,24);
  literal("metadata source-only",meta.status,"SOURCE_ONLY_UNCOMPILED");literal("metadata endpoint",meta.endpoint,E.endpoint);literal("metadata module",meta.module,E.module);
  literal("metadata full domain",nf(meta.domain),nf(S.domain));literal("metadata full result",meta.result,S.result);
  for(const k of["source","audit"])literal("metadata "+k,pin3(meta[k]),pin3(F[k].pin));
  literal("exact proof ledger",proof,inv.proof.trim());
  literal("fully applied original24 audit",nf(A.body),nf("by\n intro "+E.original24.join(" ")+"\n exact "+E.module+"."+E.endpoint+" "+E.original24.join(" ")));
  const parentCall=readCallAt(proof,E.parentCall,24);
  literal("exact parent24 order",parentCall.args,E.original24);
  S.parameters.forEach((b,n)=>{typed("parent operand "+(n+1),b.type,PS.parameters[n].type);typedArguments.push({call:E.parentCall,index:n+1,argument:parentCall.args[n],type:PS.parameters[n].type,origin:"same original24 binder"});});
  const parentPeer=JSON.parse(F.parentPeer.raw);literal("closed parent source",parentPeer.source.git_blob,F.parentSource.pin.git_blob);literal("closed parent audit",parentPeer.audit.git_blob,F.parentAudit.pin.git_blob);
  literal("closed parent check count",parentPeer.checks,640);literal("closed parent finding count",parentPeer.findings,18);literal("closed parent status",parentPeer.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  snippet("retained right clock proof",proof,"refine ⟨?_,hClock.2⟩\n  have hParent := hClock.1");
  snippet("same original witnesses and stop",proof,E.witnessPrefix);
  literal("same proof introductions",[...proof.matchAll(/^  intro ([^\n]+)$/gm)].map(m=>m[1]),["hr6 hD5 hThird","hM11 hGroup hF6","hPal",E.conditionNames.slice(0,8).join(" "),E.conditionNames.slice(8).join(" ")]);
  const cut=registerOriginalContext(PS,proof);
  literal("exact retained hCut",X.strip(cut),X.strip(inv.sourceOldPal));
  snippet("whole parent result in proof",proof,"have hWholeExisting := hCut hPal\n  refine ⟨hWholeExisting,?_⟩\n  have hExisting := hWholeExisting.1.1");
  const parentPal=X.strip(X.split(inv.sourceOldPal,"→")[1]),existing=X.project(parentPal,[1,1]);
  const extra=X.split(X.split(inv.sourceNewPal,"→")[1],"∧")[1],pre=peel(extra,8,"new eight conditions"),post=peel(pre.result,4,"new four conditions"),selected=post.result;
  [...pre.conditions,...post.conditions].forEach((t,n)=>typed("same conclusion-side condition "+n,t,E.conditions[n]));
  literal("public aliases",Object.keys(pre.aliases),Object.keys(E.aliases));
  for(const[k,v]of Object.entries(pre.aliases))typed("public alias "+k,v,E.aliases[k]);
  literal("proof aliases",[...proof.matchAll(/^  let (\w+) := ([^\n]+)$/gm)].map(m=>[m[1],m[2]]),Object.entries(E.aliases));
  const auditExtra=X.split(X.split(inv.auditNewPal,"→")[1],"∧")[1];literal("whole new applied audit clause",nf(X.strip(extra)),nf(X.strip(auditExtra)));
  const cs=proof.indexOf("  change "),ce=proof.indexOf("\n  intro "+E.conditionNames.slice(8).join(" "),cs);
  if(cs<0||ce<cs)throw Error("change boundary");
  typed("explicit whole change goal",proof.slice(cs+9,ce),post.conditions.map(x=>"("+x+")").join(" → ")+" → ("+selected+")");
  for(const[k,v]of Object.entries(E.aliases)){let t=v;for(const[a,b]of Object.entries(aliasMap))t=X.subst(t,{[a]:b});aliasMap[k]="("+t+")";dataTypes[k]="Nat → Nat";}
  E.conditions.forEach((t,n)=>put(E.conditionNames[n],t,{kind:"inherited branch condition",index:n+1}));
  typed("inherited width27",X.project(existing,E.paths.width27),"27≤N");
  snippet("exact width path",proof,"have hN27 : 27≤N := hExisting."+E.paths.width27.join("."));
  put("hN27","27≤N",{kind:"parent path",path:E.paths.width27});typed("retained U=N+1",resolve("hUN"),"U=N+1");
  room("column22 positive","0<22");room("column22 Q-width strict","22<U+3");room("whole-W back domain","22≤(U+3)+1");room("inherited guard domain","22<(U+3)+1");
  let inherited=0;
  for(const[key,name,n]of[["range","hRange",12],["one","hOne",12],["wholeFuture","hWhole",10],["nongrowingReturn","hReturn",12],["inlet","hInlet",10]]){
   const raw=X.project(existing,E.paths[key]),p=peel(raw,8,key+" eight conditions"),q=peel(p.result,n-8,key+" later conditions"),args=readCallAt(namedHave(proof,name),"hExisting."+E.paths[key].join("."),n).args;
   literal(name+" exact operand order",args,E.conditionNames.slice(0,n));
   [...p.conditions,...q.conditions].forEach((t,j)=>{typed(name+" operand "+(j+1),resolve(args[j]),t);typedArguments.push({call:name,index:j+1,argument:args[j],type:t,origin:"exact inherited Pal projection",path:E.paths[key]});});
   for(const[k,v]of Object.entries(p.aliases))typed(name+" same alias "+k,v,E.aliases[k]);
   literal(name+" complete ledger projection",X.strip(ledger.picked[key].raw),X.strip(raw));
   put(name,q.result,{kind:"inherited projection",path:E.paths[key]});inherited+=n;
  }
  literal("inherited total",inherited,56);
  const frame=destructure(proof,"SAME19 frame","hInlet.1",resolve("hInlet.1"),E.frameNames);
  frame.forEach((t,n)=>typed("same frame field "+(n+1),t,E.frameTypes[n]));
  const oneNames=["_hQL20","_hQL21","_hQB19","_hSL20","_hSB19","_hAux20","hOneRow"];
  destructure(proof,"retained Q1 row","hOne",resolve("hOne"),oneNames);
  const rowNames=["_hQ20","hQOne","hQL22","_hQB20","hQB21","_hS20","_hSEleven","_hSL21","hSL22","_hSB20","_hSB21","_hAux21"];
  destructure(proof,"all Q1 row fields","hOneRow",resolve("hOneRow"),rowNames);
  for(const[name,term]of[["hVL22","hReturn.2.2.1"],["hLow","hRange.1"],["hBack","hRange.2.1"]]){
   const t=haveType(proof,name);typed(name+" exact source projection",t,resolve(term));snippet(name+" actual proof",proof,"have "+name+" : "+t+" := "+term);put(name,t,{kind:"exact projection",term});
  }
  for(const[name,terms]of[["hQSVLow",["hQL22","hSL22","hVL22"]],["hQWBack",["hQB21","hWB22"]]]){
   if(name==="hQWBack")continue;
   const t=haveType(proof,name),fields=conjunctionPrefix(t,terms.length);terms.forEach((v,j)=>typed(name+" component "+j,resolve(v),fields[j]));snippet(name+" explicit tuple",proof,"⟨"+terms.join(",")+"⟩");put(name,t,{kind:"tuple",terms});
  }
  const wback=quantifier(resolve("hWhole.2.2.2.1"));literal("whole-W quantified index",wback.binders.map(b=>b.name),["i"]);
  const wbody=X.subst(wback.result,{i:"22"}),wd=X.split(wbody,"→");room("actual whole-W bound",wd[0]);
  const wcall=readCallAt(namedHave(proof,"hWB22"),"hWhole.2.2.2.1",2);
  literal("whole-W bound exact operands",wcall.args,["22","(by omega)"]);
  typed("hWB22 same whole W",haveType(proof,"hWB22"),wd[1]);put("hWB22",haveType(proof,"hWB22"),{kind:"existing whole-W universal bound",args:wcall.args});
  typedArguments.push({call:"hWhole.2.2.2.1",index:1,argument:"22",type:"Nat"},{call:"hWhole.2.2.2.1",index:2,argument:"(by omega)",type:wd[0],origin:"27<=N,U=N+1"});
  const qbtype=haveType(proof,"hQWBack"),qbfields=conjunctionPrefix(qbtype,2);
  ["hQB21","hWB22"].forEach((v,j)=>typed("hQWBack component "+j,resolve(v),qbfields[j]));snippet("hQWBack tuple",proof,"⟨hQB21,hWB22⟩");put("hQWBack",qbtype,{kind:"tuple"});
  const wholeQS=haveType(proof,"hWholeQS"),qs=quantifier(wholeQS),qsr=X.split(qs.result,"→"),qse=X.split(qsr[1],"=");
  typed("whole QS exact in-range domain",qsr[0],"i<U+3");typed("whole QS reflexivity",qse[0],qse[1]);snippet("whole QS literal callback",proof,"have hWholeQS : "+wholeQS+" :=\n    fun _ _ => rfl");put("hWholeQS",wholeQS,{kind:"global definitional in-range map"});
  const guards=resolve("hInlet.2.2.2.2.2");snippet("same inherited guard path",proof,"have hGuards := hInlet.2.2.2.2.2");
  put("hGuards",guards,{kind:"same inherited universal guards"});
  const gq=quantifier(guards),gb=X.split(X.subst(gq.result,{i:"22"}),"→");room("exact guard22 room",gb[0]);
  const gc=readCallAt(proof,"hGuards",2,proof.indexOf("(hGuards"));
  literal("single existing guard application",gc.args,["22","(by omega)"]);literal("one guard usage",count(proof,"(hGuards "),1);
  const gd=F.doubleSource.raw.match(/def DoubleLowGuard \(a s t : Nat\) : Prop :=\n([\s\S]*?)\n\n\/--/);
  if(!gd)throw Error("Exact Double definition");
  const gcall=readCallAt(gb[1].replace(/_root_\./g,""),"Direct196Nongrowth.DoubleLowGuard",3);
  const expansion=X.subst(gd[1].trim(),{a:"("+gcall.args[0]+")",s:"("+gcall.args[1]+")",t:"("+gcall.args[2]+")"});
  put("hGuards 22 (by omega)",expansion,{kind:"literal original DoubleLowGuard definition expansion",source:F.doubleSource.pin,unexpanded:gb[1]});
  typedArguments.push({call:"hGuards",index:1,argument:"22",type:"Nat"},{call:"hGuards",index:2,argument:"(by omega)",type:gb[0],origin:"retained width"});
  for(const[which,sig,asig,mod,ep,arity]of[["36",supplier,supplierAudit,E.supplierModule,E.supplierEndpoint,36],["35",joined,joinedAudit,E.joinedModule,E.joinedEndpoint,35]]){
   literal("supplier"+which+" public arity",sig.names.length,arity);literal("supplier"+which+" audit binders",asig.names,sig.names);
   literal("supplier"+which+" exact audit domain",nf(asig.domain),nf(sig.domain));typed("supplier"+which+" exact audit result",asig.result,sig.result);
   literal("supplier"+which+" fully applied audit",nf(asig.body),nf("by exact "+(which==="35"?"@":"")+mod+"."+ep+" "+sig.names.join(" ")));
  }
  supplier.parameters.slice(0,35).forEach((b,n)=>{literal("old35 operand name "+n,b.name,joined.parameters[n].name);literal("old35 operand type "+n,nf(b.type),nf(joined.parameters[n].type));});
  typed("whole joined35 result is retained",X.split(supplier.result,"∧")[0],joined.result);
  const suffix=X.split(supplier.result,"∧")[1];
  typed("conditional S11 exact free following ports",suffix,"s i=11 → q i=9 ∧ carry q (i+1)=0 ∧ backCarry q N i=1 ∧ backCarry q N (i+1)=1 ∧ i+1<N ∧ backCarry s (N+1) (i+1)=0 ∧ v i=3 ∧ w i=6+backCarry v (N+1) (i+1) ∧ 6≤w i ∧ w i≤7");
  const sc=checkApplication("new full36",proof,E.supplierCall,supplier,E.supplierArguments);
  typed("complete instantiated result equals entire appended branch",sc.result,selected);
  literal("primary argument total",parentCall.args.length+sc.args.length,60);
  literal("only supplier36 new imported application",count(proof,E.supplierCall),1);
  literal("no fresh proof choices",[...proof.matchAll(/\b(?:choose|Classical.choose)\b/g)].length,0);
  literal("ledger primary total",ledger.primaryArguments,60);literal("ledger inherited total",ledger.inheritedArguments,56);literal("ledger bound and guard total",ledger.rangeGuardArguments,4);
  literal("ledger exact original24",ledger.sameOriginal24,E.original24);
  literal("ledger exact paths",ledger.paths,E.paths);literal("ledger base path",ledger.projectionBase,[1,1]);
  literal("no additional original24 premises",ledger.newCallerPremises,[]);literal("no new guard index",ledger.newGuardIndices,[]);
  literal("ledger futureW identity",ledger.futureW,"nextColumns vv ((U+3)+1), not the earlier canonical w");
  const ar=JSON.parse(F.authorReport.raw),ae=JSON.parse(F.authorExecution.raw),af=JSON.parse(F.authorFailure.raw),ac=JSON.parse(F.authorCorrection.raw),am=JSON.parse(F.authorMarker.raw);
  literal("author checks",ar.checks,301);literal("author selected comparisons",ae.selectedComparisons,1);literal("author failed reader count",ae.failedComparisons,1);
  literal("author source corrections",ae.sourceCorrections,0);literal("author audit corrections",ae.auditCorrections,0);
  literal("author exact failed reader",af.error,"TypeError: s is not iterable");
  literal("author reader correction leaves source",ac.sourceChanges,0);literal("author reader correction leaves audit",ac.auditChanges,0);
  literal("unexecuted marker correction",am.comparisonInvocationsBeforeCorrection,0);
  literal("immutable author supplier36 pending",ledger.qualifications.supplier36,"AUTHOR135_12_SOURCE_ONLY_INDEPENDENT_PENDING");
  literal("immutable author joined35 pending",ledger.qualifications.joined35,"AUTHOR418_14_SOURCE_ONLY_INDEPENDENT_PENDING");
  findings.push(
   "Whole original24 source domain and fully applied imported audit retained exactly.",
   "Complete parent872d Pal result and complete conditional clock map retained by literal forward/inverse.",
   "Same eight canonical witnesses and matchedStop reused without a fresh choice.",
   "All12 local branch conditions remain conclusion-side.",
   "Inherited27<=N and U=N+1 discharge every new room obligation.",
   "All56 inherited condition operands were checked against independently projected complete parent types.",
   "All19 forward-frame fields retain the same functions, clocks and admissibility.",
   "FutureW is exactly nextColumns of futureV; it is not the earlier canonical w.",
   "The exact whole-W bound supplies reflected W22 zero, with its original finite-width domain.",
   "D/U/R and Q/S/V low bits and reflected inlets come from exact parent projections.",
   "Only the inherited guard22 is consumed, with literal original DoubleLowGuard expansion.",
   "All36 supplier operands and all24 parent operands are fully type-compared.",
   "Six current maps and the whole Q-to-S callback are definitionally the same maps.",
   "The entire joined35 conclusion remains in the output; no generic scalar proof was rerun.",
   "The S22=11 conditional keeps its exact ten following fields and free V-reflected23.",
   "Joined35 and Following36 remain author-only in held records; this transport review does not promote their proofs.",
   "Author reader failures and unexecuted marker repair remain preserved; actual source/audit unchanged.",
   "One new comparison, SOURCE_ONLY_UNCOMPILED; prior full15 replay-timeout and Drafts-import qualifications remain."
  );
 }catch(e){error=String(e.stack||e);}
 return{schema:"verification387-actual36-incremental-source-review-v1",status:error?"FAILED_REVIEW_SOURCE_ONLY":"PASS_SOURCE_ONLY_UNCOMPILED",
 target:E.id,module:E.module,endpoint:E.endpoint,source:pin3(F.source.pin),audit:pin3(F.audit.pin),parent_source:pin3(F.parentSource.pin),parent_audit:pin3(F.parentAudit.pin),
 checks:checks.length,passed:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length,findings:findings.length,check_records:checks,typed_arguments:typedArguments,
 calls:callRecords,projections:projectionRecords,index_certificates:timeCertificates,findings_detail:findings,error,
 source_comparisons:1,source_corrections:0,audit_corrections:0,native:0,host:0,activation:0,old_suite_replay:0,generic_scalar_replay:0,
 qualification:"Static transport/API review only. Joined35 and Following36 proofs remain independently pending in held records. Prior native timeout and exact Drafts import qualifications remain unpromoted."};
}
