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

function reviewConditionalClock(I) {
 const E=I.expectations,F=I.files,P=e3Parser(),L=e3Linear(P);
 const checks=[],typedArguments=[],callRecords=[],projectionRecords=[],canonicalTransports=[],timeCertificates=[],stateRecords=[],findings=[];
 let error=null;
 const ordered=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(ordered):Object.fromEntries(Object.keys(x).sort().map(k=>[k,ordered(x[k])]))):x;
 const equal=(a,b)=>JSON.stringify(ordered(a))===JSON.stringify(ordered(b));
 const brief=x=>typeof x==="string"&&x.length>1500?{complete_identity:U.pin(x),first:x.slice(0,80),last:x.slice(-80)}:x;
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
 try {

  for(const[k,v]of Object.entries(F)){
   must("custody",k+" exact whole bytes",U.pin(v.raw),pin3(v.pin));
   must("custody",k+" held whole readback",v.custody.whole_read,true);
  }
  for(const[k,p]of Object.entries(E.fixed))literal("selected "+k,F[k].pin.git_blob,p);
  const src=F.source.raw,aud=F.audit.raw,core=declaration(src,E.core),actual=declaration(src,E.actual);
  const parent=declaration(F.parent.raw,E.parent),coreAudit=declaration(aud,"audit_"+E.core),actualAudit=auditUniversal(aud),parentAudit=auditUniversal(F.parentAudit.raw);
  const metadata=JSON.parse(F.metadata.raw),ledger=JSON.parse(F.ledger.raw),inverse=JSON.parse(F.inverse.raw);
  literal("only two public declarations",Object.keys(U.declarations(src)),[E.core,E.actual]);
  must("scope","no private supplier proof copied",Object.values(U.declarations(src)).some(d=>d.private),false);
  must("scope","no proof holes or new axioms",/\b(?:sorry|admit|axiom|unsafe)\b/.test(src.replace(/\/-[\s\S]*?-\//g,"")),false);
  literal("imports",[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[E.parentModule,"P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
  literal("audit import",[...aud.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[E.module]);
  for(const text of[src,aud]){
   snippet("namespace visibility",text,"open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory");
   snippet("explicit autoImplicit setting",text,"set_option autoImplicit false");
  }
  literal("source axiom queries",[...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[E.core,E.actual]);
  literal("imported full axiom queries",[...aud.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[E.module+"."+E.core,E.module+"."+E.actual]);
  literal("core full17 names",core.names,E.core17);
  literal("actual full24 names",actual.names,E.original24);
  literal("old full24 names",parent.names,E.original24);
  literal("whole original domain",actual.domain,parent.domain);
  literal("audit original24 names",actualAudit.names,E.original24);
  literal("whole expanded audit domain",actualAudit.domain,parentAudit.domain);
  literal("actual source and audit binders",nf(actual.domain),nf(actualAudit.domain));
  const sourceSplit=X.split(actual.result,"∧"),auditSplit=X.split(actualAudit.result,"∧");
  literal("whole source parent result inverse",X.strip(sourceSplit[0]),X.strip(parent.result));
  literal("whole audit parent result inverse",X.strip(auditSplit[0]),X.strip(parentAudit.result));
  literal("new source/audit conditional",X.strip(sourceSplit[1]),X.strip(auditSplit[1]));
  for(const [label,x,y]of[
   ["inverse source domain",inverse.sourceDomain,actual.domain],
   ["inverse audit prefix",inverse.auditPrefix,actualAudit.prefix],
   ["inverse whole source result",inverse.sourceLeftResult,X.strip(sourceSplit[0])],
   ["inverse whole audit result",inverse.auditLeftResult,X.strip(auditSplit[0])],
   ["inverse new conditional",inverse.newConditional,X.strip(sourceSplit[1])]
  ])literal(label,x,y);
  for(const[k,f]of[["source","source"],["audit","audit"],["parentSource","parent"],["parentAudit","parentAudit"]])must("inverse",k,pin3(inverse[k]),pin3(F[f].pin));
  literal("metadata module",metadata.module,E.module);
  literal("metadata full arities",metadata.endpoints.map(e=>e.arity),[17,24]);
  for(const[k,f]of[["source","source"],["audit","audit"]])must("metadata",k,pin3(metadata[k]),pin3(F[f].pin));
  for(const[k,f]of[["parent","parent"],["frame","frame"],["canonicalUniqueness","uniqueness"],["foundation","foundation"]])must("dependency-binding",k,pin3(metadata.dependencies[k]),pin3(F[f].pin));
  literal("dependency native qualifications",metadata.dependencyNative,{parent:0,frame:"UNBOUND",canonicalUniqueness:"UNBOUND_EXACT_DRAFT_IMPORT"});
  literal("core fully applied audit header",nf(coreAudit.binders),nf(core.binders));
  typed("core fully applied audit result",coreAudit.result,core.result);
  literal("core audit complete caller",nf(coreAudit.body),nf("by exact "+E.module+"."+E.core+" "+E.core17.join(" ")));
  literal("actual audit complete caller",nf(actualAudit.body),nf("by intro "+E.original24.join(" ")+" exact "+E.module+"."+E.actual+" "+E.original24.join(" ")));
  const coreFields=chain(core.result);
  literal("core result field count",coreFields.length,11);
  coreFields.forEach((t,n)=>typed("core result field "+(n+1),t,E.coreFields[n]));
  core.parameters.forEach((b,n)=>typed("core binder "+b.name,b.type,E.coreTypes[n]));
  const q=quantifier(sourceSplit[1]);literal("conditional universal names",q.binders.map(b=>b.name),E.conditionalNames);
  q.binders.forEach((b,n)=>typed("conditional data "+b.name,b.type,E.conditionalTypes[n]));
  const arrows=chain(q.result,"→");literal("conditional premises plus result",arrows.length,10);
  arrows.slice(0,9).forEach((p,n)=>typed("conditional premise "+E.conditionalHypNames[n],p,E.conditionalHyps[n]));
  const conditionalFields=chain(arrows[9]);
  const expectedConditional=["t=T-6","104≤t","t+7=T+1","T=t+6",...E.coreFields.slice(3).map(t=>X.subst(t,{g:"gGlobal",e:"eGlobal",d:"dGlobal"}))];
  literal("conditional result field count",conditionalFields.length,12);
  conditionalFields.forEach((t,n)=>typed("conditional result "+(n+1),t,expectedConditional[n]));
  literal("metadata core domain",metadata.endpoints[0].domain,core.domain);
  literal("metadata core result",metadata.endpoints[0].result,core.result);
  literal("metadata actual domain",metadata.endpoints[1].domain,actual.domain);
  literal("metadata actual result",metadata.endpoints[1].result,actual.result);
  const declaredAliases=Object.fromEntries([...core.body.matchAll(/^  let (\w+) := (.+)$/gm)].map(m=>[m[1],m[2]]));
  literal("all ten same-state aliases",declaredAliases,E.aliases);
  for(const[k,v]of Object.entries(E.aliases)){let expanded=v;for(const[a,b]of Object.entries(aliasMap))expanded=X.subst(expanded,{[a]:b});aliasMap[k]="("+expanded+")";dataTypes[k]="Nat → Nat";}
  for(const b of core.parameters){if(b.type==="Nat"||nf(b.type)==="Nat→Nat")dataTypes[b.name]=b.type;else put(b.name,b.type,{kind:"core caller"});}
  const canonical=declaration(F.foundation.raw,"canonical_admissible"),frame=declaration(F.frame.raw,"high_seventeen_zero_full_frame");
  const representation=declaration(F.foundation.raw,"iterPairs_representation"),uniqueness=declaration(F.uniqueness.raw,"canonical_columns_agree");
  literal("Foundation canonical interface",canonical.names,["n","d","L","hc"]);
  literal("Foundation representation interface",representation.names,["n","d","q","L","k","hcan","hrep"]);
  literal("bounded uniqueness interface",uniqueness.names,["n","d","e","L","W","hd","he"]);
  typed("canonical admissibility result",canonical.result,"Admissible L (columnSum d L)");
  typed("representation complete existential contract",representation.result,"∃ e, Canonical (orbit n k) e (iterPairs q L k).1 ∧ (∀ i, i<(iterPairs q L k).1 → columnSum e (iterPairs q L k).1 i=(iterPairs q L k).2 i)");
  typed("uniqueness complete bounded result",uniqueness.result,"L=W ∧ ∀ i, i<L → columnSum d L i=columnSum e W i");
  const adm=checkApplication("canonical seed admissibility",core.body,"NormalizationBridge.canonical_admissible",canonical,["orbit 196 ((T-6)-3)","f","U","hf"]);
  typed("hAdm exact type",haveType(core.body,"hAdm"),adm.result);put("hAdm",adm.result,{kind:"Foundation full4"});
  const fr=checkApplication("same seven-step frame",core.body,"HighSeventeenZeroForwardGuard.high_seventeen_zero_full_frame",frame,["ff","U","hAdm","hRoom","hPrefix","hF7","hF8"]);
  let frameResult=fr.result;const frameLets={};
  for(;;){const m=/^\s*let\s+(\w+)\s*:=\s*([^\n]+)\n/.exec(frameResult);if(!m)break;frameLets[m[1]]="("+X.subst(m[2].trim(),frameLets)+")";frameResult=frameResult.slice(m[0].length);}
  frameResult=X.subst(frameResult,frameLets);
  const frameFields=chain(frameResult);
  literal("complete frame fields",frameFields.length,19);
  snippet("complete frame destructuring",core.body,"rcases hFrame with ⟨"+E.frameNames.join(",")+"⟩");
  frameFields.forEach((t,n)=>{typed("frame field "+E.frameNames[n],t,E.frameFields[n]);put(E.frameNames[n],E.frameFields[n],{kind:"frame conjunction",field:n+1});});
  snippet("whole seven-pair equality",core.body,"change iterPairs ff U 7=(U+4,ss) at hSeven");

  const widthRows=[
   ["hFW","ff","U","U+1","hFG",1],["hAW","aa","U+1","U+2","hAG",1],["hEW","ee","U+2","U+3","hEG",1],
   ["hDW","dd","U+3","U+3","hDNG",0],["hUW","uu","U+3","U+3","hUNG",0],["hRW","rr","U+3","U+3","hRNG",0],
   ["hSW","ss","U+4","U+4","hSNG",0],["hVW","vv","U+4","U+4","hVNG",0]
  ];
  snippet("exact Foundation width definition",H.block(F.foundation.raw,"nextWidth"),"if carry q L = 0 then L else L + 1");
  for(const[n,q,w,next,mode,bit]of widthRows){
   const ty="nextWidth "+q+" ("+w+")="+next;
   typed(n+" displayed type",haveType(core.body,n),ty);
   typed(n+" exact carry mode",resolve(mode),"carry "+q+" ("+w+")="+bit);
   snippet(n+" width reduction",namedHave(core.body,n),"unfold nextWidth");
   snippet(n+" mode branch",namedHave(core.body,n),bit?"exact if_neg (by omega)":"exact if_pos "+mode);
   typed(n+" selected width arithmetic",bit?"("+w+")+1":w,next);
   put(n,ty,{kind:"nextWidth definition",carry_mode:mode,bit});
  }
  const states=[
   ["hOne",1,"U+1","aa",null,"ff","U","hFW"],
   ["hTwo",2,"U+2","ee","hOne","aa","U+1","hAW"],
   ["hThree",3,"U+3","dd","hTwo","ee","U+2","hEW"],
   ["hFour",4,"U+3","uu","hThree","dd","U+3","hDW"],
   ["hFive",5,"U+3","rr","hFour","uu","U+3","hUW"],
   ["hSix",6,"U+3","qq","hFive","rr","U+3","hRW"],
   ["hEight",8,"U+4","vv","hSeven","ss","U+4","hSW"],
   ["hNine",9,"U+4","ww","hEight","vv","U+4","hVW"]
  ];
  snippet("exact Foundation pair recurrence",H.block(F.foundation.raw,"iterPairs"),"| k+1 => let prev := iterPairs q L k");
  snippet("exact Foundation pair transition",H.block(F.foundation.raw,"iterPairs"),"(nextWidth prev.2 prev.1, nextColumns prev.2 prev.1)");
  for(const[n,k,w,q,prev,oldQ,oldW,widthFact]of states){
   const type="iterPairs ff U "+k+"=("+w+","+q+")",block=namedHave(core.body,n);
   typed(n+" whole pair type",haveType(core.body,n),type);
   if(prev){
    typed(n+" previous whole state",resolve(prev),"iterPairs ff U "+(k-1)+"=("+oldW+","+oldQ+")");
    snippet(n+" exact recursive expansion",block,"change (nextWidth (iterPairs ff U "+(k-1)+").2 (iterPairs ff U "+(k-1)+").1, nextColumns (iterPairs ff U "+(k-1)+").2 (iterPairs ff U "+(k-1)+").1)=("+w+","+q+")");
    snippet(n+" previous-state substitution",block,"rw ["+prev+"]");
    snippet(n+" same nextColumns state",block,"change (nextWidth "+oldQ+" ("+oldW+"),"+q+")=("+w+","+q+")");
   }else snippet(n+" initial pair recurrence",block,"change (nextWidth ff U,nextColumns ff U)=(U+1,aa)");
   typed(n+" next-state alias",q,"nextColumns "+oldQ+" ("+oldW+")");
   snippet(n+" exact width fact",block,"rw ["+widthFact+"]");
   put(n,type,{kind:"iterPairs successor",previous:prev,width:widthFact});
   stateRecords.push({name:n,iteration:k,width:w,state:q,previous:prev});
  }
  for(const[n,p,k,w]of[["hSixWidth","hSix",6,"U+3"],["hSevenWidth","hSeven",7,"U+4"],["hNineWidth","hNine",9,"U+4"]]){
   const type="(iterPairs ff U "+k+").1="+w;
   typed(n+" type",haveType(core.body,n),type);snippet(n+" first projection",namedHave(core.body,n),"congrArg Prod.fst "+p);
   put(n,type,{kind:"whole-pair first projection",pair:p});
  }
  for(const [label,expr]of[["local time lower","104≤T-6"],["exact six-step delay","T=(T-6)+6"],["future palindrome clock","(T-6)+7=T+1"],["six iteration clock","(T-6)-3+6=T-3"],["seven iteration clock","(T-6)-3+7=T-3+1"],["nine iteration clock","(T-6)-3+9=T"],["middle time minus two","T-3+1=T-2"],["actual subtract six","(t+6)-6=t"],["actual add one","(t+6)+1=t+7"]])clockCertificate(label,expr);
  let repPosition=0,agreePosition=0;
  const transports=[
   {id:"G",step:6,target:"T-3",w:"U+3",global:"globalWidth",digit:"g",witness:"g0",input:"hg",at:"hGAt",rep:"hRepG",canon:"hG0",widthFact:"hSixWidth",width:"hGlobalWidth",agree:"hGAgree",columns:"hGColumns"},
   {id:"E",step:7,target:"T-3+1",w:"U+4",global:"ell",digit:"e",witness:"e0",input:"he",at:"hEAt",rep:"hRepE",canon:"hE0",widthFact:"hSevenWidth",width:"hEll",agree:"hEAgree",columns:"hEColumns"},
   {id:"D",step:9,target:"T",w:"U+4",global:"ell",digit:"d",witness:"d0",input:"hd",at:"hDAt",rep:"hRepD",canon:"hD0",widthFact:"hNineWidth",width:"hEndWidth",agree:"hDAgree",columns:"hDColumns"}
  ];
  for(const t of transports){
   const app=checkApplication(t.id+" iterated canonical representation",core.body,"iterPairs_representation",representation,["orbit 196 ((T-6)-3)","f","ff","U",""+t.step,"hf","fun _ _ => rfl"],repPosition);repPosition=app.end;
   const ex=quantifier(app.result);literal(t.id+" existential witness",ex.kind,"∃");
   const unpack=chain(X.subst(ex.result,{[ex.binders[0].name]:t.witness}));
   literal(t.id+" representation returns two fields",unpack.length,2);
   const rawWidth="(iterPairs ff U "+t.step+").1";
   typed(t.id+" numeric represented orbit",unpack[0],"Canonical (orbit (orbit 196 ((T-6)-3)) "+t.step+") "+t.witness+" "+rawWidth);
   typed(t.id+" represented bounded columns",unpack[1],"∀ i,i<"+rawWidth+" → columnSum "+t.witness+" "+rawWidth+" i=(iterPairs ff U "+t.step+").2 i");
   snippet(t.id+" exact existential destructuring",core.body,"obtain ⟨"+t.witness+","+t.canon+","+t.rep+"⟩ := iterPairs_representation");
   snippet(t.id+" width transport to both representation fields",core.body,"rw ["+t.widthFact+"] at "+t.canon+" "+t.rep);
   dataTypes[t.witness]="Nat → Nat";
   const at="Canonical (orbit 196 ("+t.target+")) "+t.witness+" ("+t.w+")";
   typed(t.id+" canonical target type",haveType(core.body,t.at),at);
   const block=namedHave(core.body,t.at);
   snippet(t.id+" exact time normalization",block,"have hTime : (T-6)-3+"+t.step+"="+t.target+" := by omega");
   snippet(t.id+" orbit-add orientation",block,"rw [← LychrelCertificates.orbit_add,hTime] at "+t.canon);
   snippet(t.id+" canonical witness preserved",block,"exact "+t.canon);
   put(t.at,at,{kind:"represented canonical orbit",step:t.step,clock_certificate:t.id});
   const ag=checkApplication(t.id+" bounded canonical uniqueness",core.body,"DecimalPrefixObstruction.canonical_columns_agree",uniqueness,["orbit 196 ("+t.target+")",t.witness,t.digit,"("+t.w+")",t.global,t.at,t.input],agreePosition);agreePosition=ag.end;
   const agFields=chain(ag.result);literal(t.id+" uniqueness two fields",agFields.length,2);
   typed(t.id+" same width",agFields[0],t.w+"="+t.global);
   typed(t.id+" same bounded canonical row",agFields[1],"∀ i,i<"+t.w+" → columnSum "+t.witness+" ("+t.w+") i=columnSum "+t.digit+" "+t.global+" i");
   put(t.width,t.w+"="+t.global,{kind:"canonical uniqueness width",call:t.id});
   put(t.agree,agFields[1],{kind:"canonical uniqueness bounded columns",call:t.id});
   const repTy="∀ i,i<"+t.w+" → columnSum "+t.witness+" ("+t.w+") i=(iterPairs ff U "+t.step+").2 i";
   put(t.rep,repTy,{kind:"representation at exact width",call:t.id});
   const columnsTy="∀ i,i<"+t.global+" → (iterPairs ff U "+t.step+").2 i=columnSum "+t.digit+" "+t.global+" i";
   typed(t.id+" final bounded columns",haveType(core.body,t.columns),columnsTy);
   const colBlock=namedHave(core.body,t.columns);snippet(t.id+" arbitrary in-range index",colBlock,"intro i hi");
   snippet(t.id+" internally transported range",colBlock,"have hiLocal : i<"+t.w+" := by omega");
   const cf={hi:P.parse("i<"+t.global),width:P.parse(t.w+"="+t.global)};
   const cert=L.certificate(P.parse("i<"+t.w),[{fact:"hi"},{fact:"width"}],n=>cf[n]);
   must("canonical-range",t.id+" universal width substitution",cert.ok,true);
   timeCertificates.push({kind:"bounded-range-transport",call:t.id,certificate:cert});
   snippet(t.id+" direction of both equalities",colBlock,"exact ("+t.rep+" i hiLocal).symm.trans ("+t.agree+" i hiLocal)");
   put(t.columns,columnsTy,{kind:"bounded equality transitivity",representation:t.rep,uniqueness:t.agree});
   canonicalTransports.push({...t,represented_column_type:repTy,width_equality:resolve(t.width),uniqueness_column_type:resolve(t.agree),result:columnsTy,range_certificate:cert,total_function_equality:false});
  }
  snippet("full11 core construction",core.body,"exact ⟨by omega,by omega,by omega,hGlobalWidth.symm,hEll.symm,hSixWidth.trans hGlobalWidth,hSevenWidth.trans hEll,hNineWidth.trans hEndWidth,hGColumns,hEColumns,hDColumns⟩");
  const finalCore=["104≤T-6","T=(T-6)+6","(T-6)+7=T+1","globalWidth=U+3","ell=U+4","(iterPairs ff U 6).1=globalWidth","(iterPairs ff U 7).1=ell","(iterPairs ff U 9).1=ell",resolve("hGColumns"),resolve("hEColumns"),resolve("hDColumns")];
  finalCore.forEach((t,n)=>typed("constructed core field "+(n+1),t,coreFields[n]));

  for(const b of actual.parameters){if(b.type==="Nat"||nf(b.type)==="Nat→Nat")dataTypes[b.name]=b.type;else put(b.name,b.type,{kind:"unchanged actual caller"});}
  const parentAlias=E.parentModule.split(".").pop()+"."+E.parent;
  const par=checkApplication("complete original24 parent",actual.body,parentAlias,parent,E.original24);
  snippet("whole parent first conjunct",actual.body,"refine ⟨hParent,?_⟩");
  snippet("only conditional new inputs",actual.body,"intro "+[...E.conditionalNames,...E.conditionalHypNames].join(" "));
  for(let n=0;n<q.binders.length;n++)dataTypes[q.binders[n].name]=q.binders[n].type;
  arrows.slice(0,9).forEach((t,n)=>put(E.conditionalHypNames[n],t,{kind:"conclusion-side conditional input"}));
  typed("actual hTau type",haveType(actual.body,"hTau"),"t=T-6");
  snippet("actual hTau exact congruence",namedHave(actual.body,"hTau"),"(congrArg (fun n : Nat => n-6) hSync).symm");
  put("hTau","t=T-6",{kind:"Nat subtraction congruence",source:"hSync",certificate:"actual subtract six"});
  typed("actual palindrome-clock type",haveType(actual.body,"hPalClock"),"t+7=T+1");
  snippet("actual palindrome-clock congruence",namedHave(actual.body,"hPalClock"),"congrArg (fun n : Nat => n+1) hSync.symm");
  put("hPalClock","t+7=T+1",{kind:"addition congruence",source:"hSync",certificate:"actual add one"});
  snippet("same seed canonical witness",actual.body,"have hfAt := hf\n  rw [hTau] at hfAt");
  put("hfAt",X.subst(resolve("hf"),{t:"T-6"}),{kind:"canonical clock substitution",source:"hf",equality:"hTau"});
  typed("hfAt exact required input",resolve("hfAt"),"Canonical (orbit 196 ((T-6)-3)) f U");
  const coreCall=checkApplication("actual conditional full17",actual.body,E.core,core,["T","U","globalWidth","ell","f","gGlobal","eGlobal","dGlobal","hT","hfAt","hG","hE","hD","hRoom","hPrefix","hF7","hF8"]);
  put("hBound",coreCall.result,{kind:"full17 core application"});
  typed("hTauBound statement",haveType(actual.body,"hTauBound"),"104≤t");
  snippet("hTauBound clock transport",namedHave(actual.body,"hTauBound"),"rw [hTau]\n    exact hBound.1");
  typed("hTauBound core source",resolve("hBound.1"),"104≤T-6");
  typed("entire eight-field core tail",resolve("hBound.2.2.2"),conditionalFields.slice(4).map(t=>"("+t+")").join(" ∧ "));
  snippet("entire actual conditional tuple",actual.body,"exact ⟨hTau,hTauBound,hPalClock,hSync,hBound.2.2.2⟩");
  literal("total new source calls",callRecords.length,10);
  literal("all explicit source operands",typedArguments.length,94);
  const normalizedName=s=>s.replace(/^P196\.Direct196Nongrowth\./,"");
  literal("ledger call count",ledger.calls.length,10);
  callRecords.forEach((c,n)=>{
   literal("ledger theorem "+n,normalizedName(c.theorem),normalizedName(ledger.calls[n].theorem));
   literal("ledger arity "+n,c.arity,ledger.calls[n].arity);
   literal("ledger actual operands "+n,c.args.map(x=>nf(X.strip(x))),ledger.calls[n].args.map(x=>nf(X.strip(x))));
  });
  literal("ledger total",ledger.totalAppliedArguments,94);
  literal("ledger original24",ledger.sameOriginal24,E.original24);
  literal("ledger witnesses and matched stop",ledger.sameWitnesses,["j","k","m","w","J","K","N","Q","matchedStop"]);
  literal("ledger conditional entry",ledger.conditionalEntry,X.strip(sourceSplit[1]));
  literal("no additional actual premise",ledger.scope.newOriginalCallerPremises,[]);
  const originalNames=["j","k","m","w","J","K","N","Q","matchedStop"];
  for(const name of originalNames)must("parent-preservation","retained occurrence count "+name,count(X.strip(sourceSplit[0]),name),count(X.strip(parent.result),name));
  const parentPeer=JSON.parse(F.parentPeer.raw),parentReport=JSON.parse(F.parentReport.raw),framePeer=JSON.parse(F.framePeer.raw),frameReport=JSON.parse(F.frameReport.raw);
  literal("closed parent checks/findings",[parentPeer.checks,parentPeer.findings],[460,16]);
  literal("closed frame checks/findings",[framePeer.checks,framePeer.findings],[237,12]);
  literal("parent report source",parentReport.source.git_blob,F.parent.pin.git_blob);
  literal("frame report source",framePeer.source.git_blob,F.frame.pin.git_blob);
  must("reused-authority","no parent proof execution",I.old_suite_replay,0);
  const authorExec=JSON.parse(F.authorExecution.raw),authorHistory=JSON.parse(F.authorCorrection.raw);
  const oldCheck=F.authorCheckerR0.raw,newCheck=F.authorChecker.raw;
  literal("author preflight unique exact edit",count(oldCheck,authorHistory.old),1);
  literal("author preflight forward",oldCheck.replace(authorHistory.old,authorHistory.new),newCheck);
  literal("author preflight inverse",newCheck.replace(authorHistory.new,authorHistory.old),oldCheck);
  literal("author preflight invocations",authorHistory.originalInvocations,0);
  literal("actual author failed comparisons",authorExec.failedComparisons,0);
  literal("author source/audit corrections",[authorExec.sourceCorrections,authorExec.auditCorrections],[0,0]);
  literal("author complete selected comparisons",authorExec.selectedComparisons,2);
  literal("author two report identities",pin3(authorExec.report1),pin3(authorExec.report2));
  literal("author report bound",authorExec.report1.git_blob,F.authorReport.pin.git_blob);
  literal("author checker bound",authorExec.checker.git_blob,F.authorChecker.pin.git_blob);
  const buildExec=JSON.parse(F.buildExecution.raw);
  must("scope","candidate source is not a native result",metadata.native,0);
  const global=JSON.parse(F.globalApplication.raw);
  literal("global fragment adapter binding",pin3(global.adapterSource),pin3(F.source.pin));
  literal("global fragment spec binding",pin3(global.specification),pin3(F.leanSpec.pin));
  literal("global fragment is specification only",global.status,"SOURCE_APPLICATION_FRAGMENT_NOT_A_SEED_SUPPLIER_OR_COMPILED_GLOBAL_THEOREM");
  literal("global fragment exact target",global.goalInExactSpecification,"Audit295.Original24GlobalInterface.ReturnBindingObligation");
  const fragArgs=["T","q.U","W","ell","q.f","G","E","D","hCommon.1","q.hf","hG","hE","hCommon.2.1","hEntry.2.1","hEntry.2.2.1","hEntry.2.2.2.2.1","hEntry.2.2.2.2.2"];
  const frag=readCallAt(global.fragment,E.module+"."+E.core,17);
  literal("conditional fragment full17 order",frag.args.map(nf),fragArgs.map(nf));
  snippet("conditional fragment output projections",global.fragment,"exact ⟨hMap.2.1,hMap.2.2.2⟩");
  const spec=F.leanSpec.raw;
  snippet("no universal seed supplied",spec,"def UniversalSeedSupplierObligation : Prop :=");
  snippet("conditional selected q",spec,"(q : Original24Inputs (T - 6))");
  snippet("global endpoint remains only a definition",spec,"def ReturnBindingObligation : Prop :=");
  literal("no total digit equality claim",global.noTotalDigitEquality,true);
  literal("unactivated old stop guard",global.doesNotActivateThirteenStopGuard,true);
  literal("unproved global tasks retained",global.notEstablished,["UniversalSeedSupplierObligation","SelectedSeedFalseObligation","ComplementSeedFalseObligation","Any later original24 guard complement","Other K3 fine cases","Other six coarse cases"]);
  literal("nested prior-profile genealogy is not re-reviewed",global.projectionFields.length,7);
  findings.push(
   "The original24 domain, complete old source result and expanded imported-audit result are literal retained parents. No new original caller premise is present.",
   "The full17 core retains every data and canonical hypothesis, the lower-time hypothesis, room, seven-column prefix and both following column hypotheses.",
   "The new actual conclusion quantifies the global clock and three canonical rows. Selection remains a premise of the new conditional.",
   "The reused full7 frame supplies the complete SAME iteration7 pair and all nineteen frame fields; it is not replaced by a width-only projection.",
   "Eight exact nextWidth reductions and eight successor constructions preserve the same functions and the three nongrowing clocks. Iteration7 is the retained frame equality.",
   "The iteration6,7,9 widths are exact first projections of the SAME pairs.",
   "All Nat subtraction uses in the three represented time shifts are justified for every T>=110 by affine slack certificates.",
   "Each of the three full7 representation calls uses the original numeric seed and the reflexive column representation of that seed.",
   "Each full7 canonical uniqueness call uses the same numeric orbit, exact width and represented witness. Its returned range is transported through its own width equality.",
   "All three output column equalities are bounded by the corresponding physical width. No total digit-function equality is concluded.",
   "The actual wrapper derives t=T-6 and the future-clock equality from its explicit synchronization equality and applies the full17 core without losing its eight-field tail.",
   "All ten new source applications and all94 explicit arguments were checked. Both imported audit applications retain all41 arguments and both fully qualified axiom queries.",
   "The parent460/16 and frame237/12 source reviews are reused without executing their old proofs or checks.",
   "The Drafts PrefixObstruction import remains UNBOUND_EXACT_DRAFT_IMPORT; this source-only review does not admit that module or the adapter natively.",
   "The global application remains a specification-only conditional fragment. The seven inherited profile declarations, universal seed supply, global False and guard-complement closures are outside this review.",
   "The unexecuted author audit-boundary correction is preserved exactly. No candidate source/audit correction or native execution is claimed."
  );
 } catch(e) {error=String(e.message||e);checks.push({group:"execution",label:"review stopped at first unresolved check",ok:false,error});}
 return{
  schema:"verification387-conditional-clock-report-v1",reviewer:"verification_route logical387",decision:error?"FAIL_SOURCE_REVIEW":"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",error,
  checks:checks.filter(x=>x.ok).length,findings:findings.length,source:F.source.pin,audit:F.audit.pin,module:E.module,endpoints:[{name:E.core,arity:17,status:error?"UNRESOLVED":"SOURCE_REVIEWED"},{name:E.actual,arity:24,status:error?"UNRESOLVED":"SOURCE_REVIEWED"}],
  complete_input_identity:U.pin(JSON.stringify(I,null,2)+"\n"),check_records:checks,typed_arguments:typedArguments,new_calls:callRecords,projections:projectionRecords,states:stateRecords,clock_certificates:timeCertificates,canonical_transports:canonicalTransports,substantive_findings:findings,
  source_call_arguments:typedArguments.length,source_calls:callRecords.length,imported_audit_arguments:41,global_fragment_arguments:17,global_fragment_status:"CONDITIONAL_SPECIFICATION_ONLY_PRIOR_PROFILE_GENEALOGY_NOT_REPLAYED",
  reused:{parent460:F.parentPeer.pin,frame237:F.framePeer.pin,foundation:F.foundation.pin,canonical_uniqueness_source:F.uniqueness.pin},
  source_qualification:{native:0,host:0,old_suite_replay:0,source_edits:0,audit_edits:0,frame_native:"UNBOUND",canonical_uniqueness_native:"UNBOUND_EXACT_DRAFT_IMPORT",global_seed_or_false:false}
 };
}
