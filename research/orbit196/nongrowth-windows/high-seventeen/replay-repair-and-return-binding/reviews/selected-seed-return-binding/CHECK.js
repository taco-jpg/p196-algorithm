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


function reviewReturnBinding(I) {
 const F=I.files,P=e3Parser();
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
 let aliasMap={Digits:"(Nat → Nat)"};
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

 function removeComments(s){let out="",i=0,depth=0;while(i<s.length){if(depth){if(s.slice(i,i+2)==="/-"){depth++;i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;i+=2;}else{out+=s[i]==="\n"?"\n":" ";i++;}}else if(s.slice(i,i+2)==="/-"){depth=1;i+=2;}else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;}else out+=s[i++];}if(depth)throw Error("Unclosed Lean comment");return out;}
 function named(raw,kind,name){const clean=removeComments(raw),m=new RegExp("^"+kind+"\\s+"+name+"\\b","m").exec(clean);if(!m)throw Error("Missing "+kind+" "+name);const tail=clean.slice(m.index),n=/\n(?:(?:private\s+)?(?:theorem|def|abbrev|structure)|namespace|end|#print|example)\b/.exec(tail);return tail.slice(0,n?n.index:tail.length).trim();}
 function definition(raw,name){const b=named(raw,"def",name),at=b.indexOf(":=");if(at<0)throw Error("Missing definition assignment "+name);const header=b.slice(0,at);return{header,parameters:H.binders(header,name),value:b.slice(at+2).trim()};}
 function structure(raw,name){const b=named(raw,"structure",name),p=b.indexOf("where");if(p<0)throw Error("Missing structure where "+name);const head=b.slice(0,p),tail=b.slice(p+5),fields={},matches=[...tail.matchAll(/^  ([A-Za-z_][A-Za-z0-9_']*)\s*:\s*/gm)];for(let n=0;n<matches.length;n++){const m=matches[n],end=n+1<matches.length?matches[n+1].index:tail.length;fields[m[1]]=tail.slice(m.index+m[0].length,end).trim();}return{header:head,parameters:H.binders(head,name),fields,raw:b};}
 function specialize(s,map){return X.subst(s,Object.fromEntries(Object.entries(map).map(([k,v])=>[k,"("+v+")"])));}
 function appParts(s){return H.words(X.strip(s));}
 function fieldThrough(type,field,recordName){const terms=appParts(type),name=terms[0].split(".").at(-1),raw=F[recordName].raw,S=structure(raw,name);must("structure-projection",name+" constructor arity",terms.length-1,S.parameters.length);const sub={};S.parameters.forEach((b,n)=>{const want=specialize(b.type,sub),arg=X.strip(terms[n+1]),got=inferData(arg,nf(want)==="Nat"?"Nat":"Nat → Nat");typed(name+" parameter "+b.name,got,want);sub[b.name]=arg;});must("structure-projection",name+" field exists "+field,Object.hasOwn(S.fields,field),true);const result=specialize(S.fields[field],sub);projectionRecords.push({structure:name,source:F[recordName].pin,field,input:type,result});return result;}
 function qField(name,expected){const value=specialize(SQ.fields[name],qSub);typed("q."+name+" structure field",value,expected);if(nf(value)==="Nat"||nf(value)==="Digits")dataTypes["q."+name]=value;else put("q."+name,value,"Original24Inputs field");return value;}
 let SQ,qSub;
 try{
  for(const[id,f]of Object.entries(F)){must("custody",id+" complete identity",U.pin(f.raw),pin3(f.pin));must("custody",id+" whole original bytes",f.whole_read===true,true);}
  const src=F.source.raw,aud=F.audit.raw,spec=F.specification.raw,meta=JSON.parse(F.metadata.raw),inv=JSON.parse(F.inverse.raw),ledger=JSON.parse(F.ledger.raw),author=JSON.parse(F.authorReport.raw),execution=JSON.parse(F.authorExecution.raw),peer=JSON.parse(F.clockPeer.raw);
  const endpoint=I.target.endpoint;
  must("scope","selected full10 endpoint",endpoint,"selected_seed_return_binding");
  must("scope","source-only metadata",meta.status,"SOURCE_ONLY_UNCOMPILED");
  must("scope","native zero",meta.native,0);
  must("source-inverse","literal original specification",src,inv.prefix+spec+inv.tail);
  must("source-inverse","specification inverse returns every original byte",src.slice(inv.prefix.length,src.length-inv.tail.length),spec);
  must("source-inverse","single added import",inv.prefix,"import P196.Direct196Nongrowth.ActualElevenSelectedClockReturn\n\n");
  must("source-inverse","specification original exact identity",pin3(inv.originalSpecification),F.specification.pin);
  must("source-inverse","selected source exact identity",pin3(inv.source),F.source.pin);
  must("source-inverse","clock source remains exact",pin3(inv.clockSourceUnchanged),F.clockSource.pin);
  must("authority","clock peer closed count",[peer.checks,peer.findings],[580,16]);
  must("authority","clock peer source",pin3(peer.source),F.clockSource.pin);
  must("authority","clock peer audit",pin3(peer.audit),F.clockAudit.pin);
  must("authority","clock peer source-only",peer.status,"SOURCE_ONLY_UNCOMPILED");
  must("authority","clock native zero",peer.native,0);
  must("authority","clock Drafts qualification retained",peer.qualifications.some(x=>x.includes("Drafts PrefixObstruction import remains unbound")),true);
  must("source-scope","only new public theorem",[...removeComments(src).matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),[endpoint]);
  must("source-scope","no private/new axiom/hole or executable tactic shortcut",/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(removeComments(src)),false);
  const defs=[...removeComments(spec).matchAll(/^def\s+(\w+)/gm)].map(m=>m[1]);
  must("specification","all old definitions literal",[...removeComments(src).matchAll(/^def\s+(\w+)/gm)].map(m=>m[1]),defs);
  must("specification","Original24Inputs is sole retained structure",[...removeComments(src).matchAll(/^structure\s+(\w+)/gm)].map(m=>m[1]),["Original24Inputs"]);
  must("specification","Digits abbreviation literal",named(spec,"abbrev","Digits"),"abbrev Digits := Nat → Nat");
  const d=declaration(src,endpoint),core=declaration(F.clockSource.raw,"selected_seed_same_return");
  must("public-api","arity",d.names.length,10);
  must("public-api","complete caller order",d.names,["T","ell","W","D","E","G","q","hCommon","hK3","hEntry"]);
  must("public-api","metadata caller order",d.names,meta.arguments);
  typed("complete metadata result",d.result,meta.result);
  must("public-api","complete metadata domain",nf(d.domain),nf(meta.domain));
  const expectedTypes=["Nat","Nat","Nat","Digits","Digits","Digits","Original24Inputs (T-6)","CommonFrame T ell D","K3NotNine T ell W D E G","FutureGuardEntry q"];
  d.parameters.forEach((b,n)=>{typed("public binder "+b.name,b.type,expectedTypes[n]);if(n<7)dataTypes[b.name]=b.type;});
  const common=definition(spec,"CommonFrame"),k3=definition(spec,"K3NotNine"),entry=definition(spec,"FutureGuardEntry"),same=definition(spec,"SameReturnMap"),obligation=definition(spec,"ReturnBindingObligation");
  put("hCommon",common.value,"literal CommonFrame definition");
  put("hK3",k3.value,"literal K3NotNine definition");
  put("hEntry",specialize(entry.value,{tau:"T-6"}),"literal FutureGuardEntry at dependent local clock");
  must("projection","CommonFrame retains four conjuncts",chain(common.value).length,4);
  must("projection","K3 retains seven conjuncts",chain(k3.value).length,7);
  must("projection","entry retains six conjuncts",chain(entry.value).length,6);
  SQ=structure(spec,"Original24Inputs");
  must("seed","Original24Inputs original fields",Object.keys(SQ.fields),["c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"]);
  qSub={tau:"T-6"};for(const n of ["c","b","f","a","e","d","C","B","U","V","W","L","r"])qSub[n]="q."+n;
  for(const n of ["c","b","f","a","e","d"])qField(n,"Digits");
  for(const n of ["C","B","U","V","W","L","r"])qField(n,"Nat");
  const hf=qField("hf","Canonical (orbit 196 ((T-6)-3)) q.f q.U");
  typed("hF exact q.hf",haveType(d.body,"hF"),hf);
  must("proof","hF sole assignment",nf(namedHave(d.body,"hF").split(":=").slice(1).join(":=")),"q.hf");
  put("hF",haveType(d.body,"hF"),"same q canonical F field");
  let ht=resolve("hK3.2.2.2.2.2.1");
  typed("profiled run is SAME branch",ht,"OneNineClockProfiledRun T ell 3 W D E G");
  const fieldPath=[["previous","globalClock"],["original","globalOneNine"],["entry","globalStrong"],["full","globalEntry"],["profiled","globalFull"],["run","globalProfiled"],["start","globalFrontier"]];
  for(const[field,id]of fieldPath)ht=fieldThrough(ht,field,id);
  typed("complete hE projection type",ht,"Canonical (orbit 196 (T-3+1)) E ell");
  typed("hE local annotation",haveType(d.body,"hE"),ht);
  const ePath="hK3.2.2.2.2.2.1.previous.original.entry.full.profiled.run.start";
  must("proof","hE exact projection path",nf(namedHave(d.body,"hE").split(":=").slice(1).join(":=")),ePath);
  must("ledger","canonical E path",ledger.canonicalEProjection,ePath);
  put("hE",ht,"seven named fields under retained SAME K3");
  must("clock-application","full17 interface",core.names.length,17);
  const coreArgs=["T","q.U","W","ell","q.f","G","E","D","hCommon.1","hF","hK3.2.2.1","hE","hCommon.2.1","hEntry.2.1","hEntry.2.2.1","hEntry.2.2.2.2.1","hEntry.2.2.2.2.2"];
  must("ledger","full17 exact operand ledger",ledger.clockArguments,coreArgs);
  const call=checkApplication("clock full17",d.body.replace(/_root_\./g,""),"P196.Direct196Nongrowth.ActualElevenSelectedClockReturn.selected_seed_same_return",core,coreArgs);
  const fields=chain(call.result),selected=[2,4,5,6,7,8,9,10,11];
  must("clock-result","complete eleven result fields",fields.length,11);
  must("ledger","result projection indices",ledger.resultProjection,selected);
  const output=specialize(same.value,{tau:"T-6"});
  const outputFields=chain(output);must("result","nine SameReturnMap fields",outputFields.length,9);
  for(let n=0;n<9;n++){typed("result field "+(n+1)+" from clock field "+selected[n],fields[selected[n]-1],outputFields[n]);projectionRecords.push({outputField:n+1,clockField:selected[n],type:outputFields[n]});}
  const obtain=/obtain\s+⟨([\s\S]*?)⟩\s*:=\s*hSame/.exec(d.body);
  must("proof","complete eleven-field destructuring",obtain?obtain[1].split(",").map(x=>x.trim()):null,["_hTauBound","hClock","_hPalClock","hWidthG","hWidthE","hIter6","hIter7","hIter9","hMap6","hMap7","hMap9"]);
  typed("clock synchronization comes from field2",haveType(d.body,"hSynchronized"),fields[1]);
  must("proof","synchronization sole assignment",nf(namedHave(d.body,"hSynchronized").split(":=").slice(1).join(":=")),"hClock");
  const final=/\bexact\s+⟨([\s\S]*?)⟩\s*$/.exec(d.body);
  must("proof","nine-field final assembly",final?final[1].split(",").map(x=>x.trim()):null,["hSynchronized","hWidthG","hWidthE","hIter6","hIter7","hIter9","hMap6","hMap7","hMap9"]);
  typed("same returned definition",d.result,"SameReturnMap T ell W (T-6) D E G q");
  const code=removeComments(d.body);
  must("proof","no new arithmetic or case solver",/\b(omega|decide|simp|aesop|by_cases|cases|rcases|rw|unfold)\b/.test(code),false);
  must("proof","only four named local facts",[...code.matchAll(/\bhave\s+(\w+)/g)].map(m=>m[1]),["hE","hF","hSame","hSynchronized"]);
  must("proof","no arbitrary seed construction",/\b(choose|Classical|Nonempty\.intro|Exists\.intro)\b/.test(code),false);
  const ob=quantifier(obligation.value);
  must("obligation","forall data binders",ob.binders.map(b=>b.name),d.names.slice(0,7));
  ob.binders.forEach((b,n)=>typed("obligation data "+b.name,b.type,d.parameters[n].type));
  let obTail=ob.result;
  for(let n=7;n<10;n++){const z=X.split(obTail,"→");typed("obligation premise "+d.names[n],z[0],d.parameters[n].type);obTail=z[1];}
  typed("obligation exact result",obTail,d.result);
  const starts=[...aud.matchAll(/^example\b/gm)].map(m=>m.index);must("audit","two complete examples",starts.length,2);
  const auditBlocks=starts.map((p,n)=>aud.slice(p,n+1<starts.length?starts[n+1]:aud.indexOf("\n#print",p)));
  const a0=declaration(auditBlocks[0],"",true),a1=declaration(auditBlocks[1],"",true);
  must("audit","first full10 caller names",a0.names,d.names);
  a0.parameters.forEach((b,n)=>typed("audit binder "+b.name,b.type,d.parameters[n].type));
  typed("audit direct result",a0.result,d.result);
  for(const b of d.parameters){if(!dataTypes[b.name])put(b.name,b.type,"public full10 premise");}
  const publicSig=d,publicName="P196.Direct196Nongrowth.SelectedSeedReturnBinding.selected_seed_return_binding";
  const smallFacts={hCommon:"CommonFrame T ell D",hK3:"K3NotNine T ell W D E G",hEntry:"FutureGuardEntry q"};
  Object.assign(facts,smallFacts);
  checkApplication("audit direct full10",a0.body,publicName,publicSig,d.names);
  typed("audit obligation result",a1.result,"ReturnBindingObligation");
  must("audit","obligation full10 intro order",(/^\s*by\s+intro\s+([^\n]+)/.exec(a1.body)||[])[1]?.trim().split(/\s+/),d.names);
  checkApplication("audit obligation full10",a1.body,publicName,publicSig,d.names);
  must("audit","three applications total",callRecords.length,3);
  must("audit","total applied argument count",typedArguments.length,37);
  must("axiom-audit","source query",[...src.matchAll(/^#print axioms\s+(.+)$/gm)].map(m=>m[1]),[endpoint]);
  must("axiom-audit","imported query",[...aud.matchAll(/^#print axioms\s+(.+)$/gm)].map(m=>m[1]),[publicName]);
  must("imports","source direct imports",src.split("\n").filter(x=>x.startsWith("import ")),["import P196.Direct196Nongrowth.ActualElevenSelectedClockReturn","import P196.Direct196Nongrowth.OneNineClockFrontier"]);
  must("imports","audit source import",aud.split("\n").filter(x=>x.startsWith("import ")),["import P196.Direct196Nongrowth.SelectedSeedReturnBinding"]);
  must("author-history","author exact selected pair",[pin3(author.source),pin3(author.audit)],[F.source.pin,F.audit.pin]);
  must("author-history","single author comparison",execution.authorComparisons,1);
  must("author-history","author source/audit edits",[execution.sourceEdits,execution.auditEdits],[0,0]);
  findings.push(
   {id:"literal-specification",text:"Complete original audit295 specification and its explicit open global obligations are retained byte-for-byte."},
   {id:"conditional-domain",text:"The full10 theorem keeps q:Original24Inputs(T-6), CommonFrame, K3NotNine, and FutureGuardEntry as caller hypotheses."},
   {id:"canonical-E",text:"Canonical E is obtained internally through the seven retained structure fields of the SAME K3 profiled run."},
   {id:"canonical-F",text:"Canonical F is exactly q.hf at ((T-6)-3), with q.f and q.U unchanged."},
   {id:"full17-application",text:"All seventeen clock-supplier arguments are independently matched to their specialized types."},
   {id:"clock-from-supplier",text:"T=(T-6)+6 is the second supplier result, not a new assumption or inference from palindrome facts."},
   {id:"nine-result-fields",text:"Nine exact SameReturnMap fields project from supplier fields2,4,5,6,7,8,9,10,11."},
   {id:"bounded-columns",text:"The three returned maps are bounded at widths W or ell; no whole digit-function equality is asserted."},
   {id:"applied-audits",text:"Both complete full10 audit examples and the fully qualified imported axiom query match the selected source."},
   {id:"no-global-supplier",text:"Universal seed selection, outer/rich coverage, complement exclusion and global False remain outside this composition."},
   {id:"reused-authorities",text:"Clock580 is reused without replay; seven global source bodies are inspected only for exact named projection fields."},
   {id:"native-qualified",text:"This is a source composition review. No native stage, original proof replay, scalar enumeration, or import admission is claimed."}
  );
 }catch(e){error={name:e.name,message:e.message};}
 return{schema:"verification387-return-binding-report-v1",status:error?"FAILED_SOURCE_COMPOSITION_REVIEW":"PASS_SOURCE_COMPOSITION_ONLY_UNCOMPILED",checks,checkCount:checks.length,failedChecks:checks.filter(x=>!x.ok).length,typedArguments,applicationCount:callRecords.length,callRecords,projectionRecords,findings,findingCount:findings.length,error,source:F.source.pin,audit:F.audit.pin,old_suite_replay:0,new_scalar_checks:0,native:0,host:0};
}
