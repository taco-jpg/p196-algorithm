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


function reviewExtraction(INPUT){
 const checks=[],declarations=[];
 function check(label,pass,detail){checks.push({label,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass){const e=new Error(label);e.partial={checks,declarations};throw e;}}
 const f=id=>INPUT.files[id].raw,compact=s=>s.replace(/\s+/g,""),eq=(label,a,b)=>check(label,compact(a)===compact(b),{actual:a,expected:b});
 for(const [id,r]of Object.entries(INPUT.files)){
  const p=U.pin(r.raw);for(const k of ["git_blob","bytes","sha256"])check("exact input "+id+" "+k,p[k]===r.pin[k]);
  check("whole original read "+id,r.custody.whole_read===true);
 }
 const S=f("source"),A=f("audit"),O=f("original"),F=f("foundation");
 const target=INPUT.scope.target,ns=INPUT.scope.new_module,fqn=ns+"."+target;
 check("selected source identity",U.pin(S).git_blob===INPUT.scope.selected_source);
 check("selected audit identity",U.pin(A).git_blob===INPUT.scope.selected_audit);
 check("donor source identity",U.pin(O).git_blob===INPUT.scope.original);
 const names=["ScalarColumn","scalar_column_of_equations","scalar_nongrowing_index","scalar_growing_index","back_bit","nongrowing_balance","growing_balance","column_constraints","small_reflected_one_lower","reflected_r_q_bound","nine_predecessor_s_bound",target];
 function declNames(src){return [...src.matchAll(/^(?:private\s+)?(?:theorem|def)\s+([A-Za-z0-9_']+)/gm)].map(m=>m[1]);}
 function declaration(src,n){return H.block(src,n)+"\n";}
 const onames=declNames(O),snames=declNames(S),original=Object.fromEntries(onames.map(n=>[n,declaration(O,n)])),selected=Object.fromEntries(snames.map(n=>[n,declaration(S,n)]));
 check("exact twelve selected declarations",JSON.stringify(snames)===JSON.stringify(names));
 check("one public theorem",S.match(/^theorem /gm)?.length===1);
 check("eleven private dependencies",S.match(/^private (?:theorem|def) /gm)?.length===11);
 const meta=JSON.parse(f("metadata")),inv=JSON.parse(f("inverse"));
 for(const [idx,n]of names.entries()){
   check("donor contains "+n,Object.prototype.hasOwnProperty.call(original,n));
   if(n===target){check("target only private marker removed",original[n].replace(/^private theorem /,"theorem ")===selected[n]);check("target exact inverse",selected[n].replace(/^theorem /,"private theorem ")===original[n]);check("target exact8byte visibility difference",U.pin(original[n]).bytes-U.pin(selected[n]).bytes===8);}
   else {check("literal private dependency "+n,original[n]===selected[n]);check("private marker preserved "+n,/^private (theorem|def) /.test(selected[n]));}
   const declared=meta.closure[idx];check("metadata closure order "+n,declared.name===n);
   const op=U.pin(original[n]),sp=U.pin(selected[n]);
   for(const k of ["git_blob","bytes","sha256"]){check("donor declaration pin "+n+" "+k,op[k]===declared.original[k]);check("selected declaration pin "+n+" "+k,sp[k]===declared.selected[k]);}
   declarations.push({name:n,original:op,selected:sp,identity:n===target?"ONLY_PRIVATE_PREFIX_REMOVED":"WHOLE_LITERAL",block_hash_status:"computed declaration identity; complete originals independently pinned"});
 }
 const deps={};for(const n of onames){const b=original[n].slice(original[n].indexOf(n)+n.length);deps[n]=onames.filter(x=>x!==n&&new RegExp("\\b"+x+"\\b").test(b));}
 const visited=new Set();function visit(n){if(visited.has(n))return;visited.add(n);deps[n].forEach(visit);}visit(target);
 const closure=onames.filter(n=>visited.has(n));check("independent transitive dependency closure",JSON.stringify(closure)===JSON.stringify(names),{closure});
 names.forEach((n,i)=>{check("dependency ledger exact "+n,JSON.stringify(deps[n])===JSON.stringify(meta.closure[i].dependencies));for(const dep of deps[n])check("dependency precedes "+n+" :: "+dep,names.indexOf(dep)<i);});
 const prefix=[
 "import P196.Foundations.LychrelDigitSums","",
 "/-! SOURCE_ONLY_UNCOMPILED. Literal public extraction of the previously reviewed",
 "private20 in be01accbe83174dfacc5bf3f40b4413cc4b4ba1a. All mathematical",
 "declarations and proof bodies are retained; only the selected private visibility",
 "and enclosing module change. No new arithmetic or actual196 assertion. -/",
 "set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000",
 "open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization",
 "namespace "+ns,""
 ].join("\n")+"\n";
 const extracted=prefix+names.map(n=>n===target?original[n].replace(/^private theorem /,"theorem "):original[n]).join("\n")+"\n#print axioms "+fqn+"\nend "+ns+"\n";
 check("independent complete source reconstruction",extracted===S);
 check("only Foundation imported",S.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums");
 check("exact namespace and Foundation opens",S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+ns));
 check("no original module or Double dependency",!/\b(?:DoubleLowGuard|ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8NoNine)\b/.test(S));
 check("no holes or synthetic axioms",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")));
 const sig=H.signature(S,target),osig=H.signature(original[target].replace(/^private /,""),target),asig=H.signature(A,"",true);
 eq("complete target type retained",sig.type,osig.type);
 eq("audit repeats entire public type",asig.type,sig.type);
 const binders=H.binders(sig.header,target),ab=H.binders(asig.header,"example");
 const expectedNames=["r","q","s","N","j","hr","hq","hs","hj0","hj","hRNG","hQG","hRQ","hQS","hLR","hBR","hLQ","hQP","hBQP","hBS"];
 const expectedTypes=["Nat → Nat","Nat → Nat","Nat → Nat","Nat","Nat","Admissible N r","Admissible N q","Admissible (N+1) s","0<j","j<N","carry r N=0","carry q N=1","∀ k,k<N → nextColumns r N k=q k","∀ k,k<N → nextColumns q N k=s k","carry r j=0","backCarry r N j=1","carry q j=1","q (j-1)=9","backCarry q N(j-1)=1","backCarry s(N+1)j=1"];
 check("source full20 arity",binders.length===20);check("audit full20 arity",ab.length===20);
 for(let i=0;i<20;i++){check("public operand "+(i+1)+" name",binders[i].name===expectedNames[i]);eq("public operand "+(i+1)+" type",binders[i].type,expectedTypes[i]);check("audit operand "+(i+1)+" name",ab[i].name===expectedNames[i]);eq("audit operand "+(i+1)+" type",ab[i].type,expectedTypes[i]);}
 eq("public conclusion remains False",sig.result,"False");
 const auditBody=A.slice(A.indexOf(":= by")+2,A.indexOf("#print axioms")).trim();
 eq("full20 imported application",auditBody,"by exact "+fqn+" "+expectedNames.join(" "));
 eq("audit one exact query",A.match(/^#print axioms.*$/gm)?.join("\n")||"","#print axioms "+fqn);
 eq("source one exact query",S.match(/^#print axioms.*$/gm)?.join("\n")||"","#print axioms "+fqn);
 check("audit exact module import",A.startsWith("import "+ns+"\n"));
 check("audit namespace visibility",A.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"));
 eq("metadata public header",meta.header,sig.header);
 eq("metadata type",meta.complete_type,sig.type);
 check("metadata full20 names",meta.public_arity===20&&JSON.stringify(meta.arguments)===JSON.stringify(expectedNames));
 check("metadata selected pair",meta.source.git_blob===U.pin(S).git_blob&&meta.audit.git_blob===U.pin(A).git_blob);
 check("metadata exact Foundation",meta.foundation.git_blob===INPUT.files.foundation.pin.git_blob);
 check("source inverse exact private helper list",JSON.stringify(inv.helpers_literal)===JSON.stringify(names.slice(0,-1)));
 check("inverse whole original target body",inv.original_public_declaration===original[target]);
 check("inverse whole selected target body",inv.selected_public_declaration===selected[target]);
 check("one permitted declaration edit",JSON.stringify(inv.changes)===JSON.stringify([{declaration:target,find:"private theorem ",replace:"theorem ",count:1}]));
 check("inverse donor selected",inv.donor.git_blob===INPUT.scope.original);
 eq("Foundation ScalarColumn bounds API retained",H.signature(F,"column_equation").result,"output q i+10*carry q(i+1)=q i+carry q i");
 for(const n of ["next_column_no_overflow","next_column_overflow_interior","carry_bounded","output_bounded","column_equation","back_column_equation"])check("exact Foundation dependency available "+n,new RegExp("^theorem "+n+"\\b","m").test(F));
 const peer=JSON.parse(f("originalPeer")),author=JSON.parse(f("originalAuthor"));
 check("original author120 retained",author.comparison_count===120);
 check("original peer168 retained",peer.comparisons.first_pass===168&&peer.comparisons.invocations===1);
 check("original peer exact donor",peer.selected.source.git_blob===INPUT.scope.original);
 eq("original peer literal private20 header",peer.private20_header,sig.binders);
 eq("original peer literal private20 proof",peer.private20_body,selected[target].slice(selected[target].indexOf(":=")+2).trim());
 check("original peer native qualification preserved",peer.decision.native_admission===false&&peer.native_result===null);
 check("old original author/peer not executed",INPUT.scope.old_author120_replays===0&&INPUT.scope.old_peer168_replays===0);
 const hist=JSON.parse(f("history")),halt=JSON.parse(f("halt")),execution=JSON.parse(f("authorExecution")),ar=JSON.parse(f("authorReport"));
 check("superseded9cc no completed peer",halt.completed_independent_checker_executions===0&&halt.completed_independent_reports===0);
 check("history source/audit unmodified",hist.source_corrections===0&&hist.audit_corrections===0&&hist.selected_checker_corrections===0);
 check("author extraction one selected comparison",execution.executions===1&&execution.attempts.length===1&&execution.attempts[0].checks===153&&execution.attempts[0].findings===14);
 check("author report exact",execution.report.git_blob===INPUT.files.authorReport.pin.git_blob);
 check("author no old mathematics replay",execution.old_author120_replayed===false&&execution.old_peer168_replayed===false&&execution.old_arithmetic_replayed===false);
 check("candidate native unbound",Object.values(meta.native).every(x=>x===null)&&Object.values(execution.native).every(x=>x===null));
 check("history read-only parser issue retained",hist.inspection.some(x=>x.status==="PARSER_EXPECTATION_FAILURE"&&x.source_changed===false));
 check("history superseded draft pinned",hist.superseded_draft.halt.git_blob===INPUT.files.halt.pin.git_blob);
 check("no native/actual changes in this review",INPUT.scope.native===0&&INPUT.scope.actual24_edits===0);
 const findings=[
 "The exact selected source exposes the existing private20 as one public20 endpoint; every original argument, index, width, map and carry premise is retained.",
 "All eleven private dependencies are whole-literal copies from be01. The public target differs by exactly the8-byte private prefix and its complete proof body is unchanged.",
 "An independent identifier closure over the complete donor yields exactly these twelve declarations in a valid dependency order; no unselected private donor is needed.",
 "The complete selected source is reconstructed from the pinned original declarations plus its explicit Foundation-only wrapper. The inverse restores the original private declaration exactly.",
 "The full20 imported audit repeats every source binder and False result, applies all20 arguments in order and requests the exact qualified axiom list.",
 "R/Q remain at widthN, S atN+1;0<j andj<N are unchanged. Current R lower0/back1, Q lower1 and both exact predecessor-nine premises remain.",
 "No S low bit, double guard, stronger boundary map, extra room or actual196 premise is introduced.",
 "The original author120 and peer168 records explicitly cover the same private20 header and body. Their mathematics is reused without replay.",
 "The superseded9cc draft has no completed peer report; its halt record and the extraction author's read-only parser issue remain preserved.",
 "This is a source extraction and API closure review. No native result, compiler execution, source mutation, old scalar suite or actual24 adaptation is claimed."
 ];
 return {schema:"verification387-public20-extraction-independent-report-v1",decision:"PASS",status:"SOURCE_ONLY_UNCOMPILED",reviewer:"verification387",source:U.pin(S),audit:U.pin(A),check_count:checks.length,finding_count:findings.length,checks,findings,complete_public_type:sig.type,public_arguments:binders,closure:declarations,dependency_graph:Object.fromEntries(names.map(n=>[n,deps[n]])),whole_source_reconstruction:U.pin(extracted),inverse:{original_target:U.pin(original[target]),selected_target:U.pin(selected[target]),only_private_prefix_removed:true,all_helpers_literal:true},reused:{original:INPUT.files.original.pin,author120:INPUT.files.originalAuthor.pin,peer168:INPUT.files.originalPeer.pin,peer_index:INPUT.files.originalPeerIndex.pin,Foundation:INPUT.files.foundation.pin},author:{reproduction:INPUT.files.authorRepro.pin,report:INPUT.files.authorReport.pin,history:INPUT.files.history.pin,superseded_halt:INPUT.files.halt.pin},scope:INPUT.scope,native:0};
}
return reviewExtraction(INPUT);
