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

function reviewScalarCounterexamples(I){
 const F=I.files,E=I.expectations,P=e3Parser(),checks=[],clauses=[],definitions={},fixtures=[],findings=[];let error=null;
 const norm=s=>s.replace(/\s/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(group,label,a,b){const ok=eq(a,b);checks.push({group,label,ok,actual:a,expected:b});if(!ok)throw Error(group+": "+label);}
 const source=F.source.raw,audit=F.audit.raw;
 function deannotate(s){return s.replace(/\((\d+)\s*:\s*Nat\)/g,"$1");}
 function ev(t,env){
  if(t.n!==undefined)return BigInt(t.n);
  if(t.v){if(!(t.v in env))throw Error("Unbound scalar "+t.v);return env[t.v];}
  if(t.app){const name=t.app[0]?.v,d=definitions[name];if(!d)throw Error("Unknown predicate "+name);const xs=t.app.slice(1).map(x=>ev(x,env));if(xs.length!==d.args.length||xs.some(x=>typeof x!=="bigint"||x<0n))throw Error("Predicate argument mismatch");return ev(d.ast,Object.fromEntries(d.args.map((n,j)=>[n,xs[j]])));}
  const a=ev(t.a,env),b=ev(t.b,env);
  if(t.op==="∧"){if(typeof a!=="boolean"||typeof b!=="boolean")throw Error("Nonpropositional conjunction");return a&&b;}
  if(t.op==="∨"){if(typeof a!=="boolean"||typeof b!=="boolean")throw Error("Nonpropositional disjunction");return a||b;}
  if(typeof a!=="bigint"||typeof b!=="bigint")throw Error("Nonnumeric scalar relation");
  switch(t.op){case "+":return a+b;case "*":return a*b;case "=":return a===b;case "≠":return a!==b;case "≤":return a<=b;case "<":return a<b;default:throw Error("Unsupported closed scalar operator "+t.op);}
 }
 function fixture(name,args){
  const d=definitions[name],env=Object.fromEntries(d.args.map((n,j)=>[n,BigInt(args[j])]));
  ck("witness",name+" argument count "+args.join(","),args.length,d.args.length);
  ck("witness",name+" Nat values "+args.join(","),args.every(n=>Number.isSafeInteger(n)&&n>=0),true);
  const fields=P.chain(d.ast);
  fields.forEach((t,j)=>{
   const ok=ev(t,env),left=ev(t.a,env),right=ev(t.b,env),record={predicate:name,arguments:args,clause:j+1,type:P.show(t),left:String(left),right:String(right),operator:t.op,value:ok};
   clauses.push(record);ck("closed-scalar",name+" "+args.join(",")+" clause"+(j+1),ok,true);
  });
  const value=ev(d.ast,env);ck("witness",name+" complete conjunction "+args.join(","),value,true);
  const z={predicate:name,arguments:args,clauses:fields.length,value};fixtures.push(z);return z;
 }
 try{
  for(const[n,r]of Object.entries(F)){const p=U.pin(r.raw);for(const k of["bytes","sha256","git_blob"])ck("custody",n+" "+k,p[k],r.pin[k]);ck("custody",n+" whole read",r.custody.whole_read,true);}
  ck("source","exact source",F.source.pin.git_blob,"ca3bfcee9646b2450d56c4205235147293e944de");
  ck("source","exact audit",F.audit.pin.git_blob,"28371a26a9eda904fac8098a7f97336b0939c8f5");
  ck("imports","source Std only",[...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["Std"]);
  ck("imports","audit selected module only",[...audit.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[E.module]);
  ck("imports","audit namespace opened",audit.includes("open "+E.namespace+"\n"),true);
  ck("source","exact namespace",source.includes("namespace "+E.namespace+"\n")&&source.endsWith("end "+E.namespace+"\n"),true);
  ck("source","explicit identifiers",source.includes("set_option autoImplicit false"),true);
  ck("source","only two public theorems",[...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),E.endpoints);
  ck("source","only two local scalar predicates",[...source.matchAll(/^def (\w+)/gm)].map(m=>m[1]),["LocalPorts","QToSPorts"]);
  const defArgs={LocalPorts:["uBack","uBackNext","r","rBackNext","q"],QToSPorts:["rBackNext","qNow","sNow"]};
  for(const name of ["LocalPorts","QToSPorts"]){
   const m=new RegExp("^def "+name+"([\\s\\S]*?) : Prop :=\\n([\\s\\S]*?)(?=^def |^theorem )","m").exec(source);
   ck("definition",name+" complete definition found",!!m,true);
   const bs=H.binders("def "+name+m[1]+" : Prop",name);
   ck("definition",name+" exact Nat argument order",bs.map(b=>b.name),defArgs[name]);
   bs.forEach(b=>ck("definition",name+" "+b.name+" type",norm(b.type),"Nat"));
   const body=m[2].trim(),ast=P.parse(deannotate(body));
   ck("definition",name+" Prop domain",body.includes("Admissible")||body.includes("Canonical")||body.includes("orbit"),false);
   definitions[name]={args:defArgs[name],body,ast};
  }
  ck("definition","all19 LocalPorts conjuncts",P.chain(definitions.LocalPorts.ast).length,19);
  ck("definition","all8 QToSPorts conjuncts",P.chain(definitions.QToSPorts.ast).length,8);
  E.localRows.forEach(xs=>fixture("LocalPorts",xs));E.qToSRows.forEach(xs=>fixture("QToSPorts",xs));
  const blocks=E.endpoints.map(n=>H.block(source,n)),sigs=blocks.map((b,j)=>H.signature(b,E.endpoints[j]));
  sigs.forEach((s,j)=>ck("theorem",E.endpoints[j]+" no caller premise",H.binders(s.header,E.endpoints[j]).length,0));
  ck("theorem","exact existential scalar statement",norm(sigs[0].result),norm("∃ uBack uBackNext r rBackNext q : Nat, LocalPorts uBack uBackNext r rBackNext q ∧ uBack ≠ 0 ∧ r ≠ 9"));
  ck("theorem","exact paired output statement",norm(sigs[1].result),norm("LocalPorts 1 1 0 0 1 ∧ LocalPorts 1 1 0 1 2 ∧ QToSPorts 0 1 11 ∧ QToSPorts 1 2 12"));
  const proofs=blocks.map((b,j)=>b.slice(sigs[j].header.length+2).trim());
  ck("proof","first exact concrete witness and decide",norm(proofs[0]),norm("by refine ⟨1,1,0,1,2,?_⟩ decide"));
  ck("proof","second closed decide",norm(proofs[1]),norm("by decide"));
  ck("proof","exact selected witness",E.witness,[1,1,0,1,2]);
  const witnessEnv=Object.fromEntries(defArgs.LocalPorts.map((n,j)=>[n,BigInt(E.witness[j])]));
  ck("witness","existential LocalPorts satisfied",ev(definitions.LocalPorts.ast,witnessEnv),true);
  ck("witness","nonzero current U reflected bit",ev(P.parse("uBack≠0"),witnessEnv),true);
  ck("witness","R is not nine",ev(P.parse("r≠9"),witnessEnv),true);
  ck("proof","whole paired theorem evaluates true",ev(P.parse(sigs[1].result),{}),true);
  ck("scope","Q changes one to two",E.localRows.map(xs=>xs[4]),[1,2]);
  ck("scope","S changes eleven to twelve",E.qToSRows.map(xs=>xs[2]),[11,12]);
  ck("scope","only following R bit changes in LocalPorts",E.localRows.map(xs=>xs.slice(0,3)),[[1,1,0],[1,1,0]]);
  const examples=[...audit.matchAll(/example\s*:\s*([\s\S]*?)\s*:=\s*([A-Za-z0-9_]+)(?=\s*(?:example|#print|$))/g)];
  ck("audit","two complete imported examples",examples.length,2);
  examples.forEach((m,j)=>{ck("audit","example"+(j+1)+" complete statement",norm(m[1]),norm(sigs[j].result));ck("audit","example"+(j+1)+" exact theorem term",m[2],E.endpoints[j]);});
  ck("audit","two source axiom queries",[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),E.endpoints);
  ck("audit","two qualified imported axiom queries",[...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),E.endpoints.map(n=>E.namespace+"."+n));
  for(const[name,raw]of[["source",source],["audit",audit]])ck("scope",name+" no hole/fresh axiom/unsafe code",/\b(sorry|admit|axiom|unsafe)\b/.test(raw.replace(/\/-[\s\S]*?-\//g,"")),false);
  const manifest=JSON.parse(F.manifest.raw);
  ck("manifest","selected source",manifest.source.git_blob,F.source.pin.git_blob);ck("manifest","selected audit",manifest.audit.git_blob,F.audit.pin.git_blob);
  ck("manifest","exact three retained files",manifest.files.map(f=>f.pin.git_blob),[F.source.pin.git_blob,F.audit.pin.git_blob,F.note.pin.git_blob]);
  manifest.files.forEach((f,j)=>{const p=[F.source.pin,F.audit.pin,F.note.pin][j];for(const k of["bytes","sha256","git_blob"])ck("manifest","file"+j+" "+k,f.pin[k],p[k]);});
  ck("history","author comparison not executed",manifest.author_comparison_invocations,0);
  ck("history","original peer pending retained",manifest.independent_review,"PENDING");
  ck("history","native remains unclaimed",manifest.native,null);
  ck("scope","explicit scalar-only note",F.note.raw.includes("no full admissibility or actual196 realization claim"),true);
  findings.push(
   "The two public declarations have zero caller parameters and assert only concrete scalar existential/conjunction statements.",
   "The existential witness is exactly(1,1,0,1,2); every19 LocalPorts conjuncts, Uback!=0 and R!=9 evaluate to true.",
   "The paired theorem retains LocalPorts(1,1,0,0,1) and LocalPorts(1,1,0,1,2), so the following reflectedR bit may change Q from1 to2.",
   "Its two QToSPorts witnesses are exactly(0,1,11) and(1,2,12). Every8 displayed constraint holds, including the fixed S_previous=4 equation and S_now=Q_now+10.",
   "The proof scripts are a complete explicit witness followed by decide, and a closed decide for the paired conjunction; no proof hole or fresh axiom appears.",
   "Only Std is imported by the source. The audit imports the exact local module, repeats both complete statements and uses the two exact theorem terms.",
   "Both source axiom queries and both fully qualified imported-audit queries are present. This static inspection is not a native decide/elaboration or axiom-output execution.",
   "The two premature scalar deductions are refuted by the displayed witnesses. No full admissibility, canonical digit-array realization, actual196 occurrence, or global-orbit counterexample is asserted.",
   "The original manifest's pending/native-null and historical CREATE_CONFIRMED_GET_PENDING labels remain unchanged; this review separately records complete readback of all three retained files.",
   "No corridor337, old author or generic proof suite was replayed. Historical claims about unused actual-chain deductions and unmatched ray contracts were preserved as notes, not independently broadened into this review."
  );
 }catch(e){error={message:e.message,stack:e.stack};}
 return {schema:"p196-nine-corridor-scalar-counterexamples-independent-report-v1",decision:error?"FAIL_INDEPENDENT_REVIEW":"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,source:F.source.pin,audit:F.audit.pin,
 retained_manifest:F.manifest.pin,retained_note:F.note.pin,public_declarations:2,caller_arities:[0,0],explicit_fixtures:fixtures,closed_scalar_clauses:clauses,check_records:checks,substantive_findings:findings,error,
 activity:{native:0,host:0,old_corridor_replay:0,old_author_replay:0,actual_source_edits:0,source_edits:0,audit_edits:0,full_array_existence_claim:false,actual196_existence_claim:false}};
}
