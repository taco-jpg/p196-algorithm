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

function reviewTwoThreeAttachment(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function stable(v){if(Array.isArray(v))return v.map(stable);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])]));return v;}
  function eq(id,a,b){ck(id,JSON.stringify(stable(a))===JSON.stringify(stable(b)),typeof a==="string"&&a.length>500?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
  function norm(s){return X.strip(s).replace(/\s+/g,"");}
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,s.includes(t),{required:t});}
  function argsAt(s,n,num){let at=s.indexOf(n);while(at>=0&&at>0&&/[A-Za-z0-9_\x27.]/.test(s[at-1]))at=s.indexOf(n,at+1);if(at<0)throw Error("Missing call "+n);let p=at+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Call close "+n);}if(st.pop()!==C[c])throw Error("Call delimiters "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}throw Error("Incomplete call "+n);}
  function body(s,n){const b=H.block(s,n),h=H.signature(b,n).header;return b.slice(h.length);}
  function imports(s){return [...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);}
  function publics(s){return [...s.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]);}
  function privates(s){return [...s.matchAll(/^private theorem\s+(\w+)/gm)].map(x=>x[1]);}
  function auditExamples(s){const positions=[...s.matchAll(/^example\b/gm)].map(x=>x.index);return positions.map((a,j)=>s.slice(a,j+1<positions.length?positions[j+1]:s.length).split(/\n#print axioms /)[0].trim());}
  function typecheck(id,src,name,expected,result){
    const sig=H.signature(src,name),bs=H.binders(sig.header,name);
    eq(id+".arity",bs.length,expected.length);eq(id+".names",bs.map(b=>b.name),expected.map(b=>b[0]));
    bs.forEach((b,i)=>same(id+".binder."+b.name,b.type,expected[i][1]));
    same(id+".return",sig.result,result);return{sig,binders:bs};
  }
  function application(id,src,name,signature,expected){
    const got=argsAt(src,name,expected.length),decl=signature.header.match(/^theorem\s+(\w+)/)[1],bs=H.binders(signature.header,decl);
    eq(id+".arity",bs.length,expected.length);got.forEach((v,i)=>same(id+".arg."+(i+1),v,expected[i]));
    return{call:name,arguments:bs.map((b,i)=>({position:i+1,name:b.name,type:b.type,argument:got[i]})),return_type_pin:U.pin(signature.result)};
  }

  function seq(s,n){const out=[];for(let i=0;i<n-1;i++){const p=X.split(s,"∧");out.push(X.strip(p[0]));s=p[1];}out.push(X.strip(s));return out;}
  function peelLets(s){const lets=[];s=s.trim();while(s.startsWith("let ")){const end=s.indexOf("\n");if(end<0)throw Error("Unterminated let");lets.push(s.slice(0,end).trim());s=s.slice(end+1).trim();}return{lets,rest:s};}
  function implications(s,n){const guards=[];for(let i=0;i<n;i++){const z=X.split(s,"→");guards.push(X.strip(z[0]));s=z[1];}return{guards,result:X.strip(s)};}
  function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
  function span(s,a,b){const x=s.indexOf(a),y=s.indexOf(b,x);if(x<0||y<x)throw Error("Missing span");return s.slice(x,y);}
  function specialized(s,i){s=X.subst(s,{i:String(i)});for(let j=0;j<3;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,op,b)=>String(op==="+"?Number(a)+Number(b):Math.max(Number(a)-Number(b),0)));return s;}




  function oneReplace(s,from,to,id){eq(id+".count",s.split(from).length-1,1);return s.replace(from,to);}
  function existsPart(s){s=X.strip(s);if(!s.startsWith("∃ "))throw Error("Missing existential");const p=X.split(s.slice(2),",");return{binders:p[0],result:X.strip(p[1])};}
  function contract(s){const base=X.project(s,[1]),outer=implications(X.project(s,[2]),3),ex=existsPart(outer.result),fields=seq(ex.result,12),inner=implications(fields[11],3),stop=existsPart(inner.result),stopFields=seq(stop.result,8),pal=implications(stopFields[7],1);return{base,outer,ex,fields,inner,stop,stopFields,pal,palText:stopFields[7]};}
  function defNorm(s){s=s.replace(/\((columnSum\s+[a-z]\s+[A-Z])\)/g,"$1");for(let j=0;j<4;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,o,b)=>String(o==="+"?+a + +b:Math.max(+a - +b,0)));return norm(s);}
  function dsame(id,a,b){eq(id,defNorm(a),defNorm(b));}
  function projectLets(s,path){for(const k of path){s=peelLets(X.strip(s)).rest;s=X.split(s,"∧")[k-1];}return peelLets(X.strip(s)).rest;}
  function proj(id,s,path,expected){const t=projectLets(s,path);if(expected!==undefined)dsame(id,t,expected);projections.push({id,path,type:t});return t;}
  function forallPart(ex){const sig=H.signature(ex,"",true),r=X.strip(sig.result);ck("audit.is_universal."+sig.result.length,r.startsWith("∀ "));const z=X.split(r.slice(2),",");return{sig,binders:z[0],result:z[1]};}
  function typedHave(b,label){const start=b.indexOf("have "+label+" :");if(start<0)throw Error("Missing typed "+label);const q=b.indexOf(":",start),end=b.indexOf(":=",q);return b.slice(q+1,end).trim();}
  function instantiate(sig,args){const decl=sig.header.match(/^theorem\s+(\w+)/)[1],bs=H.binders(sig.header,decl),map={};for(let j=0;j<bs.length;j++)map[bs[j].name]=args[j];return{requirements:bs.map(v=>X.subst(v.type,map)),result:X.subst(sig.result,map),map};}
  function tupleFields(id,type,names,expected){const fields=seq(type,names.length);names.forEach((n,j)=>{if(expected)dsame(id+"."+n,fields[j],expected[j]);projections.push({id:id+"."+n,path:Array(j).fill(2).concat(j===names.length-1?[]:[1]),type:fields[j]});});return Object.fromEntries(names.map((n,j)=>[n,fields[j]]));}
  const apps=[],projections=[],argumentsChecked=[],math=[],mathChecks=[];

function gcdInt(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const r=a%b;a=b;b=r;}return a;}
  function floorDiv(a,b){if(b<=0n)throw Error("nonpositive divisor");return a>=0n?a/b:-((-a+b-1n)/b);}
  function addPoly(a,b){return a.map((v,i)=>v+b[i]);}
  function scalePoly(a,k){return a.map(v=>v*k);}
  function subPoly(a,b){return addPoly(a,scalePoly(b,-1n));}
  function constantPoly(vars,c){return [...vars.map(()=>0n),BigInt(c)];}
  function arith(raw,vars){
    const s=raw.replace(/\s+/g,""),tokens=s.match(/[A-Za-z_][A-Za-z0-9_]*|\d+|[()+*]/g)||[];
    if(tokens.join("")!==s)throw Error("Scalar arithmetic token "+raw);
    let at=0;
    function atom(){const t=tokens[at++];if(t==="("){const p=sum();if(tokens[at++]!==")")throw Error("arithmetic close");return p;}if(/^\d+$/.test(t||""))return constantPoly(vars,t);const j=vars.indexOf(t);if(j<0)throw Error("Unknown scalar variable "+t);const p=constantPoly(vars,0);p[j]=1n;return p;}
    function prod(){let p=atom();while(tokens[at]==="*"){at++;const q=atom(),pc=p.slice(0,-1).every(v=>v===0n),qc=q.slice(0,-1).every(v=>v===0n);if(!pc&&!qc)throw Error("Nonlinear scalar expression");p=pc?scalePoly(q,p[p.length-1]):scalePoly(p,q[q.length-1]);}return p;}
    function sum(){let p=prod();while(tokens[at]==="+"){at++;p=addPoly(p,prod());}return p;}
    const p=sum();if(at!==tokens.length)throw Error("Unused scalar tokens");return p;
  }
  function splitMaybe(s,op){try{return X.split(s,op);}catch(e){if(String(e).includes("Missing top-level"))return null;throw e;}}
  function formula(s,vars){
    s=X.strip(s);for(const op of["∨","∧"]){const p=splitMaybe(s,op);if(p)return{op,left:formula(p[0],vars),right:formula(p[1],vars)};}
    let depth=0;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;else if(depth===0&&["=","≤","<"].includes(s[i]))return{op:s[i],left:arith(s.slice(0,i),vars),right:arith(s.slice(i+1),vars),text:s};}
    throw Error("Unknown scalar proposition "+s);
  }
  function dnfJoin(a,b){const o=[];for(const x of a)for(const y of b)o.push([...x,...y]);return o;}
  function asDNF(p,truth){
    if(p.op==="∧"||p.op==="∨"){const and=truth?p.op==="∧":p.op==="∨";const a=asDNF(p.left,truth),b=asDNF(p.right,truth);return and?dnfJoin(a,b):[...a,...b];}
    const d=subPoly(p.right,p.left),one=constantPoly(p.left.slice(0,-1),-1);
    if(p.op==="=")return truth?[[d,scalePoly(d,-1n)]]:[[addPoly(d,one)],[addPoly(scalePoly(d,-1n),one)]];
    if(p.op==="≤")return truth?[[d]]:[[addPoly(scalePoly(d,-1n),one)]];
    if(p.op==="<")return truth?[[addPoly(d,one)]]:[[scalePoly(d,-1n)]];
    throw Error("Unknown relation");
  }
  function showPoly(p,vars){return{coefficients:Object.fromEntries(vars.map((v,i)=>[v,p[i].toString()]).filter(([,c])=>c!=="0")),constant:p[p.length-1].toString(),relation:">=0"};}
  function roundPoly(p){let g=0n;for(const c of p.slice(0,-1))g=gcdInt(g,c);return g>1n?[...p.slice(0,-1).map(c=>c/g),floorDiv(p[p.length-1],g)]:p;}
  function canonicalPolys(list){
    const m=new Map();
    for(const raw of list){
      const p=roundPoly(raw),allzero=p.slice(0,-1).every(c=>c===0n);
      if(allzero&&p[p.length-1]>=0n)continue;
      const key=p.slice(0,-1).join(","),old=m.get(key);
      if(!old||p[p.length-1]<old[old.length-1])m.set(key,p);
    }
    return [...m.entries()].sort((a,b)=>(a[0]<b[0]?-1:a[0]>b[0]?1:0)).map(x=>x[1]);
  }
  function proveInfeasible(raw,vars){
    let ps=canonicalPolys(raw),active=vars.map((_,i)=>i);const steps=[];
    for(;;){
      const contradiction=ps.find(p=>p.slice(0,-1).every(v=>v===0n)&&p[p.length-1]<0n);
      if(contradiction)return{proved:true,contradiction:showPoly(contradiction,vars),steps};
      if(active.length===0)return{proved:false,residual:ps.map(p=>showPoly(p,vars)),steps};
      const choices=active.map(i=>{
        const unary=ps.filter(p=>p.slice(0,-1).every((v,j)=>j===i||v===0n));
        const lows=unary.filter(p=>p[i]>0n).map(p=>-floorDiv(p[p.length-1],p[i]));
        const highs=unary.filter(p=>p[i]<0n).map(p=>floorDiv(p[p.length-1],-p[i]));
        const low=lows.length?lows.reduce((a,b)=>a>b?a:b):null,high=highs.length?highs.reduce((a,b)=>a<b?a:b):null;
        return{i,positive:ps.filter(p=>p[i]>0n).length,negative:ps.filter(p=>p[i]<0n).length,constant:low!==null&&high!==null&&low>=high};
      }).sort((a,b)=>Number(b.constant)-Number(a.constant)||a.i-b.i);
      const c=choices[0],pos=ps.filter(p=>p[c.i]>0n),neg=ps.filter(p=>p[c.i]<0n),zero=ps.filter(p=>p[c.i]===0n),next=zero.slice();
      for(const a of pos)for(const b of neg)next.push(addPoly(scalePoly(a,-b[c.i]),scalePoly(b,a[c.i])));
      const before=ps.length;ps=canonicalPolys(next);active=active.filter(i=>i!==c.i);
      steps.push({variable:vars[c.i],input_count:before,positive_count:pos.length,negative_count:neg.length,nonnegative_combinations:pos.length*neg.length,rounded_remaining:ps.map(p=>showPoly(p,vars))});
      if(ps.length>4000)throw Error("Independent elimination size limit");
    }
  }

  
  function abs(s){return norm(s);}
  function prove(id,positive,target,bits=[]){
    const es=[...positive,target].map(abs),vars=[...new Set(es.flatMap(s=>s.match(/[A-Za-z_][A-Za-z0-9_]*/g)||[]))].sort();
    let clauses=[[]];for(const h of positive)clauses=dnfJoin(clauses,asDNF(formula(abs(h),vars),true));clauses=dnfJoin(clauses,asDNF(formula(abs(target),vars),false));
    const actualBits=bits.map(abs);for(const b of actualBits)ck("math."+id+".binary_bound_"+b,positive.some(h=>abs(h)===b+"≤1"),{variable:b});
    let cases=[{}];for(const b of actualBits)cases=cases.flatMap(c=>[{...c,[b]:0},{...c,[b]:1}]);
    const naturals=vars.map((_,i)=>{const p=constantPoly(vars,0);p[i]=1n;return p;}),runs=[];
    for(const choice of cases)for(let ci=0;ci<clauses.length;ci++){
      const raw=[...naturals,...clauses[ci]].map(p=>{const r=p.slice();for(const[v,val]of Object.entries(choice)){const j=vars.indexOf(v);r[r.length-1]+=r[j]*BigInt(val);r[j]=0n;}return r;}),proof=proveInfeasible(raw,vars);
      ck("math."+id+"."+runs.length,proof.proved,{binary_case:choice,counterexample_clause:ci,contradiction:proof.contradiction,steps:proof.steps.length});
      runs.push({binary_case:choice,counterexample_clause:ci,initial:canonicalPolys(raw).map(p=>showPoly(p,vars)),...proof});
    }
    mathChecks.push({id,positive,target,complete_binary_partition:actualBits,variables:vars,runs});return target;
  }




  for(const[k,v]of Object.entries(I.files)){eq("input."+k,U.pin(v.raw),v.pin);F[k]=v.raw;}
  const actuals=[],scopes=[];
  function compactType(t){return t.length>5000?{pin:U.pin(t),complete_in_input:true}:t;}
  function recordProjection(x){projections.push({...x,type:compactType(x.type)});}
  function commaParts(t){const out=[];for(;;){try{const z=X.split(t,",");out.push(z[0]);t=z[1];}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(t);return out;}}}
  function tupleType(t,path){return projectLets(t,path);}
  function factsTuple(tag,t,names,expected){const fs=seq(t,names.length),out={};names.forEach((n,j)=>{if(expected)dsame(tag+"."+n,fs[j],expected[j]);out[n]=fs[j];recordProjection({id:tag+"."+n,path:Array(j).fill(2).concat(j===names.length-1?[]:[1]),type:fs[j]});});return out;}
  function baseReview(tag,s,a,p,pa,name,oldName,module,oldModule,expectedImports,privateNames,ledger){
    const start=checks.length,cs=H.signature(s,name),ps=H.signature(p,oldName),b=body(s,name),pb=body(p,oldName),
      bs=H.binders(cs.header,name),pbs=H.binders(ps.header,oldName),names="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" ");
    eq(tag+".arity",bs.length,24);eq(tag+".domain.names",bs.map(x=>x.name),names);eq(tag+".domain.literal",cs.binders,ps.binders);eq(tag+".domain.types",bs,pbs);
    same(tag+".ledger_domain",cs.binders,ledger.domain);
    eq(tag+".public_inventory",publics(s),[name]);eq(tag+".private_inventory",privates(s),privateNames);
    eq(tag+".imports",imports(s),expectedImports);eq(tag+".options",s.match(/^set_option.*$/gm),p.match(/^set_option.*$/gm));eq(tag+".openings",s.match(/^open .*$/gm),p.match(/^open .*$/gm));
    has(tag+".namespace",s,"namespace "+module);has(tag+".end_namespace",s,"end "+module);
    ck(tag+".no_holes_native",!/\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac)\b/.test(s));
    const pc=contract(ps.result),cc=contract(cs.result),split=X.split(cc.pal.result,"∧"),extra=implications(split[1],8);
    eq(tag+".whole_initial_return",cc.base,pc.base);eq(tag+".outer_guards",cc.outer.guards,pc.outer.guards);
    same(tag+".outer_values",cc.outer.guards.join("→"),"r=6 → columnSum d L 5=14 → wordPrefix (columnSum c C) 5=[4,14,2,16,8]");
    eq(tag+".same_witnesses",cc.ex.binders,pc.ex.binders);same(tag+".witness_list",cc.ex.binders,"(j k m w : Nat → Nat) (J K N Q : Nat)");
    const fields=["Canonical (orbit 196 (t-6)) j J","Canonical (orbit 196 (t-7)) k K","Canonical (orbit 196 (t-8)) m N","Canonical (orbit 196 (t-11)) w Q","J=N+1","K=N+1","C=N+1","B=N+1","U=N+1","L=N+4","wordPrefix (columnSum f U) 5=[18,16,13,5,17]"];
    fields.forEach((v,j)=>{same(tag+".field."+j,cc.fields[j],v);eq(tag+".field_literal."+j,cc.fields[j],pc.fields[j]);});
    eq(tag+".inner_guards",cc.inner.guards,pc.inner.guards);same(tag+".inner_values",cc.inner.guards.join("→"),"columnSum m N 1=11 → wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14] → columnSum f U 5=6");
    eq(tag+".same_stop",cc.stop.binders,pc.stop.binders);eq(tag+".stop_name",cc.stop.binders,"matchedStop");
    for(let j=0;j<7;j++)eq(tag+".stop_field."+j,cc.stopFields[j],pc.stopFields[j]);
    eq(tag+".same_Pal",cc.pal.guards,pc.pal.guards);same(tag+".Pal_clock",cc.pal.guards[0],"Palindrome (orbit 196 (t+7))");
    eq(tag+".whole_old_Pal_result",X.strip(split[0]),pc.pal.result);
    const guards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","(columnSum f U 16=6 ∨ columnSum f U 16=7)"];
    guards.forEach((v,j)=>same(tag+".branch_guard."+j,extra.guards[j],v));
    same(tag+".ledger_new_consequence",split[1],ledger.extra);
    eq(tag+".whole_return_inverse",oneReplace(cs.result,cc.palText,pc.palText,tag+".return_inverse"),ps.result);
    const ax=forallPart(auditExamples(a)[0]),px=forallPart(auditExamples(pa)[0]),ac=contract(ax.result),pac=contract(px.result);
    eq(tag+".audit_single",auditExamples(a).length,1);same(tag+".audit_full_domain",ax.binders,cs.binders);eq(tag+".audit_literal_domain",ax.binders,px.binders);
    eq(tag+".audit_old_consequence",X.project(ac.pal.result,[1]),pac.pal.result);same(tag+".audit_new_consequence",X.project(ac.pal.result,[2]),split[1]);
    eq(tag+".audit_type_inverse",oneReplace(ax.result,ac.palText,pac.palText,tag+".audit_inverse"),px.result);
    let rebuilt=pa.split(oldModule).join(module).split(oldName).join(name);
    rebuilt=oneReplace(rebuilt,pac.palText,ac.palText,tag+".audit_raw_delta");eq(tag+".whole_audit_reconstruction",rebuilt,a);
    same(tag+".audit_all24_applied",auditExamples(a)[0].slice(ax.sig.header.length),":= by intro "+names.join(" ")+" exact "+module+"."+name+" "+names.join(" "));
    has(tag+".audit_axioms",a,"#print axioms "+module+"."+name);
    const callee=oldModule.split(".").at(-1)+"."+oldName;
    apps.push(application(tag+".parent24",b,callee,ps,names));
    const marker="  intro hF17 hF9 hF11One hF12Four hF13Five hF14Two hF15Ten hFChoice";
    same(tag+".same_witness_proof",b.slice(0,b.indexOf(marker)),
      ":= by have hParent := "+callee+" "+names.join(" ")+" refine ⟨hParent.1,?_⟩ intro hr6 hD5 hThird obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,hExtra⟩ := hParent.2 hr6 hD5 hThird refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩ intro hM11 hGroup hF6 obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,hNine,hRoomF,hSelected,hCut⟩ := hExtra hM11 hGroup hF6 refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,hNine,hRoomF,hSelected,?_⟩ intro hPal have hExisting := hCut hPal refine ⟨hExisting,?_⟩");
    has(tag+".same_branch_intros",b,marker);
    const E=Object.fromEntries(bs.map(x=>[x.name,x.type]));
    const gn=["hF17","hF9","hF11One","hF12Four","hF13Five","hF14Two","hF15Ten","hFChoice"];gn.forEach((n,j)=>E[n]=guards[j]);
    E.hExisting=pc.pal.result;E.hAdmF=pc.stopFields[2];E.hPrefixSix=pc.stopFields[3];E.hNine=pc.stopFields[4];E.hRich=pc.stopFields[0];E.hPal=cc.pal.guards[0];
    actuals.push({tag,source:U.pin(s),audit:U.pin(a),parent_source:U.pin(p),parent_audit:U.pin(pa),full_type:cs.type,full_expanded_audit:ax.sig.type,new_consequence:split[1]});
    return{tag,s,a,p,pa,name,oldName,module,oldModule,cs,ps,b,pb,bs,names,cc,pc,extra,guards,gn,E,start};
  }
  function typed(C,n){return typedHave(C.b,n);}
  function reg(C,n){const st=C.b.indexOf("have "+n+" ");if(st<0)throw Error("Missing fact "+n);const en=C.b.indexOf("\n  have ",st+1);return C.b.slice(st,en<0?C.b.length:en);}
  function aliases(t){
    let z=defNorm(t.replace(/columnSum f U/g,"ff")).replace(/\((ff|aa|ee|dd|uu|rr|qq|ss|vv)\)/g,"$1");
    for(let j=0;j<3;j++)z=z.replace(/\(\(U\+(\d+)\)\+(\d+)\)/g,(_,a,b)=>"(U+"+(+a + +b)+")");
    z=z.replace(/\(((?:ff|aa|ee|dd|uu|rr|qq|ss|vv)\d+)\)/g,"$1");
    z=z.replace(/\((carry(?:ff|aa|ee|dd|uu|rr|qq|ss|vv)\d+)\)/g,"$1");
    z=z.replace(/\((backCarry(?:ff|aa|ee|dd|uu|rr|qq|ss|vv)(?:U|\(U\+\d+\))\d+)\)/g,"$1");
    return z;
  }
  function asame(id,x,y){eq(id,aliases(x),aliases(y));}
  function projectCall(C,label,root,argNames=[],after=[]){
    const z=reg(C,label),m=z.match(new RegExp("\\b"+root+"((?:\\.[12])+)"));if(!m)throw Error("Missing projected root "+label);
    const path=m[1].slice(1).split(".").map(Number),type=projectLets(C.E[root],path),imp=implications(type,argNames.length);
    argNames.forEach((n,j)=>asame(C.tag+".projection."+label+".premise."+j,imp.guards[j],C.E[n]));
    if(argNames.length)has(C.tag+".projection."+label+".args",norm(z),norm(root+m[1]+" "+argNames.join(" ")));
    const t=projectLets(imp.result,after);C.E[label]=t;recordProjection({id:C.tag+"."+label,from:root,path,arguments:argNames,post:after,type:t});return t;
  }
  function typeFact(C,n,t){asame(C.tag+".type."+n,typed(C,n),t);C.E[n]=t;}
  function projectFact(C,n,root,path){const t=projectLets(C.E[root],path);asame(C.tag+".projection."+n,typed(C,n),t);has(C.tag+".projection_code."+n,norm(reg(C,n)),norm(":= "+root+path.map(x=>"."+x).join("")));C.E[n]=t;recordProjection({id:C.tag+"."+n,from:root,path,type:t});return t;}


  const P="P196.Direct196Nongrowth.",name="actual196_older_third_seventeen_one_five_two_six_seven_future";
  const C=baseReview("edbd24",F.source,F.audit,F.parentSource,F.parentAudit,name,
    "actual196_older_third_seventeen_nine_fifteen_not_eight",
    P+"ActualElevenOlderThirdSeventeenOneFiveTwoSixSevenFuture",
    P+"ActualElevenOlderThirdSeventeenNineFifteenNotEight",
    [P+"ActualElevenOlderThirdSeventeenNineFifteenNotEight",P+"NongrowingTwoThreeTenSmallFuture",P+"TwoThreeFourFollowingRefinement",P+"NongrowingFourTenSmallFuture",P+"HighSeventeenZeroForwardGuard",P+"HighSeventeenZeroActualGuard","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"],[],JSON.parse(F.ledger));
  const b=C.b,E=C.E;
  eq("selected.source",U.pin(F.source).git_blob,"edbdad7a81780fea6918e19b269b217a15637c9b");
  eq("selected.audit",U.pin(F.audit).git_blob,"225cb957ebf3912e24da36a82884086866d607c5");
  eq("selected.parent",U.pin(F.parentSource).git_blob,"5bb14e36a6477001196540eabda0e742e54a7c37");
  for(const[k,v]of Object.entries(I.reuse))eq("reuse."+k+".no_replay",v.replayed,false);
  for(const[k,n]of [["parentPeer",613],["twoThreePeer",535],["smallPeer",1598],["roomPeer",699]])eq("reuse."+k+".checks",JSON.parse(F[k]).metrics.checks,n);
  const rootPeer=JSON.parse(F.root51Peer);
  eq("reuse.root51.checks",rootPeer.checks,275);eq("reuse.root51.findings",rootPeer.findings,20);
  eq("reuse.root51.source",rootPeer.selected_source,U.pin(F.root51Source));eq("reuse.root51.audit",rootPeer.audit,U.pin(F.root51Audit));
  eq("reuse.frame237",JSON.parse(F.frameReproduction).checks,237);eq("reuse.allguards175",JSON.parse(F.allGuardsReproduction).review.checks,175);
  const e665Name=publics(F.ancestorE665)[0],e665Contract=contract(H.signature(F.ancestorE665,e665Name).result);
  E.hE665=projectCall(C,"hE665","hExisting");
  eq("edbd24.hE665_whole_type",E.hE665,e665Contract.pal.result);
  E.hPrior=projectCall(C,"hPrior","hE665");E.hBase=projectCall(C,"hBase","hPrior");
  E.hN=projectCall(C,"hN","hBase",["hF17"],[1]);asame("edbd24.hN.result",E.hN,"16≤N");
  E.hF8=projectCall(C,"hF8","hBase",["hF17"],[1]);asame("edbd24.hF8.result",E.hF8,"ff 8=0");
  E.hJoined=projectCall(C,"hJoined","hBase",["hF17","hF9","hF11One","hF12Four","hF13Five","hF14Two"]);
  E.hTen=projectCall(C,"hTen","hPrior",["hF17","hF9","hF11One","hF12Four","hF13Five","hF14Two","hF15Ten"]);
  const roomName=publics(F.roomSource)[0],roomBody=body(F.roomSource,roomName);
  eq("edbd24.room_block_literal",span(b,"  have hNMore :","  obtain ⟨z,Z"),span(roomBody,"  have hNMore :","  obtain ⟨z,Z"));
  function numericTimeBlock(s){const a=s.indexOf("  obtain ⟨z,Z"),last="  have ht : 8≤t := by omega",b=s.indexOf(last,a);if(a<0||b<0)throw Error("Missing numeric-time block");return s.slice(a,b+last.length+1);}
  eq("edbd24.numeric_time_block_literal",numericTimeBlock(b),numericTimeBlock(roomBody));
  E.hRoom17=typed(C,"hRoom17");same("edbd24.room17.type",E.hRoom17,"17<N");
  E.hNMore=typed(C,"hNMore");same("edbd24.room16.type",E.hNMore,"16<N");
  E.hF2=typed(C,"hF2");asame("edbd24.F2.from_prefix",E.hF2,"ff 2=13");
  has("edbd24.F2.projection",b,"(List.cons.inj (List.cons.inj (List.cons.inj hPrefixSix).2).2).1");
  E.ht=typed(C,"ht");same("edbd24.time.type",E.ht,"8≤t");
  E.hStopLower=projectFact(C,"hStopLower","hRich",[1,1]);same("edbd24.stop.lower",E.hStopLower,"7≤matchedStop");
  E.hF6Nine=typed(C,"hF6Nine");asame("edbd24.F6.type",E.hF6Nine,"ff 6=9");
  has("edbd24.F6.same_stop",b,"hNine 6 (by decide) (by omega)");
  const oldPrefix=span(roomBody,"  have hPrefix7 :","  let ff :="),newPrefix=span(b,"  have hPrefix7 :","  let ff :=");
  eq("edbd24.seven_prefix_literal",newPrefix,oldPrefix);
  const lets=["let ff := columnSum f U","let aa := nextColumns ff U","let ee := nextColumns aa (U+1)","let dd := nextColumns ee (U+2)","let uu := nextColumns dd (U+3)","let rr := nextColumns uu (U+3)","let qq := nextColumns rr (U+3)","let ss := nextColumns qq (U+3)","let vv := nextColumns ss ((U+3)+1)"];
  for(const x of lets)has("edbd24.same_alias."+x.split(" ")[1],b,x);
  const publicLets=peelLets(C.extra.result);
  eq("edbd24.return_aliases",publicLets.lets,lets.slice(0,8));
  const returnFields=seq(publicLets.rest,3);
  const fName="high_seventeen_zero_full_frame",fSig=H.signature(F.frameSource,fName),fCall="HighSeventeenZeroForwardGuard."+fName;
  const fArgs=["ff","U","hAdmF","(by omega)","hPrefix7","hF17","hF8"];
  apps.push(application("edbd24.frame7",b,fCall,fSig,fArgs));
  const fInst=instantiate(fSig,fArgs),fLets=peelLets(fInst.result);
  const fFields=seq(fLets.rest,19),fNames=["_hIter","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG","hAA","hEA","hDA","hUA","hRA","hQA","hSA","hVA","hSNG","_hVNG","_hWNG"];
  const expectedFrameLets=["let N := U+3","let a := nextColumns ff U","let e := nextColumns a (U+1)","let d := nextColumns e (U+2)","let u := nextColumns d N","let r := nextColumns u N","let q := nextColumns r N","let s := nextColumns q N","let v := nextColumns s (N+1)"];
  eq("edbd24.frame_alias_bindings",fLets.lets,expectedFrameLets);
  const fMap={N:"(U+3)",a:"aa",e:"ee",d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv"};
  const fTypes=fFields.map(t=>X.subst(t,fMap));
  fNames.forEach((n,j)=>{E[n]=fTypes[j];recordProjection({id:"edbd24.frame."+n,path:Array(j).fill(2).concat(j===18?[]:[1]),type:fTypes[j]});});
  const wantedFrame=["iterPairs ff U 7=((U+3)+1,ss)","carry ff U=1","carry aa (U+1)=1","carry ee (U+2)=1","carry dd (U+3)=0","carry uu (U+3)=0","carry rr (U+3)=0","carry qq (U+3)=1","Admissible (U+1) aa","Admissible (U+2) ee","Admissible (U+3) dd","Admissible (U+3) uu","Admissible (U+3) rr","Admissible (U+3) qq","Admissible ((U+3)+1) ss","Admissible ((U+3)+1) vv","carry ss ((U+3)+1)=0","carry vv ((U+3)+1)=0","carry (nextColumns vv ((U+3)+1)) ((U+3)+1)=0"];
  fTypes.forEach((t,j)=>asame("edbd24.frame_type."+j,t,wantedFrame[j]));
  has("edbd24.frame_unpack",norm(b),norm("obtain ⟨"+fNames.join(",")+"⟩ := hFrame"));
  const hTenNames=["_hFValues","_hKValues","_hPorts","_hNext","_hSmall","hMode","hDRange","hGrow"],hTenFields=seq(E.hTen,8);
  hTenNames.forEach((n,j)=>{E[n]=peelLets(hTenFields[j]).rest;recordProjection({id:"edbd24.ten."+n,path:Array(j).fill(2).concat(j===7?[]:[1]),type:E[n]});});
  has("edbd24.ten_unpack",norm(b),norm("obtain ⟨"+hTenNames.join(",")+"⟩ := hTenCopy"));
  E.hGrowingRows=projectCall(C,"hGrowingRows","hGrow",["hDRange"]);
  E.hAL17=projectFact(C,"hAL17","hGrow",[2,2,2,1]);asame("edbd24.lowA17",E.hAL17,"carry aa 17=0");
  E.hAB16=projectFact(C,"hAB16","hGrowingRows",[2,1]);asame("edbd24.backA16",E.hAB16,"backCarry aa (U+1) 16=0");
  typeFact(C,"hCurrent","((ff 16=6 ∧ aa 16=7 ∧ ee 16=10 ∧ dd 16=2) ∨ (ff 16=7 ∧ aa 16=8 ∧ ee 16=11 ∧ dd 16=3)) ∧ carry ee 17=1 ∧ backCarry ee (U+2) 16=1");
  typeFact(C,"hDTwoThree","dd 16=2 ∨ dd 16=3");
  typeFact(C,"hAEPairs","(aa 16=7 ∧ ee 16=10) ∨ (aa 16=8 ∧ ee 16=11)");
  const modeNames=["_hD15","_hU15","_hR15","hQ15","_hS15","hDB16","hUB16","hRB16","hQB15","hDL16","hUL16","hRL16","hQL16","hSL16"];
  const modeTypes=["dd 15=8","uu 15=17","rr 15=14","qq 15=10","ss 15=4","backCarry dd (U+3) 16=0","backCarry uu (U+3) 16=0","backCarry rr (U+3) 16=1","backCarry qq (U+3) 15=1","carry dd 16=0","carry uu 16=1","carry rr 16=1","carry qq 16=1","carry ss 16=0"];
  const modeFields=seq(E.hMode,14);modeNames.forEach((n,j)=>{E[n]=modeFields[j];asame("edbd24.mode."+n,E[n],modeTypes[j]);recordProjection({id:"edbd24.mode."+n,path:Array(j).fill(2).concat(j===13?[]:[1]),type:E[n]});});
  has("edbd24.mode_unpack",norm(b),norm("obtain ⟨"+modeNames.join(",")+"⟩ := hMode"));
  E.hForward=projectCall(C,"hForward","hJoined");
  E.hSB16=projectFact(C,"hSB16","hForward",[2,2,1]);
  E.hVB16=projectFact(C,"hVB16","hForward",[2,2,2,1]);
  asame("edbd24.S_back16",E.hSB16,"backCarry ss ((U+3)+1) 16=0");
  asame("edbd24.V_back16",E.hVB16,"backCarry vv ((U+3)+1) 16=0");


  function tupleItems(t){t=X.strip(t);if(!t.startsWith("⟨")||!t.endsWith("⟩"))throw Error("Tuple expected "+t);return commaParts(t.slice(1,-1));}
  function lookup(expr,extra={}){
    expr=X.strip(expr);if(expr.startsWith("⟨"))return tupleItems(expr).map(x=>lookup(x,extra)).join(" ∧ ");
    const m=expr.match(/^([A-Za-z_]\w*)((?:\.[12])*)(?:\s+([\s\S]*))?$/);if(!m)throw Error("Unresolved proof "+expr);
    let t=extra[m[1]]??E[m[1]];if(t===undefined)throw Error("Missing premise "+m[1]);
    if(m[2])t=projectLets(t,m[2].slice(1).split(".").map(Number));
    if(m[3]){const xs=H.words(m[3]),imp=implications(t,xs.length);xs.forEach((x,j)=>asame("argument_call."+expr+"."+j,imp.guards[j],lookup(x,extra)));t=imp.result;}
    return t;
  }
  const defMaps=[];
  for(const i of [16,17])for(const [x,w,y]of [["aa","(U+1)","ee"],["ee","(U+2)","dd"],["dd","(U+3)","uu"],["uu","(U+3)","rr"],["rr","(U+3)","qq"],["qq","(U+3)","ss"],["ss","((U+3)+1)","vv"]])defMaps.push("nextColumns "+x+" "+w+" "+i+"="+y+" "+i);
  const roomTypes=["16<((U+3)+1)","16<(U+3)","17<(U+1)","17<(U+3)"];
  function supplier(label,file,endpoint,args,extra={}){
    const name=endpoint.split(".").at(-1),sig=H.signature(F[file],name),bs=H.binders(sig.header,name);
    apps.push(application("edbd24."+label,b,endpoint,sig,args));const inst=instantiate(sig,args);
    for(let j=0;j<bs.length;j++){
      const arg=args[j],req=inst.requirements[j],rawType=norm(bs[j].type);
      if(rawType==="Nat"||rawType==="Nat→Nat"){
        ck("edbd24."+label+".object_arg."+j,rawType==="Nat"?/^(?:\d+|U(?:\+\d+)*)$/.test(arg.replace(/[\s()]/g,"")):["ff","aa","ee","dd","uu","rr","qq","ss","vv"].includes(arg),{argument:arg,type:req});
      }else if(arg==="rfl")ck("edbd24."+label+".definitional_map."+j,defMaps.some(t=>aliases(t)===aliases(req)),{required:req});
      else if(arg==="(by decide)"){const q=aliases(req).match(/^0<(\d+)$/);ck("edbd24."+label+".literal_room."+j,!!q&&Number(q[1])>0,{required:req});}
      else if(arg==="(by omega)")ck("edbd24."+label+".derived_room."+j,roomTypes.some(t=>aliases(t)===aliases(req)),{required:req,inlet:["17<N","U=N+1"]});
      else asame("edbd24."+label+".premise."+j,lookup(arg,extra),req);
      argumentsChecked.push({call:endpoint,label,position:j+1,name:bs[j].name,type:req,argument:arg});
    }
    E[label]=inst.result;return inst;
  }
  const small=supplier("hSBound","smallSource","NongrowingFourTenSmallFuture.nongrowing_two_zero_backs_small",
    ["ss","vv","((U+3)+1)","16","hSA","hVA","(by omega)","hSNG","rfl","hSL16","hSB16","hVB16"]);
  asame("edbd24.S_bound",projectLets(E.hSBound,[1]),"ss 16≤4");
  E.hNotThree=typed(C,"hNotThree");asame("edbd24.S_not_three",E.hNotThree,"ss 16≠3");
  const gName="actual_high_seventeen_zero_all_guards",gSig=H.signature(F.allGuardsSource,gName),gCall="HighSeventeenZeroActualGuard."+gName;
  const gArgs=["t","U","f","(by omega)","hf","(by omega)","hPrefix7"];
  apps.push(application("edbd24.allguards7",b,gCall,gSig,gArgs));
  eq("edbd24.allguards_three_conclusions",argsAt(b,gCall,10).slice(7),["hPal","hF17","hF8"]);
  const gInst=instantiate(gSig,gArgs),gImp=implications(gInst.result,3);
  asame("edbd24.allguards_Pal",gImp.guards[0],E.hPal);asame("edbd24.allguards_F17",gImp.guards[1],E.hF17);asame("edbd24.allguards_F8",gImp.guards[2],E.hF8);
  const gLets=peelLets(gImp.result);eq("edbd24.guard_aliases",gLets.lets,[lets[0],...expectedFrameLets]);
  has("edbd24.guard_family",norm(X.subst(gLets.rest,fMap)),norm("∀ i, i<(U+3)+1 → _root_.Direct196Nongrowth.DoubleLowGuard (ss i)"));
  same("edbd24.same_guard16",typedHave(b,"hGuard16"),"_root_.Direct196Nongrowth.DoubleLowGuard (ss 16) (carry ss 16+carry ss ((U+3)+1-1-16)) (carry vv 16+carry vv ((U+3)+1-1-16))");
  has("edbd24.guard_application",b,"hGuards 16 (by omega)");
  has("edbd24.guard_three_contradiction",b,"simpa [_root_.Direct196Nongrowth.DoubleLowGuard,hThree] using hGuard16");
  ck("edbd24.no_guard17",!/hGuards\s+17\b|DoubleLowGuard \(ss 17\)/.test(b));
  const ports=supplier("hFuturePorts","twoThreeSource","NongrowingTwoThreeTenSmallFuture.two_three_ten_small_future_ports",
    ["dd","uu","rr","qq","ss","(U+3)","16","hDA","hUA","hRA","hQA","(by decide)","(by omega)","hDNG","hUNG","hRNG","hQG","rfl","rfl","rfl","rfl","hDTwoThree","⟨hDL16,hUL16,hRL16,hQL16⟩","⟨hDB16,hUB16,hRB16⟩","hQ15","hQB15","hSBound.1","hNotThree"]);
  asame("edbd24.complete_ports_returned",returnFields[0],ports.result);
  const bound=supplier("hFollowingBound","root51Source","TwoThreeFourFollowingRefinement.two_growing_seven_eight_following_bound",
    ["aa","ee","dd","(U+1)","17","hAA","hEA","(by decide)","(by omega)","hAG","hEG","rfl","rfl","hAEPairs","⟨hAL17,hCurrent.2.1⟩","⟨hAB16,hCurrent.2.2⟩"]);
  asame("edbd24.following_bound_result",bound.result,"(aa 16=7 ∧ ee 16=10 ∧ dd 17≤9) ∨ (aa 16=8 ∧ ee 16=11 ∧ dd 17≤11)");
  typeFact(C,"hSixBound","ff 16=6 → dd 17≤9");typeFact(C,"hSevenBound","dd 17≤11");


  function alternatives(s){const out=[];for(;;){let z;try{z=X.split(s,"∨");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(X.strip(s));return out;}out.push(X.strip(z[0]));s=z[1];}}
  const growing=alternatives(projectLets(E.hGrowingRows,[2,2]));
  eq("edbd24.growing_four_cases",growing.length,4);
  const growWanted=[[6,7,10,2,0,1,1],[7,8,11,3,0,1,1],[8,9,12,4,0,1,1],[9,0,3,4,1,0,0]];
  growing.forEach((t,j)=>{const [fv,av,ev,dv,fl,el,eb]=growWanted[j],vals=["ff 16="+fv,"aa 16="+av,"ee 16="+ev,"dd 16="+dv,"carry ff 17="+fl,"carry ee 17="+el,"backCarry ee (U+2) 16="+eb];seq(t,7).forEach((v,k)=>asame("edbd24.growing_case."+j+"."+k,v,vals[k]));});
  const twoFamilies=alternatives(projectLets(E.hFuturePorts,[2,2,2]));
  eq("edbd24.D_family_count",twoFamilies.length,2);
  const two=seq(twoFamilies[0],4),three=seq(twoFamilies[1],3);
  asame("edbd24.two_inlet",two[0],"dd 16=2");asame("edbd24.three_inlet",three[0],"dd 16=3");
  const twoRows=alternatives(two[3]),threeRows=alternatives(three[2]);
  eq("edbd24.two_row_count",twoRows.length,3);eq("edbd24.three_row_count",threeRows.length,4);
  const rows2=twoRows.map(t=>seq(t,7)),rows3=threeRows.map((t,j)=>seq(t,[9,9,8,8][j]));
  [1,2,4].forEach((n,j)=>asame("edbd24.two_S_value."+j,rows2[j][3],"ss 16="+n));
  [0,1,2,4].forEach((n,j)=>asame("edbd24.three_S_value."+j,rows3[j][3],"ss 16="+n));
  const sixExtra={hSix:"ff 16=6",hDB17:rows2[2][4],hUB17:rows2[2][5],hRB17:rows2[2][6]};
  const sevenExtra={hDB17:rows3[3][4],hUB17:rows3[3][5],hRB17:rows3[3][6]};
  asame("edbd24.six_four_back",lookup("⟨hDB17,hUB17,hRB17⟩",sixExtra),"backCarry dd (U+3) 17=1 ∧ backCarry uu (U+3) 17=0 ∧ backCarry rr (U+3) 17=0");
  asame("edbd24.seven_four_back",lookup("⟨hDB17,hUB17,hRB17⟩",sevenExtra),"backCarry dd (U+3) 17=1 ∧ backCarry uu (U+3) 17=0 ∧ backCarry rr (U+3) 17=1");
  const impossible=supplier("sixFourFalse","root51Source","TwoThreeFourFollowingRefinement.bounded_one_zero_zero_impossible",
    ["dd","uu","rr","(U+3)","17","hDA","hUA","hRA","(by omega)","hDNG","hUNG","rfl","rfl","⟨hFuturePorts.1,hFuturePorts.2.1⟩","⟨hDB17,hUB17,hRB17⟩","(hSixBound hSix)"],sixExtra);
  same("edbd24.six_false_result",impossible.result,"False");
  const next=supplier("sevenFourPorts","root51Source","TwoThreeFourFollowingRefinement.bounded_one_zero_one_ports",
    ["dd","uu","rr","qq","(U+3)","17","hDA","hUA","hRA","(by omega)","hDNG","hUNG","hRNG","rfl","rfl","rfl","⟨hFuturePorts.1,hFuturePorts.2.1,hFuturePorts.2.2.1⟩","⟨hDB17,hUB17,hRB17⟩","hSevenBound"],sevenExtra);
  const finalSix=implications(returnFields[1],1),finalSeven=implications(returnFields[2],2);
  asame("edbd24.public_six_guard",finalSix.guards[0],"ff 16=6");asame("edbd24.public_six_result",finalSix.result,"ss 16≠4");
  asame("edbd24.public_seven_guard",finalSeven.guards[0],"ff 16=7");asame("edbd24.public_seven_S_guard",finalSeven.guards[1],"ss 16=4");
  asame("edbd24.public_complete_next_ports",finalSeven.result,next.result);
  eq("edbd24.full_supplier_argument_count",argumentsChecked.length,91);
  scopes.push({same_D_families:twoFamilies,selected_two_S4:twoRows[2],selected_three_S4:threeRows[3],next_return:next.result,unused_S17_guard:true});


  const requiredProof=[
    "change ff 16=6 ∨ ff 16=7 at hFChoice",
    "rcases hGrowingRows.2.2 with hSix | hSeven | hEight | hNine",
    "exact ⟨Or.inl ⟨hF16,hA16,hE16,hD16⟩,hEL17,hEB16⟩",
    "exact ⟨Or.inr ⟨hF16,hA16,hE16,hD16⟩,hEL17,hEB16⟩",
    "change ff 16=8 at hBad","change ff 16=9 at hBad",
    "exact Or.inl hSix.2.2.2","exact Or.inr hSeven.2.2.2",
    "exact Or.inl ⟨hSix.2.1,hSix.2.2.1⟩","exact Or.inr ⟨hSeven.2.1,hSeven.2.2.1⟩",
    "rcases hFollowingBound with hFirst | hSecond",
    "exact hFirst.2.2","change aa 16=8 at hBad","exact hSecond.2.2",
    "refine ⟨hFuturePorts,?_,?_⟩",
    "intro hSix hFour","intro hSeven hFour",
    "rcases hFuturePorts.2.2.2 with hTwo | hThree",
    "rcases hTwo.2.2.2 with hOne | hTwoS | hFourS",
    "rcases hThree.2.2 with hZero | hOne | hTwoS | hFourS",
    "have hBad := hOne.2.2.2.1","have hBad := hTwoS.2.2.2.1","have hBad := hZero.2.2.2.1",
    "obtain ⟨_hU16,_hR16,_hQ16,_hS16,hDB17,hUB17,hRB17⟩ := hFourS",
    "obtain ⟨_hU16,_hR16,_hQ16,_hS16,hDB17,hUB17,hRB17,_hQB16⟩ := hFourS"
  ];
  requiredProof.forEach((s,j)=>has("edbd24.case_proof."+j,norm(b),norm(s)));
  const current="(f=6 ∧ a=7 ∧ e=10 ∧ d=2) ∨ (f=7 ∧ a=8 ∧ e=11 ∧ d=3)";
  const growCases=growWanted.map(([f,a,e,d,fl,el,eb])=>"(f="+f+" ∧ a="+a+" ∧ e="+e+" ∧ d="+d+" ∧ fl="+fl+" ∧ el="+el+" ∧ eb="+eb+")").join(" ∨ ");
  prove("current_six_seven_selection",[growCases,"f=6 ∨ f=7"],"("+current+") ∧ el=1 ∧ eb=1");
  prove("current_D_two_three",[current],"d=2 ∨ d=3");
  prove("current_A_E_pairs",[current],"(a=7 ∧ e=10) ∨ (a=8 ∧ e=11)");
  const boundCases="(a=7 ∧ e=10 ∧ dn≤9) ∨ (a=8 ∧ e=11 ∧ dn≤11)";
  prove("six_following_bound",[current,"f=6",boundCases],"dn≤9");
  prove("both_following_bound",[boundCases],"dn≤11");
  prove("six_D_two",[current,"f=6"],"d=2");
  prove("seven_D_three",[current,"f=7"],"d=3");
  function scalarCase(row,d){
    const ms=[["backCarrydd(U+3)17","db"],["backCarryuu(U+3)17","ub"],["backCarryrr(U+3)17","rb"],["ss16","s"]];
    const fields=[row[3],row[4],row[5],row[6]].map(v=>{let z=aliases(v);for(const[a,c]of ms)z=z.split(a).join(c);return z;});
    ck("scalar_case_atoms."+d+"."+fields[0],fields.every(t=>/^(s|db|ub|rb)=[0-4]$/.test(t)),fields);
    return "(d="+d+" ∧ "+fields.join(" ∧ ")+")";
  }
  const reducedCases=[...rows2.map(r=>scalarCase(r,2)),...rows3.map(r=>scalarCase(r,3))].join(" ∨ ");
  prove("six_four_exact_back_selection",[reducedCases,"d=2","s=4"],"db=1 ∧ ub=0 ∧ rb=0");
  prove("seven_four_exact_back_selection",[reducedCases,"d=3","s=4"],"db=1 ∧ ub=0 ∧ rb=1");
  prove("new_application_room",["17<N","U=N+1"],"9≤U ∧ 16<U+4 ∧ 16<U+3 ∧ 17<U+1 ∧ 17<U+3");
  eq("edbd24.claimed_arguments",JSON.parse(F.ledger).applications.reduce((x,a)=>x+a.arity,0),91);
  eq("edbd24.no_added_premise",JSON.parse(F.ledger).new_actual_premises,[]);
  has("edbd24.explicit_actual_guard",JSON.parse(F.ledger).guard,"Only SAME S16");


  findings.push(
    {id:"scope",text:"One new original24 actual composition is reviewed. The exact baeb28 and Root51 suppliers are reused through peer535/18 and275/20; no supplier proof suite is executed."},
    {id:"identity",text:"The selected sourceedbd and complete expanded audit225c are hash-bound with all inputs and remain unchanged."},
    {id:"domain",text:"Every original24 input, canonical time, width, current prefix and caller order remains literally equal to the parent."},
    {id:"whole_parent",text:"The complete5bb14 result and expanded audit are preserved by whole inverses, including both nine-arm exclusions and all preceding qualified branches."},
    {id:"witnesses",text:"The same j/k/m/w, J/K/N/Q witnesses and matchedStop are repackaged without reselection."},
    {id:"guards",text:"The original outer/inner/Palindrome guards remain conclusion-side. The new F16six/seven disjunction is also conclusion-side."},
    {id:"projection_history",text:"The seven-step parent projection resolves to the exact e665 return. Further projections reach the same old ten-case and joined forward records."},
    {id:"room",text:"The literal reviewed25f symmetry proof excludes N16 andN17 with SAME F2=13 against F14=2/F15=10, deriving17<N internally."},
    {id:"time",text:"The numeric width/canonical-equality block is literal reviewed25f source and supplies the actual time room; no new age assumption is introduced."},
    {id:"prefix",text:"Original six-prefix and same matchedStop give F6=9 and the exact seven-prefix used by both frame and actual guard suppliers."},
    {id:"frame",text:"All19 fields of the full7 frame match the actual ff/aa/ee/dd/uu/rr/qq/ss/vv chain, widths and growing/nongrowing clocks."},
    {id:"current_rows",text:"The retained four growing cases are restricted by F16=6/7 to the exact6/7/10/2 and7/8/11/3 F/A/E/D tuples, with E low17/back16 bothone."},
    {id:"inlet",text:"The inherited Q15=10/Q-back15=1 and D/U/R/Q lows0111, D/U/R backs001 are projected from the same ten-case record."},
    {id:"S_bound",text:"The exact full12 small-S supplier uses SAME S/V reflected16zero and S-low16zero to derive S16≤4."},
    {id:"S_guard",text:"The unchanged actual allguards7 application supplies SAME S16 DoubleLowGuard. Coefficient3 is excluded; no S17 guard is requested or assumed."},
    {id:"full28",text:"All28 argument types, four definitional maps and derived room match. Its entire seven-family correlated result is retained as the first new conjunct."},
    {id:"full16_growing",text:"The two-growing bound is applied at17 with A widthU+1, the actual A/E previous pair, low01 and previous reflected01. F16six givesD17≤9; both cases giveD17≤11."},
    {id:"six_four",text:"Under F16six/S16four, the exact D2 branch selects reflectedD/U/R17=100. The full16 nongrowing impossibility receives those SAME ports and D17≤9."},
    {id:"seven_four",text:"Under F16seven/S16four, the exact D3 branch selects reflectedD/U/R17=101. The full19 supplier receives low001 andD17≤11."},
    {id:"next_tuple",text:"The complete D/U/R17=9/9/18 tuple, low18=001, reflectedD/U18=10 and correlated Q17=17/18 with reflectedR18=0/1 are returned unchanged."},
    {id:"free_ports",text:"All other original baeb families and free reflected bits remain visible; no phase, M witness or future guard is fixed beyond the stated condition."},
    {id:"audit",text:"The full expanded universal audit reconstructs byte-exactly from the parent and explicitly applies all24 arguments."},
    {id:"applications",text:"All91 new supplier arguments are checked individually, in addition to parent24, frame7 and actual guard7 applications."},
    {id:"authority",text:"Frozen author pending labels remain intact. Later613/535/275/1598/699/237/175 independent authorities are bound separately; older qualified ancestors are not promoted."},
    {id:"custody",text:"Complete input and independent checker are saved and read before two deterministic whole-report runs. Reviewer failures/corrections, if any, are retained separately."},
    {id:"qualification",text:"PASS_SOURCE_ONLY_UNCOMPILED. No native compiler, author builder, prior suite, graph/census, host, original intake, ref or activation operation occurs."}
  );
  return{schema:"p196-independent-two-three-actual24-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"verification_route",passed:checks.length,
    metrics:{checks:checks.length,findings:findings.length,actual_endpoints:1,arity:24,supplier_arguments:argumentsChecked.length,exact_applications:apps.length,projection_records:projections.length,new_local_implications:mathChecks.length,negated_clauses:mathChecks.reduce((z,x)=>z+x.runs.length,0),source_corrections:0,audit_corrections:0,native:0},
    actuals,scopes,applications:apps,arguments:argumentsChecked,projections,linear_certificates:mathChecks,checks,findings,reuse:I.reuse,historical_authority:I.historical_authority,dependency_qualification:I.dependency_qualification,qualifications:I.qualifications};
}
