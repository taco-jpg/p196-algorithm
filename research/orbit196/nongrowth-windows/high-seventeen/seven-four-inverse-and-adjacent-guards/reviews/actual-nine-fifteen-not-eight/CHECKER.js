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

function reviewFifteenHighEight(I){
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
  const publicTypes=[],proofReuse=[],prefixProofs=[],actuals=[];
  const namespace="P196.Direct196Nongrowth.HighSeventeenNineFifteenHighObstruction";
  const oldName="fifteen_nine_forces_preceding_three";
  const newNames=["fifteen_high_forces_preceding_three","fifteen_eight_forces_preceding_three"];
  const oldSig=H.signature(F.oldGenericSource,oldName),oldBody=body(F.oldGenericSource,oldName);
  const oldBs=H.binders(oldSig.header,oldName);
  const commonReturn=["s (i-1)=3",null,null,null,"u i≤3","r i≤8","backCarry d (L+3) i=1","backCarry u (L+3) i=0","backCarry r (L+3) i=0","u (i-1)=17","r (i-1)=15","q (i-1)=11"];
  eq("generic.publics",publics(F.generic),newNames);
  eq("generic.private_inventory",privates(F.generic),["back_bit","growing_balance","nongrowing_balance","column_constraints"]);
  eq("generic.imports",imports(F.generic),["P196.Foundations.LychrelDigitSums"]);
  eq("generic.options",F.generic.match(/^set_option.*$/gm),F.oldGenericSource.match(/^set_option.*$/gm));
  eq("generic.openings",F.generic.match(/^open .*$/gm),F.oldGenericSource.match(/^open .*$/gm));
  has("generic.namespace",F.generic,"namespace "+namespace);
  has("generic.namespace_end",F.generic,"end "+namespace);
  ck("generic.no_proof_holes",!/\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac)\b/.test(F.generic));
  for(const n of privates(F.generic))eq("generic.private_literal."+n,H.block(F.generic,n),H.block(F.oldGenericSource,n));
  const delta=JSON.parse(F.genericDelta);
  const insertion=delta.sourceInsertion;
  eq("generic.whole_additive_inverse",oneReplace(F.generic,insertion,"","generic.insertion_inverse"),F.highSource);
  eq("generic.audit_additive_prefix",F.highAudit+delta.auditAppend,F.genericAudit);
  eq("generic.high_public_literal",H.block(F.generic,newNames[0]),H.block(F.highSource,newNames[0]));
  const examples=auditExamples(F.genericAudit);
  eq("generic.audit_count",examples.length,2);
  const G={};
  for(let p=0;p<2;p++){
    const tag=p===0?"high38":"eight38",name=newNames[p],sig=H.signature(F.generic,name),bs=H.binders(sig.header,name),b=body(F.generic,name);
    G[tag]={name,sig,bs,b};
    eq(tag+".arity",bs.length,38);
    eq(tag+".first37_literal",bs.slice(0,37),oldBs.slice(0,37));
    eq(tag+".final_binder",bs[37],p===0?{name:"hFHigh",type:"17≤f i"}:{name:"hFEight",type:"f i=8"});
    const wanted=commonReturn.slice();wanted[1]=p===0?"a i+3=f i":"a i=14";wanted[2]=p===0?"e i+4=f i":"e i=13";wanted[3]=p===0?"d i+7=f i":"d i=10";
    seq(sig.result,12).forEach((t,j)=>same(tag+".return_field."+j,t,wanted[j]));
    const ex=H.signature(examples[p],"",true);
    same(tag+".audit_binders",ex.binders,sig.binders);same(tag+".audit_return",ex.result,sig.result);
    same(tag+".audit_fully_applied",examples[p].slice(ex.header.length),":= by exact @"+namespace+"."+name+" "+bs.map(x=>x.name).join(" "));
    has(tag+".audit_axioms",F.genericAudit,"#print axioms "+namespace+"."+name);
    const suffix=b.slice(b.indexOf("  have hDP :=")),oldSuffix=oldBody.slice(oldBody.indexOf("  have hDP :="));
    eq(tag+".whole_common_suffix",suffix,oldSuffix);
    proofReuse.push({tag,kind:"literal reviewed suffix",source:U.pin(F.oldGenericSource),review:I.reuse.generic401,suffix:U.pin(suffix)});
    eq(tag+".inlet_setup_literal",b.slice(0,b.indexOf("  have hFPorts :")),oldBody.slice(0,oldBody.indexOf("  have hFPorts :")));
    eq(tag+".E_carry_segment_literal",span(b,"  have hEP :=","  have hEEq :="),span(oldBody,"  have hEP :=","  have hEEq :="));
    const facts={
      hFPorts:"carry f i=1 ∧ backCarry f L (i-1)=1 ∧ carry f (i+1)="+(p===0?1:0)+" ∧ backCarry f L i="+(p===0?1:0),
      hAAffine:wanted[1],hARange:"14≤a i ∧ a i≤15",
      hAPorts:"carry a i=0 ∧ backCarry a (L+1) (i-1)=0 ∧ carry a (i+1)=1 ∧ backCarry a (L+1) i=1",
      hEAffine:wanted[2],hERange:"13≤e i ∧ e i≤14",
      hDAffine:wanted[3],hDRange:"10≤d i ∧ d i≤11"
    };
    for(const[n,t]of Object.entries(facts))same(tag+".new_fact."+n,typedHave(b,n),t);
    for(const n of ["hFP","hF","hAP","hA","hEP","hE","hFEq","hAEq","hEEq"]){
      const re=new RegExp("  have "+n+" := ([^\\n]+)");
      const a=b.match(re),o=oldBody.match(re);ck(tag+".helper_present."+n,!!a&&!!o);eq(tag+".helper_call_literal."+n,a[1],o[1]);
      if(n.endsWith("Eq")){
        const map={hFEq:"hFA",hAEq:"hAE",hEEq:"hED"}[n];
        has(tag+".map_rewrite."+n,b,"  rw ["+map+"] at "+n);
      }
    }
    const final=b.slice(b.lastIndexOf("  exact "));
    eq(tag+".final_packaging_literal",final,oldBody.slice(oldBody.lastIndexOf("  exact ")));
    publicTypes.push({tag,module:namespace,name,arity:38,complete_type:sig.type,complete_audit_type:ex.type,new_prefix:b.slice(0,b.indexOf("  have hDP :=")),shared_suffix:U.pin(suffix)});
  }
  for(const[k,v]of Object.entries(I.reuse)){eq("reuse."+k+".not_replayed",v.replayed,false);}
  for(const[k,n]of [["oldGenericReproduction",401],["templateReproduction",569],["parentReproduction",979]]){
    const r=JSON.parse(F[k]);eq("reuse."+k+".checks",r.metrics.checks,n);eq("reuse."+k+".status",r.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  }
  eq("reuse.frame237",JSON.parse(F.frameReproduction).checks,237);
  eq("reuse.guards175",JSON.parse(F.allGuardsReproduction).review.checks,175);
  eq("selected.generic",U.pin(F.generic).git_blob,"ba7174d4debbcea6a6779c21e0b71c2506d94b9f");
  eq("selected.audit",U.pin(F.genericAudit).git_blob,"0455072091cc1afee03172c0d7778365e7fe6ee3");


  const templateName="actual196_older_third_seventeen_nine_fifteen_not_nine";
  const templateModule="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenNineFifteenNotNine";
  const templateSig=H.signature(F.templateSource,templateName),templateBody=body(F.templateSource,templateName),templateContract=contract(templateSig.result);
  function literalProject(s,path){for(const k of path){s=peelLets(X.strip(s)).rest;s=X.split(s,"∧")[k-1];}return X.strip(s);}
  function compact(t){return typeof t==="string"&&t.length>3000?{pin:U.pin(t),complete_in_input:true}:t;}
  const templateFollowing=literalProject(templateContract.pal.result,[1]);
  const wantedNames="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" ");
  const guards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=9","columnSum f U 12=14","columnSum f U 13=11","columnSum f U 14=15"];
  const guardNames=["hF7","hF9","hF11","hF12","hF13","hF14"];
  const configs=[
    {tag:"actualHigh24",s:"actualHigh",a:"auditHigh",p:"parentSource",pa:"parentAudit",ledger:"ledgerHigh",name:"actual196_older_third_seventeen_nine_fifteen_small",oldName:"actual196_older_third_seventeen_one_five_two_following_exits",module:"P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenNineFifteenSmall",oldModule:"P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoFollowingExits",point:"high38",path:[1,1,1],result:"columnSum f U 15≤16"},
    {tag:"actualEight24",s:"actualEight",a:"auditEight",p:"actualHigh",pa:"auditHigh",ledger:"ledgerEight",name:"actual196_older_third_seventeen_nine_fifteen_not_eight",oldName:"actual196_older_third_seventeen_nine_fifteen_small",module:"P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenNineFifteenNotEight",oldModule:"P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenNineFifteenSmall",point:"eight38",path:[1,1,1,1],result:"columnSum f U 15≠8"}
  ];
  const templateCallee="ActualElevenOlderThirdSeventeenOneFiveTwoFollowingNine.actual196_older_third_seventeen_one_five_two_following_nine";
  const oldPointCall="HighSeventeenNineFifteenNineObstruction.fifteen_nine_forces_preceding_three";
  const oldPointArgs=argsAt(templateBody,oldPointCall,38);
  const oldInitial="  intro hF7 hF9 hF11 hF12 hF13 hF14 hF15\n  have hBefore66 := hExisting.1.1.1.1";
  const sourcePins={actualHigh:"3743d389bb4c8bf9577c2eff9cfddcdc0601dcde",actualEight:"5bb14e36a6477001196540eabda0e742e54a7c37"};
  for(const C of configs){
    const tag=C.tag,s=F[C.s],a=F[C.a],p=F[C.p],pa=F[C.pa],ledger=JSON.parse(F[C.ledger]),sig=H.signature(s,C.name),ps=H.signature(p,C.oldName),b=body(s,C.name),bs=H.binders(sig.header,C.name),pbs=H.binders(ps.header,C.oldName),cc=contract(sig.result),pc=contract(ps.result),pair=X.split(cc.pal.result,"∧"),extra=implications(pair[1],6);
    eq(tag+".selected_source",U.pin(s).git_blob,sourcePins[C.s]);eq(tag+".arity",bs.length,24);eq(tag+".domain_names",bs.map(x=>x.name),wantedNames);
    eq(tag+".literal_domain",sig.binders,ps.binders);eq(tag+".domain_types",bs,pbs);eq(tag+".template_domain",sig.binders,templateSig.binders);same(tag+".ledger_domain",sig.binders,ledger.domain);
    eq(tag+".publics",publics(s),[C.name]);eq(tag+".private_inventory",privates(s),[]);
    eq(tag+".imports",imports(s),[C.oldModule,namespace,"P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard","P196.Direct196Nongrowth.HighSeventeenZeroActualGuard","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
    eq(tag+".options",s.match(/^set_option.*$/gm),F.templateSource.match(/^set_option.*$/gm));eq(tag+".openings",s.match(/^open .*$/gm),F.templateSource.match(/^open .*$/gm));
    has(tag+".namespace",s,"namespace "+C.module);has(tag+".namespace_end",s,"end "+C.module);
    ck(tag+".no_holes_native",!/\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac)\b/.test(s));
    eq(tag+".whole_initial_parent",cc.base,pc.base);eq(tag+".outer_guards_literal",cc.outer.guards,pc.outer.guards);
    same(tag+".outer_guards",cc.outer.guards.join("→"),"r=6 → columnSum d L 5=14 → wordPrefix (columnSum c C) 5=[4,14,2,16,8]");
    eq(tag+".same_witnesses",cc.ex.binders,pc.ex.binders);same(tag+".witness_list",cc.ex.binders,"(j k m w : Nat → Nat) (J K N Q : Nat)");
    for(let j=0;j<11;j++)eq(tag+".original_witness_field."+j,cc.fields[j],pc.fields[j]);
    eq(tag+".inner_guards_literal",cc.inner.guards,pc.inner.guards);same(tag+".inner_guards",cc.inner.guards.join("→"),"columnSum m N 1=11 → wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14] → columnSum f U 5=6");
    eq(tag+".same_stop",cc.stop.binders,pc.stop.binders);eq(tag+".stop_name",cc.stop.binders,"matchedStop");
    for(let j=0;j<7;j++)eq(tag+".original_stop_field."+j,cc.stopFields[j],pc.stopFields[j]);
    eq(tag+".same_Pal",cc.pal.guards,pc.pal.guards);same(tag+".Pal_clock",cc.pal.guards[0],"Palindrome (orbit 196 (t+7))");
    eq(tag+".whole_Pal_parent",X.strip(pair[0]),pc.pal.result);
    guards.forEach((t,j)=>same(tag+".new_guard."+j,extra.guards[j],t));same(tag+".new_result",extra.result,C.result);
    same(tag+".ledger_extra",pair[1],ledger.extra);eq(tag+".no_new_actual_premises",ledger.new_actual_premises,[]);
    eq(tag+".whole_return_inverse",oneReplace(sig.result,cc.palText,pc.palText,tag+".return_inverse"),ps.result);
    const exs=auditExamples(a),axs=H.signature(exs[0],"",true),ax=forallPart(exs[0]),px=forallPart(auditExamples(pa)[0]),ac=contract(ax.result),pac=contract(px.result);
    eq(tag+".audit_count",exs.length,1);same(tag+".audit_full24",ax.binders,sig.binders);eq(tag+".audit_domain_literal",ax.binders,px.binders);
    eq(tag+".audit_parent_literal",X.project(ac.pal.result,[1]),pac.pal.result);same(tag+".audit_new_consequence",X.project(ac.pal.result,[2]),pair[1]);
    eq(tag+".audit_type_inverse",oneReplace(ax.result,ac.palText,pac.palText,tag+".audit_type_inverse"),px.result);
    let rebuilt=pa.split(C.oldModule).join(C.module).split(C.oldName).join(C.name);
    rebuilt=oneReplace(rebuilt,pac.palText,ac.palText,tag+".audit_raw_delta");eq(tag+".whole_audit_inverse",rebuilt,a);
    same(tag+".audit_all24_applied",exs[0].slice(axs.header.length),":= by intro "+wantedNames.join(" ")+" exact "+C.module+"."+C.name+" "+wantedNames.join(" "));
    has(tag+".audit_axioms",a,"#print axioms "+C.module+"."+C.name);
    const callee=C.oldModule.split(".").at(-1)+"."+C.oldName;
    apps.push(application(tag+".parent24",b,callee,ps,wantedNames));
    const marker="  intro hF7 hF9 hF11 hF12 hF13 hF14";
    eq(tag+".same_witness_proof_prefix",oneReplace(b.slice(0,b.indexOf(marker)),callee,templateCallee,tag+".same_witness_callee"),templateBody.slice(0,templateBody.indexOf(marker)));
    const actualFollowing=literalProject(pc.pal.result,C.path);
    eq(tag+".exact_old_following_projection",actualFollowing,templateFollowing);
    has(tag+".path_code",b,"have hPriorFollowing := hExisting"+C.path.map(k=>"."+k).join(""));
    eq(tag+".ledger_path",ledger.paths.toOldFf357,C.path);
    const before=literalProject(actualFollowing,[1,1,1,1]),oldBefore=literalProject(templateFollowing,[1,1,1,1]);
    eq(tag+".before66_type_literal",before,oldBefore);
    projections.push({tag,root:"hExisting",path:C.path,type:compact(actualFollowing)},{tag,root:"hPriorFollowing",path:[1,1,1,1],type:compact(before)});
    const base=literalProject(before,[1,1,1,1]);
    for(const[label,target]of [["hNRoom","16≤N"],["hF8","columnSum f U 8=0"]]){
      const line=b.split("\n").find(x=>x.includes("have "+label+" :")),match=line.match(/\(hBase((?:\.[12])+)\s+hF7\)\.1/);
      ck(tag+"."+label+".projection_parsed",!!match);
      const path=match[1].slice(1).split(".").map(Number),branch=implications(projectLets(base,path),1);
      same(tag+"."+label+".guard",branch.guards[0],guards[0]);same(tag+"."+label+".actual_type",projectLets(branch.result,[1]),target);same(tag+"."+label+".declared_type",typedHave(b,label),target);
      projections.push({tag,label,root:"hBase",path,argument:"hF7",post:[1],type:target});
    }
    let inverse=oneReplace(b,callee,templateCallee,tag+".proof_parent_inverse");
    const pointName=G[C.point].name,pointCall="HighSeventeenNineFifteenHighObstruction."+pointName;
    inverse=oneReplace(inverse,pointCall,oldPointCall,tag+".proof_point_inverse");
    if(C.point==="high38"){
      const currentInitial="  intro hF7 hF9 hF11 hF12 hF13 hF14\n  apply Classical.byContradiction\n  intro hNot\n  have hHigh : 17≤columnSum f U 15 := by omega\n  have hPriorFollowing := hExisting.1.1.1\n  have hBefore66 := hPriorFollowing.1.1.1.1";
      inverse=oneReplace(inverse,currentInitial,oldInitial,tag+".proof_new_bound_inverse");
      inverse=oneReplace(inverse,"⟨hLow14.1,hLow14.2.1,hLow14.2.2.1⟩ hHigh","⟨hLow14.1,hLow14.2.1,hLow14.2.2.1⟩ hF15",tag+".proof_final_argument_inverse");
      same(tag+".negated_bound",typedHave(b,"hHigh"),"17≤columnSum f U 15");
    }else inverse=oneReplace(inverse,"  have hPriorFollowing := hExisting.1.1.1.1\n  have hBefore66 := hPriorFollowing.1.1.1.1","  have hBefore66 := hExisting.1.1.1.1",tag+".proof_projection_inverse");
    eq(tag+".entire_proof_inverse_to_reviewed569",inverse,templateBody);
    proofReuse.push({tag,kind:"whole exact proof inverse",template_source:U.pin(F.templateSource),template_proof:U.pin(templateBody),current_proof:U.pin(b),review:I.reuse.actual569,unchanged_arithmetic_replayed:false});
    const expected=oldPointArgs.slice(0,37).concat(C.point==="high38"?"hHigh":"hF15");
    apps.push(application(tag+".new_supplier38",b,pointCall,G[C.point].sig,expected));
    const currentArgs=argsAt(b,pointCall,38),inst=instantiate(G[C.point].sig,currentArgs),oldInst=instantiate(oldSig,oldPointArgs);
    for(let j=0;j<37;j++)same(tag+".supplier_requirement_"+(j+1),inst.requirements[j],oldInst.requirements[j]);
    dsame(tag+".supplier_last_requirement",inst.requirements[37],C.point==="high38"?"17≤futureF 15":"futureF 15=8");
    dsame(tag+".supplier_first_return",X.project(inst.result,[1]),"futureS 14=3");
    same(tag+".source_hS3",typedHave(b,"hS3"),"futureS 14=3");
    has(tag+".same_projection_hS3",b,"have hS3 : futureS 14=3 := hThree.1");
    const previousNames=["hF14","hA14","hE14","hD14","hQ13"];
    eq(tag+".same_previous_tuple",currentArgs[35],"⟨"+previousNames.join(",")+"⟩");
    eq(tag+".same_previous_low_tuple",currentArgs[36],"⟨hLow14.1,hLow14.2.1,hLow14.2.2.1⟩");
    same(tag+".previous_A14",typedHave(b,"hA14"),"futureA 14=8");same(tag+".previous_E14",typedHave(b,"hE14"),"futureE 14=15");same(tag+".previous_D14",typedHave(b,"hD14"),"futureD 14=8");same(tag+".previous_Q13",typedHave(b,"hQ13"),"futureQ 13=1");
    const tail=b.slice(b.indexOf("  have hS3 :"));
    eq(tag+".same_actual_guard_tail",tail,templateBody.slice(templateBody.indexOf("  have hS3 :")));
    has(tag+".guard_scope",tail,"_root_.Direct196Nongrowth.DoubleLowGuard (futureS 14)");
    has(tag+".guard_use",tail,"hGuards 14 (by dsimp [futureWidth]; omega)");
    for(let j=0;j<38;j++)argumentsChecked.push({tag,position:j+1,name:G[C.point].bs[j].name,argument:currentArgs[j],type:inst.requirements[j],status:j<37?"same exact verified569 premise":"new selected premise"});
    actuals.push({tag,module:C.module,name:C.name,arity:24,source:U.pin(s),audit:U.pin(a),parent_source:U.pin(p),parent_audit:U.pin(pa),full_type:U.pin(sig.type),full_expanded_audit:U.pin(axs.type),complete_types_in_input:true,new_guards:extra.guards,new_consequence:extra.result,whole_parent_inverse:true,same_witnesses:cc.ex.binders,same_stop:cc.stop.binders,supplier:pointCall,source_edits:0});
  }


  function low(v,l,n){return["10*"+n+"≤"+v+"+"+l,v+"+"+l+"≤10*"+n+"+9"];}
  function back(v,b,bn){return["10*"+b+"≤"+v+"+"+bn,v+"+"+bn+"≤10*"+b+"+9"];}
  const reusedInlet={F:"fp=15 implies fl=1 and fpb=1",A:"ap=8 implies al=0 and apb=0",E:"ep=15 implies el=1 and epb=1; 13≤e≤14 implies eln=1 and eb=1"};
  proofReuse.push({kind:"previous and E-column carry implications",review:I.reuse.generic401,contracts:reusedInlet,old_linear_ids:["F.previous_low","F.previous_back","A.previous_low","A.previous_back","E.previous_low","E.previous_back","E.current_nextlow","E.current_back"],old_suite_replayed:false});
  for(const tag of ["high38","eight38"]){
    const high=tag==="high38",choice=high?["17≤f","f≤18"]:["f=8"],bit=high?1:0,proofIds=[];
    function goal(n,p,t){const id=tag+"."+n;proofIds.push(id);return prove(id,p,t);}
    const fn=goal("F.nextlow",[...choice,"fl=1",...low("f","fl","fln")],"fln="+bit);
    const fb=goal("F.reflected",[...choice,"fbn≤1",...back("f","fb","fbn")],"fb="+bit);
    const aa=goal("A.affine",["fp=15","fl=1","fpb=1",fn,fb,...choice,"a+10*(fln+fpb)=f+fp+fl+fb"],high?"a+3=f":"a=14");
    const ar=goal("A.range",[aa,...choice],"14≤a ∧ a≤15");
    const an=goal("A.nextlow",[ar,"al=0",...low("a","al","aln")],"aln=1");
    const ab=goal("A.reflected",[ar,"abn≤1",...back("a","ab","abn")],"ab=1");
    const ee=goal("E.affine",[aa,"ap=8","al=0","apb=0",an,ab,"e+10*(aln+apb)=a+ap+al+ab"],high?"e+4=f":"e=13");
    const er=goal("E.range",[ee,...choice],"13≤e ∧ e≤14");
    const dd=goal("D.affine",[ee,"ep=15","el=1","epb=1","eln=1","eb=1","d+10*(eln+epb)=e+ep+el+eb"],high?"d+7=f":"d=10");
    const dr=goal("D.range",[dd,...choice],"10≤d ∧ d≤11");
    prefixProofs.push({tag,proof_ids:proofIds,changed_premise:choice,new_affine_results:[aa,ee,dd],reused_D_suffix_inlet:dr,reused_E_range:er,actual_after_bits_unassigned:["fbn","abn","ebn"],statement:high?"All actual coefficients f=17 or18 are covered.":"The exact f=8 case is covered."});
  }
  prove("actual_high.negated_bound_successor",["16<x"],"17≤x");


  findings.push(
    {id:"scope",text:"Four new declarations are reviewed: two full38 generic implications and two original24 actual attachments. Prior401/569/979/237/175 scopes are reused without execution."},
    {id:"identities",text:"Every complete source, audit and reused authority in the input is hash-bound. The current generic preserves the entire earlier high38 declaration and audit literally."},
    {id:"generic_domain",text:"Both generic declarations preserve the complete first37 callers of the reviewed nine-case supplier; only the final coefficient premise changes to F_i≥17 or F_i=8."},
    {id:"same_maps",text:"All current and preceding maps, growing/nongrowing clocks, admissibilities and the two-step lower index room remain explicit."},
    {id:"private_visibility",text:"The generic imports the exact Foundation module and declares four local private helpers literally equal to the reviewed helpers. No private dependency is called across modules."},
    {id:"inlet_reuse",text:"The unchanged prior-column carry facts and the bounded E-column carry implication are reused from the earlier independent source review. Their corresponding source segments and argument contexts are checked."},
    {id:"high_prefix",text:"F_i≥17 together with admissibility gives F_i∈{17,18}, current and reflected F carries one, A_i+3=F_i, E_i+4=F_i and D_i+7=F_i."},
    {id:"eight_prefix",text:"F_i=8 gives the next low and current reflected F carries zero, then A_i=14, E_i=13 and D_i=10."},
    {id:"D_range",text:"Both new prefixes establish 10≤D_i≤11. The complete reviewed proof suffix from hDP through final tuple is byte-identical in both cases."},
    {id:"preceding_row",text:"The unchanged suffix retains SAME preceding U/R/Q=17/15/11, SAME S=3 and all current D/U/R reflected carries and upper bounds."},
    {id:"free_bits",text:"No free next reflected carry is assigned beyond what the arithmetic derives; no finite-word existence or actual196 reachability is inferred."},
    {id:"generic_audits",text:"Both generic imported examples preserve their complete domains and conclusions and explicitly apply all38 arguments, with exact qualified axiom-print names."},
    {id:"actual_domains",text:"Each actual declaration preserves all24 caller premises, current-prefix hypothesis and canonical times literally."},
    {id:"whole_parents",text:"Complete source-return and expanded-audit inverses retain627a inside3743 and3743 inside5bb14; no earlier conclusion is dropped."},
    {id:"same_witnesses",text:"Original j/k/m/w and J/K/N/Q witnesses, their canonical fields and matchedStop are reused without existential reselection."},
    {id:"branch_guards",text:"The same outer, inner, future-palindrome and six nine-arm coefficient guards remain conclusion-side. Neither new result adds a caller premise."},
    {id:"projection_alignment",text:"The new parent projection paths resolve exactly to the previously reviewed ff357 history. Both subsequent before66 and width/F8 projections retain their exact types."},
    {id:"proof_inverse",text:"The actual proof bodies reduce byte-exactly to the reviewed569 transport after the listed parent, projection, supplier and final-bound substitutions. That historical arithmetic is not replayed."},
    {id:"supplier_application",text:"Every full38 application is checked. The first37 argument expressions and instantiated obligations are unchanged; the final premise is exactly the new bound or coefficient equality."},
    {id:"same_guard",text:"Both applications produce SAME S14=3 and reuse the identical allguards7 tail on that row at t+7. The existing DoubleLowGuard contradiction closes the new conditional result."},
    {id:"new_actual_results",text:"The high attachment yields F15≤16. Its successor yields F15≠8 while retaining the previously established F15≠9 and every older branch result."},
    {id:"expanded_audits",text:"Each complete expanded universal audit reconstructs byte-exactly from its parent and explicitly introduces and applies all24 caller arguments."},
    {id:"custody",text:"Independent input and checker are created and wholly read before execution. Frozen author pending labels stay intact; later independent receipts are bound separately."},
    {id:"qualification",text:"PASS_SOURCE_ONLY_UNCOMPILED. No Lean/native compiler, old mathematical suite, author builder, graph/census, host, original intake, activation or ref operation is performed. Ancestor qualification remains unchanged."}
  );
  return{schema:"p196-independent-fifteen-high-eight-source-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"verification_route",passed:checks.length,
    metrics:{checks:checks.length,findings:findings.length,public_endpoints:4,explicit_arities:[38,38,24,24],new_linear_implications:mathChecks.length,negated_clauses:mathChecks.reduce((z,x)=>z+x.runs.length,0),supplier_arguments_checked:argumentsChecked.length,exact_applications:apps.length,projection_records:projections.length,source_corrections:0,audit_corrections:0,native:0},
    generic_public_types:publicTypes,actuals,proof_reuse:proofReuse,new_prefixes:prefixProofs,applications:apps,arguments:argumentsChecked,projections,linear_certificates:mathChecks,
    checks,findings,reuse:I.reuse,qualifications:I.qualifications,
    historical_authority:{high:JSON.parse(F.ledgerHigh).authority,eight:JSON.parse(F.ledgerEight).authority,labels_preserved:true},
    dependency_qualification:JSON.parse(F.parentReproduction).dependency_qualification};
}
