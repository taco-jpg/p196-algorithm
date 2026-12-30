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
function reviewFollowingAttachments(I){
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
    same(tag+".ledger_domain",cs.binders,ledger.original24_domain);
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
    const guards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=8"];
    guards.forEach((v,j)=>same(tag+".branch_guard."+j,extra.guards[j],v));
    same(tag+".ledger_new_consequence",split[1],ledger.new_result||ledger.result);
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
    const marker="  intro hF17 hF9 hF11One hF12Four hF13Five hF14Two hF15Ten hF16";
    same(tag+".same_witness_proof",b.slice(0,b.indexOf(marker)),
      ":= by have hParent := "+callee+" "+names.join(" ")+" refine ⟨hParent.1,?_⟩ intro hr6 hD5 hThird obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,hExtra⟩ := hParent.2 hr6 hD5 hThird refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩ intro hM11 hGroup hF6 obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,hNine,hRoomF,hSelected,hCut⟩ := hExtra hM11 hGroup hF6 refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,hNine,hRoomF,hSelected,?_⟩ intro hPal have hExisting := hCut hPal refine ⟨hExisting,?_⟩");
    has(tag+".same_branch_intros",b,marker);
    const E=Object.fromEntries(bs.map(x=>[x.name,x.type]));
    const gn=["hF17","hF9","hF11One","hF12Four","hF13Five","hF14Two","hF15Ten","hF16"];gn.forEach((n,j)=>E[n]=guards[j]);
    E.hExisting=pc.pal.result;E.hAdmF=pc.stopFields[2];E.hPrefixSix=pc.stopFields[3];E.hNine=pc.stopFields[4];E.hRich=pc.stopFields[0];E.hPal=cc.pal.guards[0];
    actuals.push({tag,source:U.pin(s),audit:U.pin(a),parent_source:U.pin(p),parent_audit:U.pin(pa),full_type:cs.type,full_expanded_audit:ax.sig.type,new_consequence:split[1]});
    return{tag,s,a,p,pa,name,oldName,module,oldModule,cs,ps,b,pb,bs,names,cc,pc,extra,guards,gn,E,start};
  }
  function typed(C,n){return typedHave(C.b,n);}
  function reg(C,n){const st=C.b.indexOf("have "+n+" ");if(st<0)throw Error("Missing fact "+n);const en=C.b.indexOf("\n  have ",st+1);return C.b.slice(st,en<0?C.b.length:en);}
  function aliases(t){return defNorm(t.replace(/columnSum f U/g,"ff")).replace(/\((ff|aa|ee|dd|uu|rr|qq|ss|vv)\)/g,"$1");}
  function asame(id,x,y){eq(id,aliases(x),aliases(y));}
  function projectCall(C,label,root,argNames=[],after=[]){
    const z=reg(C,label),m=z.match(new RegExp("\\b"+root+"((?:\\.[12])+)"));if(!m)throw Error("Missing projected root "+label);
    const path=m[1].slice(1).split(".").map(Number),type=projectLets(C.E[root],path),imp=implications(type,argNames.length);
    argNames.forEach((n,j)=>asame(C.tag+".projection."+label+".premise."+j,imp.guards[j],C.E[n]));
    if(argNames.length)has(C.tag+".projection."+label+".args",norm(z),norm(root+m[1]+" "+argNames.join(" ")));
    const t=after.length?projectLets(imp.result,after):imp.result;C.E[label]=t;recordProjection({id:C.tag+"."+label,from:root,path,arguments:argNames,post:after,type:t});return t;
  }
  function typeFact(C,n,t){asame(C.tag+".type."+n,typed(C,n),t);C.E[n]=t;}
  function projectFact(C,n,root,path){const t=projectLets(C.E[root],path);asame(C.tag+".projection."+n,typed(C,n),t);has(C.tag+".projection_code."+n,norm(reg(C,n)),norm(":= "+root+path.map(x=>"."+x).join("")));C.E[n]=t;recordProjection({id:C.tag+"."+n,from:root,path,type:t});return t;}
  for(const[k,v]of Object.entries(I.reuse)){eq("reuse."+k+".status",v.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("reuse."+k+".not_replayed",v.replayed,false);}
  eq("reuse.parent569.metrics",JSON.parse(F.parentIndependentReproduction).metrics.checks,569);
  eq("reuse.following426.metrics",JSON.parse(F.followingIndependentReproduction).metrics.checks,426);
  eq("reuse.2251336.metrics",JSON.parse(F.supplier225IndependentReproduction).metrics.checks,1336);
  eq("reuse.226227349.metrics",JSON.parse(F.supplier226227IndependentReproduction).metrics.checks,349);
  eq("reuse.frame237.metrics",JSON.parse(F.frameIndependentReproduction).checks,237);
  eq("reuse.allguards175.metrics",JSON.parse(F.allGuardsIndependentReproduction).review.checks,175);
  for(const k of["source225","audit225","source627","audit627","parentSource","parentAudit","supplier225Source","supplier226Source","supplier227Source"])eq("selected."+k,U.pin(F[k]).git_blob,I.files[k].pin.git_blob);
  eq("selected.actual225",U.pin(F.source225).git_blob,"ca3c46969227b5f20a990b1c6db6fc022649fc31");
  eq("selected.actual627",U.pin(F.source627).git_blob,"627a0f6b096492bc1f2c938dcd93ac43c379d18f");
  const basePrefix="P196.Direct196Nongrowth.";
  const C225=baseReview("actual225",F.source225,F.audit225,F.parentSource,F.parentAudit,
    "actual196_older_third_seventeen_one_five_two_following_zero","actual196_older_third_seventeen_nine_fifteen_not_nine",
    basePrefix+"ActualElevenOlderThirdSeventeenOneFiveTwoFollowingZero",basePrefix+"ActualElevenOlderThirdSeventeenNineFifteenNotNine",
    [basePrefix+"ActualElevenOlderThirdSeventeenNineFifteenNotNine",basePrefix+"ThreeGrowingTenNineFollowingGuard",basePrefix+"HighSeventeenZeroForwardGuard",basePrefix+"HighSeventeenZeroActualGuard","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"],[],JSON.parse(F.ledger225));
  const privateNames=["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"];
  const C627=baseReview("actual627",F.source627,F.audit627,F.source225,F.audit225,
    "actual196_older_third_seventeen_one_five_two_following_exits","actual196_older_third_seventeen_one_five_two_following_zero",
    basePrefix+"ActualElevenOlderThirdSeventeenOneFiveTwoFollowingExits",basePrefix+"ActualElevenOlderThirdSeventeenOneFiveTwoFollowingZero",
    [basePrefix+"ActualElevenOlderThirdSeventeenOneFiveTwoFollowingZero",basePrefix+"ThreeGrowingTenNineSmallExits",basePrefix+"MatchedThreePhaseGuardedExit",basePrefix+"HighSeventeenZeroForwardGuard",basePrefix+"HighSeventeenZeroActualGuard","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"],privateNames,JSON.parse(F.ledger627));

  function parentProjections(C){
    const E=C.E;if(C.tag==="actual627"){projectCall(C,"hBeforeZero","hExisting");eq(C.tag+".before_zero_path",norm(reg(C,"hBeforeZero")),norm("have hBeforeZero := hExisting.1"));}
    const root=C.tag==="actual627"?"hBeforeZero":"hExisting";
    projectCall(C,"hBase",root);has(C.tag+".base_exact_path",reg(C,"hBase"),root+".1.1.1.1.1.1");
    projectCall(C,"hN","hBase",["hF17"],[1]);dsame(C.tag+".N16",E.hN,"16≤N");asame(C.tag+".N16_type",typed(C,"hN"),E.hN);
    projectCall(C,"hF8","hBase",["hF17"],[1]);asame(C.tag+".F8_zero",E.hF8,"columnSum f U 8=0");asame(C.tag+".F8_type",typed(C,"hF8"),E.hF8);
    projectCall(C,"hFollowing",root,C.gn);projectCall(C,"hCurrent",root,C.gn);projectCall(C,"hTen",root,C.gn.slice(0,7));
    projectFact(C,"hF17Ten","hCurrent",[1,1]);
    asame(C.tag+".F17_ten",E.hF17Ten,"columnSum f U 17=10");
  }
  parentProjections(C225);parentProjections(C627);
  function forwardFacts(C){
    const {tag,b,pc,E}=C;
    same(tag+".prefix.six",E.hPrefixSix,"[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5]=[18,16,13,5,17,6]");
    typeFact(C,"hF2","columnSum f U 2=13");typeFact(C,"hF1","columnSum f U 1=16");
    has(tag+".prefix.F2_projection",reg(C,"hF2"),"(List.cons.inj (List.cons.inj (List.cons.inj hPrefixSix).2).2).1");
    has(tag+".prefix.F1_projection",reg(C,"hF1"),"(List.cons.inj (List.cons.inj hPrefixSix).2).1");
    const roomBlock=span(b,"  have hF2 :","  obtain ⟨z,Z,hz,_hLower,hUpper⟩"),donorBody=body(F.followingSource,"actual196_older_third_seventeen_one_five_two_following_nine");
    eq(tag+".room_literal_reviewed426",roomBlock,span(donorBody,"  have hF2 :","  obtain ⟨z,Z,hz,_hLower,hUpper⟩"));
    has(tag+".Foundation_symmetry",H.block(F.foundation,"Admissible"),"(∀ i, i < L → q i = q (L - 1 - i))");
    for(const[n,v]of[["hNMore","16<N"],["hRoom17","17<N"],["hRoom18","18<N"]])typeFact(C,n,v);
    for(const[n,u,j,idx,left,right]of[["hNMore",17,2,14,13,2],["hRoom17",18,2,15,13,10],["hRoom18",19,1,17,16,10]]){
      const z=reg(C,n);has(tag+"."+n+".same_symmetry",z,"hAdmF.2.2.2.1 "+j+" (by omega)");has(tag+"."+n+".exact_index",z,"have hIndex : U-1-"+j+"="+idx+" := by omega");
      eq(tag+"."+n+".mirror_numeric",u-1-j,idx);ck(tag+"."+n+".conflicting_values",left!==right,{left,right});
    }
    const widthSig=H.signature(F.foundation,"numeric196_width_bounds"),agreeSig=H.signature(F.prefixObstruction,"canonical_columns_agree");
    apps.push(application(tag+".numeric_width",b,"DecimalWidthGrowth.numeric196_width_bounds",widthSig,["t"]));
    apps.push(application(tag+".canonical_width",b,"DecimalPrefixObstruction.canonical_columns_agree",agreeSig,["(orbit 196 t)","d","z","L","Z","hd","hz"]));
    has(tag+".width_upper",widthSig.result,"2*W ≤ K+7");typeFact(C,"ht","8≤t");has(tag+".time_not_premise",b,"have ht : 8≤t := by omega");
    dsame(tag+".width_U",pc.fields[8],"U=N+1");dsame(tag+".width_L",pc.fields[9],"L=N+4");
    typeFact(C,"hStopLower","7≤matchedStop");asame(tag+".stop_lower_projection",projectLets(E.hRich,[1,1]),typed(C,"hStopLower"));
    has(tag+".stop_lower_code",b,"hStopLower : 7≤matchedStop := hRich.1.1");
    typeFact(C,"hF6Nine","columnSum f U 6=9");has(tag+".F6_nine_interval",b,"hNine 6 (by decide) (by omega)");
    const nineFirst=X.split(X.strip(E.hNine).slice(2),",");dsame(tag+".nine_quantifier",nineFirst[0],"i");
    const ninePrem=implications(nineFirst[1],2);dsame(tag+".nine_lower",ninePrem.guards[0],"6≤i");dsame(tag+".nine_upper",ninePrem.guards[1],"i<matchedStop");
    asame(tag+".nine_conclusion",ninePrem.result,"columnSum f U i=9");
    typeFact(C,"hPrefix7","[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5,columnSum f U 6]=[18,16,13,5,17,6,9]");
    has(tag+".prefix7_append",b,"congrArg (fun xs : List Nat => xs ++ [columnSum f U 6]) hPrefixSix");
    has(tag+".prefix7_trans",b,"exact hp.trans hr");
    const definitions=[["ff","columnSum f U"],["aa","nextColumns ff U"],["ee","nextColumns aa (U+1)"],["dd","nextColumns ee (U+2)"],["uu","nextColumns dd (U+3)"],["rr","nextColumns uu (U+3)"],["qq","nextColumns rr (U+3)"],["ss","nextColumns qq (U+3)"],["vv","nextColumns ss ((U+3)+1)"]];
    definitions.forEach(([n,v])=>has(tag+".definition."+n,b,"let "+n+" := "+v));C.definitions=definitions;
    const currentLets=peelLets(E.hCurrent).lets;
    eq(tag+".current_same8_aliases",currentLets,definitions.slice(0,8).map(([n,v])=>"let "+n+" := "+v));
    const frameName="high_seventeen_zero_full_frame",frameSig=H.signature(F.frameSource,frameName),frameArgs=["ff","U","hAdmF","(by omega)","hPrefix7","hF17","hF8"];
    apps.push(application(tag+".frame7",b,"HighSeventeenZeroForwardGuard."+frameName,frameSig,frameArgs));
    const frameInst=instantiate(frameSig,frameArgs),frameBody=peelLets(frameInst.result),frameMap={N:"(U+3)",a:"aa",e:"ee",d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv"};
    const frameType=X.subst(frameBody.rest,frameMap),frameNames=["_hIter","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG","hAA","hEA","hDA","hUA","hRA","hQA","_hSA","_hVA","_hSNG","_hVNG","_hWNG"];
    Object.assign(E,factsTuple(tag+".frame19",frameType,frameNames));
    same(tag+".frame_unpack",span(b,"  obtain ⟨_hIter"," := hFrame"),"obtain ⟨"+frameNames.join(",")+"⟩");
    projectCall(C,"hFour","hCurrent");projectCall(C,"hFuture","hCurrent");
    typeFact(C,"hA17E17D17","aa 17=9 ∧ ee 17=18 ∧ dd 17=12");
    const cases=seq(X.project(E.hFuture,[1]).replace(/TEMP/g,"TEMP"),1)[0];
    const disj=(()=>{const z=X.split(cases,"∨"),y=X.split(z[1],"∨");return[z[0],y[0],y[1]];})();
    const expectedRows=[[0,8,17,11,0,0],[1,9,18,12,0,0],[10,9,18,12,1,1]];
    disj.forEach((t,j)=>same(tag+".current_three_rows."+j,aliases(t),aliases("ff 17="+expectedRows[j][0]+" ∧ aa 17="+expectedRows[j][1]+" ∧ ee 17="+expectedRows[j][2]+" ∧ dd 17="+expectedRows[j][3]+" ∧ carry ff 18="+expectedRows[j][4]+" ∧ backCarry ff U 17="+expectedRows[j][5])));
    has(tag+".case_split_retains_same_F17",b,"rcases hFuture.1 with hZero | hOne | hTenCase");
    has(tag+".case_zero_conflict",b,"change ff 17=0 at hBad");has(tag+".case_one_conflict",b,"change ff 17=1 at hBad");
    has(tag+".case_ten_three_projections",b,"exact ⟨hTenCase.2.1,hTenCase.2.2.1,hTenCase.2.2.2.1⟩");
    asame(tag+".case_ten_A",projectLets(disj[2],[2,1]),"aa 17=9");asame(tag+".case_ten_E",projectLets(disj[2],[2,2,1]),"ee 17=18");asame(tag+".case_ten_D",projectLets(disj[2],[2,2,2,1]),"dd 17=12");
    projectFact(C,"hAB17","hFuture",[2,1]);
    const fourNames=["_hU16","_hR16","hQ16","_hS16","hDL17","hUL17","hRL17","_hQL17","_hDB17","_hUB17","_hRB17","_hQB16"];
    const fourExpected=["uu 16=9","rr 16=9","qq 16=0","ss 16=1","carry dd 17=0","carry uu 17=1","carry rr 17=1","carry qq 17=0","backCarry dd (U+3) 17=1","backCarry uu (U+3) 17=0","backCarry rr (U+3) 17=1","backCarry qq (U+3) 16=0"];
    Object.assign(E,factsTuple(tag+".four12",E.hFour,fourNames,fourExpected));
    same(tag+".four_unpack",span(b,"  obtain ⟨_hU16"," := hFour"),"obtain ⟨"+fourNames.join(",")+"⟩");
    const tenNames=["_hFChoice","_hKChoice","_hPorts","_hNext","_hSmall","_hMode","_hDRange","hGrow"];
    Object.assign(E,factsTuple(tag+".ten8",E.hTen,tenNames));
    same(tag+".ten_unpack",span(b,"  obtain ⟨_hFChoice"," := hTenCopy"),"obtain ⟨"+tenNames.join(",")+"⟩");
    projectFact(C,"hAL17","hGrow",[2,2,2,1]);
    projectFact(C,"hF18","hFollowing",[2,2,2,2,2,1]);
    asame(tag+".F18_same_nine",E.hF18,"ff 18=9");
    const guardName="actual_high_seventeen_zero_all_guards",guardSig=H.signature(F.allGuardsSource,guardName),guardArgs=["t","U","f","(by omega)","hf","(by omega)","hPrefix7"];
    apps.push(application(tag+".allguards7",b,"HighSeventeenZeroActualGuard."+guardName,guardSig,guardArgs));
    has(tag+".guard_conclusion_inputs",b,"t U f (by omega) hf (by omega) hPrefix7 hPal hF17 hF8");
    const gi=instantiate(guardSig,guardArgs),gim=implications(gi.result,3);
    asame(tag+".guard.same_Pal",gim.guards[0],E.hPal);asame(tag+".guard.same_F7",gim.guards[1],E.hF17);asame(tag+".guard.same_F8",gim.guards[2],E.hF8);
    const gp=peelLets(gim.result),gm={N:"(U+3)",a:"aa",e:"ee",d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv"},
      gt=X.subst(gp.rest,gm),gf=X.split(X.strip(gt).slice(2),","),gad=implications(gf[1],1);
    dsame(tag+".guard.quantifier",gf[0],"i");dsame(tag+".guard_room",gad.guards[0],"i<(U+3)+1");
    C.guardAt=X.subst(gad.result,{i:"17"});
    dsame(tag+".guard.exact17_type",typed(C,"hGuard17"),C.guardAt);has(tag+".guard17_actual",b,"hGuards 17 (by omega)");
    typeFact(C,"hSNotThree","ss 17≠3");has(tag+".guard17_reduce",b,"simpa [_root_.Direct196Nongrowth.DoubleLowGuard,hThree] using hGuard17");
    C.guardGeneral=gad.result;
    return C;
  }
  forwardFacts(C225);
  eq("actual627.literal_forward_context",span(C627.b,"  have hF17Ten :","  have hGuard18 :"),span(C225.b,"  have hF17Ten :","  have hZero :="));
  for(const[k,v]of Object.entries(C225.E))if(!(k in C627.E))C627.E[k]=v;
  C627.definitions=C225.definitions;C627.guardGeneral=C225.guardGeneral;
  const guardDef=F.guardSource.slice(F.guardSource.indexOf("def DoubleLowGuard"),F.guardSource.indexOf("\n\n/--",F.guardSource.indexOf("def DoubleLowGuard")));
  same("guard.complete_definition",guardDef,"def DoubleLowGuard (a s t : Nat) : Prop := a % 5 = 0 ∨ (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨ (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨ (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))");
  for(const n of[3,8])for(const r of[0,1,2,4])ck("guard.residue."+n+"."+r,n%5!==r);

  function validateForwardSupplier(C,which){
    const isZero=which===225,src=isZero?F.supplier225Source:F.supplier226Source,
      supplier=isZero?"three_growing_ten_nine_guard_forces_zero_back":"three_growing_ten_nine_guard_excludes_four_five",
      ns=isZero?"ThreeGrowingTenNineFollowingGuard":"ThreeGrowingTenNineSmallExits",
      sig=H.signature(src,supplier),bs=H.binders(sig.header,supplier),
      edges=[["ff","U","aa",isZero?[18]:[18,19]],["aa","(U+1)","ee",isZero?[18]:[18,19]],["ee","(U+2)","dd",isZero?[18]:[18,19]],["dd","(U+3)","uu",isZero?[17,18]:[17,18,19]],["uu","(U+3)","rr",isZero?[17,18]:[17,18,19]],["rr","(U+3)","qq",isZero?[17]:[17,18]],["qq","(U+3)","ss",isZero?[17]:[17,18]]];
    const maps=edges.map(e=>e[3].length===1?"rfl":"⟨"+e[3].map(()=>"rfl").join(",")+"⟩");
    const args=["ff","aa","ee","dd","uu","rr","qq","ss","U","17","hAdmF","hAA","hEA","hDA","hUA","hRA","hQA","⟨by decide,by omega⟩","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG",...maps,
      "⟨hF17Ten,hA17E17D17.1,hA17E17D17.2.1,hA17E17D17.2.2⟩","⟨hAL17,hDL17,hUL17,hRL17⟩","hAB17","hQ16","hF18",isZero?"hSNotThree":"⟨hSNotThree,hSNotEight⟩"];
    apps.push(application(C.tag+".supplier"+which,C.b,ns+"."+supplier,sig,args));
    eq(C.tag+".supplier"+which+".arity",bs.length,38);
    has(C.tag+".supplier"+which+".public_scope",src,"namespace P196.Direct196Nongrowth."+ns);
    const inst=instantiate(sig,args),E=C.E;
    function argType(arg,index){
      arg=X.strip(arg);if(E[arg])return E[arg];
      if(["ff","aa","ee","dd","uu","rr","qq","ss"].includes(arg))return"Nat → Nat";
      if(arg==="U"||arg==="17")return"Nat";
      if(index===17){same(C.tag+".supplier"+which+".room_term",arg,"⟨by decide,by omega⟩");return"0<17 ∧ 17+"+(isZero?1:2)+"<U";}
      if(index>=25&&index<=31){
        const e=edges[index-25],def=C.definitions.find(([n])=>n===e[2])[1];
        same(C.tag+".supplier"+which+".definition."+index,def,"nextColumns "+e[0]+" "+e[1]);
        return e[3].map(i=>"nextColumns "+e[0]+" "+e[1]+" "+i+"="+e[2]+" "+i).join(" ∧ ");
      }
      if(arg.startsWith("⟨")&&arg.endsWith("⟩"))return commaParts(arg.slice(1,-1)).map(v=>argType(v,index)).join(" ∧ ");
      const m=arg.match(/^(hA17E17D17)((?:\.[12])+)$/);
      if(m)return projectLets(E[m[1]],m[2].slice(1).split(".").map(Number));
      throw Error("Forward supplier unresolved "+arg+" position "+index);
    }
    for(let j=0;j<args.length;j++){
      const provided=argType(args[j],j);asame(C.tag+".supplier"+which+".arg_type."+(j+1),provided,inst.requirements[j]);
      argumentsChecked.push({scope:C.tag,supplier:which,position:j+1,name:bs[j].name,argument:args[j],required:inst.requirements[j],provided});
    }
    if(isZero){
      C.E.hZero=inst.result;
      asame(C.tag+".zero.back18",X.project(inst.result,[1]),"backCarry ff U 18=0");
      asame(C.tag+".zero.back19",X.project(inst.result,[2,1]),"backCarry ff U 19=0");
      const rem=implications(X.project(inst.result,[2,2]),1);
      asame(C.tag+".zero.conditional_room",rem.guards[0],"17+2<U");eq(C.tag+".closed_index18",17+1,18);eq(C.tag+".closed_index19",17+2,19);asame(C.tag+".zero.conditional_bound",rem.result,"ff 19≤9");
      asame(C.tag+".complete_new_result",C.extra.result,"backCarry ff U 18=0 ∧ backCarry ff U 19=0 ∧ ff 19≤9");
      has(C.tag+".final_exact_assembly",C.b,"exact ⟨hZero.1,hZero.2.1,hZero.2.2 (by omega)⟩");
    }else{E.hExclusions=inst.result;asame(C.tag+".four_five_result",inst.result,"ff 19≠4 ∧ ff 19≠5");}
    return inst;
  }
  validateForwardSupplier(C225,225);
  dsame("actual627.guard18_same_type",typed(C627,"hGuard18"),X.subst(C627.guardGeneral,{i:"18"}));
  has("actual627.guard18_call",C627.b,"hGuards 18 (by omega)");
  typeFact(C627,"hSNotEight","ss 18≠8");
  has("actual627.guard18_reduce",C627.b,"simpa [_root_.Direct196Nongrowth.DoubleLowGuard,hEight] using hGuard18");
  validateForwardSupplier(C627,226);
  projectCall(C627,"hZero","hExisting",C627.gn);
  projectFact(C627,"hF19Bound","hZero",[2,2]);
  asame("actual627.F19Bound",C627.E.hF19Bound,"columnSum f U 19≤9");
  typeFact(C627,"hRoom19","19<N");
  const r19=reg(C627,"hRoom19");
  has("actual627.room19.Nboundary",r19,"have hNEq : N=19 := by omega");
  has("actual627.room19.Uboundary",r19,"have hUEq : U=20 := by omega");
  has("actual627.room19.symmetry",r19,"hAdmF.2.2.2.1 2 (by omega)");
  has("actual627.room19.index",r19,"have hIndex : U-1-2=17 := by omega");
  has("actual627.room19.rewrite",r19,"rw [hIndex] at hSym");
  eq("actual627.room19.mirror",20-1-2,17);ck("actual627.room19.coefficient_conflict",13!==10);
  for(const n of privateNames)eq("actual627.private_literal_reviewed426."+n,H.block(F.source627,n),H.block(F.followingSource,n));
  const canonicalBlock=span(C627.b,"  have hmA :","\n\n  have hM18Cases");
  const oldCanon=span(body(F.followingSource,"actual196_older_third_seventeen_one_five_two_following_nine"),"  have hmA :","\n\n  have hM16");
  eq("actual627.canonical_frame_literal_reviewed426",canonicalBlock,oldCanon);

  for(const[n,t]of Object.entries({
    hmA:"Admissible N (columnSum m N)",hkA:"Admissible (N+1) (columnSum k K)",hjA:"Admissible (N+1) (columnSum j J)",hcA:"Admissible (N+1) (columnSum c C)",hbA:"Admissible (N+1) (columnSum b B)",
    hMGrow:"carry (columnSum m N) N=1",hKNG:"carry (columnSum k K) (N+1)=0",hJNG:"carry (columnSum j J) (N+1)=0",hCNG:"carry (columnSum c C) (N+1)=0",hBNG:"carry (columnSum b B) (N+1)=0"
  }))typeFact(C627,n,t);
  const edgeRows=[["MK","m","N","k","K","N",8],["KJ","k","K","j","J","(N+1)",7],["JC","j","J","c","C","(N+1)",6],["CB","c","C","b","B","(N+1)",5],["BF","b","B","f","U","(N+1)",4]];
  for(const[edge,x,xw,y,yw,sourceWidth,clock]of edgeRows){
    typeFact(C627,"h"+edge,"∀ i, i<N+1 → nextColumns (columnSum "+x+" "+xw+") "+sourceWidth+" i=(columnSum "+y+" "+yw+") i");
    const mode=edge==="MK"?"MGrow":edge[0]+"NG",block=span(C627.b,"  have h"+edge+"Raw","  have h"+mode+" :"),yProof="h"+y.toUpperCase()+"Step";
    apps.push(application("actual627.columns."+edge,block,"same_canonical_next_columns",psig(F.source627,"same_canonical_next_columns"),["(orbit 196 (t-"+clock+"))",x,y,xw,yw,"h"+x,yProof]));
    apps.push(application("actual627.width."+edge,block,"same_canonical_next_width",psig(F.source627,"same_canonical_next_width"),["(orbit 196 (t-"+clock+"))",x,y,xw,yw,"h"+x,yProof]));
    const step=span(C627.b,"  have "+yProof,"  have h"+edge+"Raw");
    apps.push(application("actual627.clock."+edge,step,"same_actual_previous_step",psig(F.source627,"same_actual_previous_step"),["t",String(clock),"(by decide)","(by omega)"]));
    has("actual627.clock_exact."+edge,step,"orbit 196 (t-"+(clock-1)+")=step (orbit 196 (t-"+clock+"))");
    const rewrites={MK:["hKN"],KJ:["hKN","hJN"],JC:["hJN","hCN"],CB:["hCN","hBN"],BF:["hBN","hUN"]};
    has("actual627.width_substitution."+edge,block,"simpa only ["+rewrites[edge].join(",")+"] using hWidth");
  }
  projectFact(C627,"hM18Cases","hFollowing",[2,2,2,2,2,2,1]);
  asame("actual627.both_M18_phases",C627.E.hM18Cases,"(columnSum m N 18=3 ∧ backCarry (columnSum m N) N 18=0 ∧ carry (columnSum m N) 19=0) ∨ (columnSum m N 18=12 ∧ backCarry (columnSum m N) N 18=1 ∧ carry (columnSum m N) 19=1)");
  typeFact(C627,"hMPhase","columnSum m N 18=3+9*backCarry (columnSum m N) N 18 ∧ carry (columnSum m N) 19=backCarry (columnSum m N) N 18");
  has("actual627.both_M18_case_split",C627.b,"rcases hM18Cases with hThree | hTwelve");
  projectFact(C627,"hLowList","hFollowing",[2,2,2,2,2,2,2,1]);
  projectFact(C627,"hBackList","hFollowing",[2,2,2,2,2,2,2,2]);
  const rows=["k K","j J","c C","b B"],prefixes=["K","J","C","B"],low=[1,1,0,0],back=[0,0,1,1];
  asame("actual627.low19_list",C627.E.hLowList,"["+rows.map(r=>"carry (columnSum "+r+") 19").join(",")+"]=[1,1,0,0]");
  asame("actual627.back19_list",C627.E.hBackList,"["+rows.map(r=>"backCarry (columnSum "+r+") (N+1) 19").join(",")+"]=[0,0,1,1]");
  for(let j=0;j<4;j++)for(const[k,vals,lst]of[["L",low,"hLowList"],["B",back,"hBackList"]]){
    const name="h"+prefixes[j]+k+"19",atom=(k==="L"?"carry":"backCarry")+" (columnSum "+rows[j]+")"+(k==="L"?"":" (N+1)")+" 19="+vals[j];
    typeFact(C627,name,atom);
    let ex=lst;for(let n=0;n<=j;n++)ex="(List.cons.inj "+ex+")"+(n===j?".1":".2");
    same("actual627.list_projection."+name,reg(C627,name).slice(reg(C627,name).indexOf(":=")+2).split("\n  refine ")[0].trim(),ex);
  }
  const exitName="matched_three_phase_guarded_exit_ports",exitSig=H.signature(F.supplier227Source,exitName),exitBs=H.binders(exitSig.header,exitName);
  const exitArgs=["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","19","hmA","hkA","hjA","hcA","hbA","⟨by decide,hRoom19⟩","hMGrow","hKNG","hJNG","hCNG","hBNG",
    "(hMK 19 (by omega))","(hKJ 19 (by omega))","(hJC 19 (by omega))","(hCB 19 (by omega))","(hBF 19 (by omega))","hMPhase.1","hMPhase.2","⟨hKL19,hJL19,hCL19,hBL19⟩","⟨hKB19,hJB19,hCB19,hBB19⟩","hF19Bound","hExclusions"];
  apps.push(application("actual627.exit30",C627.b,"MatchedThreePhaseGuardedExit."+exitName,exitSig,exitArgs));
  const exitInst=instantiate(exitSig,exitArgs);
  function olderArg(arg){
    arg=X.strip(arg);if(C627.E[arg])return C627.E[arg];
    if(arg==="N"||arg==="19")return"Nat";
    if(/^columnSum [a-z] [A-Z]$/.test(arg))return"Nat → Nat";
    if(arg==="by decide")return"0<19";
    if(arg.startsWith("⟨")&&arg.endsWith("⟩"))return commaParts(arg.slice(1,-1)).map(olderArg).join(" ∧ ");
    if(/^hMPhase\.[12]$/.test(arg))return projectLets(C627.E.hMPhase,[Number(arg.at(-1))]);
    const m=arg.match(/^(hMK|hKJ|hJC|hCB|hBF) 19 \(by omega\)$/);
    if(m){const tail=X.split(C627.E[m[1]].slice(2),",")[1],v=implications(tail,1);dsame("actual627.exit_map_room."+m[1],v.guards[0],"i<N+1");return X.subst(v.result,{i:"19"});}
    throw Error("Unresolved exit argument "+arg);
  }
  for(let j=0;j<exitArgs.length;j++){const provided=olderArg(exitArgs[j]);asame("actual627.exit_arg_type."+(j+1),provided,exitInst.requirements[j]);argumentsChecked.push({scope:"actual627",supplier:227,position:j+1,name:exitBs[j].name,argument:exitArgs[j],required:exitInst.requirements[j],provided});}
  const output=X.split(C627.extra.result,"∧");
  asame("actual627.complete_exclusions",output[0],C627.E.hExclusions);
  dsame("actual627.complete_all_four_families",output[1],exitInst.result);
  const alternatives=[];let rest=X.strip(output[1]);for(let j=0;j<3;j++){const z=X.split(rest,"∨");alternatives.push(z[0]);rest=z[1];}alternatives.push(rest);
  alternatives.forEach((t,j)=>dsame("actual627.K19_family."+j,projectLets(t,[1]),"columnSum k K 19="+[2,3,4,9][j]));
  has("actual627.no_witness_reselection",C627.b,"refine ⟨hExclusions,?_⟩");
  eq("actual627.only_original_function_existentials",C627.cc.ex.binders,C225.cc.ex.binders);
  math.push({id:"finite_width_boundaries",scope:"actual225/627",cases:[{N:16,U:17,reflection:[2,14],values:[13,2]},{N:17,U:18,reflection:[2,15],values:[13,10]},{N:18,U:19,reflection:[1,17],values:[16,10]},{N:19,U:20,reflection:[2,17],values:[13,10]}],no_added_width_premise:true});

  prove("actual225.supplier_room",["18<N","U=N+1"],"18<U ∧ 19<U");
  prove("actual225.time_context",["16≤N","L=N+4","L=Z","2*Z≤t+7"],"8≤t");
  prove("actual225.guard_and_prefix_rooms",["18<N","U=N+1","7≤stop","8≤t"],"9≤U ∧ 17<U+3+1 ∧ 18<U+3+1 ∧ 6<stop ∧ 3≤t");
  prove("actual225.same_F17_selects_ten",["(F=0 ∧ A=8 ∧ E=17 ∧ D=11) ∨ (F=1 ∧ A=9 ∧ E=18 ∧ D=12) ∨ (F=10 ∧ A=9 ∧ E=18 ∧ D=12)","F=10"],"A=9 ∧ E=18 ∧ D=12");
  prove("actual627.only_boundary19",["18<N","N≤19"],"N=19");
  prove("actual627.boundary_width20",["N=19","U=N+1"],"U=20");
  prove("actual627.boundary_reflection_false",["F2=13","F17=10","F2=F17"],"0=1");
  prove("actual627.M18_two_phase_equation",["(M=3 ∧ back=0 ∧ low=0) ∨ (M=12 ∧ back=1 ∧ low=1)"],"M=3+9*back ∧ low=back");
  prove("actual627.map_all_rooms",["19<N","U=N+1","8≤t"],"19<N+1 ∧ 19<U ∧ 8≤t ∧ 7≤t ∧ 6≤t ∧ 5≤t ∧ 4≤t");
  const usedPublics=[
    [F.frameSource,"high_seventeen_zero_full_frame"],[F.allGuardsSource,"actual_high_seventeen_zero_all_guards"],
    [F.supplier225Source,"three_growing_ten_nine_guard_forces_zero_back"],[F.supplier226Source,"three_growing_ten_nine_guard_excludes_four_five"],
    [F.supplier227Source,"matched_three_phase_guarded_exit_ports"],[F.foundation,"numeric196_width_bounds"],[F.prefixObstruction,"canonical_columns_agree"]
  ];
  for(const[src,n]of usedPublics)ck("visibility.public."+n,new RegExp("^theorem "+n+"\\b","m").test(src));
  const sameWidths=["hJN","hKN","hCN","hBN","hUN"];
  sameWidths.forEach((n,j)=>has("actual627.same_width_field."+n,C627.b,n));
  eq("no_native.execution_requested",I.exclusions.native,0);
  eq("no_host.execution_requested",I.exclusions.host,0);

  findings.push(
    {id:"scope",text:"Two exact additive original24 attachments are reviewed: ca3c225 and627a226/227. No generic supplier mathematics or preceding suite is replayed."},
    {id:"identities",text:"All four current source/audit blobs are bound by full bytes, SHA256 and Git identity; no source or audit edit is made."},
    {id:"domain",text:"Both declarations preserve every original24 caller, canonical time, width and original current-prefix premise literally."},
    {id:"whole_parent",text:"Complete source-result and expanded-audit inverses retain5bb226 insideca3c andca3c inside627a, including every earlier conditional result."},
    {id:"same_witnesses",text:"The same j/k/m/w functions, J/K/N/Q widths and matchedStop are repackaged with no existential reselection."},
    {id:"guards",text:"The original outer/inner guards and futurePalindrome(t+7) remain conclusion-side. The new eight coefficient conditions add no caller hypothesis."},
    {id:"new225",text:"ca3c returns reflected F18=F19=0 and F19≤9 on the same F witness."},
    {id:"parent_projections",text:"Every newly used projection resolves against the complete parent type, including currentF17, followingF18, lowA17 and the correlated D/U/R frame."},
    {id:"same_chain",text:"The literal ff/aa/ee/dd/uu/rr/qq/ss/vv nextColumns chain matches all frame, supplier and guard applications."},
    {id:"current_ten",text:"The inheritedF17=10 selects the10/9/18/12 F/A/E/D row; the zero and one alternatives are excluded without a new assumption."},
    {id:"frame19",text:"All19 fields of the reviewed full7 frame supply the exact three growing clocks, three nongrowing clocks, growingQ and actual admissibilities."},
    {id:"room225",text:"The reviewed literal symmetry block excludes olderN16/17/18 using retainedF2/F14/F15 andF1/F17. It supplies strict19<Fwidth internally."},
    {id:"guard17",text:"The existing allguards7 endpoint yields SAME S17 guard. Coefficient3 is excluded independently of both inlet values."},
    {id:"supplier225",text:"All38 instantiated argument types and every definitional map are checked. The conditional finalF19 bound is applied only after its strict room is derived."},
    {id:"supplier226",text:"All38 argument types and two/three-column definitional maps match. SAME S18 guard excludes coefficient8 and yieldsF19≠4/5."},
    {id:"room627",text:"N19 would implyFwidth20 and reflectionF2=F17, contradicting13=10. Therefore19<N holds for the older matched supplier."},
    {id:"canonical_maps",text:"Five local private helpers and the full canonical frame are literal copies of the reviewed following-nine source; all five original rows and clocks are checked."},
    {id:"M_phases",text:"Both M18=3/12 phases remain and are converted to the exact affine phase equation; no free reflected M bit is assigned prematurely."},
    {id:"supplier227",text:"All30 matched-exit arguments are instantiated at olderN/index19 with exact low1100/back0011 and F19≤9/F19≠4/5."},
    {id:"four_families",text:"The full K19=2/3/4/9 alternatives, correlated J/C/B/F rows, carry fields and conditional M branches are retained exactly."},
    {id:"audit",text:"Both fully expanded imported universal audits reconstruct byte-exactly from their parents and explicitly apply all24 arguments."},
    {id:"qualification",text:"Frozen author pending labels are preserved. Later569/426/1336/349/237/175 peer authorities are bound separately without promoting earlier pending modules or native objects."},
    {id:"reproduction",text:"Complete input and independent code are remotely saved before two deterministic whole-report executions. All reviewer corrections, if any, remain in separate immutable history."},
    {id:"native",text:"PASS_SOURCE_ONLY_UNCOMPILED. No author builder, old suite, graph/census, host, native compiler, original intake, activation or ref operation occurs."}
  );
  return{schema:"p196-independent-following-zero-exits-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"verification_route",passed:checks.length,
    metrics:{checks:checks.length,findings:findings.length,actual_endpoints:2,actual_explicit_arguments:48,supplier_arguments_checked:argumentsChecked.length,exact_applications:apps.length,projection_records:projections.length,new_local_implications:mathChecks.length,negated_clauses:mathChecks.reduce((z,x)=>z+x.runs.length,0),source_corrections:0,audit_corrections:0,native:0},
    actuals,applications:apps,arguments:argumentsChecked,projections,linear_certificates:mathChecks,mathematical_notes:math,checks,findings,reuse:I.reuse,
    historical_authority:I.historical_authority,dependency_qualification:I.dependency_qualification,exclusions:I.exclusions};
}
