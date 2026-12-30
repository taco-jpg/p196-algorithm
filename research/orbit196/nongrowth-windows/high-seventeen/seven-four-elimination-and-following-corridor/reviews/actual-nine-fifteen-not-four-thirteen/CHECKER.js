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
function reviewFifteenFourThirteen(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok){const e=Error("CHECK FAILED "+id);e.evidence=evidence;throw e;}checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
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
  const sourceTypes=[],proofReuse=[],helperApplications=[],newFacts=[],actuals=[];
  const namespace="P196.Direct196Nongrowth.HighSeventeenNineFifteenHighObstruction";
  const name="fifteen_four_thirteen_forces_preceding_large";
  const oldNames=["fifteen_high_forces_preceding_three","fifteen_eight_forces_preceding_three"];
  const oldSig=H.signature(F.parentGeneric,oldNames[1]),oldBs=H.binders(oldSig.header,oldNames[1]);
  const sig=H.signature(F.generic,name),bs=H.binders(sig.header,name),b=body(F.generic,name);
  eq("generic.selected",U.pin(F.generic).git_blob,"56cefb4d0c5b38b191826ef8704dbc650cf82277");
  eq("generic.audit_selected",U.pin(F.genericAudit).git_blob,"91e3e7ac08cc821f0ad76dccd4acb6337721810c");
  eq("generic.inventory",publics(F.generic),oldNames.concat(name));
  eq("generic.imports",imports(F.generic),["P196.Foundations.LychrelDigitSums"]);
  eq("generic.private_inventory",privates(F.generic),["back_bit","growing_balance","nongrowing_balance","column_constraints"]);
  for(const n of privates(F.generic))eq("generic.private_literal."+n,H.block(F.generic,n),H.block(F.parentGeneric,n));
  for(const n of oldNames)eq("generic.old_public_literal."+n,H.block(F.generic,n),H.block(F.parentGeneric,n));
  eq("generic.options",F.generic.match(/^set_option.*$/gm),F.parentGeneric.match(/^set_option.*$/gm));
  eq("generic.openings",F.generic.match(/^open .*$/gm),F.parentGeneric.match(/^open .*$/gm));
  has("generic.namespace",F.generic,"namespace "+namespace);
  has("generic.end",F.generic,"end "+namespace);
  ck("generic.no_holes_native",!/\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac)\b/.test(F.generic));
  const delta=JSON.parse(F.genericDelta);
  eq("generic.exact_source_inverse",oneReplace(F.generic,delta.sourceInsertion,"","generic.additive_inverse"),F.parentGeneric);
  eq("generic.audit_prefix",F.parentGenericAudit+delta.auditAppend,F.genericAudit);
  eq("generic.arity",bs.length,38);eq("generic.first37_literal",bs.slice(0,37),oldBs.slice(0,37));
  eq("generic.new_binder",bs[37],{name:"hFFourThirteen",type:"f i=4 ∨ f i=13"});
  const desiredFields=[
    "s (i-1)=10+backCarry q (L+3) (i-1)","s (i-1)=10 ∨ s (i-1)=11",
    "a i=10","e i=9","d i=5+backCarry e (L+2) i","d i=5 ∨ d i=6",
    "10≤u i","u i≤13","r i≤8","backCarry d (L+3) i=0","backCarry u (L+3) i=1","backCarry r (L+3) i=0",
    "u (i-1)=16","r (i-1)=14","q (i-1)=9","carry q i=0",
    "(f i=4 ∧ carry f (i+1)=0 ∧ backCarry f L i=0) ∨ (f i=13 ∧ carry f (i+1)=1 ∧ backCarry f L i=1)"
  ];
  seq(sig.result,17).forEach((t,j)=>same("generic.return."+j,t,desiredFields[j]));
  const exs=auditExamples(F.genericAudit);eq("generic.audit_count",exs.length,3);
  const ex=H.signature(exs[2],"",true);
  same("generic.audit_binders",ex.binders,sig.binders);same("generic.audit_result",ex.result,sig.result);
  same("generic.audit_all38_applied",exs[2].slice(ex.header.length),":= by exact @"+namespace+"."+name+" "+bs.map(x=>x.name).join(" "));
  has("generic.audit_axioms",F.genericAudit,"#print axioms "+namespace+"."+name);
  const facts={
   hPredSucc:"i-1+1=i",hPredPred:"i-1-1=i-2",hPredTwoSucc:"i-2+1=i-1",
   hFPreviousPorts:"carry f i=1 ∧ backCarry f L (i-1)=1",
   hFPorts:desiredFields[16],hA10:"a i=10",
   hAPorts:"carry a i=0 ∧ backCarry a (L+1) (i-1)=0 ∧ carry a (i+1)=1 ∧ backCarry a (L+1) i=1",
   hE9:"e i=9",hEPorts:"carry e i=1 ∧ backCarry e (L+2) (i-1)=1 ∧ carry e (i+1)=1",
   hDAffine:desiredFields[4],hDChoice:desiredFields[5],
   hDPorts:"carry d i=0 ∧ backCarry d (L+3) (i-1)=0 ∧ carry d (i+1)=0 ∧ backCarry d (L+3) i=0",
   hURange:"10≤u i ∧ u i≤13",
   hUPorts:"carry u (i+1)=1 ∧ backCarry u (L+3) i=1",
   hRUpper:desiredFields[8],hRB0:desiredFields[11],hUP16:desiredFields[12],
   hUPPreviousPorts:"carry u i=1 ∧ backCarry u (L+3) (i-1)=1",
   hRP14:desiredFields[13],hRPPorts:"carry r i=1 ∧ backCarry r (L+3) (i-1)=1",
   hQP9:desiredFields[14],hQPorts:"carry q (i-1)=0 ∧ backCarry q (L+3) (i-2)=0 ∧ carry q i=0",
   hSAffine:desiredFields[0],hSChoice:desiredFields[1]
  };
  for(const[n,t]of Object.entries(facts)){same("generic.fact."+n,typedHave(b,n),t);newFacts.push({name:n,type:t});}
  const oldNine=body(F.oldGeneric,"fifteen_nine_forces_preceding_three");
  same("reuse.F_previous_pair",typedHave(b,"hFPreviousPorts"),seq(typedHave(oldNine,"hFPorts"),3).slice(0,2).join(" ∧ "));
  same("reuse.A_previous_pair",seq(typedHave(b,"hAPorts"),4).slice(0,2).join(" ∧ "),seq(typedHave(oldNine,"hAPorts"),4).slice(0,2).join(" ∧ "));
  same("reuse.E_previous_pair",seq(typedHave(b,"hEPorts"),3).slice(0,2).join(" ∧ "),seq(typedHave(oldNine,"hEPorts"),4).slice(0,2).join(" ∧ "));
  proofReuse.push({scope:"F15/A8/E15 preceding carry implications",source:U.pin(F.oldGeneric),review:I.reuse.generic401,replayed:false});
  const calls=[
   ["hFP","column_constraints",["f","L","(i-1)","hf","(by omega)"],"hPredSucc"],
   ["hF","column_constraints",["f","L","i","hf","hi"],""],
   ["hAP","column_constraints",["a","(L+1)","(i-1)","ha","(by omega)"],"hPredSucc"],
   ["hA","column_constraints",["a","(L+1)","i","ha","(by omega)"],""],
   ["hEP","column_constraints",["e","(L+2)","(i-1)","he","(by omega)"],"hPredSucc"],
   ["hE","column_constraints",["e","(L+2)","i","he","(by omega)"],""],
   ["hDP","column_constraints",["d","(L+3)","(i-1)","hd","(by omega)"],"hPredSucc"],
   ["hD","column_constraints",["d","(L+3)","i","hd","(by omega)"],""],
   ["hU","column_constraints",["u","(L+3)","i","hu","(by omega)"],""],
   ["hR","column_constraints",["r","(L+3)","i","hr","(by omega)"],""],
   ["hUP","column_constraints",["u","(L+3)","(i-1)","hu","(by omega)"],"hPredSucc"],
   ["hRP","column_constraints",["r","(L+3)","(i-1)","hr","(by omega)"],"hPredSucc"],
   ["hQPP","column_constraints",["q","(L+3)","(i-2)","hq","(by omega)"],"hPredTwoSucc"],
   ["hQP","column_constraints",["q","(L+3)","(i-1)","hq","(by omega)"],"hPredSucc"],
   ["hFEq","growing_balance",["f","L","i","hf","(by omega)","hi","hFG"],"hFA"],
   ["hAEq","growing_balance",["a","(L+1)","i","ha","(by omega)","(by omega)","hAG"],"hAE"],
   ["hEEq","growing_balance",["e","(L+2)","i","he","(by omega)","(by omega)","hEG"],"hED"],
   ["hDEq","nongrowing_balance",["d","(L+3)","i","hd","(by omega)","hDNg"],"hDU"],
   ["hUEq","nongrowing_balance",["u","(L+3)","i","hu","(by omega)","hUNg"],"hUR"],
   ["hDPEq","nongrowing_balance",["d","(L+3)","(i-1)","hd","(by omega)","hDNg"],"hPredSucc,hDUP"],
   ["hUPEq","nongrowing_balance",["u","(L+3)","(i-1)","hu","(by omega)","hUNg"],"hPredSucc,hURP"],
   ["hRPEq","nongrowing_balance",["r","(L+3)","(i-1)","hr","(by omega)","hRNg"],"hPredSucc,hRQP"],
   ["hQPEq","growing_balance",["q","(L+3)","(i-1)","hq","(by omega)","(by omega)","hQG"],"hPredSucc,hPredPred,hQSP"]
  ];
  for(const [label,callee,args,rw]of calls){
    const line=b.split("\n").find(x=>x.startsWith("  have "+label+" :="));ck("helper."+label+".present",!!line);
    const hs=psig(F.generic,callee),got=argsAt(line,callee,args.length);
    eq("helper."+label+".args",got,args);const inst=instantiate(hs,args);
    helperApplications.push({label,callee,args,instantiated_result:inst.result,requirements:inst.requirements,normalization:rw});
    if(rw)has("helper."+label+".rewrite",b,"  rw ["+rw+"] at "+label);
  }
  const tuple="⟨hSAffine,hSChoice,hA10,hE9,hDAffine,hDChoice,hURange.1,hURange.2,hRUpper,hDB0,hUB1,hRB0,hUP16,hRP14,hQP9,hQL0,hFPorts⟩";
  same("generic.final_tuple",b.slice(b.lastIndexOf("  exact ")), "exact "+tuple);
  const finalNames=["hSAffine","hSChoice","hA10","hE9","hDAffine","hDChoice","hURange.1","hURange.2","hRUpper","hDB0","hUB1","hRB0","hUP16","hRP14","hQP9","hQL0","hFPorts"];
  const aliases={hDB0:seq(facts.hDPorts,4)[3],hUB1:seq(facts.hUPorts,2)[1],hQL0:seq(facts.hQPorts,3)[2]};
  finalNames.forEach((x,j)=>{let t=aliases[x]||facts[x];if(x==="hURange.1")t="10≤u i";if(x==="hURange.2")t="u i≤13";same("generic.output_projection."+j,t,desiredFields[j]);projections.push({id:"generic.output."+j,name:x,type:t});});
  sourceTypes.push({module:namespace,name,arity:38,full_type:sig.type,full_audit_type:ex.type,source:U.pin(F.generic),audit:U.pin(F.genericAudit)});
  for(const[k,v]of Object.entries(I.reuse))eq("reuse."+k+".not_replayed",v.replayed,false);
  eq("reuse.parent_generic_checks",JSON.parse(F.parentGenericPeer).metrics.checks,613);
  eq("reuse.parent_actual_checks",JSON.parse(F.parentPeer).metrics.checks,1244);
  eq("reuse.old_generic_checks",JSON.parse(F.oldGenericPeer).metrics.checks,401);
  eq("reuse.frame_checks",JSON.parse(F.framePeer).checks,237);

  const actualName="actual196_older_third_seventeen_nine_fifteen_not_four_thirteen";
  const parentName="actual196_older_third_seventeen_one_five_two_six_seven_future";
  const templateName="actual196_older_third_seventeen_nine_fifteen_not_eight";
  const actualModule="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenNineFifteenNotFourThirteen";
  const parentModule="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoSixSevenFuture";
  const templateModule="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenNineFifteenNotEight";
  const as=H.signature(F.source,actualName),ps=H.signature(F.parentSource,parentName),ts=H.signature(F.templateSource,templateName);
  const ab=body(F.source,actualName),tb=body(F.templateSource,templateName);
  const ac=contract(as.result),pc=contract(ps.result),tc=contract(ts.result);
  const pair=X.split(ac.pal.result,"∧"),extra=implications(pair[1],6),ledger=JSON.parse(F.ledger);
  const names24="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" ");
  const guardTypes=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=9","columnSum f U 12=14","columnSum f U 13=11","columnSum f U 14=15"];
  eq("actual.selected",U.pin(F.source).git_blob,"32c433f25b4ba8a6e8a1db73bc367893b63680d2");
  eq("actual.audit_selected",U.pin(F.audit).git_blob,"5a092a87e5cfdfcaabe2b282a8d422a18f514801");
  eq("actual.public_inventory",publics(F.source),[actualName]);eq("actual.private_inventory",privates(F.source),[]);
  eq("actual.imports",imports(F.source),[parentModule,namespace,"P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
  eq("actual.options",F.source.match(/^set_option.*$/gm),F.templateSource.match(/^set_option.*$/gm));
  eq("actual.openings",F.source.match(/^open .*$/gm),F.templateSource.match(/^open .*$/gm));
  has("actual.namespace",F.source,"namespace "+actualModule);has("actual.namespace_end",F.source,"end "+actualModule);
  ck("actual.no_holes_native",!/\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac)\b/.test(F.source));
  const actualBinders=H.binders(as.header,actualName);
  eq("actual.arity",actualBinders.length,24);eq("actual.names",actualBinders.map(x=>x.name),names24);
  eq("actual.domain_literal",as.binders,ps.binders);eq("actual.template_domain",as.binders,ts.binders);
  eq("actual.domain_types",actualBinders,H.binders(ps.header,parentName));same("actual.ledger_domain",as.binders,ledger.domain);
  eq("actual.initial_parent",ac.base,pc.base);eq("actual.outer_guards_literal",ac.outer.guards,pc.outer.guards);
  same("actual.outer_guards",ac.outer.guards.join("→"),"r=6 → columnSum d L 5=14 → wordPrefix (columnSum c C) 5=[4,14,2,16,8]");
  eq("actual.same_witnesses",ac.ex.binders,pc.ex.binders);
  same("actual.witness_names",ac.ex.binders,"(j k m w : Nat → Nat) (J K N Q : Nat)");
  for(let j=0;j<11;j++)eq("actual.witness_field."+j,ac.fields[j],pc.fields[j]);
  eq("actual.inner_guards_literal",ac.inner.guards,pc.inner.guards);
  same("actual.inner_guards",ac.inner.guards.join("→"),"columnSum m N 1=11 → wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14] → columnSum f U 5=6");
  eq("actual.same_stop",ac.stop.binders,pc.stop.binders);eq("actual.stop_name",ac.stop.binders,"matchedStop");
  for(let j=0;j<7;j++)eq("actual.stop_field."+j,ac.stopFields[j],pc.stopFields[j]);
  eq("actual.Pal_literal",ac.pal.guards,pc.pal.guards);
  same("actual.Pal_clock",ac.pal.guards[0],"Palindrome (orbit 196 (t+7))");
  eq("actual.whole_Pal_parent",X.strip(pair[0]),pc.pal.result);
  guardTypes.forEach((t,j)=>same("actual.new_guard."+j,extra.guards[j],t));
  same("actual.new_result",extra.result,"columnSum f U 15≠4 ∧ columnSum f U 15≠13");
  same("actual.ledger_extra",pair[1],ledger.extra);eq("actual.no_new_premises",ledger.new_actual_premises,[]);
  eq("actual.whole_return_inverse",oneReplace(as.result,ac.palText,pc.palText,"actual.return_inverse"),ps.result);
  const inv=JSON.parse(F.inverse);
  eq("actual.author_source_inverse",oneReplace(as.result,inv.pal_change.source_new,inv.pal_change.source_old,"actual.author_inverse"),ps.result);
  eq("actual.author_inverse_source",inv.source.git_blob,U.pin(F.source).git_blob);
  eq("actual.author_inverse_audit",inv.audit.git_blob,U.pin(F.audit).git_blob);
  const exa=auditExamples(F.audit),exp=auditExamples(F.parentAudit);eq("actual.audit_count",exa.length,1);
  const axs=H.signature(exa[0],"",true),ax=forallPart(exa[0]),px=forallPart(exp[0]),axc=contract(ax.result),pxc=contract(px.result);
  same("actual.audit_binders",ax.binders,as.binders);eq("actual.audit_domain_literal",ax.binders,px.binders);
  eq("actual.audit_parent_literal",X.project(axc.pal.result,[1]),pxc.pal.result);
  same("actual.audit_new_result",X.project(axc.pal.result,[2]),pair[1]);
  eq("actual.audit_type_inverse",oneReplace(ax.result,axc.palText,pxc.palText,"actual.audit_type_inverse"),px.result);
  let ar=F.parentAudit.split(parentModule).join(actualModule).split(parentName).join(actualName);
  ar=oneReplace(ar,pxc.palText,axc.palText,"actual.audit_delta");eq("actual.audit_whole_inverse",ar,F.audit);
  same("actual.audit_all24_applied",exa[0].slice(axs.header.length),":= by intro "+names24.join(" ")+" exact "+actualModule+"."+actualName+" "+names24.join(" "));
  has("actual.audit_axioms",F.audit,"#print axioms "+actualModule+"."+actualName);
  const parentCall=parentModule.split(".").at(-1)+"."+parentName;
  const templateParentCall="ActualElevenOlderThirdSeventeenNineFifteenSmall.actual196_older_third_seventeen_nine_fifteen_small";
  apps.push(application("actual.parent24",ab,parentCall,ps,names24));
  const marker="  intro hF7 hF9 hF11 hF12 hF13 hF14";
  eq("actual.same_witness_proof_prefix",oneReplace(ab.slice(0,ab.indexOf(marker)),parentCall,templateParentCall,"actual.parent_call_inverse"),tb.slice(0,tb.indexOf(marker)));
  function literalProject(s,path){for(const k of path){s=peelLets(X.strip(s)).rest;s=X.split(s,"∧")[k-1];}return X.strip(s);}
  const oldFollowing=literalProject(tc.pal.result,[1,1,1,1,1]);
  const currentFollowing=literalProject(pc.pal.result,[1,1,1,1,1,1]);
  eq("actual.projection_same_ff357",currentFollowing,oldFollowing);
  eq("actual.ledger_projection",ledger.paths.toOldFf357,[1,1,1,1,1,1]);
  has("actual.projection_code",ab,"  have hPriorFollowing := hExisting.1.1.1.1.1.1");
  const before=literalProject(currentFollowing,[1,1,1,1]);
  const oldBefore=literalProject(oldFollowing,[1,1,1,1]);
  eq("actual.before66_same_type",before,oldBefore);
  const transport=span(ab,"  have hBefore66 :=","  have hSSmall :");
  const oldTransport=span(tb,"  have hBefore66 :=","  have hThree :=");
  const removedObsoleteSetup="  obtain ⟨z,Z,hz,_hLower,hUpper⟩ :=\n    DecimalWidthGrowth.numeric196_width_bounds t\n  have hLZ : L=Z :=\n    (DecimalPrefixObstruction.canonical_columns_agree\n      (orbit 196 t) d z L Z hd hz).1\n  have ht : 8≤t := by omega\n";
  eq("actual.entire_transport_literal",transport,oneReplace(oldTransport,removedObsoleteSetup,"","actual.obsolete_setup_inverse"));
  proofReuse.push({scope:"Entire actual future-row setup through hE14",review:I.reuse.generic613,parent:U.pin(F.templateSource),current_fragment:U.pin(transport),template_fragment:U.pin(oldTransport),removed_obsolete_setup:removedObsoleteSetup,replayed:false});
  const following=implications(projectLets(before,[1,1,1,2]),5);
  following.guards.forEach((t,j)=>same("actual.following_guard."+j,t,guardTypes[j]));
  const lets=peelLets(following.result),actualLets=ab.split("\n").filter(x=>/^  let future/.test(x)).map(x=>x.trim());
  eq("actual.following_same_aliases",actualLets,lets.lets);
  const sSmall=projectLets(following.result,[2,1,1]);
  same("actual.existing_S14_bound",sSmall,"futureS 14≤4");
  same("actual.new_hSSmall_type",typedHave(ab,"hSSmall"),sSmall);
  has("actual.bound_projection_code",ab,"have hSSmall : futureS 14≤4 := hFollowing.2.1.1");
  projections.push({id:"actual.hPriorFollowing",path:[1,1,1,1,1,1],type_pin:U.pin(currentFollowing)},{id:"actual.hFollowing",path:[1,1,1,2],guard_arguments:["hF7","hF9","hF11","hF12","hF13"],type:following.result},{id:"actual.hSSmall",path:[2,1,1],type:sSmall});
  const base=literalProject(before,[1,1,1,1]);
  for(const[label,target]of [["hNRoom","16≤N"],["hF8","columnSum f U 8=0"]]){
    const line=ab.split("\n").find(x=>x.includes("have "+label+" :")),match=line.match(/\(hBase((?:\.[12])+)\s+hF7\)\.1/);
    ck("actual."+label+".parsed",!!match);const path=match[1].slice(1).split(".").map(Number),branch=implications(projectLets(base,path),1);
    same("actual."+label+".guard",branch.guards[0],guardTypes[0]);same("actual."+label+".projected",projectLets(branch.result,[1]),target);
    same("actual."+label+".declared",typedHave(ab,label),target);projections.push({id:label,path,argument:"hF7",post:[1],type:target});
  }
  same("actual.U_same_N",ac.fields[8],"U=N+1");
  const frameName="high_seventeen_zero_full_frame",frameSig=H.signature(F.frameSource,frameName),frameCall="HighSeventeenZeroForwardGuard."+frameName;
  const frameArgs=["futureF","U","hAdmF","(by omega)","hPrefix7","hF7","hF8"];
  apps.push(application("actual.frame7",ab,frameCall,frameSig,frameArgs));
  eq("actual.frame_call_literal",argsAt(ab,frameCall,7),argsAt(tb,frameCall,7));
  const call="HighSeventeenNineFifteenHighObstruction."+name;
  const oldCall="HighSeventeenNineFifteenHighObstruction.fifteen_eight_forces_preceding_three";
  const oldArgs=argsAt(tb,oldCall,38),expected=oldArgs.slice(0,37).concat("hChoice");
  apps.push(application("actual.supplier38",ab,call,sig,expected));
  const got=argsAt(ab,call,38),inst=instantiate(sig,got),oldInst=instantiate(oldSig,oldArgs);
  for(let j=0;j<37;j++)same("actual.supplier_requirement."+(j+1),inst.requirements[j],oldInst.requirements[j]);
  dsame("actual.last_hypothesis",inst.requirements[37],"futureF 15=4 ∨ futureF 15=13");
  same("actual.nine_definitional_maps",got.slice(26,35).join(" "),"rfl rfl rfl rfl rfl rfl rfl rfl rfl");
  eq("actual.previous_tuple",got[35],"⟨hF14,hA14,hE14,hD14,hQ13⟩");
  eq("actual.low_tuple",got[36],"⟨hLow14.1,hLow14.2.1,hLow14.2.2.1⟩");
  for(const[n,t]of Object.entries({hA14:"futureA 14=8",hE14:"futureE 14=15",hD14:"futureD 14=8",hQ13:"futureQ 13=1"}))same("actual.typed_previous."+n,typedHave(ab,n),t);
  dsame("actual.same_S_affine",X.project(inst.result,[1]),"futureS 14=10+backCarry futureQ (U+3) 14");
  dsame("actual.same_S_choice",X.project(inst.result,[2,1]),"futureS 14=10 ∨ futureS 14=11");
  same("actual.choice_negation",typedHave(ab,"hNoChoice"),"¬(futureF 15=4 ∨ futureF 15=13)");
  same("actual.same_S_lower",typedHave(ab,"hLargeS"),"10≤futureS 14");
  has("actual.choice_projection_code",ab,"rcases hLarge.2.1 with hTen | hEleven <;> omega");
  same("actual.final_pair",ab.slice(ab.lastIndexOf("  exact ")),"exact ⟨fun hFour => hNoChoice (Or.inl hFour), fun hThirteen => hNoChoice (Or.inr hThirteen)⟩");
  ck("actual.no_new_guard_call",!ab.includes("actual_high_seventeen_zero_all_guards"));
  for(let j=0;j<38;j++)argumentsChecked.push({position:j+1,name:bs[j].name,argument:got[j],type:inst.requirements[j],status:j<37?"same literal reviewed613 actual premise":"new disjunctive coefficient premise"});
  actuals.push({module:actualModule,name:actualName,arity:24,source:U.pin(F.source),audit:U.pin(F.audit),full_type:U.pin(as.type),full_expanded_audit:U.pin(axs.type),complete_in_input:true,whole_parent:U.pin(F.parentSource),same_witnesses:ac.ex.binders,same_stop:ac.stop.binders,guards:extra.guards,result:extra.result,new_guard_applications:0});

  function low(v,l,n){return["10*"+n+"≤"+v+"+"+l,v+"+"+l+"≤10*"+n+"+9"];}
  function back(v,b,bn){return["10*"+b+"≤"+v+"+"+bn,v+"+"+bn+"≤10*"+b+"+9"];}
  const newLinearBindings=[];
  function goal(label,positive,target){const id="new38."+label;const r=prove(id,positive,target);newLinearBindings.push({source_fact:label,certificate:id,conclusion:r});return r;}
  prove("room.current_extended",["2≤i","i<L"],"0<i ∧ i<L+1 ∧ i<L+2 ∧ i<L+3");
  prove("room.predecessors",["2≤i","i<L","p+1=i","z+2=i"],"0<p ∧ p<L ∧ z<L ∧ z+1=p");
  const fchoice="f=4 ∨ f=13";
  const fports=goal("hFPorts",[fchoice,"fl=1","fbn≤1",...low("f","fl","fn"),...back("f","fb","fbn")],"(f=4 ∧ fn=0 ∧ fb=0) ∨ (f=13 ∧ fn=1 ∧ fb=1)");
  const a10=goal("hA10",[fports,"fp=15","fl=1","fpb=1","a+10*(fn+fpb)=f+fp+fl+fb"],"a=10");
  const aCurrent=goal("hAPorts.current",[a10,"al=0","abn≤1",...low("a","al","an"),...back("a","ab","abn")],"an=1 ∧ ab=1");
  const e9=goal("hE9",[a10,aCurrent,"ap=8","al=0","apb=0","e+10*(an+apb)=a+ap+al+ab"],"e=9");
  const en=goal("hEPorts.current",[e9,"el=1",...low("e","el","en")],"en=1");
  const da=goal("hDAffine",[e9,en,"ep=15","el=1","epb=1","d+10*(en+epb)=e+ep+el+eb"],"d=5+eb");
  const dc=goal("hDChoice",[da,"eb≤1"],"d=5 ∨ d=6");
  const dp=goal("hDPorts",[dc,"dp=8","dpl=0","db≤1","dbn≤1",...low("dp","dpl","dl"),...back("dp","dpb","db"),...low("d","dl","dn"),...back("d","db","dbn")],"dl=0 ∧ dpb=0 ∧ dn=0 ∧ db=0");
  const ur=goal("hURange",[dc,dp,"dbn≤1","u+10*(dn+db)=2*d+dl+dbn"],"10≤u ∧ u≤13");
  const up=goal("hUPorts",[ur,"ul≤1","ubn≤1",...low("u","ul","un"),...back("u","ub","ubn")],"un=1 ∧ ub=1");
  const rr=goal("hRUpper",[ur,up,"ul≤1","ubn≤1","r+10*(un+ub)=2*u+ul+ubn"],"r≤8");
  const rb=goal("hRB0",[rr,"rbn≤1",...back("r","rb","rbn")],"rb=0");
  const upp=goal("hUP16",[dp,"dp=8","dpl=0","up+10*(dl+dpb)=2*dp+dpl+db"],"up=16");
  const uports=goal("hUPPreviousPorts",[upp,"upl=1","ub≤1",...low("up","upl","ul"),...back("up","upb","ub")],"ul=1 ∧ upb=1");
  const rpp=goal("hRP14",[upp,uports,up,"upl=1","rp+10*(ul+upb)=2*up+upl+ub"],"rp=14");
  const rports=goal("hRPPorts",[rpp,"rpl=1","rb≤1",...low("rp","rpl","rl"),...back("rp","rpb","rb")],"rl=1 ∧ rpb=1");
  const qp=goal("hQP9",[rpp,rports,rb,"rpl=1","qp+10*(rl+rpb)=2*rp+rpl+rb"],"qp=9");
  const qports=goal("hQPorts",[qp,"qpp=1","qppl≤1","qpb≤1",...low("qpp","qppl","qpl"),...back("qpp","qppb","qpb"),...low("qp","qpl","ql")],"qpl=0 ∧ qppb=0 ∧ ql=0");
  const sa=goal("hSAffine",[qp,qports,"qpp=1","sp+10*(ql+qppb)=qp+qpp+qpl+qpb"],"sp=10+qpb");
  const sc=goal("hSChoice",[sa,"qpb≤1"],"sp=10 ∨ sp=11");
  prove("actual.room_15",["16≤N","U=N+1"],"15<U ∧ 9≤U");
  prove("actual.same_S_lower",[sc],"10≤sp");
  prove("actual.same_S_contradiction",["10≤sp","sp≤4"],"0=1");
  const factLabels=newLinearBindings.map(x=>x.source_fact);
  for(const label of ["hFPorts","hA10","hE9","hDAffine","hDChoice","hDPorts","hURange","hUPorts","hRUpper","hRB0","hUP16","hUPPreviousPorts","hRP14","hRPPorts","hQP9","hQPorts","hSAffine","hSChoice"])ck("arithmetic.source_coverage."+label,factLabels.includes(label),{source_type:facts[label]});
  proofReuse.push({scope:"Only unchanged preceding F/A/E carry facts",facts:{F:"fl=1 ∧ fpb=1",A:"al=0 ∧ apb=0",E:"el=1 ∧ epb=1"},review:I.reuse.generic401,replayed:false});

  findings.push(
    {id:"scope",text:"Two new declarations are reviewed: additive full38 four/thirteen supplier and original24 actual attachment; earlier full38/full24 suites are reused without replay."},
    {id:"identity",text:"Every complete source, audit, inverse and reused review authority is hash-bound in the saved input."},
    {id:"generic_parent",text:"Both old38 declarations, four private Foundation helpers and complete imported audit prefix remain byte-identical."},
    {id:"generic_domain",text:"All first37 supplier callers are literal; only the final premise is F_i=4 or13. Width room i<L and lower room2≤i remain explicit."},
    {id:"same_maps",text:"Three current growing maps, two current nongrowing maps, three preceding nongrowing maps and the preceding Q-growing map use the same rows and exact indices."},
    {id:"F_phase",text:"Both F4/low-next0/reflected0 and F13/low-next1/reflected1 survive the supplier statement. Both give A_i=10 and E_i=9."},
    {id:"current_bounds",text:"The new algebra derives D_i=5+E-reflected_i, D_i=5 or6, U_i in10..13, R_i≤8 and current D/U/R reflected bits0/1/0."},
    {id:"previous_row",text:"The same preceding balances give U16,R14,Q9. Q_(i-2)=1 forces the exact incoming and next low carries zero."},
    {id:"S_affine",text:"The complete growing Q equation gives S_(i-1)=10+backQ_(i-1), hence10 or11. Its reflected variable is preserved."},
    {id:"source_linkage",text:"Every new named arithmetic fact,23 helper applications, explicit predecessor rewrites and all17 return projections are checked against the selected source."},
    {id:"universal_math",text:"New implications use independent symbolic natural-number elimination, with complete negated disjunction clauses. No graph, old census or author arithmetic runner is executed."},
    {id:"generic_audit",text:"The third imported example reproduces the full38 domain and result and explicitly applies every argument with qualified endpoint and axiom-print names."},
    {id:"actual_domain",text:"The original24 caller names, types and all canonical times remain literal to edbd; no added caller assumption."},
    {id:"parent_inverse",text:"The complete old actual statement, same j/k/m/w and J/K/N/Q witnesses, matchedStop, all parent fields and expanded audit are preserved by exact inverses."},
    {id:"branch_guards",text:"Future Palindrome(t+7) and the same six nine-arm coefficient guards remain conclusion-side, without any new selected-frame or current-row guard."},
    {id:"transport_reuse",text:"The actual proof prefix through A14/E14/D14 is exact to reviewed613 after parent/projection changes and removal of the now-unused numeric-width-to-time block. Its old guard call is no longer needed."},
    {id:"same_following",text:"The sixfold parent projection selects the exact old ff357 following record. SAME futureS14≤4 is projected from hFollowing.2.1.1 with identical future-row aliases."},
    {id:"room",text:"The original U=N+1 and retained16≤N derive15<U internally. The supplier needs no stronger width premise."},
    {id:"actual_application",text:"All38 arguments are checked; the first37 expressions and obligations match the earlier verified application, including all nine definitional maps and both previous-row tuples."},
    {id:"actual_contradiction",text:"F15=4 or13 supplies SAME S14=10 or11, contradicting the retained bound≤4. The final pair excludes each coefficient separately."},
    {id:"no_extra_guard",text:"The new contradiction does not call a new DoubleLowGuard or canonical guard-transport theorem; it uses the existing S14 upper bound."},
    {id:"free_ports",text:"No unreturned future reflected bit, earlier M phase or witness is assigned. All inherited branch alternatives stay in the retained parent."},
    {id:"custody",text:"Complete independent input and checker are saved before two deterministic reports. Frozen author peer-pending labels are preserved and this later receipt is separately bound."},
    {id:"qualification",text:"PASS_SOURCE_ONLY_UNCOMPILED. No native execution, source compilation, host, provider original, activation, ref action, author builder or prior-suite replay. Ancestor qualifications remain unchanged."}
  );
  return {schema:"p196-independent-four-thirteen-supplier-actual-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"verification_route",
   metrics:{checks:checks.length,findings:findings.length,new_public_arities:[38,24],new_generic_helpers:0,new_linear_implications:mathChecks.length,negated_clauses:mathChecks.reduce((z,x)=>z+x.runs.length,0),helper_applications:helperApplications.length,supplier_arguments_checked:argumentsChecked.length,applications:apps.length,projection_records:projections.length,source_corrections:0,audit_corrections:0,native:0},
   source_types:sourceTypes,actuals,new_facts:newFacts,helper_applications:helperApplications,applications:apps,arguments:argumentsChecked,projections,new_linear_bindings:newLinearBindings,linear_certificates:mathChecks,
   proof_reuse:proofReuse,checks,findings,reuse:I.reuse,qualifications:I.qualifications,historical_authority:JSON.parse(F.ledger).authority,dependency_qualification:JSON.parse(F.parentPeer).dependency_qualification||JSON.parse(F.parentPeer).qualifications};
}
