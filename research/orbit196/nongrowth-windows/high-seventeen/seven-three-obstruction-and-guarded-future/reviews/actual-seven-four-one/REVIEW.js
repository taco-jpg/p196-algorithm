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
function reviewSevenFourOne(I){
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



  const sourceTypes=[],proofReuse=[],callTypes=[],localFacts=[],actuals=[];
  for(const[k,v]of Object.entries(I.files)){eq("input."+k,U.pin(v.raw),v.pin);F[k]=v.raw;}
  const names24="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" ");
  const names={current:I.endpoints.current,parent:I.endpoints.parent,ancestor:I.endpoints.ancestor};
  const sigs={current:H.signature(F.source,names.current),parent:H.signature(F.parentSource,names.parent),ancestor:H.signature(F.ancestorSource,names.ancestor)};
  const bodies={current:body(F.source,names.current),parent:body(F.parentSource,names.parent)};
  const contracts={current:contract(sigs.current.result),parent:contract(sigs.parent.result),ancestor:contract(sigs.ancestor.result)};
  const guards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=7"];
  const oldPal={current:contracts.parent.pal.result,parent:contracts.ancestor.pal.result},newParts={};
  const expectedSourcePins={current:"aee57ce7f1e21efdc7301f27b54b7d50ab3ef0eb",parent:"ba1a2c9dbcab104d25132e78143f15985f6d2b7f"};
  const expectedAuditPins={current:"222d1cef89a82e5571323a4ff22bf5548eb746e7",parent:"fb75d861c048877743181664b225a40dc471bd7b"};
  const fiveHelpers=["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"];
  for(const level of ["parent","current"]){
    const source=level==="current"?F.source:F.parentSource,audit=level==="current"?F.audit:F.parentAudit;
    const parentLevel=level==="current"?"parent":"ancestor",parentSource=level==="current"?F.parentSource:F.ancestorSource,parentAudit=level==="current"?F.parentAudit:F.ancestorAudit;
    const s=sigs[level],ps=sigs[parentLevel],c=contracts[level],pc=contracts[parentLevel],b=bodies[level];
    const module=I.modules[level],parentModule=I.modules[parentLevel],name=names[level],parentName=names[parentLevel];
    const bs=H.binders(s.header,name),pair=X.split(c.pal.result,"∧");
    eq(level+".source_pin",U.pin(source).git_blob,expectedSourcePins[level]);eq(level+".audit_pin",U.pin(audit).git_blob,expectedAuditPins[level]);
    eq(level+".public_inventory",publics(source),[name]);eq(level+".private_inventory",privates(source),level==="current"?fiveHelpers:[]);
    eq(level+".original24",bs.length,24);eq(level+".caller_names",bs.map(x=>x.name),names24);
    eq(level+".literal_caller_domain",s.binders,ps.binders);eq(level+".caller_types",bs,H.binders(ps.header,parentName));
    same(level+".t_canonical_domain",bs[16].type,"Canonical (orbit 196 (t-3)) f U");
    eq(level+".initial_parent_conjunct",c.base,pc.base);eq(level+".outer_guards_literal",c.outer.guards,pc.outer.guards);
    same(level+".outer_guards",c.outer.guards.join("→"),"r=6 → columnSum d L 5=14 → wordPrefix (columnSum c C) 5=[4,14,2,16,8]");
    eq(level+".same_eight_witnesses",c.ex.binders,pc.ex.binders);same(level+".witness_names",c.ex.binders,"(j k m w : Nat → Nat) (J K N Q : Nat)");
    for(let j=0;j<11;j++)eq(level+".witness_field."+j,c.fields[j],pc.fields[j]);
    eq(level+".inner_guards_literal",c.inner.guards,pc.inner.guards);same(level+".inner_guards",c.inner.guards.join("→"),"columnSum m N 1=11 → wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14] → columnSum f U 5=6");
    eq(level+".same_matchedStop",c.stop.binders,pc.stop.binders);eq(level+".stop_name",c.stop.binders,"matchedStop");
    for(let j=0;j<7;j++)eq(level+".stop_field."+j,c.stopFields[j],pc.stopFields[j]);
    eq(level+".same_Pal_guard",c.pal.guards,pc.pal.guards);same(level+".future_clock",c.pal.guards[0],"Palindrome (orbit 196 (t+7))");
    eq(level+".whole_parent_result",X.strip(pair[0]),pc.pal.result);
    same(level+".new_conclusion_exact",pair[1],I.contracts[level+"_extra"]);
    eq(level+".source_return_inverse",oneReplace(s.result,c.palText,pc.palText,level+".source_inverse"),ps.result);
    const ext=implications(pair[1],8),lets=peelLets(ext.result),end=implications(lets.rest,1);
    guards.forEach((g,j)=>same(level+".new_guard."+j,ext.guards[j],g));
    same(level+".same_S16_condition",end.guards[0],"ss 16=4");
    const sourceLets=b.split("\n").filter(x=>/^  let (ff|aa|ee|dd|uu|rr|qq|ss|vv) :=/.test(x)).map(x=>x.trim());
    eq(level+".same_future_aliases",sourceLets,lets.lets);
    newParts[level]={guards:ext.guards,lets:lets.lets,result:end.result};
    const exs=auditExamples(audit),oldExs=auditExamples(parentAudit);
    eq(level+".one_full_imported_example",exs.length,1);const ax=forallPart(exs[0]),pax=forallPart(oldExs[0]),axc=contract(ax.result),paxc=contract(pax.result);
    same(level+".audit_caller_domain",ax.binders,s.binders);eq(level+".audit_domain_literal",ax.binders,pax.binders);
    eq(level+".audit_parent_literal",X.project(axc.pal.result,[1]),paxc.pal.result);same(level+".audit_new_result",X.project(axc.pal.result,[2]),pair[1]);
    eq(level+".audit_return_inverse",oneReplace(ax.result,axc.palText,paxc.palText,level+".audit_type_inverse"),pax.result);
    let reconstructed=parentAudit.split(parentModule).join(module).split(parentName).join(name);
    reconstructed=oneReplace(reconstructed,paxc.palText,axc.palText,level+".audit_reconstruct");eq(level+".whole_expanded_audit_inverse",reconstructed,audit);
    same(level+".applied24_audit",exs[0].slice(ax.sig.header.length),":= by intro "+names24.join(" ")+" exact "+module+"."+name+" "+names24.join(" "));
    eq(level+".one_imported_axiom_query",(audit.match(/^#print axioms /gm)||[]).length,1);
    has(level+".qualified_axiom_query",audit,"#print axioms "+module+"."+name);
    ck(level+".no_holes_native",!/\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac)\b/.test(source));
    eq(level+".openings_literal",source.match(/^open .*$/gm),parentSource.match(/^open .*$/gm));
    eq(level+".options_literal",source.match(/^set_option.*$/gm),parentSource.match(/^set_option.*$/gm));
    has(level+".namespace",source,"namespace "+module);has(level+".namespace_end",source,"end "+module);
    const parentCall=parentModule.split(".").at(-1)+"."+parentName;
    apps.push(application(level+".parent24",b,parentCall,ps,names24));
    for(const q of ["refine ⟨hParent.1,?_⟩","intro hr6 hD5 hThird","hParent.2 hr6 hD5 hThird","intro hM11 hGroup hF6","hExtra hM11 hGroup hF6","intro hPal","have hExisting := hCut hPal","refine ⟨hExisting,?_⟩"])has(level+".same_witness_flow."+q,b,q);
    sourceTypes.push({scope:level,module,name,arity:24,domain:bs,result_pin:U.pin(s.result),new_result:pair[1],source:U.pin(source),audit:U.pin(audit),audit_result_pin:U.pin(ax.result)});
  }
  eq("parent.imports",imports(F.parentSource),[I.modules.ancestor,"P196.Direct196Nongrowth.GrowingEighteenTwelveAdjacentGuards","P196.Direct196Nongrowth.NongrowingFourTenSmallFuture","P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard","P196.Direct196Nongrowth.HighSeventeenZeroActualGuard","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
  eq("current.imports",imports(F.source),[I.modules.parent,"P196.Direct196Nongrowth.SevenFourInverseProfiles","P196.Direct196Nongrowth.FourNongrowingFourteenHighPorts","P196.Direct196Nongrowth.OlderHighAdjacentBounds","P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
  for(const name of fiveHelpers)eq("current.local_helper_literal."+name,H.block(F.source,name),H.block(F.donorSource,name));
  const helpers=fiveHelpers.map(n=>H.block(F.source,n)).join("\n\n")+"\n\n";
  eq("current.complete_local_helper_closure",helpers.trim(),I.source_fragments.canonical_helpers.trim());
  for(const level of ["parent","current"]){
    const setup=I.source_fragments[level+"_setup"];let expected=setup.original;
    for(let j=0;j<setup.changes.length;j++)expected=oneReplace(expected,setup.changes[j][0],setup.changes[j][1],level+".setup_edit."+j);
    eq(level+".copied_setup_inverse",expected,setup.current);has(level+".setup_is_actual_proof",bodies[level],setup.current);
    if(level==="current")has("current.setup_original_is_ba1a",bodies.parent,setup.original);
    else has("parent.setup_original_is_edbd",body(F.edbdSource,"actual196_older_third_seventeen_one_five_two_six_seven_future"),setup.original);
    proofReuse.push({scope:level+".setup",old_fragment:U.pin(setup.original),new_fragment:U.pin(setup.current),edits:setup.changes.map(([before,after])=>({before:U.pin(before),after:U.pin(after)})),old_math_replayed:false});
  }
  const repair=JSON.parse(F.repairPlan);
  for(const [k,oldPin]of[["source",repair.originalSource],["audit",repair.originalAudit]]){
    const repairAt=F[k].lastIndexOf(repair.replacement.after);ck("history."+k+".last_new_clause_found",repairAt>=0);const prior=F[k].slice(0,repairAt)+repair.replacement.before+F[k].slice(repairAt+repair.replacement.after.length);
    const pin=U.pin(prior);eq("history."+k+".old_pin",pin,{bytes:oldPin.bytes,sha256:oldPin.sha256,git_blob:oldPin.git_blob});
    eq("history."+k+".five_byte_delta",U.pin(F[k]).bytes-pin.bytes,5);
  }
  eq("history.no_native_failure",repair.nativeFailureClaimed,false);
  const parentExpected=["qq 17=17","ss 17=11","backCarry rr (U+3) 18=0","carry ss 17=0","carry vv 17=1"];
  seq(newParts.parent.result,5).forEach((s,i)=>same("parent.final_field."+i,s,parentExpected[i]));
  const currentExpected=["18<N","ff 17=1","aa 17=8","ee 17=16","carry ff 18=0","backCarry ff U 17=0","carry aa 18=0","backCarry aa (U+1) 17=0","carry ee 18=1","backCarry ee (U+2) 17=1","columnSum k K 17=13","columnSum j J 17=6","columnSum c C 17=14","columnSum b B 17=10","carry (columnSum k K) 18=1","carry (columnSum j J) 18=0","carry (columnSum c C) 18=1","carry (columnSum b B) 18=1","backCarry (columnSum k K) (N+1) 18=0","backCarry (columnSum j J) (N+1) 18=1","backCarry (columnSum c C) (N+1) 18=1","backCarry (columnSum b B) (N+1) 18=0","(columnSum m N 17=4 ∧ carry (columnSum m N) 18=0 ∧ backCarry (columnSum m N) N 17=0) ∨ (columnSum m N 17=13 ∧ carry (columnSum m N) 18=1 ∧ backCarry (columnSum m N) N 17=1)"];
  seq(newParts.current.result,23).forEach((s,i)=>same("current.final_field."+i,s,currentExpected[i]));
  eq("same_future_aliases_both",newParts.current.lets,newParts.parent.lets);
  ck("no_extra_M_back18_constraint",!newParts.current.result.includes("backCarry (columnSum m N) N 18"));

  function seqL(s,n){const out=[];for(let j=0;j<n-1;j++){s=peelLets(X.strip(s)).rest;const v=X.split(s,"∧");out.push(X.strip(v[0]));s=v[1];}out.push(peelLets(X.strip(s)).rest);return out;}
  function disjs(s,n){const out=[];for(let j=0;j<n-1;j++){const v=X.split(X.strip(s),"∨");out.push(X.strip(v[0]));s=v[1];}out.push(X.strip(s));return out;}
  function closedTerms(s){
    for(let j=0;j<4;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,o,b)=>String(o==="+"?+a + +b:Math.max(+a - +b,0)));
    for(let j=0;j<4;j++)s=s
      .replace(/\((columnSum\s+\w+\s+\w+)\)/g,"$1")
      .replace(/\(((?:carry|output)\s+\w+\s+\d+)\)/g,"$1")
      .replace(/\((backCarry\s+\w+\s+(?:\w+|\([^()]+\))\s+\d+)\)/g,"$1")
      .replace(/\((\w+\s+\d+)\)/g,"$1");
    return s;
  }
  function csame(id,a,b){same(id,closedTerms(a),closedTerms(b));}
  function recordProjection(id,s,path,expected){
    const t=projectLets(s,path);if(expected!==undefined)csame(id,t,expected);
    projections.push({id,path,...(t.length>16000?{type_pin:U.pin(t)}:{type:t})});return t;
  }
  const common={};
  for(const level of["parent","current"]){
    const b=bodies[level],c=contracts[level],p=I.paths[level],priorPal=oldPal[level];
    const e665=recordProjection(level+".retained_e665",priorPal,p.toE665);
    has(level+".e665_path_code",b,"have hE665 := hExisting."+p.toE665.join("."));
    const base=recordProjection(level+".hBase",e665,p.withinE665.base);
    const tenImp=implications(recordProjection(level+".hTen_path",e665,p.withinE665.ten),7);
    guards.slice(0,7).forEach((g,j)=>same(level+".hTen_guard."+j,tenImp.guards[j],g));
    same(level+".complete_ten_contract",tenImp.result,I.contracts.ten);
    const joinedImp=implications(recordProjection(level+".hJoined_path",base,p.withinE665.base_joined),6);
    guards.slice(0,6).forEach((g,j)=>same(level+".hJoined_guard."+j,joinedImp.guards[j],g));
    same(level+".complete_joined_contract",joinedImp.result,I.contracts.joined);
    for(const [label,path,wanted]of[["hN",p.withinE665.base_room,"16≤N"],["hF8",p.withinE665.base_F8,"columnSum f U 8=0"]]){
      const q=implications(recordProjection(level+"."+label+".path",base,path),1);
      same(level+"."+label+".guard",q.guards[0],guards[0]);
      recordProjection(level+"."+label+".result",q.result,[1],wanted);
      same(level+"."+label+".typed",typedHave(b,label),wanted);
      has(level+"."+label+".source_path",b,"(hBase."+path.join(".")+" hF17).1");
    }
    same(level+".U_width",c.fields[8],"U=N+1");same(level+".L_width",c.fields[9],"L=N+4");
    const allImp=implications(recordProjection(level+".edbd_path",priorPal,p.toEdExtra),8);
    guards.slice(0,7).forEach((g,j)=>same(level+".edbd_guard."+j,allImp.guards[j],g));
    same(level+".edbd_guard.choice",allImp.guards[7],"columnSum f U 16=6 ∨ columnSum f U 16=7");
    const all=peelLets(allImp.result).rest,next=implications(recordProjection(level+".next_path",all,[2,2]),2);
    same(level+".next_F_guard",next.guards[0],"ff 16=7");same(level+".next_S_guard",next.guards[1],"ss 16=4");
    const nextFields=seqL(next.result,9),nextWant=["dd 17=9","uu 17=9","rr 17=18","carry dd 18=0","carry uu 18=0","carry rr 18=1","backCarry dd (U+3) 18=1","backCarry uu (U+3) 18=0","(qq 17=17 ∧ backCarry rr (U+3) 18=0) ∨ (qq 17=18 ∧ backCarry rr (U+3) 18=1)"];
    nextFields.forEach((v,j)=>csame(level+".next_field."+j,v,nextWant[j]));
    const ten=seqL(tenImp.result,8),grow=seqL(ten[7],5),growRows=implications(grow[4],1);
    same(level+".grow_range_guard",growRows.guards[0],ten[6]);
    same(level+".mode_lowS16",seqL(ten[5],14)[13],"carry ss 16=0");
    csame(level+".lowA17",grow[3],"carry aa 17=0");
    recordProjection(level+".grow_backF16",growRows.result,[1],"backCarry ff U 16=0");
    recordProjection(level+".grow_backA16",growRows.result,[2,1],"backCarry aa (U+1) 16=0");
    const growingCases=disjs(projectLets(growRows.result,[2,2]),4);
    for(let j=0;j<4;j++)csame(level+".growing_branch_selector."+j,seqL(growingCases[j],7)[0],"ff 16="+[6,7,8,9][j]);
    const selected=seqL(growingCases[1],7),selectedWant=["ff 16=7","aa 16=8","ee 16=11","dd 16=3","carry ff 17=0","carry ee 17=1","backCarry ee (U+2) 16=1"];
    selected.forEach((v,j)=>csame(level+".selected_seven."+j,v,selectedWant[j]));
    const joined=seqL(joinedImp.result,4),forward=seqL(joined[3],7);
    csame(level+".joined_backS16",forward[2],"backCarry ss ((U+3)+1) 16=0");
    csame(level+".joined_backV16",forward[3],"backCarry vv ((U+3)+1) 16=0");
    common[level]={e665,base,ten:tenImp.result,joined:joinedImp.result,all,next:next.result,growingCases,selected,forward};
  }
  eq("retained_e665_identical",common.current.e665,common.parent.e665);
  const olde=implications(projectLets(common.current.e665,[2]),8);
  guards.slice(0,7).forEach((g,j)=>same("older.guard."+j,olde.guards[j],g));
  same("older.exclude_nine_guard",olde.guards[7],"columnSum f U 16≠9");
  const older=seqL(olde.result,11),olderWant=["columnSum m N 16=18","carry (columnSum m N) 16=0","carry (columnSum m N) 17=1","backCarry (columnSum m N) N 16=1","8≤columnSum k K 17","columnSum k K 16=8","carry (columnSum k K) 17=0","carry (columnSum j J) 17=1","carry (columnSum c C) 17=1","backCarry (columnSum k K) (N+1) 17=1"];
  olderWant.forEach((s,j)=>csame("older.common."+j,older[j],s));
  const olderCases=disjs(older[10],3);
  for(let j=0;j<3;j++)csame("older.branch."+j,seqL(olderCases[j],9)[0],"columnSum f U 16="+[6,7,8][j]);
  const olderSeven=seqL(olderCases[1],9),followingExpected=["carry (columnSum b B) 17=1","backCarry (columnSum k K) (N+1) 17=1","backCarry (columnSum j J) (N+1) 17=0","backCarry (columnSum c C) (N+1) 17=1","backCarry (columnSum b B) (N+1) 17=1"];
  followingExpected.forEach((s,j)=>csame("older.selected_seven_port."+j,olderSeven[4+j],s));
  same("current.following_port_typed",typedHave(bodies.current,"hFollowingPorts"),followingExpected.join(" ∧ "));
  has("current.following_port_projection",bodies.current,"exact hSeven.2.2.2.2");
  const fports=projectLets(common.parent.all,[1]),dThree=disjs(projectLets(fports,[2,2,2]),2)[1],dThreeParts=seqL(dThree,3),sCases=disjs(dThreeParts[2],4);
  csame("parent.future_D_three",dThreeParts[0],"dd 16=3");csame("parent.future_Q_low17",dThreeParts[1],"carry qq 17=1");
  for(let j=0;j<3;j++)csame("parent.excluded_S_family."+j,seqL(sCases[j],j<2?9:8)[3],"ss 16="+j);
  const sFour=seqL(sCases[3],8);
  ["uu 16=7","rr 16=15","qq 16=12","ss 16=4","backCarry dd (U+3) 17=1","backCarry uu (U+3) 17=0","backCarry rr (U+3) 17=1","backCarry qq (U+3) 16=1"].forEach((v,j)=>csame("parent.selected_S4_row."+j,sFour[j],v));
  same("parent.Q_base_typed",typedHave(bodies.parent,"hQBase"),"qq 16=12 ∧ carry qq 17=1 ∧ backCarry qq (U+3) 16=1");
  for(const [label,type]of Object.entries({hD16:"dd 16=3",hSL16:"carry ss 16=0",hSB16:"backCarry ss ((U+3)+1) 16=0",hVB16:"backCarry vv ((U+3)+1) 16=0",hSL17:"carry ss 17=0",hVEmission:"vv 16=2*ss 16+backCarry ss ((U+3)+1) 17",hSB17:"backCarry ss ((U+3)+1) 17=1",hV16:"vv 16=9",hVB17:"backCarry vv ((U+3)+1) 17=0",hVL16:"carry vv 16=1",hVL17:"carry vv 17=1",hQRange:"17≤qq 17 ∧ qq 17≤18",hQPorts:"carry qq 18=1 ∧ backCarry qq (U+3) 17=1",hSRelation:"ss 17+6=qq 17",hNoEighteen:"qq 17≠18",hQOnly:"qq 17=17 ∧ backCarry rr (U+3) 18=0"})){
    same("parent.typed."+label,typedHave(bodies.parent,label),type);localFacts.push({scope:"ba1a",name:label,type});
  }
  for(const level of["parent","current"]){
    const b=bodies[level],frameName="high_seventeen_zero_full_frame",sig=H.signature(F.frameSource,frameName),args=["ff","U","hAdmF","(by omega)","hPrefix7","hF17","hF8"];
    apps.push(application(level+".frame7",b,"HighSeventeenZeroForwardGuard."+frameName,sig,args));
    const inst=instantiate(sig,args),frameRest=peelLets(inst.result).rest;
    const mapped=X.subst(frameRest,{N:"(U+3)",a:"aa",e:"ee",d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv"});
    const frameNames=["_hIter","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG","hAA","hEA","hDA","hUA","hRA","hQA","hSA","hVA","hSNG","_hVNG","_hWNG"];
    const frameWant=["iterPairs ff U 7=((U+3)+1,ss)","carry ff U=1","carry aa (U+1)=1","carry ee (U+2)=1","carry dd (U+3)=0","carry uu (U+3)=0","carry rr (U+3)=0","carry qq (U+3)=1","Admissible (U+1) aa","Admissible (U+2) ee","Admissible (U+3) dd","Admissible (U+3) uu","Admissible (U+3) rr","Admissible (U+3) qq","Admissible ((U+3)+1) ss","Admissible ((U+3)+1) vv","carry ss ((U+3)+1)=0","carry vv ((U+3)+1)=0","carry (nextColumns vv ((U+3)+1)) ((U+3)+1)=0"];
    seqL(mapped,19).forEach((v,j)=>same(level+".frame_field."+frameNames[j],v,frameWant[j]));
    has(level+".frame_exact_unpack",b,"obtain ⟨_hIter,hFG,hAG,hEG,hDNG,hUNG,hRNG,hQG,\n    hAA,hEA,hDA,hUA,hRA,hQA,hSA,hVA,hSNG,_hVNG,_hWNG⟩ := hFrame");
    callTypes.push({scope:level+".frame",arity:7,requirements:inst.requirements,result:inst.result,full_frame_fields:frameWant});
  }

  const supplierSpecs=[
    ["future","root57Source","three_growing_seven_nine_inverse",21,
      ["ff","aa","ee","dd","U","17","hAdmF","hAA","hEA","(by decide)","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","⟨hF16Seven,hA16,hE16⟩","⟨hFL17,hAL17,hEL17⟩","⟨hFB16,hAB16,hEB16⟩","hD17"]],
    ["inverse","root57Source","four_nongrowing_seven_inverse",23,
      ["(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","ff","(N+1)","17","hkA","hjA","hcA","hbA","(by omega)","hKNG","hJNG","hCNG","hBNG","(hKJ 17 (by omega))","(hJC 17 (by omega))","(hCB 17 (by omega))","(hBF 17 (by omega))","⟨hKL17,hJL17,hCL17,hFollowingPorts.1⟩","hFollowingPorts.2","hOneNineTen"]],
    ["phase","root57Source","eighteen_thirteen_matched_predecessor",13,
      ["(columnSum m N)","(columnSum k K)","N","17","hmA","(by decide)","(by omega)","hMGrow","(hMK 17 (by omega))","hM16","hML17","hMB16","hK17"]],
    ["bound","older69","growing_next_bound_of_matched_previous",10,
      ["(columnSum m N)","(columnSum k K)","N","17","4","hmA","hMGrow","(hMK 18 (by omega))","hRoom18","hMatched"]],
    ["high","root23Source","four_nongrowing_fourteen_high_ports",23,
      ["(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","ff","(N+1)","18","hkA","hjA","hcA","hbA","(by omega)","hKNG","hJNG","hCNG","hBNG","(hKJ 18 (by omega))","(hJC 18 (by omega))","(hCB 18 (by omega))","(hBF 18 (by omega))","⟨hKL18,hJL18,hCL18,hBL18⟩","⟨hKB18,hJB18,hCB18⟩","hK18"]]
  ];
  const supplierNamespaces={root57Source:"SevenFourInverseProfiles",older69:"OlderHighAdjacentBounds",root23Source:"FourNongrowingFourteenHighPorts"};
  const instances={};
  for(const[id,key,name,arity,args]of supplierSpecs){
    const sig=H.signature(F[key],name),bs=H.binders(sig.header,name),callee=supplierNamespaces[key]+"."+name;
    eq("supplier."+id+".full_arity",bs.length,arity);ck("supplier."+id+".public_visibility",publics(F[key]).includes(name));
    apps.push(application("current."+id,bodies.current,callee,sig,args));
    const inst=instantiate(sig,args);instances[id]=inst;
    callTypes.push({scope:"aee57."+id,callee,arity,source:U.pin(F[key]),full_type:sig.type,arguments:args,instantiated_requirements:inst.requirements,instantiated_result:inst.result});
  }
  eq("current.new_supplier_argument_total",supplierSpecs.reduce((n,x)=>n+x[3],0),90);
  csame("future.prev_requirement",instances.future.requirements[17],"ff 16=7 ∧ aa 16=8 ∧ ee 16=11");
  csame("future.low_requirement",instances.future.requirements[18],"carry ff 17=0 ∧ carry aa 17=0 ∧ carry ee 17=1");
  csame("future.back_requirement",instances.future.requirements[19],"backCarry ff U 16=0 ∧ backCarry aa (U+1) 16=0 ∧ backCarry ee (U+2) 16=1");
  csame("future.D_requirement",instances.future.requirements[20],"dd 17=9");
  const future=seqL(instances.future.result,5),futureRows=disjs(future[4],3);
  csame("future.E16",future[0],"ee 17=16");csame("future.E_low18",future[1],"carry ee 18=1");csame("future.E_back17",future[2],"backCarry ee (U+2) 17=1");
  csame("future.one_row",futureRows[0],"ff 17=1 ∧ aa 17=8 ∧ carry ff 18=0 ∧ backCarry ff U 17=0");
  csame("future.nine_extra_bit",seqL(futureRows[1],5)[4],"backCarry ff U 18=1");
  csame("future.ten_selector",seqL(futureRows[2],4)[0],"ff 17=10");
  const aRows=disjs(future[3],2);
  csame("future.A_small_row",aRows[0],"aa 17=8 ∧ carry aa 18=0 ∧ backCarry aa (U+1) 17=0");
  csame("future.A_large_selector",seqL(aRows[1],3)[0],"aa 17=17");
  csame("inverse.lower_requirement",instances.inverse.requirements[20],"carry (columnSum k K) 17=0 ∧ carry (columnSum j J) 17=1 ∧ carry (columnSum c C) 17=1 ∧ carry (columnSum b B) 17=1");
  csame("inverse.reflected_requirement",instances.inverse.requirements[21],"backCarry (columnSum k K) (N+1) 17=1 ∧ backCarry (columnSum j J) (N+1) 17=0 ∧ backCarry (columnSum c C) (N+1) 17=1 ∧ backCarry (columnSum b B) (N+1) 17=1");
  csame("inverse.F_alternatives",instances.inverse.requirements[22],"ff 17=1 ∨ ff 17=9 ∨ ff 17=10");
  const inv=seqL(instances.inverse.result,8),invRows=disjs(inv[7],3);
  const invWant=["columnSum k K 17=13","carry (columnSum k K) 18=1","carry (columnSum j J) 18=0","carry (columnSum c C) 18=1","carry (columnSum b B) 18=1","backCarry (columnSum j J) (N+1) 18=1","backCarry (columnSum c C) (N+1) 18=1"];
  invWant.forEach((s,j)=>csame("inverse.common_port."+j,inv[j],s));
  csame("inverse.one_row",invRows[0],"ff 17=1 ∧ columnSum j J 17=6 ∧ columnSum c C 17=14 ∧ columnSum b B 17=10 ∧ backCarry (columnSum k K) (N+1) 18=0 ∧ backCarry (columnSum b B) (N+1) 18=0");
  for(const j of[1,2]){
    const row=seqL(invRows[j],6);
    csame("inverse.high_selector."+j,row[0],"ff 17="+[0,9,10][j]);
    csame("inverse.high_K_back18."+j,row[4],"backCarry (columnSum k K) (N+1) 18=1");
    csame("inverse.high_B_back18."+j,row[5],"backCarry (columnSum b B) (N+1) 18="+(j-1));
  }
  csame("phase.previous_M",instances.phase.requirements[9],"columnSum m N 16=18");
  csame("phase.lower_M",instances.phase.requirements[10],"carry (columnSum m N) 17=1");
  csame("phase.reflected_M",instances.phase.requirements[11],"backCarry (columnSum m N) N 16=1");
  csame("phase.current_K",instances.phase.requirements[12],"columnSum k K 17=13");
  csame("phase.both_alternatives_retained",instances.phase.result,currentExpected[22]);
  csame("bound.strict_room",instances.bound.requirements[8],"17+1<N");
  csame("bound.next_map",instances.bound.requirements[7],"nextColumns (columnSum m N) N 18=(columnSum k K) 18");
  csame("bound.current_phase_bound",instances.bound.requirements[9],"columnSum m N 17≤4+9*backCarry (columnSum m N) N 17");
  csame("bound.result",instances.bound.result,"columnSum k K 18+backCarry (columnSum m N) N 17≤4+10");
  csame("high.lower_requirement",instances.high.requirements[20],"carry (columnSum k K) 18=1 ∧ carry (columnSum j J) 18=0 ∧ carry (columnSum c C) 18=1 ∧ carry (columnSum b B) 18=1");
  csame("high.reflected_requirement",instances.high.requirements[21],"backCarry (columnSum k K) (N+1) 18=1 ∧ backCarry (columnSum j J) (N+1) 18=1 ∧ backCarry (columnSum c C) (N+1) 18=1");
  csame("high.bound_requirement",instances.high.requirements[22],"columnSum k K 18≤14");
  const high=seqL(instances.high.result,13);
  csame("high.B_reflected18_zero",high[11],"backCarry (columnSum b B) (N+1) 18=0");
  csame("high.F18_both_values",high[12],"(ff 18=1 ∧ backCarry (columnSum b B) (N+1) 19=0) ∨ (ff 18=2 ∧ backCarry (columnSum b B) (N+1) 19=1)");
  const newTyped={hSevenFrame:"aa 16=8 ∧ ee 16=11 ∧ dd 16=3 ∧ carry ff 17=0 ∧ carry ee 17=1 ∧ backCarry ee (U+2) 16=1",hAL17:"carry aa 17=0",hFB16:"backCarry ff U 16=0",hAB16:"backCarry aa (U+1) 16=0",hD17:"dd 17=9",hOneNineTen:"ff 17=1 ∨ ff 17=9 ∨ ff 17=10",hMatched:"columnSum m N 17≤4+9*backCarry (columnSum m N) N 17",hK18:"columnSum k K 18≤14",hFOnly:"ff 17=1",hFirstFuture:"aa 17=8 ∧ carry ff 18=0 ∧ backCarry ff U 17=0",hAPorts:"carry aa 18=0 ∧ backCarry aa (U+1) 17=0",hFirstOlder:"columnSum j J 17=6 ∧ columnSum c C 17=14 ∧ columnSum b B 17=10 ∧ backCarry (columnSum k K) (N+1) 18=0 ∧ backCarry (columnSum b B) (N+1) 18=0"};
  for(const[n,t]of Object.entries(newTyped)){same("current.typed."+n,typedHave(bodies.current,n),t);localFacts.push({scope:"aee57",name:n,type:t});}
  const finalLabels=["hRoom18","hFOnly","hFirstFuture.1","hFuture.1","hFirstFuture.2.1","hFirstFuture.2.2","hAPorts.1","hAPorts.2","hFuture.2.1","hFuture.2.2.1","hK17","hJ17","hC17","hB17","hKL18","hJL18","hCL18","hBL18","hKB18Zero","hJB18","hCB18","hBB18Zero","hMPhase"];
  same("current.exact_final_tuple",bodies.current.slice(bodies.current.lastIndexOf("  exact ")), "exact ⟨"+finalLabels.join(",")+"⟩");
  const finalTypes=["18<N","ff 17=1",seqL(futureRows[0],4)[1],future[0],seqL(futureRows[0],4)[2],seqL(futureRows[0],4)[3],seqL(aRows[0],3)[1],seqL(aRows[0],3)[2],future[1],future[2],inv[0],...seqL(invRows[0],6).slice(1,4),...inv.slice(1,5),seqL(invRows[0],6)[4],inv[5],inv[6],seqL(invRows[0],6)[5],instances.phase.result];
  finalLabels.forEach((label,j)=>{csame("current.final_projection."+label,finalTypes[j],currentExpected[j]);projections.push({scope:"aee57.final",label,type:finalTypes[j]});});
  const parentApps=[
   ["small","smallSource","NongrowingFourTenSmallFuture.nongrowing_two_zero_backs_small","nongrowing_two_zero_backs_small",["ss","vv","((U+3)+1)","16","hSA","hVA","(by omega)","hSNG","rfl","hSL16","hSB16","hVB16"]],
   ["guards","allGuardsSource","HighSeventeenZeroActualGuard.actual_high_seventeen_zero_all_guards","actual_high_seventeen_zero_all_guards",["t","U","f","(by omega)","hf","(by omega)","hPrefix7"]],
   ["no18","point233Source","GrowingEighteenTwelveAdjacentGuards.growing_eighteen_twelve_two_guards_impossible","growing_eighteen_twelve_two_guards_impossible",["qq","ss","vv","(U+3)","17","hQA","hSA","hVA","(by omega)","hQG","hSNG","rfl","⟨rfl,rfl⟩","⟨hQEighteen,hSTwelve⟩","⟨hSL17,hVL17⟩","⟨hGuard17,hGuard18⟩"]]
  ];
  const parentInstances={};
  for(const[id,key,callee,name,args]of parentApps){
    const sig=H.signature(F[key],name);
    ck("parent.supplier_public."+id,publics(F[key]).includes(name));apps.push(application("parent."+id,bodies.parent,callee,sig,args));
    const inst=instantiate(sig,args);parentInstances[id]=inst;
    callTypes.push({scope:"ba1a."+id,callee,arity:args.length,source:U.pin(F[key]),full_type:sig.type,arguments:args,instantiated_requirements:inst.requirements,instantiated_result:inst.result});
  }
  has("parent.guard_extra_arguments",bodies.parent,"t U f (by omega) hf (by omega) hPrefix7 hPal hF17 hF8");
  csame("parent.small_all_four_fields",parentInstances.small.result,"ss 16≤4 ∧ carry ss 17=0 ∧ vv 16≤9 ∧ vv 16=2*ss 16+backCarry ss ((U+3)+1) 17");
  csame("parent.point233_strict_room",parentInstances.no18.requirements[8],"17+1<(U+3)");
  csame("parent.point233_Q_map",parentInstances.no18.requirements[11],"nextColumns qq (U+3) 18=ss 18");
  csame("parent.point233_S_maps",parentInstances.no18.requirements[12],"nextColumns ss ((U+3)+1) 17=vv 17 ∧ nextColumns ss ((U+3)+1) 18=vv 18");
  csame("parent.point233_current",parentInstances.no18.requirements[13],"qq 17=18 ∧ ss 17=12");
  csame("parent.point233_lower",parentInstances.no18.requirements[14],"carry ss 17=0 ∧ carry vv 17=1");
  const guardFormula=(i)=>"(ss "+i+"%5=0 ∨ (ss "+i+"%5=1 ∧ 2*(carry ss "+i+"+backCarry ss ((U+3)+1) "+(i+1)+")+(carry vv "+i+"+backCarry vv ((U+3)+1) "+(i+1)+")≤5) ∨ (ss "+i+"%5=2 ∧ carry ss "+i+"+backCarry ss ((U+3)+1) "+(i+1)+"=0 ∧ carry vv "+i+"+backCarry vv ((U+3)+1) "+(i+1)+"≤1) ∨ (ss "+i+"%5=4 ∧ (carry ss "+i+"+backCarry ss ((U+3)+1) "+(i+1)+"=2 ∨ (carry ss "+i+"+backCarry ss ((U+3)+1) "+(i+1)+"=1 ∧ 1≤carry vv "+i+"+backCarry vv ((U+3)+1) "+(i+1)+"))))";
  csame("parent.point233_complete_two_guards",parentInstances.no18.requirements[15],guardFormula(17)+" ∧ "+guardFormula(18));
  eq("parent.point233_returns_false",parentInstances.no18.result,"False");
  has("parent.guard_definition_exact",F.guardSource,"a % 5 = 0 ∨\n  (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨\n  (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨\n  (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))");
  has("parent.guard_mirror_rewrite",bodies.parent,"have hIndex : (U+3)+1-1-i=(U+3)+1-(i+1) := by omega\n    rw [hIndex] at hg\n    exact hg");
  for(const i of[16,17,18])has("parent.derived_guard."+i,bodies.parent,"have hGuard"+i+" := hGuardAt "+i+" (by omega)");
  has("parent.no_guard19",bodies.parent,"⟨hGuard17,hGuard18⟩");
  same("parent.final_tuple",bodies.parent.slice(bodies.parent.lastIndexOf("  exact ")),"exact ⟨hQOnly.1,by omega,hQOnly.2,hSL17,hVL17⟩");

  const cb=bodies.current,pb=bodies.parent;
  const canonicalFragment=span(cb,"  have hmA :","  have hStopLower :");
  has("canonical.literal_donor_fragment",F.donorSource,canonicalFragment);
  proofReuse.push({scope:"SAME M→K→J→C→B→F canonical transport",fragment:U.pin(canonicalFragment),donor:U.pin(F.donorSource),peer:I.reuse.canonical_helpers,old_math_replayed:false});
  const canonicalPairs=[
   ["M","K",8,"m","k","N","K","hm","hKStep","hMKRaw","hMK","N","hMGrow","1"],
   ["K","J",7,"k","j","K","J","hk","hJStep","hKJRaw","hKJ","(N+1)","hKNG","0"],
   ["J","C",6,"j","c","J","C","hj","hCStep","hJCRaw","hJC","(N+1)","hJNG","0"],
   ["C","B",5,"c","b","C","B","hc","hBStep","hCBRaw","hCB","(N+1)","hCNG","0"],
   ["B","F",4,"b","f","B","U","hb","hFStep","hBFRaw","hBF","(N+1)","hBNG","0"]
  ];
  const columnsSig=psig(F.source,"same_canonical_next_columns");
  for(const[from,to,shift,x,y,L,W,hx,hy,raw,map,width,clock,bit]of canonicalPairs){
    const at=cb.indexOf("  have "+raw+" :="),end=cb.indexOf("\n  have ",at+5),frag=cb.slice(at,end);
    const args=["(orbit 196 (t-"+shift+"))",x,y,L,W,hx,hy];
    apps.push(application("canonical."+from+to,frag,"same_canonical_next_columns",columnsSig,args));
    same("canonical."+from+to+".map_type",typedHave(cb,map),"∀ i, i<N+1 → nextColumns (columnSum "+x+" "+L+") "+width+" i=(columnSum "+y+" "+W+") i");
    same("canonical."+from+to+".clock",typedHave(cb,clock),"carry (columnSum "+x+" "+L+") "+width+"="+bit);
    has("canonical."+from+to+".same_time_step",cb,"same_actual_previous_step t "+shift+" (by decide) (by omega)");
    const req=instantiate(columnsSig,args);callTypes.push({scope:"canonical."+from+to,arguments:args,requirements:req.requirements,result:req.result,source_columns:x,target_columns:y,source_time:"t-"+shift,target_time:"t-"+(shift-1)});
  }
  for(const level of["parent","current"]){
    const b=bodies[level];
    for(const[label,wanted]of[["hF2","columnSum f U 2=13"],["hNMore","16<N"],["hRoom17","17<N"],["ht","8≤t"]])same(level+".derived_room."+label,typedHave(b,label),wanted);
    has(level+".F2_from_same_prefix",b,"(List.cons.inj (List.cons.inj (List.cons.inj hPrefixSix).2).2).1");
    has(level+".room16_reflection",b,"have hIndex : U-1-2=14 := by omega");
    has(level+".room17_reflection",b,"have hIndex : U-1-2=15 := by omega");
    has(level+".time_width_original_row",b,"DecimalWidthGrowth.numeric196_width_bounds t");
    has(level+".numeric_width_alignment",b,"(orbit 196 t) d z L Z hd hz");
    has(level+".SAME_prefix_extension",b,"have hF6Nine : columnSum f U 6=9 := hNine 6 (by decide) (by omega)");
  }
  same("current.derived_strict_room18",typedHave(cb,"hRoom18"),"18<N");
  has("current.room18_reflection",cb,"have hIndex : U-1-2=16 := by omega");
  for(const n of["column_equation","output_bounded","carry_bounded","back_column_equation","backCarry_bounded"]){
    const fs=H.signature(F.foundation,n);
    callTypes.push({scope:"Foundation."+n,source:U.pin(F.foundation),full_type:fs.type});
    ck("Foundation."+n+".public",publics(F.foundation).includes(n));
  }
  const widthSig=H.signature(F.foundation,"numeric196_width_bounds");
  same("Foundation.numeric_width_upper",widthSig.result,"∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧ K+11≤4*W ∧ 2*W≤K+7");
  const backEq=H.signature(F.foundation,"back_column_equation");
  has("Foundation.reflected_equation_inlet",backEq.result,"backCarry");
  for(const t of[
   "change backOutput ff U 18+10*backCarry ff U 18=\n        ff 18+backCarry ff U 19 at he",
   "have hb := backCarry_bounded ff U 19 hAdmF.2.2.1",
   "have hHigh := hHighRestriction (Or.inl hNine)",
   "have hHigh := hHighRestriction (Or.inr hTen)",
   "exact hNineRow.2.2.2.2","exact hTenRow.2.2.2.2.2"
  ])has("current.contradiction_source."+t,cb,t);
  const parentEquations=[
   ["hVEmission","vv 16=2*ss 16+backCarry ss ((U+3)+1) 17"],
   ["hSRelation","ss 17+6=qq 17"]
  ];
  parentEquations.forEach(([n,t])=>same("parent.normalized_equation."+n,typedHave(pb,n),t));
  has("parent.Q_growth_source",pb,"change ss 17+10*(carry qq 18+backCarry qq (U+3) 16)=\n    qq 17+qq 16+carry qq 17+backCarry qq (U+3) 17 at hQGrowth");
  has("parent.Q_mirror_index",pb,"have hQIndex : (U+3)-17+1=(U+3)-16 := by omega");
  has("parent.lowerV_exact_column",pb,"change output vv 16+10*carry vv 17=vv 16+carry vv 16 at he");
  has("parent.reflectedV_exact_column",pb,"change backOutput vv ((U+3)+1) 16+10*backCarry vv ((U+3)+1) 16=\n      vv 16+backCarry vv ((U+3)+1) 17 at he");
  prove("parent_guard4_forces_next_S_back",["sb≤1","sb=2 ∨ (sb=1 ∧ 1≤vl+vb)"],"sb=1");
  prove("parent_S4_emits_V9",["s=4","sb=1","v=2*s+sb"],"v=9");
  prove("parent_V9_reflected_next_zero",["v=9","b=0","o≤9","o+10*b=v+bn"],"bn=0");
  prove("parent_guard4_forces_current_V_low",["vl≤1","1=2 ∨ (1=1 ∧ 1≤vl+0)"],"vl=1");
  prove("parent_V9_low_next_one",["v=9","vl=1","vn≤1","o≤9","o+10*vn=v+vl"],"vn=1");
  prove("parent_Q17_18_low_next",["17≤q","q≤18","ql=1","qn≤1","o≤9","o+10*qn=q+ql"],"qn=1");
  prove("parent_Q17_18_reflected_current",["17≤q","qb≤1","bo≤9","bo+10*qb=q+qbn"],"qb=1");
  prove("parent_Qgrow_S_relation",["qn=1","qpb=1","qp=12","ql=1","qb=1","s+10*(qn+qpb)=q+qp+ql+qb"],"s+6=q");
  prove("parent_Q18_S12",["s+6=q","q=18"],"s=12");
  prove("parent_Q17_S11",["s+6=q","q=17"],"s=11");
  prove("room16_N_equality",["16≤n","n≤16"],"n=16");
  prove("room17_N_equality",["16<n","n≤17"],"n=17");
  prove("room18_N_equality",["17<n","n≤18"],"n=18");
  for(const[n,target]of[[16,14],[17,15],[18,16]]){
    prove("mirror_index_"+n,["n="+n,"u=n+1","j+3=u"],"j="+target);
    prove("mirror_conflict_"+n,["f2=13","fj="+{16:2,17:10,18:7}[n],"f2=fj"],"0=1");
  }
  prove("time_room8",["16≤n","l=n+4","l=z","2*z≤t+7"],"8≤t");
  prove("canonical_new_rooms",["18<n","u=n+1"],"17<n ∧ 18<n+1 ∧ 17<u ∧ 18<u ∧ 18<u+3");
  prove("parent_guard_rooms",["17<n","u=n+1"],"16<(u+3)+1 ∧ 17<(u+3)+1 ∧ 18<(u+3)+1 ∧ 18<u+3");
  prove("phase_matched_bound",["(m=4 ∧ b=0) ∨ (m=13 ∧ b=1)"],"m≤4+9*b");
  prove("bound_drop_nonnegative_back",["k+b≤14"],"k≤14");
  prove("high_point_F18_bound",["(f=1 ∧ b=0) ∨ (f=2 ∧ b=1)"],"f≤2");
  prove("F17_nine_impossible",["o+10*b=f+bn","b=1","bn≤1","f≤2"],"0=1");
  prove("F17_ten_impossible",["bb=0","bb=1"],"0=1");
  prove("F17_only_one",["f=1 ∨ f=9 ∨ f=10","f<9 ∨ 9<f","f<10 ∨ 10<f"],"f=1");
  prove("future_A8_selects_small_ports",["a=8","(a=8 ∧ an=0 ∧ ab=0) ∨ (a=17 ∧ an=1 ∧ ab=1)"],"an=0 ∧ ab=0");
  const peerBindings=[
    ["ancestorPeer","ancestorSource",587],["edbdPeer","edbdSource",1244],
    ["root57Peer","root57Source",594],["root23Peer","root23Source",151],
    ["point233Peer","point233Source",229],["smallPeer","smallSource",1598],
    ["framePeer","frameSource",237],["allGuardsPeer","allGuardsSource",175]
  ];
  for(const[peer,key,count]of peerBindings){
    const p=JSON.parse(F[peer]),known=p.metrics?.checks??p.counts?.checks??p.review?.checks??p.checks;
    eq("peer."+peer+".checks",known,count);
    has("peer."+peer+".exact_source_binding",F[peer],U.pin(F[key]).git_blob);
  }
  const root57=JSON.parse(F.root57Peer);eq("peer.root57.arities",root57.metrics.arities,[21,23,13]);
  const parentManifest=JSON.parse(F.parentRepro);
  has("history.parent_author_only_binding",F.parentRepro,"152");
  proofReuse.push({scope:"Prior source interfaces only",reuse:I.reuse,replayed:false});
  findings.push(
    "The current aee57 declaration retains the complete ba1a result, all 24 original callers, the same eight witnesses, and the same matchedStop.",
    "The immediate ba1a composition is reviewed here; its previously author-only composition status is not silently inherited as a peer result.",
    "The ancestor32c and earlier edbd source reviews are reused by exact complete-reproduction pins without rerunning their mathematics.",
    "Both expanded imported audits have exact whole-parent inverses, full24 applications and qualified axiom queries.",
    "All eight F guards and the SAME S16=4 condition remain on the conclusion side; no caller, selected-frame or new width premise is added.",
    "The ba1a guard adapter keeps the next reflected inlet and derives SAME S/V guards at16/17/18 from the existing actual future palindrome.",
    "S16=4 and the original carry frame force backS17=1, V16=9, backV17=0, lowV16=lowV17=1.",
    "The retained seven-row result selects Q16=12 with its exact low/reflected carries; no old row census is rerun.",
    "The existing Q17 alternative yields S17+6=Q17; the exact reviewed full16 supplier eliminates Q17=18 using the SAME adjacent guards.",
    "The ba1a conclusion retains Q17=17,S17=11,backR18=0,lowS17=0,lowV17=1.",
    "The aee57 strict room18<N is derived internally from the SAME F2=13 versus reflected F14=2,F15=10,F16=7.",
    "All five canonical M→K→J→C→B→F helpers and the complete transport fragment are literal from the independently reviewed25f source.",
    "The M step grows while K/J/C/B steps do not; the maps refer to the original canonical rows and widths.",
    "All90 explicit arguments of the three Root57 endpoints, the accepted older full10 bound and Root23 full23 are audited against their exact public signatures.",
    "The growing inverse supplies F17=1/9/10 and the correlated A/E ports; the nongrowing inverse supplies K17=13 and all after-carries.",
    "Both M17=4 and M17=13 phases are retained and give the same matched upper bound for K18.",
    "The strict growing bound gives K18≤14 without assigning the free next reflected M bit.",
    "For F17=9 or10, the exact full23 point forces backB18=0 and F18≤2.",
    "F17=10 contradicts its retained backB18=1; F17=9 contradicts its retained backF18=1 and the Foundation reflected-column equation.",
    "The surviving F17=1 branch returns all23 promised fields, including A17=8,E17=16 and both correlated M phases.",
    "The five-byte line-break correction is verified in both source and audit; the original raw artifacts remain history and no native failure is inferred.",
    "New universal affine checks cover only the local composition obligations; no old author builder, supplier census or accepted proof suite is executed.",
    "The source/import audit checks public visibility and local helper closure, but is not a Lean elaboration or kernel execution.",
    "Inherited author-only source qualifications remain unchanged outside the two explicit composition deltas.",
    "No native, host, original-intake, ref, controller, activation or actual-source mutation is performed."
  );
  return {schema:"p196-seven-four-one-independent-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",metrics:{checks:checks.length,findings:findings.length,new_actual_declarations:2,original_callers:24,new_primary_supplier_arguments:90,local_affine_implications:mathChecks.length,negated_clauses:mathChecks.reduce((n,x)=>n+x.runs.length,0),supplier_calls:apps.length,projection_records:projections.length,old_suite_replays:0,author_builder_replays:0,native:0},
    targets:{current:{source:U.pin(F.source),audit:U.pin(F.audit)},parent_delta:{source:U.pin(F.parentSource),audit:U.pin(F.parentAudit)}},
    checks,findings,sourceTypes,apps,callTypes,projections,localFacts,mathChecks,proofReuse,
    qualifications:["Independent source/API/mathematical composition review only.","Root57/Root23/233 and previous source reviews reused exactly; no supplier native admission is inferred.","The historical LF correction and author-only inherited labels are preserved."]};
}
