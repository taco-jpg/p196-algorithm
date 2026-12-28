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
function reviewSevenFourInverse(I){
  const checks=[],findings=[],F={},mathChecks=[],scalarCertificates=[],applications=[],projections=[];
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
  function psig(s,n){let b=H.block(s,n).replace(/^private /,"");if(!b.includes(":= by"))b=b.replace(":=",":= by\n exact ");return H.signature(b,n);}
  function span(s,a,b){const x=s.indexOf(a),y=s.indexOf(b,x);if(x<0||y<x)throw Error("Missing span");return s.slice(x,y);}
  function specialized(s,i){s=X.subst(s,{i:String(i)});for(let j=0;j<3;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,op,b)=>String(op==="+"?Number(a)+Number(b):Math.max(Number(a)-Number(b),0)));return s;}





  function ors(s){const a=[];for(;;){let p;try{p=X.split(s,"∨");}catch(e){if(!String(e).includes("Missing top-level"))throw e;a.push(X.strip(s));return a;}a.push(X.strip(p[0]));s=p[1];}}
  function tupleParts(s){s=X.strip(s);if(!s.startsWith("⟨")||!s.endsWith("⟩"))throw Error("Tuple syntax");s=s.slice(1,-1);const a=[];for(;;){let p;try{p=X.split(s,",");}catch(e){if(!String(e).includes("Missing top-level"))throw e;a.push(s.trim());return a;}a.push(p[0].trim());s=p[1];}}
  function instantiate(sig,args){const name=sig.header.match(/^theorem\s+(\w+)/)[1],bs=H.binders(sig.header,name);if(bs.length!==args.length)throw Error("Instantiation arity "+name);const map=Object.fromEntries(bs.map((x,i)=>[x.name,args[i]]));return{binders:bs,requirements:bs.map(x=>X.subst(x.type,map)),result:X.subst(sig.result,map)};}
  for(const [k,v]of Object.entries(I.files)){eq("input."+k,U.pin(v.raw),v.pin);F[k]=v.raw;}
  eq("source.pin",U.pin(F.source).git_blob,"035d3d8a9a994f91c35cfea5433b5abda34e8faa");
  eq("audit.pin",U.pin(F.audit).git_blob,"55c52bd1e5f8a71972017d0ee4b9611123e522f7");
  eq("foundation.pin",U.pin(F.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  eq("helpers.pin",U.pin(F.reviewedHelpers).git_blob,"baebf67fd1ffeb4af679109341523654e4fd6817");
  const module="P196.Direct196Nongrowth.SevenFourInverseProfiles";
  eq("source.imports",imports(F.source),["P196.Foundations.LychrelDigitSums"]);
  eq("audit.imports",imports(F.audit),[module]);
  has("source.namespace",F.source,"namespace "+module);has("source.namespace.close",F.source,"end "+module);
  for(const s of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000","open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"])has("source.scope."+s,F.source,s);
  ck("source.no_placeholders",!/\b(?:sorry|admit|native_decide|unsafe|by_contra)\b|\baxiom\s/.test(F.source));
  ck("source.no_actual_orbit_declaration",!/theorem actual|Canonical\s|\borbit\s/.test(F.source));
  const primitive=["back_bit","growing_balance","nongrowing_balance","column_constraints"];
  primitive.forEach(n=>eq("literal_helper."+n,H.block(F.source,n),H.block(F.reviewedHelpers,n)));
  const scalarNames=["narrow_first_seven_bounds","narrow_second_eight_lower","narrow_eleven_nine_inverse","narrow_eight_sixteen_inverse","narrow_seven_first_inverse","narrow_b_inverse","narrow_c_inverse","narrow_j_inverse","narrow_k_inverse","narrow_cjk_ten","narrow_cjk_fourteen","narrow_m_eighteen_thirteen"];
  eq("private.inventory",privates(F.source),[...primitive,...scalarNames]);
  const names=["three_growing_seven_nine_inverse","four_nongrowing_seven_inverse","eighteen_thirteen_matched_predecessor"];
  eq("public.inventory",publics(F.source),names);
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



  const expectedBinders=[
    [["f","Nat → Nat"],["a","Nat → Nat"],["e","Nat → Nat"],["d","Nat → Nat"],["N","Nat"],["i","Nat"],["hf","Admissible N f"],["ha","Admissible (N+1) a"],["he","Admissible (N+2) e"],["hi0","0<i"],["hi","i<N"],["hFG","carry f N=1"],["hAG","carry a (N+1)=1"],["hEG","carry e (N+2)=1"],["hFA","nextColumns f N i=a i"],["hAE","nextColumns a (N+1) i=e i"],["hED","nextColumns e (N+2) i=d i"],["hPrev","f (i-1)=7 ∧ a (i-1)=8 ∧ e (i-1)=11"],["hLow","carry f i=0 ∧ carry a i=0 ∧ carry e i=1"],["hBackPrev","backCarry f N (i-1)=0 ∧ backCarry a (N+1) (i-1)=0 ∧ backCarry e (N+2) (i-1)=1"],["hD","d i=9"]],
    [["k","Nat → Nat"],["j","Nat → Nat"],["c","Nat → Nat"],["b","Nat → Nat"],["f","Nat → Nat"],["N","Nat"],["i","Nat"],["hk","Admissible N k"],["hj","Admissible N j"],["hc","Admissible N c"],["hb","Admissible N b"],["hi","i<N"],["hKNG","carry k N=0"],["hJNG","carry j N=0"],["hCNG","carry c N=0"],["hBNG","carry b N=0"],["hKJ","nextColumns k N i=j i"],["hJC","nextColumns j N i=c i"],["hCB","nextColumns c N i=b i"],["hBF","nextColumns b N i=f i"],["hLow","carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=1"],["hBack","backCarry k N i=1 ∧ backCarry j N i=0 ∧ backCarry c N i=1 ∧ backCarry b N i=1"],["hF","f i=1 ∨ f i=9 ∨ f i=10"]],
    [["m","Nat → Nat"],["k","Nat → Nat"],["N","Nat"],["i","Nat"],["hm","Admissible N m"],["hi0","0<i"],["hi","i<N"],["hMG","carry m N=1"],["hMK","nextColumns m N i=k i"],["hMPrev","m (i-1)=18"],["hMLow","carry m i=1"],["hMBackPrev","backCarry m N (i-1)=1"],["hK","k i=13"]]
  ];
  const result0="e i=16 ∧ carry e (i+1)=1 ∧ backCarry e (N+2) i=1 ∧ ((a i=8 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0) ∨ (a i=17 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1)) ∧ ((f i=1 ∧ a i=8 ∧ carry f (i+1)=0 ∧ backCarry f N i=0) ∨ (f i=9 ∧ a i=17 ∧ carry f (i+1)=0 ∧ backCarry f N i=1 ∧ backCarry f N (i+1)=1) ∨ (f i=10 ∧ a i=8 ∧ carry f (i+1)=1 ∧ backCarry f N i=1))";
  const result1="k i=13 ∧ carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=1 ∧ carry b (i+1)=1 ∧ backCarry j N (i+1)=1 ∧ backCarry c N (i+1)=1 ∧ ((f i=1 ∧ j i=6 ∧ c i=14 ∧ b i=10 ∧ backCarry k N (i+1)=0 ∧ backCarry b N (i+1)=0) ∨ (f i=9 ∧ j i=7 ∧ c i=16 ∧ b i=14 ∧ backCarry k N (i+1)=1 ∧ backCarry b N (i+1)=0) ∨ (f i=10 ∧ j i=7 ∧ c i=16 ∧ b i=14 ∧ backCarry k N (i+1)=1 ∧ backCarry b N (i+1)=1))";
  const result2="(m i=4 ∧ carry m (i+1)=0 ∧ backCarry m N i=0) ∨ (m i=13 ∧ carry m (i+1)=1 ∧ backCarry m N i=1)";
  const expectedResults=[result0,result1,result2],publicRecords=[];
  const meta=JSON.parse(F.metadata),examples=[...F.audit.matchAll(/^example\b/gm)].map(x=>x.index);
  eq("audit.example_count",examples.length,3);
  names.forEach((n,j)=>{
    const sig=H.signature(F.source,n),bs=H.binders(sig.header,n),want=expectedBinders[j];
    eq("public."+n+".arity",bs.length,[21,23,13][j]);
    eq("public."+n+".names",bs.map(x=>x.name),want.map(x=>x[0]));
    bs.forEach((x,i)=>same("public."+n+".binder."+x.name,x.type,want[i][1]));
    same("public."+n+".result",sig.result,expectedResults[j]);
    same("metadata."+n+".header",meta.publics[j].header,sig.header);
    eq("metadata."+n+".args",meta.publics[j].arguments,bs.map(x=>x.name));
    same("metadata."+n+".result",meta.publics[j].returnType,sig.result);
    const ex=F.audit.slice(examples[j],examples[j+1]??F.audit.length).split("\n#print axioms")[0].trim(),ax=H.signature(ex,"",true);
    same("audit."+n+".header",ax.header,sig.header.replace(/^theorem\s+\w+/,"example"));
    same("audit."+n+".body",ex.slice(ax.header.length),":= by exact "+module+"."+n+" "+bs.map(x=>x.name).join(" "));
    eq("audit."+n+".complete_arguments",argsAt(ex,module+"."+n,bs.length),bs.map(x=>x.name));
    has("audit."+n+".axioms",F.audit,"#print axioms "+module+"."+n);
    has("source."+n+".axioms",F.source,"#print axioms "+n);
    ck("public."+n+".no_broad_omega",!/\bomega\b/.test(body(F.source,n)));
    publicRecords.push({name:n,arity:bs.length,arguments:bs,complete_type:sig.type,return_type:sig.result});
  });

  const wantedVars=[["f","a","fn","fb"],["a","e","an","ab","abn"],["e","en","eb","ebn"],["a","an","ab","abn"],["f","a","fn","fb","fbn"],["b","f","bn","bbn"],["c","b","cn","cbn"],["j","c","jn","jbn"],["k","j","kn","kbn"],["b","c","j","kb"],["b","c","j","kb"],["m","mn","mb","mbn"]];
  const wantedTargets=[
    "7≤a ∧ a≤17","9≤e","e=16 ∧ en=1 ∧ eb=1",
    "(a=8 ∧ an=0 ∧ ab=0) ∨ (a=17 ∧ an=1 ∧ ab=1)",
    "(f=1 ∧ a=8 ∧ fn=0 ∧ fb=0) ∨ (f=9 ∧ a=17 ∧ fn=0 ∧ fb=1 ∧ fbn=1) ∨ (f=10 ∧ a=8 ∧ fn=1 ∧ fb=1)",
    "bn=1 ∧ ((f=1 ∧ b=10 ∧ bbn=0) ∨ (f=9 ∧ b=14 ∧ bbn=0) ∨ (f=10 ∧ b=14 ∧ bbn=1))",
    "cn=1 ∧ cbn=1 ∧ ((b=10 ∧ c=14) ∨ (b=14 ∧ c=16))",
    "jn=0 ∧ jbn=1 ∧ ((c=14 ∧ j=6) ∨ (c=16 ∧ j=7))",
    "k=13 ∧ kn=1 ∧ ((j=6 ∧ kbn=0) ∨ (j=7 ∧ kbn=1))",
    "c=14 ∧ j=6 ∧ kb=0","c=16 ∧ j=7 ∧ kb=1",
    "(m=4 ∧ mn=0 ∧ mb=0) ∨ (m=13 ∧ mn=1 ∧ mb=1)"
  ];
  const S={};
  scalarNames.forEach((n,j)=>{
    const sig=psig(F.source,n),bs=H.binders(sig.header,n),ns=bs.filter(x=>norm(x.type)==="Nat"),hs=bs.filter(x=>norm(x.type)!=="Nat");
    eq("scalar."+n+".variables",ns.map(x=>x.name),wantedVars[j]);
    ck("scalar."+n+".small_context",ns.length<=5);
    ck("scalar."+n+".explicit_proposition_names",hs.length>0&&hs.every(x=>x.name.startsWith("_h")));
    same("scalar."+n+".target",sig.result,wantedTargets[j]);
    const blocks=H.block(F.source,n),tail=blocks.slice(blocks.indexOf(":= by")+5).trim();
    ck("scalar."+n+".ordinary_omega_only",/^by\s+(?:have hNextBit : \w+≤1 := by omega\s+)?omega$/.test("by "+tail.replace(/^by\s*/,"")));
    S[n]={sig,vars:ns.map(x=>x.name),hypotheses:Object.fromEntries(hs.map(x=>[x.name,x.type])),positive:hs.map(x=>x.type),target:sig.result};
  });
  const cuts=[
    ["narrow_second_eight_lower","an",["_hA","_hLow"]],
    ["narrow_eleven_nine_inverse","en",["_hE","_hLow"]],
    ["narrow_eight_sixteen_inverse","an",["_hA","_hLow"]],
    ["narrow_seven_first_inverse","fn",["_hF","_hLow"]],
    ["narrow_b_inverse","bn",["_hB","_hLow"]],
    ["narrow_c_inverse","cn",["_hC","_hLow"]],
    ["narrow_j_inverse","jn",["_hBack","_hLow"]],
    ["narrow_k_inverse","kn",["_hK","_hLow"]],
    ["narrow_m_eighteen_thirteen","mn",["_hM","_hLow"]]
  ];
  eq("metadata.carry_cuts",meta.carry_cuts,cuts.map(x=>x.slice(0,2)));
  const bitBounds={};
  for(const[n,v,hs]of cuts){has("cut.source."+n,H.block(F.source,n),"have hNextBit : "+v+"≤1 := by omega");prove("new_bit_cut."+n,hs.map(x=>S[n].hypotheses[x]),v+"≤1");bitBounds[n]={variable:v,upper:1,source_hypotheses:hs};}
  prove("unbounded_first_residue",S.narrow_first_seven_bounds.positive,S.narrow_first_seven_bounds.target);
  scalarCertificates.push({name:"narrow_first_seven_bounds",kind:"Universal integer affine elimination, with nonnegative Nat variables",finite_truncation:false,variables:S.narrow_first_seven_bounds.vars,hypotheses:S.narrow_first_seven_bounds.hypotheses,target:S.narrow_first_seven_bounds.target,explanation:"The inequalities bound f-10*fn between0 and9. The equation gives a=(f-10*fn)+7+fb with0≤fb≤1; no bound on f or fn is assumed."});
  function valPoly(p,vars,env){return p.slice(0,-1).reduce((n,c,j)=>n+c*BigInt(env[vars[j]]),p[p.length-1]);}
  function evalForm(p,vars,env){if(p.op==="∧")return evalForm(p.left,vars,env)&&evalForm(p.right,vars,env);if(p.op==="∨")return evalForm(p.left,vars,env)||evalForm(p.right,vars,env);const a=valPoly(p.left,vars,env),b=valPoly(p.right,vars,env);return p.op==="="?a===b:p.op==="≤"?a<=b:a<b;}
  function literalDomain(p,v,vars){
    if(p.op==="∧"||p.op==="∨"){const a=literalDomain(p.left,v,vars),b=literalDomain(p.right,v,vars);if(p.op==="∧")return a&&b?a.filter(x=>b.includes(x)):a||b;return a&&b?[...new Set([...a,...b])].sort((x,y)=>x-y):null;}
    if(p.op!=="=")return null;const j=vars.indexOf(v),pairs=[[p.left,p.right],[p.right,p.left]];
    for(const[a,b]of pairs)if(a[j]===1n&&a.slice(0,-1).every((x,k)=>k===j||x===0n)&&a.at(-1)===0n&&b.slice(0,-1).every(x=>x===0n)&&b.at(-1)>=0n)return[Number(b.at(-1))];
    return null;
  }
  function simpleUpper(p,v,vars){
    if(p.op==="∧"||p.op==="∨"){const a=simpleUpper(p.left,v,vars),b=simpleUpper(p.right,v,vars);if(p.op==="∧")return a===null?b:b===null?a:Math.min(a,b);return a===null||b===null?null:Math.max(a,b);}
    const polys=asDNF(p,true);if(polys.length!==1)return null;const j=vars.indexOf(v),ups=[];
    for(const q of polys[0])if(q[j]<0n&&q.slice(0,-1).every((x,k)=>k===j||x<=0n))ups.push(Number(floorDiv(q.at(-1),-q[j])));
    return ups.length?Math.min(...ups):null;
  }
  for(const name of scalarNames.slice(1)){
    const s=S[name],vs=s.vars,trees=s.positive.map(x=>formula(norm(x),vs)),goal=formula(norm(s.target),vs),ranges={},boundProofs=[];
    const derived=name==="narrow_second_eight_lower"?"e":null;
    for(const v of vs){if(v===derived)continue;
      let ds=null,up=null;for(let j=0;j<trees.length;j++){const d=literalDomain(trees[j],v,vs),u=simpleUpper(trees[j],v,vs);if(d)ds=ds?ds.filter(x=>d.includes(x)):d;if(u!==null)up=up===null?u:Math.min(up,u);}
      if(bitBounds[name]?.variable===v)up=up===null?1:Math.min(up,1);
      if(ds){if(up!==null)ds=ds.filter(x=>x<=up);ranges[v]=ds;boundProofs.push({variable:v,kind:"Exact equality-disjunction projection",values:ds});}
      else {ck("domain."+name+"."+v,up!==null&&up>=0&&up<=18,{upper:up});ranges[v]=Array.from({length:up+1},(_,i)=>i);boundProofs.push({variable:v,kind:bitBounds[name]?.variable===v?"New universal carry bound":"Nat upper bound projected from complete hypotheses",lower:0,upper:up});}
    }
    let derive=null;
    if(derived){same("derived_unique."+name,s.hypotheses._hMap,"e+10*an=a+8+ab");derive={variable:"e",equation:s.hypotheses._hMap,coefficient:1,expression:"a+8+ab-10*an"};}
    const dimensions=Object.keys(ranges),retained=[];let candidates=0,rejected=0;
    function walk(j,env){if(j<dimensions.length){const v=dimensions[j];for(const x of ranges[v])walk(j+1,{...env,[v]:x});return;}
      candidates++;if(derived){env.e=env.a+8+env.ab-10*env.an;if(env.e<0){rejected++;return;}}
      if(!trees.every(t=>evalForm(t,vs,env))){rejected++;return;}
      ck("scalar_case."+name+"."+retained.length,evalForm(goal,vs,env),{assignment:env});retained.push(vs.map(v=>env[v]));
    }
    walk(0,{});
    ck("scalar_nonvacuous."+name,retained.length>0,{candidates,retained:retained.length});
    eq("scalar_partition_count."+name,candidates,Object.values(ranges).reduce((n,a)=>n*a.length,1));
    eq("scalar_partition_total."+name,candidates,rejected+retained.length);
    scalarCertificates.push({name,kind:"Exhaustive finite reduction of the full new scalar contract",variables:vs,hypotheses:s.hypotheses,target:s.target,range_justifications:boundProofs,ranges,derived_variable:derive,candidates,rejected,retained_count:retained.length,retained});
  }
  function observed(name,cols){const r=scalarCertificates.find(x=>x.name===name);return [...new Set(r.retained.map(row=>cols.map(c=>row[r.variables.indexOf(c)]).join(",")))].sort();}
  eq("F_inverse.exact_three_profiles",observed("narrow_seven_first_inverse",["f","a","fn","fb"]),["1,8,0,0","10,8,1,1","9,17,0,1"].sort());
  eq("F_inverse.free_after_bits",observed("narrow_seven_first_inverse",["f","fbn"]),["1,0","1,1","9,1","10,0","10,1"].sort());
  eq("M_inverse.exact_profiles",observed("narrow_m_eighteen_thirteen",["m","mn","mb"]),["4,0,0","13,1,1"].sort());
  eq("M_inverse.free_after_bits",observed("narrow_m_eighteen_thirteen",["m","mbn"]),["4,0","4,1","13,0","13,1"].sort());
  eq("B_inverse.all_F_rows",observed("narrow_b_inverse",["f","b","bbn"]),["1,10,0","9,14,0","10,14,1"].sort());

  function atomize(s){
    let z=s.replace(/\s+/g,"");
    for(const q of ["f","a","e","d","k","j","c","b","m"]){
      for(const [idx,suf]of [["(i+1)","n"],["(i-1)","p"],["i","0"]]){
        for(const[w,tag]of [["(N+2)","N2"],["(N+1)","N1"],["N","N"]]){
          z=z.split("backCarry"+q+w+idx).join("bk_"+q+"_"+tag+"_"+suf);
          z=z.split("nextColumns"+q+w+idx).join("out_"+q+"_"+tag+"_"+suf);
        }
        z=z.split("carry"+q+idx).join("lo_"+q+"_"+suf);
        z=z.split(q+idx).join("x_"+q+"_"+suf);
      }
      for(const [w,tag]of [["(N+2)","N2"],["(N+1)","N1"],["N","N"]])z=z.split("carry"+q+w).join("clock_"+q+"_"+tag);
    }
    return z;
  }
  function canonicalFormula(s,vs){const p=formula(atomize(s),vs);function c(t){if(t.op==="∧"||t.op==="∨")return{op:t.op,left:c(t.left),right:c(t.right)};return{op:t.op,difference:subPoly(t.left,t.right).map(x=>x.toString())};}return c(p);}
  function equivalent(id,a,b){
    if(/Admissible|Nat→|∀/.test(norm(a)+norm(b))){same(id,a,b);return;}
    const za=atomize(a),zb=atomize(b),vs=[...new Set((za+" "+zb).match(/[A-Za-z_][A-Za-z0-9_]*/g)||[])].sort();
    try{eq(id,canonicalFormula(za,vs),canonicalFormula(zb,vs));}catch(e){throw Error(id+"; "+String(e.message)+"; obtained="+za+"; required="+zb);}
  }
  function projection(t,path,id){for(const d of path)t=X.split(t,"∧")[d-1];t=X.strip(t);projections.push({id,path,type:t});return t;}
  function rewriteType(t,rewrites,E,id){let out=atomize(t);
    for(const r0 of rewrites){const r=r0.trim();if(["Nat.add_zero","Nat.zero_add","Nat.mul_zero","Nat.mul_one"].includes(r))continue;
      const e=atomize(infer(r,E,id+".rewrite")),parts=X.split(e,"="),a=X.strip(parts[0]),b=X.strip(parts[1]);
      ck(id+".rewrite_atom."+r,/^[A-Za-z_]\w*$/.test(a),{equality:e});
      out=X.subst(out,{[a]:"("+b+")"});
    }return out;
  }
  function infer(raw,E,id="infer"){
    const s=X.strip(raw).trim();
    if(/^by\b/.test(s))return infer(s.replace(/^by\s*/,""),E,id);
    if(/^exact\b/.test(s))return infer(s.replace(/^exact\s*/,""),E,id);
    const sim=s.match(/^simpa only\s*\[([\s\S]*?)\]\s+using\s+([\s\S]+)$/);
    if(sim)return rewriteType(infer(sim[2],E,id+".using"),sim[1].split(",").map(x=>x.trim()),E,id);
    if(s.startsWith("And.intro ")){const xs=argsAt(s,"And.intro",2);return "("+infer(xs[0],E,id+".left")+") ∧ ("+infer(xs[1],E,id+".right")+")";}
    if(s.startsWith("⟨"))return tupleParts(s).map((x,j)=>"("+infer(x,E,id+"."+j)+")").join(" ∧ ");
    if(s.startsWith("Or.elim ")){
      const xs=argsAt(s,"Or.elim",3),parts=X.split(infer(xs[0],E,id+".cases"),"∨"),out=[];
      for(let j=0;j<2;j++){const fun=X.strip(xs[j+1]),m=fun.match(/^fun\s+(\w+)\s*=>\s*Or\.(inl|inr)\s+([\s\S]+)$/);if(!m)throw Error("Unsupported Or.elim branch "+fun);eq(id+".or_position."+j,m[2],j?"inr":"inl");out.push(infer(m[3],{...E,[m[1]]:parts[j]},id+".branch"+j));}
      return "("+out[0]+") ∨ ("+out[1]+")";
    }
    const m=s.match(/^([A-Za-z_]\w*)((?:\.[12])*)$/);if(!m||E[m[1]]===undefined)throw Error("Unresolved proof term "+s);
    return m[2]?projection(E[m[1]],m[2].slice(1).split(".").map(Number),id+"."+s):E[m[1]];
  }

  function factBlock(b,label){
    const re=new RegExp("^  have "+label+"\\b","m"),m=re.exec(b);if(!m)throw Error("Missing fact "+label);
    const rest=b.slice(m.index),z=/\n  (?=have |rw |exact |refine |rcases |apply |· )/.exec(rest);
    return z?rest.slice(0,z.index):rest.trimEnd();
  }
  function typedFact(b,label,E){
    const t=factBlock(b,label),i=t.indexOf(":"),j=t.indexOf(":=",i);if(i<0||j<0)throw Error("Typed fact syntax "+label);
    const type=t.slice(i+1,j).trim(),proof=t.slice(j+2).trim();
    equivalent("typed."+label,infer(proof,E,"typed."+label),type);E[label]=type;return type;
  }
  function callFact(b,label,n,objectArgs,E,customArgs){
    const sig=psig(F.source,n),bs=H.binders(sig.header,n),actual=customArgs||argsAt(factBlock(b,label),n,bs.length),inst=instantiate(sig,actual);
    const objects=bs.filter(x=>["Nat","Nat→Nat"].includes(norm(x.type)));
    eq("call."+label+".objects",actual.slice(0,objects.length).map(norm),objectArgs.map(norm));
    for(let j=objects.length;j<bs.length;j++)equivalent("call."+label+".premise."+bs[j].name,infer(actual[j],E,"call."+label+"."+j),inst.requirements[j]);
    E[label]=inst.result;applications.push({fact:label,helper:n,arity:bs.length,arguments:bs.map((x,j)=>({name:x.name,type:inst.requirements[j],argument:actual[j]})),result:inst.result});return inst.result;
  }
  function mappedBalance(b,label,map,E){has("map_rewrite."+label,b,"rw ["+map+"] at "+label);E[label]=rewriteType(E[label],[map],E,"map_rewrite."+label);}
  function checkProof(id,expr,target,E){
    expr=X.strip(expr).trim();
    if(expr.startsWith("Or.inl ")){checkProof(id+".left",expr.slice(7),X.split(target,"∨")[0],E);return;}
    if(expr.startsWith("Or.inr ")){checkProof(id+".right",expr.slice(7),X.split(target,"∨")[1],E);return;}
    if(expr.startsWith("⟨")){const xs=tupleParts(expr),ys=seq(target,xs.length);xs.forEach((x,j)=>checkProof(id+"."+j,x,ys[j],E));return;}
    equivalent(id,infer(expr,E,id),target);
  }
  function publicEnvironment(j){return Object.fromEntries(expectedBinders[j]);}

  const growthBody=body(F.source,names[0]),G=publicEnvironment(0);
  const growthHaves=[...growthBody.matchAll(/^\s*have\s+(\w+)/gm)].map(x=>x[1]);
  eq("growth.local_inventory",growthHaves,["hAi","hEi","hFC","hAC","hEC","hFM","hAM","hEM","hFL","hAL","hEL","hFR","hAR","hER","hABound","hELower","hEN","hAN","hFN"]);
  same("growth.hAi",factBlock(growthBody,"hAi"),"have hAi : i<N+1 := Nat.lt_trans hi (Nat.lt_succ_self N)");
  same("growth.hEi",factBlock(growthBody,"hEi"),"have hEi : i<N+2 := Nat.lt_trans hAi (Nat.lt_succ_self (N+1))");
  G.hAi="i<N+1";G.hEi="i<N+2";
  for(const[label,q,w]of [["hFC","f","N"],["hAC","a","(N+1)"],["hEC","e","(N+2)"]])callFact(growthBody,label,"column_constraints",[q,w,"i"],G);
  for(const[label,q,w,map]of [["hFM","f","N","hFA"],["hAM","a","(N+1)","hAE"],["hEM","e","(N+2)","hED"]]){
    callFact(growthBody,label,"growing_balance",[q,w,"i"],G);mappedBalance(growthBody,label,map,G);
  }
  for(const label of ["hFL","hAL","hEL","hFR","hAR","hER"])typedFact(growthBody,label,G);
  callFact(growthBody,"hABound","narrow_first_seven_bounds",["(f i)","(a i)","(carry f (i+1))","(backCarry f N i)"],G);
  callFact(growthBody,"hELower","narrow_second_eight_lower",["(a i)","(e i)","(carry a (i+1))","(backCarry a (N+1) i)","(backCarry a (N+1) (i+1))"],G);
  callFact(growthBody,"hEN","narrow_eleven_nine_inverse",["(e i)","(carry e (i+1))","(backCarry e (N+2) i)","(backCarry e (N+2) (i+1))"],G);
  callFact(growthBody,"hAN","narrow_eight_sixteen_inverse",["(a i)","(carry a (i+1))","(backCarry a (N+1) i)","(backCarry a (N+1) (i+1))"],G);
  callFact(growthBody,"hFN","narrow_seven_first_inverse",["(f i)","(a i)","(carry f (i+1))","(backCarry f N i)","(backCarry f N (i+1))"],G);
  const growthExact=growthBody.match(/\n  exact ([\s\S]+)$/);ck("growth.final_exact_present",!!growthExact);
  checkProof("growth.complete_return",growthExact[1],result0,G);
  const olderBody=body(F.source,names[1]),O=publicEnvironment(1);
  eq("older.local_inventory",[...olderBody.matchAll(/\bhave\s+(\w+)/g)].map(x=>x[1]),["hKC","hJCol","hCC","hBC","hKM","hJM","hCM","hBM","hB","hBChoices","hC","hCChoices","hJ","hJChoices","hK","hT","hT","hT"]);
  for(const[label,q]of [["hKC","k"],["hJCol","j"],["hCC","c"],["hBC","b"]])callFact(olderBody,label,"column_constraints",[q,"N","i"],O);
  for(const[label,q,map]of [["hKM","k","hKJ"],["hJM","j","hJC"],["hCM","c","hCB"],["hBM","b","hBF"]]){
    callFact(olderBody,label,"nongrowing_balance",[q,"N","i"],O);mappedBalance(olderBody,label,map,O);
  }
  callFact(olderBody,"hB","narrow_b_inverse",["(b i)","(f i)","(carry b (i+1))","(backCarry b N (i+1))"],O);
  const bChoices=factBlock(olderBody,"hBChoices");
  same("older.B_choices_complete_code",bChoices,"have hBChoices : b i=10 ∨ b i=14 := by\n rcases hB.2 with h | h | h\n · exact Or.inl h.2.1\n · exact Or.inr h.2.1\n · exact Or.inr h.2.1");
  O.hBChoices="b i=10 ∨ b i=14";
  const bRows=ors(projection(O.hB,[2],"older.hB.rows"));
  eq("older.B_choice_count",bRows.length,3);
  bRows.forEach((t,j)=>checkProof("older.B_choice."+j,(j?"Or.inr":"Or.inl")+" h.2.1",O.hBChoices,{...O,h:t}));
  callFact(olderBody,"hC","narrow_c_inverse",["(c i)","(b i)","(carry c (i+1))","(backCarry c N (i+1))"],O);
  typedFact(olderBody,"hCChoices",O);
  callFact(olderBody,"hJ","narrow_j_inverse",["(j i)","(c i)","(carry j (i+1))","(backCarry j N (i+1))"],O);
  typedFact(olderBody,"hJChoices",O);
  callFact(olderBody,"hK","narrow_k_inverse",["(k i)","(j i)","(carry k (i+1))","(backCarry k N (i+1))"],O);

  const refine=olderBody.match(/\n  refine (⟨[^\n]+⟩)/);ck("older.return_prefix_present",!!refine);
  const pref=tupleParts(refine[1]),wantPrefix=seq(result1,8);eq("older.return_prefix_count",pref.length,8);eq("older.return_last_goal",pref[7],"?_");
  pref.slice(0,7).forEach((x,j)=>checkProof("older.common_return."+j,x,wantPrefix[j],O));
  const caseStart=olderBody.indexOf("  rcases hB.2 with hOne | hNine | hTen");ck("older.case_split_present",caseStart>=0);
  const arms=olderBody.slice(caseStart).split(/\n  · /).slice(1);eq("older.case_count",arms.length,3);
  const armNames=["hOne","hNine","hTen"];
  arms.forEach((arm,j)=>{
    const E={...O,[armNames[j]]:bRows[j]},n=j?"narrow_cjk_fourteen":"narrow_cjk_ten";
    callFact("  "+arm,"hT",n,["(b i)","(c i)","(j i)","(backCarry k N (i+1))"],E);
    const ex=arm.match(/\n    exact ([\s\S]+)$/);ck("older.case_exact."+j,!!ex);
    checkProof("older.correlated_return."+j,ex[1],wantPrefix[7],E);
  });
  const matchedBody=body(F.source,names[2]),M=publicEnvironment(2);
  eq("matched.local_inventory",[...matchedBody.matchAll(/\bhave\s+(\w+)/g)].map(x=>x[1]),["hMC","hMM"]);
  callFact(matchedBody,"hMC","column_constraints",["m","N","i"],M);
  callFact(matchedBody,"hMM","growing_balance",["m","N","i"],M);mappedBalance(matchedBody,"hMM","hMK",M);
  has("matched.apply_same_private",matchedBody,"apply narrow_m_eighteen_thirteen");
  const partial=argsAt(matchedBody,"narrow_m_eighteen_thirteen",7),goals=matchedBody.split(/\n  · /).slice(1);
  eq("matched.remaining_goals",goals.length,3);
  const completeArgs=[...partial,...goals.map(x=>"(by "+x.trim()+")")];
  callFact(matchedBody,"hMatchedResult","narrow_m_eighteen_thirteen",["(m i)","(carry m (i+1))","(backCarry m N i)","(backCarry m N (i+1))"],M,completeArgs);
  equivalent("matched.complete_return",M.hMatchedResult,result2);
  const foundationNames=["carry_bounded","next_column_overflow_interior","next_column_no_overflow","column_equation","back_column_equation","output_bounded"];
  foundationNames.forEach(n=>ck("Foundation.public."+n,new RegExp("(?:theorem|lemma)\\s+"+n+"\\b").test(F.foundation),{source:"8a865176625283648a8a20dd2411ed77670eb0a2",name:n}));
  eq("metadata.source",meta.source,U.pin(F.source));eq("metadata.audit",meta.audit,U.pin(F.audit));
  eq("metadata.helper_origin",meta.helper_origin,{source:"baebf67fd1ffeb4af679109341523654e4fd6817",names:primitive,mode:"literal_reuse"});
  ck("metadata.no_global_claim",meta.global_claim===false&&meta.native_calls===0);
  const peer=JSON.parse(F.helpersPeer);eq("reused535.checks",peer.metrics.checks,535);eq("reused535.findings",peer.metrics.findings,18);
  eq("reused535.pin",U.pin(F.helpersPeer).git_blob,"a3a8e1618604450b13f3cfa81c2f518621c96c16");
  findings.push(
    {id:"scope",text:"Three new Foundation-only public declarations with21,23,13 explicit arguments are reviewed, with no actual196 reachability assertion."},
    {id:"identity",text:"Selected035d source and55c52 audit remain unchanged and are bound by exact whole-file identities."},
    {id:"imports",text:"The sole source import is the exact established Foundations.LychrelDigitSums module; no unresolved Foundation alias or external private helper is used."},
    {id:"helpers",text:"The four private arithmetic/column helpers are literal baeb bodies and reuse the exact535+18 authority without re-executing it."},
    {id:"scalar_scope",text:"All twelve new scalar contracts contain at most five Nat variables and explicit proposition arguments. No helper conclusion is silently treated as a public premise."},
    {id:"carry_cuts",text:"All nine explicit next-carry upper bounds are proved independently from the exact preceding inequalities and match their source occurrences."},
    {id:"unbounded_first",text:"The first scalar lemma is verified for unbounded natural f and fn by integer affine elimination; no finite truncation is used."},
    {id:"finite_completeness",text:"Every other scalar implication is checked by a complete finite reduction. Every range is justified by an explicit hypothesis, exact equality-disjunction projection, or the newly proved carry bound."},
    {id:"derived_e",text:"The second scalar's e is uniquely solved from its coefficient-one map equation after enumerating the bounded other variables; negative derived values are correctly rejected as non-Nat."},
    {id:"growth_frame",text:"The first public theorem retains the SAME growing F/A/E maps, previous7/8/11 row, lower001, previous reflected001 and current D9."},
    {id:"growth_room",text:"Strict i<N and positive i are retained. The wider A/E interior inequalities follow from successive Nat bounds, without strengthening the caller."},
    {id:"E_inverse",text:"The exact column balances force E16, outgoing E carry1 and current E reflected1."},
    {id:"A_inverse",text:"The correlated A alternatives are8 with outgoing/current reflected00 and17 with11."},
    {id:"F_inverse",text:"The complete F alternatives are1,9,10 with their correlated A and low/reflected ports."},
    {id:"F_boundary",text:"F9 requires the actual next reflected F carry1. The other F branches retain both locally allowed next reflected values."},
    {id:"NG_frame",text:"The second public theorem retains four SAME nongrowing maps with lower0111 and current reflected1011."},
    {id:"NG_inverse",text:"Back-substitution B→C→J→K forces K13 and the exact J/C/B rows6/14/10 or7/16/14, with all output lower/reflected carries returned."},
    {id:"correlation",text:"The F1/F9/F10 alternatives preserve their own K/B next reflected bits; no independent cross-product replaces the three correlated rows."},
    {id:"matched_frame",text:"The third public theorem uses a genuine prior M18 growing column, current low1, prior reflected1 and SAME K13 output."},
    {id:"matched_result",text:"The exact alternatives M4 with next low/current reflected00 andM13 with11 are returned. Next reflected M remains free in both scalar alternatives."},
    {id:"public_trace",text:"Every helper application, projected bound, simpa rewrite, Or.elim branch and final tuple is checked against its exact instantiated type."},
    {id:"audit",text:"All three imported examples reproduce the full public statements and explicitly apply all57 arguments with qualified names; all three axiom-print commands are present."},
    {id:"method",text:"The author builder/checker, old suites and exploration DATA are not executed. Only the newly stated scalar and application obligations are evaluated."},
    {id:"qualification",text:"PASS_SOURCE_ONLY_UNCOMPILED. This review makes no native, kernel, runtime-object, global classification or actual-orbit occurrence claim."}
  );
  return{schema:"p196-independent-seven-four-inverse-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"verification_route",metrics:{checks:checks.length,findings:findings.length,publics:3,arities:[21,23,13],explicit_arguments:57,private_new_scalars:12,universal_affine_implications:mathChecks.length,negated_clauses:mathChecks.reduce((n,x)=>n+x.runs.length,0),finite_scalar_certificates:scalarCertificates.filter(x=>x.retained).length,finite_candidates:scalarCertificates.reduce((n,x)=>n+(x.candidates||0),0),retained_scalar_cases:scalarCertificates.reduce((n,x)=>n+(x.retained_count||0),0),helper_applications:applications.length,projection_records:projections.length,source_corrections:0,audit_corrections:0,native:0},target:{source:U.pin(F.source),audit:U.pin(F.audit)},publics:publicRecords,scalar_certificates:scalarCertificates,linear_certificates:mathChecks,applications,projections,checks,findings,reuse:I.reuse,qualifications:I.qualifications,exclusions:I.exclusions};
}
