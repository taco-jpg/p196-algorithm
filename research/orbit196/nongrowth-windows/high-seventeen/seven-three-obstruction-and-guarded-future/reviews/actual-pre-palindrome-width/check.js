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

function reviewWidth27FollowingCorridor(I){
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




  const sourceTypes=[],reuse=[],callTypes=[],facts={};
  for(const[k,v]of Object.entries(I.files)){eq("input."+k,U.pin(v.raw),v.pin);F[k]=v.raw;}
  const expectedPins={
    baseSource:"aee57ce7f1e21efdc7301f27b54b7d50ab3ef0eb",baseAudit:"222d1cef89a82e5571323a4ff22bf5548eb746e7",
    widthSource:"6be2d1cfc2758364a40baf5059b97b5f3c254fd3",widthAudit:"34529bb3a6dfeaea93da1e25fb1c87c117ccdd9c",
    corridorSource:"372b64019e1c651966a8a08dc903955664ae4573",corridorAudit:"9cc41af1a6cddf9b7dc2fada7184f0f69089b35b",
    widthSupplier:"5c14327833098a595570f3d39cd6afe1e8fcd83d",widthAdmission:"f75cedc1d6cebcbfc6daf2880dafc0c937a83987",
    root36Source:"18abfc10348e888d2c6883b63555e6c5304c68b9",root36Audit:"aa447277073a6500b88a797d225c4f1955a7d8bf",
    root36Peer:"28b76899c2a84ba6906576f8f7eca7a18fd13df4",basePeer:"82717cea05912fd584029a77c10a421ffea27c1f",
    baseReport:"1aa25fcff7d4744a80064eff12b61223b78829f9",framePeer:"602281089dd6e1b064fe4094ee91486f9ea1a296",
    foundation:"8a865176625283648a8a20dd2411ed77670eb0a2"
  };
  for(const[k,p]of Object.entries(expectedPins))eq("frozen_identity."+k,U.pin(F[k]).git_blob,p);
  const names24="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" ");
  const names=I.endpoints,sigs={},bodies={},contracts={},extra={};
  for(const level of ["base","width","corridor"]){
    sigs[level]=H.signature(F[level+"Source"],names[level]);
    bodies[level]=body(F[level+"Source"],names[level]);
    contracts[level]=contract(sigs[level].result);
  }
  const originalFlow=span(bodies.base,"  refine ⟨hParent.1,?_⟩","  intro hPal\n");
  const expectedOuter="r=6 → columnSum d L 5=14 → wordPrefix (columnSum c C) 5=[4,14,2,16,8]";
  const expectedInner="columnSum m N 1=11 → wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14] → columnSum f U 5=6";
  for(const level of ["width","corridor"]){
    const previous=level==="width"?"base":"width",src=F[level+"Source"],audit=F[level+"Audit"],oldAudit=F[previous+"Audit"];
    const s=sigs[level],p=sigs[previous],c=contracts[level],pc=contracts[previous],b=bodies[level];
    const bs=H.binders(s.header,names[level]),pair=X.split(c.pal.result,"∧");
    eq(level+".public_inventory",publics(src),[names[level]]);eq(level+".private_inventory",privates(src),[]);
    eq(level+".arity",bs.length,24);eq(level+".caller_names",bs.map(v=>v.name),names24);
    eq(level+".literal_domain",s.binders,p.binders);eq(level+".all_caller_types",bs,H.binders(p.header,names[previous]));
    bs.forEach((v,i)=>same(level+".original_argument."+i,v.type,H.binders(sigs.base.header,names.base)[i].type));
    eq(level+".initial_parent_conjunct",c.base,pc.base);
    eq(level+".outer_guards_literal",c.outer.guards,pc.outer.guards);same(level+".outer_guards",c.outer.guards.join("→"),expectedOuter);
    eq(level+".same_eight_witnesses",c.ex.binders,pc.ex.binders);same(level+".witness_names",c.ex.binders,"(j k m w : Nat → Nat) (J K N Q : Nat)");
    for(let j=0;j<11;j++)eq(level+".retained_witness_field."+j,c.fields[j],pc.fields[j]);
    eq(level+".inner_guards_literal",c.inner.guards,pc.inner.guards);same(level+".inner_guards",c.inner.guards.join("→"),expectedInner);
    eq(level+".same_stop",c.stop.binders,pc.stop.binders);same(level+".stop_name",c.stop.binders,"matchedStop");
    for(let j=0;j<7;j++)eq(level+".retained_stop_field."+j,c.stopFields[j],pc.stopFields[j]);
    eq(level+".same_future_palindrome",c.pal.guards,pc.pal.guards);
    same(level+".future_clock",c.pal.guards[0],"Palindrome (orbit 196 (t+7))");
    eq(level+".whole_previous_palindrome_result",X.strip(pair[0]),pc.pal.result);
    eq(level+".complete_result_inverse",oneReplace(s.result,c.palText,pc.palText,level+".inverse"),p.result);
    extra[level]=X.strip(pair[1]);
    eq(level+".literal_witness_proof_flow",span(b,"  refine ⟨hParent.1,?_⟩","  intro hPal\n"),originalFlow);
    apps.push(application(level+".parent_application",b,I.modules[previous].split(".").at(-1)+"."+names[previous],p,names24));
    eq(level+".options",src.match(/^set_option.*$/gm),F.baseSource.match(/^set_option.*$/gm));
    eq(level+".open_namespaces",src.match(/^open .*$/gm),F.baseSource.match(/^open .*$/gm));
    has(level+".namespace",src,"namespace "+I.modules[level]);has(level+".namespace_end",src,"end "+I.modules[level]);
    eq(level+".source_queries",(src.match(/^#print axioms /gm)||[]).length,1);has(level+".source_query",src,"#print axioms "+names[level]);
    ck(level+".no_holes_or_native",!/\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac)\b/.test(src));
    const ax=forallPart(auditExamples(audit)[0]),oldAx=forallPart(auditExamples(oldAudit)[0]);
    const ac=contract(ax.result),pac=contract(oldAx.result);
    eq(level+".one_full_example",auditExamples(audit).length,1);
    same(level+".audit_full24_domain",ax.binders,s.binders);eq(level+".audit_domain_literal",ax.binders,oldAx.binders);
    eq(level+".audit_parent",X.project(ac.pal.result,[1]),pac.pal.result);
    same(level+".audit_new_conclusion",X.project(ac.pal.result,[2]),extra[level]);
    eq(level+".audit_type_inverse",oneReplace(ax.result,ac.palText,pac.palText,level+".audit_inverse"),oldAx.result);
    let reconstructed=oldAudit.split(I.modules[previous]).join(I.modules[level]).split(names[previous]).join(names[level]);
    reconstructed=oneReplace(reconstructed,pac.palText,ac.palText,level+".audit_reconstruct");
    eq(level+".whole_audit_reconstruction",reconstructed,audit);
    same(level+".fully_applied_imported_example",auditExamples(audit)[0].slice(ax.sig.header.length),":= by intro "+names24.join(" ")+" exact "+I.modules[level]+"."+names[level]+" "+names24.join(" "));
    eq(level+".audit_axiom_queries",(audit.match(/^#print axioms /gm)||[]).length,1);
    has(level+".qualified_imported_query",audit,"#print axioms "+I.modules[level]+"."+names[level]);
    sourceTypes.push({scope:level,module:I.modules[level],endpoint:names[level],arity:24,domain:bs,result_pin:U.pin(s.result),new_result:extra[level],source:U.pin(src),audit:U.pin(audit),expanded_audit_result:U.pin(ax.result)});
  }
  eq("width.imports",imports(F.widthSource),[I.modules.base,"P196.Direct196Nongrowth.PrePalindromeWidth"]);
  eq("corridor.imports",imports(F.corridorSource),[I.modules.width,I.modules.root36,I.modules.frame]);
  same("width.only_new_conclusion",extra.width,"27≤N");
  const widthTail=bodies.width.slice(bodies.width.indexOf("  intro hPal\n")+"  intro hPal\n".length);
  same("width.complete_new_proof",widthTail,"refine ⟨hCut hPal,?_⟩ exact Direct196Nongrowth.PrePalindromeWidth.eight_earlier_width_twentyseven t N m hm hPal");
  const widthSig=H.signature(F.widthSupplier,names.widthSupplier),widthBinders=H.binders(widthSig.header,names.widthSupplier);
  eq("width_supplier.public",publics(F.widthSupplier).includes(names.widthSupplier),true);
  eq("width_supplier.explicit5",widthBinders.length,5);
  eq("width_supplier.names",widthBinders.map(v=>v.name),["t","N","m","hm","hpal"]);
  ["Nat","Nat","Nat → Nat","Canonical (orbit 196 (t - 8)) m N","Palindrome (orbit 196 (t + 7))"].forEach((v,j)=>same("width_supplier.type."+j,widthBinders[j].type,v));
  same("width_supplier.result",widthSig.result,"27≤N");
  apps.push(application("width.exact_full5",bodies.width,I.modules.widthSupplier+"."+names.widthSupplier,widthSig,["t","N","m","hm","hPal"]));
  same("width.hm_exact_same_M",contracts.width.fields[2],widthBinders[3].type);
  same("width.hPal_exact",contracts.width.pal.guards[0],widthBinders[4].type);
  has("width_supplier.namespace",F.widthSupplier,"namespace "+I.modules.widthSupplier);
  const adm=JSON.parse(F.widthAdmission),basePeer=JSON.parse(F.basePeer),baseReport=JSON.parse(F.baseReport),root36Peer=JSON.parse(F.root36Peer),framePeer=JSON.parse(F.framePeer);
  eq("admission.source",adm.source.git_blob,U.pin(F.widthSupplier).git_blob);
  eq("admission.decision",adm.decision,"ADMITTED_THREE_EXACT_WIDTH_AND_ROOM_THEOREMS");
  eq("admission.full5_claim",adm.claims.find(x=>x.name===I.modules.widthSupplier+"."+names.widthSupplier).arity,5);
  eq("admission.not_actual24",adm.actual24_attachment_admitted,false);
  eq("admission.public_axioms",adm.actual_axioms[I.modules.widthSupplier+"."+names.widthSupplier],["propext","Quot.sound"]);
  eq("reuse.parent_checks",basePeer.metrics.checks,990);eq("reuse.parent_findings",basePeer.metrics.findings,25);
  eq("reuse.parent_report_checks",baseReport.metrics.checks,990);eq("reuse.parent_report_findings",baseReport.metrics.findings,25);
  has("reuse.parent_exact_source",JSON.stringify(baseReport.targets),U.pin(F.baseSource).git_blob);
  eq("reuse.root36_checks",root36Peer.checks,167);eq("reuse.root36_findings",root36Peer.findings,18);
  eq("reuse.root36_arities",root36Peer.public_arities,[15,21]);
  for(const [k,name]of[["root36Source","SevenFourFollowingCorridor.lean"],["root36Audit","ImportedAudit.lean"]])
    eq("reuse.root36_exact."+k,root36Peer.files.find(x=>x.path==="source/"+name).git_blob,U.pin(F[k]).git_blob);
  eq("reuse.frame_checks",framePeer.checks,237);eq("reuse.frame_findings",framePeer.findings,12);
  has("reuse.frame_exact_source",JSON.stringify(framePeer),U.pin(F.frameSource).git_blob);
  reuse.push({scope:"prior actual parent",report:U.pin(F.baseReport),reproduction:U.pin(F.basePeer),checks:990,findings:25,replayed:false});
  reuse.push({scope:"Root36 exact full15/21 mathematics",reproduction:U.pin(F.root36Peer),checks:167,findings:18,replayed:false});
  reuse.push({scope:"same seven-step full frame",reproduction:U.pin(F.framePeer),checks:237,findings:12,replayed:false});
  reuse.push({scope:"accepted full5 theorem",admission:U.pin(F.widthAdmission),source:U.pin(F.widthSupplier),native_reexecuted:false,custody_reaudit:false});


  const c=contracts.corridor,b=bodies.corridor,guards=[
    "columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4",
    "columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=7"
  ];
  const ext=implications(extra.corridor,8),extLets=peelLets(ext.result),end=implications(extLets.rest,1),parts=seq(end.result,3);
  guards.forEach((g,i)=>same("corridor.conclusion_guard."+i,ext.guards[i],g));
  same("corridor.same_S16_guard",end.guards[0],"ss 16=4");
  const sourceLets=b.split("\n").filter(x=>/^  let (ff|aa|ee|dd|uu|rr|qq|ss|vv) :=/.test(x)).map(x=>x.trim());
  eq("corridor.same_future_aliases",sourceLets,extLets.lets);
  eq("corridor.alias_definitions",sourceLets,[
    "let ff := columnSum f U","let aa := nextColumns ff U","let ee := nextColumns aa (U+1)",
    "let dd := nextColumns ee (U+2)","let uu := nextColumns dd (U+3)","let rr := nextColumns uu (U+3)",
    "let qq := nextColumns rr (U+3)","let ss := nextColumns qq (U+3)","let vv := nextColumns ss ((U+3)+1)"
  ]);
  same("corridor.width_equality",c.fields[8],"U=N+1");
  same("corridor.SAME_M_canonical",c.fields[2],"Canonical (orbit 196 (t-8)) m N");
  const hExisting=contracts.width.pal.result;
  const hN27=recordProjection("corridor.N27",hExisting,[2],"27≤N");
  same("corridor.hN27_typed",typedHave(b,"hN27"),hN27);
  has("corridor.hN27_source",b,"have hN27 : 27≤N := hExisting.2");
  const hAee=recordProjection("corridor.hAee",hExisting,[1]);eq("corridor.aee_complete_type",hAee,contracts.base.pal.result);
  const hBa1a=recordProjection("corridor.hBa1a",hAee,[1]);
  has("corridor.hAee_source",b,"have hAee := hExisting.1");has("corridor.hBa1a_source",b,"have hBa1a := hAee.1");
  const hE665=recordProjection("corridor.hE665",hBa1a,I.paths.toE665);
  has("corridor.hE665_source",b,"have hE665 := hBa1a."+I.paths.toE665.join("."));
  const hBase=recordProjection("corridor.hBase",hE665,I.paths.base);
  has("corridor.hBase_source",b,"have hBase := hE665."+I.paths.base.join("."));
  const F8imp=implications(recordProjection("corridor.F8_implication",hBase,I.paths.F8),1);
  same("corridor.F8_guard",F8imp.guards[0],guards[0]);
  facts.hF8=recordProjection("corridor.F8_result",F8imp.result,[1],"columnSum f U 8=0");
  same("corridor.F8_typed",typedHave(b,"hF8"),facts.hF8);
  has("corridor.F8_source",b,"(hBase."+I.paths.F8.join(".")+" hF17).1");
  facts.hStopLower=recordProjection("corridor.stop_lower",c.stopFields[0],[1,1],"7≤matchedStop");
  same("corridor.stop_lower_typed",typedHave(b,"hStopLower"),facts.hStopLower);
  has("corridor.stop_lower_source",b,"have hStopLower : 7≤matchedStop := hRich.1.1");
  same("corridor.nine_interval",c.stopFields[4],"∀ i, 6≤i → i<matchedStop → columnSum f U i=9");
  same("corridor.six_prefix",c.stopFields[3],"[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5]=[18,16,13,5,17,6]");
  facts.hF6Nine=typedHave(b,"hF6Nine");same("corridor.F6_nine",facts.hF6Nine,"columnSum f U 6=9");
  has("corridor.F6_source",b,"hNine 6 (by decide) (by omega)");
  facts.hPrefix7=typedHave(b,"hPrefix7");
  same("corridor.prefix7",facts.hPrefix7,"[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5,columnSum f U 6]=[18,16,13,5,17,6,9]");
  has("corridor.prefix_append",b,"congrArg (fun xs : List Nat => xs ++ [columnSum f U 6]) hPrefixSix");
  has("corridor.prefix_rewrite",b,"[18,16,13,5,17,6,9] := by rw [hF6Nine]");
  has("corridor.prefix_trans",b,"exact hp.trans hr");
  facts.hAdmF=c.stopFields[2];same("corridor.admissible_same_F",facts.hAdmF,"Admissible U (columnSum f U)");
  const priorOneImp=implications(recordProjection("corridor.one_ports",hAee,[2]),8);
  priorOneImp.guards.forEach((v,i)=>same("corridor.one_guard."+i,v,guards[i]));
  const oneLets=peelLets(priorOneImp.result),oneCondition=implications(oneLets.rest,1);
  eq("corridor.one_aliases",oneLets.lets,extLets.lets);same("corridor.one_S16",oneCondition.guards[0],end.guards[0]);
  const oneNames=["_hRoom18","hF17One","hA17","hE17","hFL18","hFB17","hAL18","hAB17","hEL18","hEB17","_hOlder"];
  const oneExpected=["18<N","ff 17=1","aa 17=8","ee 17=16","carry ff 18=0","backCarry ff U 17=0","carry aa 18=0","backCarry aa (U+1) 17=0","carry ee 18=1","backCarry ee (U+2) 17=1"];
  const oneFields=seqL(oneCondition.result,11);
  oneNames.forEach((n,i)=>{facts[n]=oneFields[i];if(i<10)csame("corridor.one_field."+n,oneFields[i],oneExpected[i]);projections.push({id:"corridor.one_tuple."+n,index:i,type:oneFields[i]});});
  const callGuards=["hF17","hF9","hF11One","hF12Four","hF13Five","hF14Two","hF15Ten","hF16Seven","hSFour"];
  eq("corridor.one_full_guard_application",argsAt(b,"hAee.2",9),callGuards);
  same("corridor.one_obtain",span(b,"  obtain ⟨_hRoom18","  have hNo18"),"obtain ⟨"+oneNames.join(",")+"⟩ := hOne");
  const no18Imp=implications(recordProjection("corridor.no18_ports",hBa1a,[2]),8);
  no18Imp.guards.forEach((v,i)=>same("corridor.no18_guard."+i,v,guards[i]));
  const no18Lets=peelLets(no18Imp.result),no18Condition=implications(no18Lets.rest,1);
  eq("corridor.no18_aliases",no18Lets.lets,extLets.lets);same("corridor.no18_S16",no18Condition.guards[0],end.guards[0]);
  facts.hRBack18=recordProjection("corridor.R_back18",no18Condition.result,[2,2,1],"backCarry rr (U+3) 18=0");
  same("corridor.R_back18_typed",typedHave(b,"hRBack18"),facts.hRBack18);
  has("corridor.R_back18_source",b,"hNo18.2.2.1");
  eq("corridor.no18_full_guard_application",argsAt(b,"hBa1a.2",9),callGuards);
  const allImp=implications(recordProjection("corridor.edbd_ports",hBa1a,[1,1,2]),8);
  allImp.guards.slice(0,7).forEach((v,i)=>same("corridor.edbd_guard."+i,v,guards[i]));
  same("corridor.edbd_choice",allImp.guards[7],"columnSum f U 16=6 ∨ columnSum f U 16=7");
  eq("corridor.edbd_application",argsAt(b,"hBa1a.1.1.2",8),callGuards.slice(0,7).concat(["(Or.inr hF16Seven)"]));
  const allLets=peelLets(allImp.result);eq("corridor.edbd_aliases",allLets.lets,extLets.lets.slice(0,8)); ck("corridor.edbd_no_unused_V_alias",!/\bvv\b/.test(allLets.rest));
  const nextImp=implications(recordProjection("corridor.following_ports",allLets.rest,[2,2]),2);
  same("corridor.next_F16_guard",nextImp.guards[0],"ff 16=7");same("corridor.next_S16_guard",nextImp.guards[1],"ss 16=4");
  eq("corridor.next_guard_application",argsAt(b,"hAll.2.2",2),["hF16Seven","hSFour"]);
  const nextNames=["_hD17","_hU17","_hR17","hDL18","hUL18","_hRL18","hDB18","hUB18","_hQCases"];
  const nextExpected=["dd 17=9","uu 17=9","rr 17=18","carry dd 18=0","carry uu 18=0","carry rr 18=1","backCarry dd (U+3) 18=1","backCarry uu (U+3) 18=0","(qq 17=17 ∧ backCarry rr (U+3) 18=0) ∨ (qq 17=18 ∧ backCarry rr (U+3) 18=1)"];
  Object.assign(facts,tupleFields("corridor.next_tuple",nextImp.result,nextNames,nextExpected));
  same("corridor.next_obtain",span(b,"  obtain ⟨_hD17","  have hBounds"),"obtain ⟨"+nextNames.join(",")+"⟩ := hNext");
  const frameSig=H.signature(F.frameSource,names.frame),frameArgs=["ff","U","hAdmF","(by omega)","hPrefix7","hF17","hF8"];
  apps.push(application("corridor.frame_full7",b,"HighSeventeenZeroForwardGuard."+names.frame,frameSig,frameArgs));
  ck("frame.public_visible",publics(F.frameSource).includes(names.frame));
  const frameType=instantiate(frameSig,frameArgs),frameLets=peelLets(frameType.result);
  const frameAliases={N:"(U+3)",a:"aa",e:"ee",d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv"};
  eq("frame.alias_inventory",frameLets.lets.map(v=>v.match(/^let (\w+) :=/)[1]),["N","a","e","d","u","r","q","s","v"]);
  const frameExpanded=X.subst(frameLets.rest,frameAliases);
  const frameNames=["_hIter","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG","hAA","hEA","hDA","hUA","hRA","hQA","hSA","hVA","hSNG","_hVNG","_hWNG"];
  const frameExpected=["iterPairs ff U 7=((U+3)+1,ss)","carry ff U=1","carry aa (U+1)=1","carry ee (U+2)=1","carry dd (U+3)=0","carry uu (U+3)=0","carry rr (U+3)=0","carry qq (U+3)=1","Admissible (U+1) aa","Admissible (U+2) ee","Admissible (U+3) dd","Admissible (U+3) uu","Admissible (U+3) rr","Admissible (U+3) qq","Admissible ((U+3)+1) ss","Admissible ((U+3)+1) vv","carry ss ((U+3)+1)=0","carry vv ((U+3)+1)=0","carry (nextColumns vv ((U+3)+1)) ((U+3)+1)=0"];
  Object.assign(facts,tupleFields("frame.complete_tuple",frameExpanded,frameNames,frameExpected));
  same("frame.source_obtain",span(b,"  obtain ⟨_hIter","  change ss"),"obtain ⟨"+frameNames.join(",")+"⟩ := hFrame");
  for(const [j,known]of[[2,facts.hAdmF],[4,facts.hPrefix7],[5,guards[0]],[6,facts.hF8]])
    csame("frame.argument_type."+j,X.subst(frameType.requirements[j],{ff:"(columnSum f U)"}),known);
  same("frame.room_requirement",frameType.requirements[3],"9≤U");
  callTypes.push({call:"frame7",requirements:frameType.requirements,result:frameExpanded});


  function changeAt(label){
    const e=b.indexOf(" at "+label),a=b.lastIndexOf("  change ",e);
    if(e<0||a<0)throw Error("Missing change at "+label);
    return b.slice(a+"  change ".length,e).trim();
  }
  const changedGoal=span(b,"  change ss","  intro hSFour").trim().slice("change ".length).trim();
  same("corridor.change_same_complete_goal",changedGoal,extLets.rest);
  const ngSig=H.signature(F.root36Source,names.nongrowing);
  const ngArgs=["dd","uu","rr","(U+3)","18","hDA","hUA","hRA","(by omega)","hDNG","hUNG","rfl","rfl","⟨hDL18,hUL18⟩","⟨hDB18,hUB18,hRBack18⟩"];
  apps.push(application("corridor.NG_full15",b,"SevenFourFollowingCorridor."+names.nongrowing,ngSig,ngArgs));
  const ngType=instantiate(ngSig,ngArgs);
  const ngWant=["Nat → Nat","Nat → Nat","Nat → Nat","Nat","Nat",facts.hDA,facts.hUA,facts.hRA,"18<(U+3)",facts.hDNG,facts.hUNG,"nextColumns dd (U+3) 18=uu 18","nextColumns uu (U+3) 18=rr 18",facts.hDL18+" ∧ "+facts.hUL18,facts.hDB18+" ∧ "+facts.hUB18+" ∧ "+facts.hRBack18];
  ngType.requirements.forEach((v,i)=>csame("corridor.NG_argument_requirement."+i,v,ngWant[i]));
  const ngExpected=["10≤dd 18","dd 18≤12","carry dd 19=1","uu 18≤4","carry uu 19=0","rr 18≤9","uu 18+20=2*dd 18+backCarry dd (U+3) 19","rr 18=2*uu 18+backCarry uu (U+3) 19"];
  seq(ngType.result,8).forEach((v,i)=>csame("corridor.NG_supplier_field."+i,v,ngExpected[i]));
  seq(parts[0],8).forEach((v,i)=>csame("corridor.NG_public_field."+i,v,ngExpected[i]));
  csame("corridor.NG_complete_change",changeAt("hBounds"),ngType.result);
  csame("corridor.NG_complete_return",parts[0],ngType.result);
  facts.hBounds=parts[0];
  const growSig=H.signature(F.root36Source,names.growing);
  const growArgs=["ff","aa","ee","dd","U","18","hAdmF","hAA","hEA","(by decide)","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","⟨hF17One,hA17,hE17⟩","⟨hFL18,hAL18,hEL18⟩","⟨hFB17,hAB17,hEB17⟩","⟨hBounds.1,hBounds.2.1⟩"];
  apps.push(application("corridor.growing_full21",b,"SevenFourFollowingCorridor."+names.growing,growSig,growArgs));
  const growType=instantiate(growSig,growArgs);
  const growWant=["Nat → Nat","Nat → Nat","Nat → Nat","Nat → Nat","Nat","Nat","Admissible U ff",facts.hAA,facts.hEA,"0<18","18<U",facts.hFG,facts.hAG,facts.hEG,"nextColumns ff U 18=aa 18","nextColumns aa (U+1) 18=ee 18","nextColumns ee (U+2) 18=dd 18",
    facts.hF17One+" ∧ "+facts.hA17+" ∧ "+facts.hE17,
    facts.hFL18+" ∧ "+facts.hAL18+" ∧ "+facts.hEL18,
    facts.hFB17+" ∧ "+facts.hAB17+" ∧ "+facts.hEB17,
    ngExpected[0]+" ∧ "+ngExpected[1]];
  growType.requirements.forEach((v,i)=>csame("corridor.growing_argument_requirement."+i,v,growWant[i]));
  csame("corridor.growing_admissible_same_folded_F",X.subst(growType.requirements[6],{ff:"(columnSum f U)"}),facts.hAdmF);
  const growExpected=["4≤aa 18","aa 18≤6","aa 18+6=dd 18","ee 18=dd 18+2","backCarry aa (U+1) 18=0","carry aa 19=0","backCarry ee (U+2) 18=1","carry ee 19=1","carry ff 19=backCarry ff U 18","ff 18+1=aa 18+9*backCarry ff U 18","(3≤ff 18 ∧ ff 18≤5 ∧ backCarry ff U 18=0 ∧ carry ff 19=0) ∨ (12≤ff 18 ∧ ff 18≤14 ∧ backCarry ff U 18=1 ∧ carry ff 19=1)"];
  seq(growType.result,11).forEach((v,i)=>csame("corridor.growing_supplier_field."+i,v,growExpected[i]));
  seq(parts[1],11).forEach((v,i)=>csame("corridor.growing_public_field."+i,v,growExpected[i]));
  csame("corridor.growing_complete_change",changeAt("hGrowing"),growType.result);
  csame("corridor.growing_complete_return",parts[1],growType.result);
  facts.hGrowing=parts[1];
  has("corridor.preserve_whole_supplier_contracts",b,"refine ⟨hBounds,hGrowing,?_⟩");
  const growNames=["_hALower","_hAUpper","hAD","hED","_hAB","_hAL","_hEB","_hEL","hFLBack","hFBalance","hWrap"];
  Object.assign(facts,tupleFields("corridor.growing_unpack",parts[1],growNames,growExpected));
  same("corridor.growing_obtain",span(b,"  obtain ⟨_hALower","  rcases hDValues"),"obtain ⟨"+growNames.join(",")+"⟩ := hGrowingCopy");
  has("corridor.copy_growing",b,"have hGrowingCopy := hGrowing");
  const boundsNames=["hDLower","hDUpper","hDLow19","hUUpper","hULow19","hRUpper","hDUBalance","hURBalance"];
  Object.assign(facts,tupleFields("corridor.bounds_unpack",parts[0],boundsNames,ngExpected));
  same("corridor.range_cases_typed",typedHave(b,"hDValues"),"dd 18=10 ∨ dd 18=11 ∨ dd 18=12");
  has("corridor.range_lower_projection",b,"have hlo := hBounds.1");
  has("corridor.range_upper_projection",b,"have hhi := hBounds.2.1");
  has("corridor.case_dispatch",b,"rcases hDValues with hTen | hEleven | hTwelve <;>\n    rcases hWrap with hSmall | hLarge");
  const rows=disjs(parts[2],6);
  const rowExpressions=I.expected_rows.map(([f,a,e,d,lo,back])=>["ff 18="+f,"aa 18="+a,"ee 18="+e,"dd 18="+d,"carry ff 19="+lo,"backCarry ff U 18="+back]);
  rows.forEach((v,i)=>seq(v,6).forEach((w,j)=>same("corridor.correlated_row."+i+"."+I.row_columns[j],w,rowExpressions[i][j])));
  const finalLeaves=b.slice(b.indexOf("  rcases hDValues")).split("\n").filter(x=>x.trim().startsWith("· exact"));
  eq("corridor.six_explicit_leaves",finalLeaves.length,6);
  finalLeaves.forEach((v,i)=>{
    eq("corridor.leaf_six_components."+i,(v.match(/by omega/g)||[]).length,6);
    eq("corridor.leaf_or_inr_depth."+i,(v.match(/Or\.inr/g)||[]).length,i);
    eq("corridor.leaf_or_inl."+i,(v.match(/Or\.inl/g)||[]).length,i===5?0:1);
  });
  eq("corridor.both_carry_modes_per_D",I.expected_rows.map(r=>[r[3],r[4],r[5]]),[[10,0,0],[10,1,1],[11,0,0],[11,1,1],[12,0,0],[12,1,1]]);
  ck("corridor.no_added_M_phase_restriction",!/\b(?:columnSum\s+m|backCarry\s+m|carry\s+m)\b/.test(end.result));
  ck("corridor.no_added_next_S_guard",!/\bDoubleLowGuard\b/.test(end.result));
  ck("corridor.no_D12_elimination_import",!imports(F.corridorSource).some(x=>x.includes("TwelveObstruction")));
  callTypes.push({call:"Root36.full15",arguments:ngArgs,requirements:ngType.requirements,result:ngType.result,definitional_maps:[sourceLets[4],sourceLets[5]]});
  callTypes.push({call:"Root36.full21",arguments:growArgs,requirements:growType.requirements,result:growType.result,definitional_maps:sourceLets.slice(1,4)});
  const priorM=seqL(oneCondition.result,23)[22];
  same("corridor.both_prior_M_phases_retained",priorM,"(columnSum m N 17=4 ∧ carry (columnSum m N) 18=0 ∧ backCarry (columnSum m N) N 17=0) ∨ (columnSum m N 17=13 ∧ carry (columnSum m N) 18=1 ∧ backCarry (columnSum m N) N 17=1)");
  callTypes.push({call:"priorM retained",result:priorM,selected:false});


  prove("new_room_frame",["27≤N","U=N+1"],"9≤U");
  prove("new_room_NG18",["27≤N","U=N+1"],"18<U+3");
  prove("new_room_growing18",["27≤N","U=N+1"],"18<U");
  prove("same_nine_interval_at_six",["7≤cut"],"6<cut");
  prove("new_D18_range_partition",["10≤d","d≤12"],"d=10 ∨ d=11 ∨ d=12");
  const localMathRows=[];
  for(let i=0;i<I.expected_rows.length;i++){
    const [f,a,e,d,fn,fb]=I.expected_rows[i];
    const wrap=fb===0?["3≤f","f≤5","fb=0","fn=0"]:["12≤f","f≤14","fb=1","fn=1"];
    const positive=["10≤d","d≤12","a+6=d","e=d+2","fn=fb","f+1=a+9*fb","d="+d,...wrap];
    const target="f="+f+" ∧ a="+a+" ∧ e="+e+" ∧ d="+d+" ∧ fn="+fn+" ∧ fb="+fb;
    prove("new_complete_correlated_row_"+i,positive,target);
    localMathRows.push({source_case:i,D_value:d,wrap:fb,positive,target});
  }
  const relay1=JSON.parse(F.relay1),relay2=JSON.parse(F.relay2),relay3=JSON.parse(F.relay3Selected),correction=JSON.parse(F.transferCorrection);
  for(const p of relay1.pairs){
    const base=p.id==="width-source"?F.baseSource:F.baseAudit,target=p.id==="width-source"?F.widthSource:F.widthAudit;
    eq("recovery."+p.id+".base",U.pin(base).git_blob,p.base);
    eq("recovery."+p.id+".whole",p.ops.map(o=>o.text??base.slice(...o.copy)).join(""),target);
    eq("recovery."+p.id+".pin",U.pin(target),p.target);
  }
  eq("recovery.corridor_source",relay2.source.ops0to9.concat([relay3]).map(o=>o.text??F.widthSource.slice(...o.copy)).join(""),F.corridorSource);
  eq("recovery.corridor_audit",relay2.audit.ops.map(o=>o.text??F.widthAudit.slice(...o.copy)).join(""),F.corridorAudit);
  eq("recovery.corridor_source_pin",U.pin(F.corridorSource),relay2.source.target);
  eq("recovery.corridor_audit_pin",U.pin(F.corridorAudit),relay2.audit.target);
  const original=JSON.parse(F.relay3Original).text,at=correction.operation.delete_utf16_at;
  eq("recovery.message_character",original[at],")");
  eq("recovery.exact_message_normalization",original.slice(0,at)+original.slice(at+1),relay3.text);
  eq("recovery.final_op_identity",U.pin(relay3.text),correction.selected_op_pin);
  eq("recovery.no_candidate_mutation",correction.source_mutation,false);
  eq("recovery.no_native_failure",correction.native_failure,false);
  findings.push(
    "Both new declarations retain every original24 caller literally; no time, width, carry, tail or selected-frame premise is added.",
    "Each entire prior result is recovered by replacing only the new palindrome consequence with its exact parent consequence.",
    "The original eight canonical witnesses, all retained witness fields and the SAME matchedStop are preserved.",
    "The width successor applies the exact accepted full5 theorem to t,N,m,hm,hPal. Its SAME t−8 / t+7 clock requires no new actual assumption.",
    "The prior full5 admission is bound by exact source and admission bytes; its native evidence is reused, not re-executed or independently re-audited here.",
    "The corridor retains width27 and derives the frame room and both strict column18 rooms using U=N+1.",
    "The original eight seven/S4 branch conditions and the SAME S16=4 condition remain conclusion-side.",
    "The F6=9 interval fact and retained six-entry prefix yield the exact seven-entry F prefix required by the existing full7 frame.",
    "The frame supplies SAME F/A/E/D/U/R/Q/S/V maps, admissibility and clocks; all19 tuple positions are checked.",
    "The nongrowing call receives actual lower D/U bits00 and reflected D/U/R bits100 from exact parent projections.",
    "Every explicit argument of Root36 full15 and full21 is checked against the SAME local rows and widths.",
    "The growing call uses the retained F17/A17/E17=1/8/16 inlet, lower bits001 and previous reflected bits001.",
    "Both complete supplier contracts are returned; the consumer does not project away their balances or carry equalities.",
    "D18 values10/11/12 and the two F carry modes produce all six exact F/A/E/D rows in the public order.",
    "The six case implications are checked independently by exact integer affine infeasibility; no producer or old supplier mathematics is replayed.",
    "Both retained M17 phases4/13 and all six F18 cases remain present. No later D12 obstruction is imported or credited.",
    "Each expanded imported audit is reconstructed from the exact prior audit and supplies all24 arguments plus one fully qualified axiom query.",
    "All new external names are public and their source modules are imported; no inaccessible private-helper call is introduced.",
    "One extra parenthesis in the collaboration transfer was normalized only after matching the separately supplied final-op and whole-source digests. The frozen candidate is unchanged.",
    "Source-only status applies to both actual successors; this review performs no Lean compilation, native replay, host operation, ref or controller action.",
    "All old source, API and mathematical reviews are reused at their exact narrower scopes; no transitive compile credit is inferred.",
    "Complete source/audit inputs and reviewer code are preserved before execution; current output publication remains create-confirmed with Git whole-readback pending under the shared403 limit."
  );
  return{
    schema:"p196-width27-following-corridor-independent-review-v1",
    status:"PASS_SOURCE_ONLY_UNCOMPILED",
    metrics:{checks:checks.length,findings:findings.length,new_actual_declarations:2,original_callers_each:24,new_supplier_explicit_arguments:41,frame_arguments:7,parent_arguments:48,total_supplier_calls:apps.length,projection_records:projections.length,local_affine_implications:mathChecks.length,negated_clauses:mathChecks.reduce((n,x)=>n+x.runs.length,0),old_suite_replays:0,author_builder_replays:0,native:0},
    targets:{width:{source:U.pin(F.widthSource),audit:U.pin(F.widthAudit)},corridor:{source:U.pin(F.corridorSource),audit:U.pin(F.corridorAudit)}},
    checks,findings,sourceTypes,apps,callTypes,projections,localMathRows,mathChecks,reuse,
    qualifications:{source_only:true,candidate_source_corrections:0,candidate_audit_corrections:0,message_only_transfer_normalization:1,whole_native_custody_reaudit:false,old_mathematical_replay:false,root36_not_native_admitted_by_this_review:true,create_confirmed_inputs_before_execution:true,Git_GET:"PENDING_RATE_LIMIT",host:0,native:0,refs:0,activation:0}
  };
}
