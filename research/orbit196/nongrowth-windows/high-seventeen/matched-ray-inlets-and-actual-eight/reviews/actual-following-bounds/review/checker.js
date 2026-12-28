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


function reviewFollowingBounds(I){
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
  function appTerms(s){
    s=closedTerms(s);
    for(let j=0;j<4;j++)s=s.replace(/\((backCarry\s+(?:columnSum\s+\w+\s+\w+|\w+)\s+(?:\w+|\([^()]+\))\s+\d+)\)/g,"$1");
    return s;
  }
  function csame(id,a,b){same(id,appTerms(a),appTerms(b));}
  function recordProjection(id,s,path,expected){
    const t=projectLets(s,path);if(expected!==undefined)csame(id,t,expected);
    projections.push({id,path,...(t.length>16000?{type_pin:U.pin(t)}:{type:t})});return t;
  }



  const reuse=[],types=[],callTypes=[],facts={};
  for(const[k,v]of Object.entries(I.files)){eq("input."+k,U.pin(v.raw),v.pin);F[k]=v.raw;}
  const n=I.endpoint,pn=I.parentEndpoint,mod=I.module,pmod=I.parentModule;
  const sig=H.signature(F.source,n),ps=H.signature(F.parentSource,pn),b=body(F.source,n),pb=body(F.parentSource,pn);
  const c=contract(sig.result),pc=contract(ps.result),bs=H.binders(sig.header,n),pbs=H.binders(ps.header,pn);
  const names24="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" ");
  eq("current.frozen_source",U.pin(F.source).git_blob,"6c701bf36de894866dd5970dc9bae8ddf8ca777e");
  eq("current.frozen_audit",U.pin(F.audit).git_blob,"02fe92c6a043056e1e4ec4891f12df4b1da3cc54");
  eq("parent.frozen_source",U.pin(F.parentSource).git_blob,"7420601dcbdbce7ef889a79ea05ecf3ad6c1086f");
  eq("parent.frozen_audit",U.pin(F.parentAudit).git_blob,"029b5492fdd951ce2c26e75c355a0ae70256d708");
  eq("current.public_inventory",publics(F.source),[n]);
  eq("current.original24",bs.length,24);eq("current.original_names",bs.map(x=>x.name),names24);
  eq("current.literal_domain",sig.binders,ps.binders);
  bs.forEach((v,j)=>same("current.caller."+v.name,v.type,pbs[j].type));
  eq("parent.base_conjunct",c.base,pc.base);
  eq("parent.outer_guards",c.outer.guards,pc.outer.guards);
  eq("parent.same_eight_witnesses",c.ex.binders,pc.ex.binders);
  for(let j=0;j<11;j++)eq("parent.witness_field."+j,c.fields[j],pc.fields[j]);
  eq("parent.inner_guards",c.inner.guards,pc.inner.guards);
  eq("parent.same_stop",c.stop.binders,pc.stop.binders);
  for(let j=0;j<7;j++)eq("parent.stop_field."+j,c.stopFields[j],pc.stopFields[j]);
  eq("parent.same_future_palindrome",c.pal.guards,pc.pal.guards);
  same("parent.clock",c.pal.guards[0],"Palindrome (orbit 196 (t+7))");
  eq("parent.complete_conjunction_grouping",X.project(c.pal.result,[1]),pc.pal.result);
  const extra=X.project(c.pal.result,[2]);
  eq("parent.whole_type_inverse",oneReplace(sig.result,c.palText,pc.palText,"parent.inverse"),ps.result);
  eq("parent.same_witness_proof_flow",span(b,"  refine ⟨hParent.1,?_⟩","  intro hPal\n"),span(pb,"  refine ⟨hParent.1,?_⟩","  intro hPal\n"));
  apps.push(application("parent.full24",b,pmod.split(".").at(-1)+"."+pn,ps,names24));
  has("parent.whole_result_retained",b,"have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩");
  eq("current.options",F.source.match(/^set_option.*$/gm),F.parentSource.match(/^set_option.*$/gm));
  eq("current.opens",F.source.match(/^open .*$/gm),F.parentSource.match(/^open .*$/gm));
  has("current.namespace",F.source,"namespace "+mod);has("current.namespace_end",F.source,"end "+mod);
  ck("current.no_holes_or_native",!/\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac)\b/.test(F.source));
  eq("current.source_query_count",(F.source.match(/^#print axioms /gm)||[]).length,1);
  has("current.source_query",F.source,"#print axioms "+n);
  const ax=forallPart(auditExamples(F.audit)[0]),pax=forallPart(auditExamples(F.parentAudit)[0]),ac=contract(ax.result),pac=contract(pax.result);
  eq("audit.one_example",auditExamples(F.audit).length,1);
  same("audit.original24",ax.binders,sig.binders);eq("audit.literal_domain",ax.binders,pax.binders);
  eq("audit.correct_parent_grouping",X.project(ac.pal.result,[1]),pac.pal.result);
  same("audit.new_result",X.project(ac.pal.result,[2]),extra);
  eq("audit.complete_type_inverse",oneReplace(ax.result,ac.palText,pac.palText,"audit.inverse"),pax.result);
  let rebuilt=F.parentAudit.split(pmod).join(mod).split(pn).join(n);
  rebuilt=oneReplace(rebuilt,pac.palText,ac.palText,"audit.reconstruction");
  eq("audit.whole_reconstruction",rebuilt,F.audit);
  same("audit.all24_applied",auditExamples(F.audit)[0].slice(ax.sig.header.length),":= by intro "+names24.join(" ")+" exact "+mod+"."+n+" "+names24.join(" "));
  eq("audit.query_count",(F.audit.match(/^#print axioms /gm)||[]).length,1);
  has("audit.qualified_query",F.audit,"#print axioms "+mod+"."+n);
  eq("imports.exact",imports(F.source),[pmod,"P196.Direct196Nongrowth.OlderHighAdjacentBounds",
    "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
  const parentPeer=JSON.parse(F.parentPeer);
  eq("reuse.parent_checks",parentPeer.metrics.checks,610);eq("reuse.parent_findings",parentPeer.metrics.findings,24);
  has("reuse.parent_exact_source",F.parentPeer,U.pin(F.parentSource).git_blob);
  has("reuse.parent_exact_audit",F.parentPeer,U.pin(F.parentAudit).git_blob);
  eq("reuse.parent_report",U.pin(F.parentReport).git_blob,"62d6d12a7b858f358fb3ef2942c8e8d3e791c4b7");
  reuse.push({scope:"Closed610/24 actual F18-three exclusion",reproduction:U.pin(F.parentPeer),report:U.pin(F.parentReport),replayed:false});
  const priv=privates(F.parentSource);eq("helpers.same_inventory",privates(F.source),priv);eq("helpers.count",priv.length,5);
  for(const name of priv)eq("helpers.literal."+name,H.block(F.source,name),H.block(F.parentSource,name));
  eq("transport.literal_canonical_setup",span(b,"  obtain ⟨z,Z","  let ff :=").trimEnd(),
    span(pb,"  obtain ⟨z,Z","  have hBa1a :=").trimEnd());
  const inv=JSON.parse(F.authorInverse);
  same("author.inverse.sourceOld",inv.palChange.sourceOld,pc.palText);
  same("author.inverse.sourceNew",inv.palChange.sourceNew,c.palText);
  same("author.inverse.auditOld",inv.palChange.auditOld,pac.palText);
  same("author.inverse.auditNew",inv.palChange.auditNew,ac.palText);
  const packet=JSON.parse(F.authorPacket),ledger=JSON.parse(F.ledger);
  eq("author.original24_ledger",ledger.original24,names24);
  eq("author.new_argument_count",ledger.totalNewArguments,21);
  eq("author.no_source_correction",packet.sourceCorrections,0);
  eq("author.no_caller_added",packet.newCallerHypotheses,[]);
  eq("author.no_guard_added",packet.newActualGuardHypotheses,[]);
  types.push({module:mod,endpoint:n,source:U.pin(F.source),audit:U.pin(F.audit),arity:24,callers:bs,
    complete_result:U.pin(sig.result),expanded_audit_result:U.pin(ax.result),new_result:extra});

  const supplierModule="P196.Direct196Nongrowth.OlderHighAdjacentBounds";
  const admission=JSON.parse(F.supplierAdmission),nativePeer=JSON.parse(F.supplierNativePeer),projection=JSON.parse(F.supplierProjection);
  function nativePin(x){return{bytes:x.bytes,sha256:x.sha256,git_blob:x.computed_git_blob};}
  eq("admission.exact_pin",U.pin(F.supplierAdmission).git_blob,"66fafd7242b6e1eae74c5fab05f1c870c7fdbf0d");
  eq("admission.independent_pin",nativePin(admission.independent_review_record),U.pin(F.supplierNativePeer));
  eq("admission.projection_pin",nativePin(admission.accepted_context_projection_record),U.pin(F.supplierProjection));
  eq("admission.status",admission.status,"ROOT_SCOPED_NATIVE_PREFIX_ADMITTED_SEVEN_FULL_ENDPOINTS");
  eq("admission.original_batch_failed",admission.original_terminal_conclusion,"failure");
  eq("admission.no_whole177_credit",admission.full_scope_exclusions.full_component_admission,false);
  eq("admission.no_failed_module_credit",admission.full_scope_exclusions.failed_or_unattempted_endpoints_admitted,0);
  for(const[label,obj]of [["root",admission],["peer",nativePeer],["projection",projection]]){
    const selected=obj.accepted_modules[supplierModule];
    eq("admission."+label+".source",nativePin(selected.source),U.pin(F.supplierSource));
    eq("admission."+label+".audit",nativePin(selected.audit),U.pin(F.supplierAudit));
    eq("admission."+label+".object",selected.object.computed_git_blob,"7e968c811e683c33ea26a4c5d7c9d07e1a401acb");
    eq("admission."+label+".arguments",selected.full_explicit_arguments,69);
  }
  reuse.push({scope:"Existing scoped native admission of exact OlderHighAdjacentBounds",source:U.pin(F.supplierSource),audit:U.pin(F.supplierAudit),
    admission:U.pin(F.supplierAdmission),independent:U.pin(F.supplierNativePeer),projection:U.pin(F.supplierProjection),
    object:"7e968c811e683c33ea26a4c5d7c9d07e1a401acb",full177_admitted:false,old_generic_reproof:false,
    original_runtime_or_binary_intake:false,new_native_credit:false});


  function sevenBranch(x){const pre=implications(x,8),ls=peelLets(pre.result),last=implications(ls.rest,1);return{guards:pre.guards,lets:ls.lets,lastGuard:last.guards[0],result:last.result};}
  const expectedGuards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=7"];
  const expectedLets=["let ff := columnSum f U","let aa := nextColumns ff U","let ee := nextColumns aa (U+1)","let dd := nextColumns ee (U+2)","let uu := nextColumns dd (U+3)","let rr := nextColumns uu (U+3)","let qq := nextColumns rr (U+3)","let ss := nextColumns qq (U+3)","let vv := nextColumns ss ((U+3)+1)"];
  const branch=sevenBranch(extra);
  eq("new_branch.same_eight_guards",branch.guards,expectedGuards);
  eq("new_branch.same_nine_aliases",branch.lets,expectedLets);
  same("new_branch.same_S16_guard",branch.lastGuard,"ss 16=4");
  same("new_branch.whole_return",branch.result,
    "columnSum k K 19+backCarry (columnSum m N) N 18≤13 ∧ ((ff 18=12 ∨ ff 18=13) → backCarry (columnSum k K) (N+1) 19=1 ∧ 6≤columnSum m N 19)");
  same("new_branch.author_ledger",extra,ledger.extra);
  eq("new_branch.actual_guard_premises",ledger.newGuardPremises,[]);
  eq("new_branch.actual_caller_premises",ledger.newCallerPremises,[]);
  eq("new_branch.older_phases_preserved",ledger.bothM18Phases,true);
  eq("new_branch.M19_reflected_free",ledger.unassignedM19ReflectedBit,"unchanged");
  const olderParent=recordProjection("path.hOlderParent",pc.pal.result,[1]);
  has("path.hOlderParent.source",b,"have hOlderParent := hExisting.1");
  const d12Parent=recordProjection("path.hD12Parent",olderParent,[1]);
  has("path.hD12Parent.source",b,"have hD12Parent := hOlderParent.1");
  const corridorParent=recordProjection("path.hCorridorParent",d12Parent,[1]);
  has("path.hCorridorParent.source",b,"have hCorridorParent := hD12Parent.1");
  const widthParent=recordProjection("path.hWidthParent",corridorParent,[1]);
  has("path.hWidthParent.source",b,"have hWidthParent := hCorridorParent.1");
  recordProjection("path.hN27",widthParent,[2],"27≤N");
  same("path.hN27.typed",typedHave(b,"hN27"),"27≤N");
  has("path.hN27.source",b,"have hN27 : 27≤N := hWidthParent.2");
  const olderBranch=sevenBranch(recordProjection("path.older_branch",olderParent,[2]));
  eq("older.same_guards",olderBranch.guards,branch.guards);
  eq("older.same_aliases",olderBranch.lets,branch.lets);
  eq("older.same_S16_guard",olderBranch.lastGuard,branch.lastGuard);
  const guardNames=["hF17","hF9","hF11One","hF12Four","hF13Five","hF14Two","hF15Ten","hF16Seven","hSFour"];
  eq("older.all_nine_guard_applications",argsAt(b,"hOlderParent.2",9),guardNames);
  const older=olderBranch.result;
  const matched=recordProjection("path.hMatched",older,[2,1,1],"columnSum m N 18=3+9*backCarry (columnSum m N) N 18");
  recordProjection("path.matched_low",older,[2,1,2],"carry (columnSum m N) 19=backCarry (columnSum m N) N 18");
  has("matched.exact_source_projection",b,"have hMatched := hOlder.2.1.1");
  const phases=recordProjection("path.both_M18_phases",older,[2,2,1],
    "((columnSum m N 18=3 ∧ carry (columnSum m N) 19=0 ∧ backCarry (columnSum m N) N 18=0) ∨ (columnSum m N 18=12 ∧ carry (columnSum m N) 19=1 ∧ backCarry (columnSum m N) N 18=1))");
  const rows=disjs(recordProjection("path.four_correlated_rows",older,[2,2,2]),4);
  const rowNames=["hThree","hTwelve","hFour","hThirteen"],values=[3,12,4,13],ports=[0,1,0,1];
  const expectedRows=[
    ["ff 18=3","columnSum j J 18=15","columnSum c C 18=10","columnSum b B 18=1","backCarry (columnSum k K) (N+1) 19=0","backCarry (columnSum c C) (N+1) 19=0","backCarry (columnSum b B) (N+1) 19=0"],
    ["ff 18=12","columnSum j J 18=16","columnSum c C 18=12","columnSum b B 18=5","backCarry (columnSum k K) (N+1) 19=1","backCarry (columnSum c C) (N+1) 19=0","backCarry (columnSum b B) (N+1) 19=1"],
    ["ff 18=4","columnSum j J 18=15","columnSum c C 18=10","columnSum b B 18=1","backCarry (columnSum k K) (N+1) 19=0","backCarry (columnSum c C) (N+1) 19=0","backCarry (columnSum b B) (N+1) 19=1"],
    ["ff 18=13","columnSum j J 18=16","columnSum c C 18=12","columnSum b B 18=6","backCarry (columnSum k K) (N+1) 19=1","backCarry (columnSum c C) (N+1) 19=1","backCarry (columnSum b B) (N+1) 19=0"]
  ];
  rows.forEach((row,j)=>{
    const fields=seq(row,7);
    fields.forEach((v,k)=>csame("older.row."+values[j]+".field."+k,v,expectedRows[j][k]));
    recordProjection("older.row."+values[j]+".F18",row,[1],expectedRows[j][0]);
    recordProjection("older.row."+values[j]+".Kback19",row,[2,2,2,2,1],expectedRows[j][4]);
  });
  same("branch.hKBack19.complete_proof",span(b,"  have hKBack19 :","  refine ⟨hKBack19,?_⟩"),
    "have hKBack19 : backCarry (columnSum k K) (N+1) 19=1 := by "+
    "rcases hOlder.2.2.2 with hThree | hTwelve | hFour | hThirteen "+
    "· have hValue := hThree.1 rcases hLarge with hTwelve | hThirteen <;> omega "+
    "· exact hTwelve.2.2.2.2.1 "+
    "· have hValue := hFour.1 rcases hLarge with hTwelve | hThirteen <;> omega "+
    "· exact hThirteen.2.2.2.2.1");


  facts.hmA=typedHave(b,"hmA");same("transport.hmA",facts.hmA,"Admissible N (columnSum m N)");
  facts.hkA=typedHave(b,"hkA");same("transport.hkA",facts.hkA,"Admissible (N+1) (columnSum k K)");
  facts.hMGrow=typedHave(b,"hMGrow");same("transport.M_growth",facts.hMGrow,"carry (columnSum m N) N=1");
  facts.hMK=typedHave(b,"hMK");
  same("transport.boundary_inclusive_map",facts.hMK,
    "∀ i, i<N+1 → nextColumns (columnSum m N) N i=(columnSum k K) i");
  facts.map19="nextColumns (columnSum m N) N 19=(columnSum k K) 19";
  facts.room19="18+1<N";
  facts.matched=matched;
  facts.matchedBound="columnSum m N 18≤3+9*backCarry (columnSum m N) N 18";
  facts.hKBack19=typedHave(b,"hKBack19");
  const upperName="growing_next_bound_of_matched_previous",lowerName="growing_matched_next_lower_of_next_back";
  const upperSig=H.signature(F.supplierSource,upperName),lowerSig=H.signature(F.supplierSource,lowerName);
  typecheck("supplier.full10",F.supplierSource,upperName,[
    ["x","Nat → Nat"],["w","Nat → Nat"],["N","Nat"],["i","Nat"],["B","Nat"],
    ["hx","Admissible N x"],["hGrow","carry x N=1"],
    ["hMap","nextColumns x N (i+1)=w (i+1)"],["hRoom","i+1<N"],
    ["hMatched","x i≤B+9*backCarry x N i"]],
    "w (i+1)+backCarry x N i≤B+10");
  typecheck("supplier.full11",F.supplierSource,lowerName,[
    ["m","Nat → Nat"],["k","Nat → Nat"],["N","Nat"],["i","Nat"],
    ["hm","Admissible N m"],["hk","Admissible (N+1) k"],["hGrow","carry m N=1"],
    ["hMap","nextColumns m N (i+1)=k (i+1)"],["hRoom","i+1<N"],
    ["hMatched","m i=3+9*backCarry m N i"],["hKBack","backCarry k (N+1) (i+1)=1"]],
    "6≤m (i+1)");
  const supplierExamples=auditExamples(F.supplierAudit);
  const selectedInterfaces=[[upperName,upperSig,0],[lowerName,lowerSig,3]];
  for(const[name,decl,index]of selectedInterfaces){
    const example=supplierExamples[index],as=H.signature(example,"",true);
    same("supplier.audit."+name+".domain",as.binders,decl.binders);
    same("supplier.audit."+name+".return",as.result,decl.result);
    const ab=H.binders(decl.header,name),full=supplierModule+"."+name;
    same("supplier.audit."+name+".fully_applied",example.slice(as.header.length),
      ":= by exact "+full+" "+ab.map(x=>x.name).join(" "));
    has("supplier.audit."+name+".axioms",F.supplierAudit,"#print axioms "+full);
    for(const[label,obj]of [["admission",admission],["native_peer",nativePeer]]){
      const iface=obj.complete_public_interfaces.find(x=>x.endpoint===full);
      ck("supplier."+label+"."+name+".exists",!!iface);
      eq("supplier."+label+"."+name+".arity",iface.explicit_arguments,ab.length);
      same("supplier."+label+"."+name+".whole_header",iface.public_header,decl.header);
      same("supplier."+label+"."+name+".whole_audit_header",iface.full_header,as.header);
      same("supplier."+label+"."+name+".full_call",iface.full_call,full+" "+ab.map(x=>x.name).join(" "));
      same("supplier."+label+"."+name+".return",iface.return_type,decl.result);
    }
  }
  const upperArgs=["(columnSum m N)","(columnSum k K)","N","18","3","hmA","hMGrow","(hMK 19 (by omega))","(by omega)","(by omega)"];
  const lowerArgs=["(columnSum m N)","(columnSum k K)","N","18","hmA","hkA","hMGrow","(hMK 19 (by omega))","(by omega)","hOlder.2.1.1","hKBack19"];
  apps.push(application("new.full10",b,"OlderHighAdjacentBounds."+upperName,upperSig,upperArgs));
  apps.push(application("new.full11",b,"OlderHighAdjacentBounds."+lowerName,lowerSig,lowerArgs));
  const upperInst=instantiate(upperSig,upperArgs),lowerInst=instantiate(lowerSig,lowerArgs);
  const upperFacts=["Nat → Nat","Nat → Nat","Nat","Nat","Nat",facts.hmA,facts.hMGrow,facts.map19,facts.room19,facts.matchedBound];
  const lowerFacts=["Nat → Nat","Nat → Nat","Nat","Nat",facts.hmA,facts.hkA,facts.hMGrow,facts.map19,facts.room19,facts.matched,facts.hKBack19];
  for(const[id,inst,args,supplied]of [["upper",upperInst,upperArgs,upperFacts],["lower",lowerInst,lowerArgs,lowerFacts]]){
    inst.requirements.forEach((req,j)=>csame("call_type."+id+".arg."+(j+1),req,supplied[j]));
    callTypes.push({id,arguments:args.map((arg,j)=>({position:j+1,argument:arg,expected_type:inst.requirements[j],supplied_type:supplied[j]})),result:inst.result});
  }
  const upperResult=X.project(branch.result,[1]);
  same("return.hK19Bound",typedHave(b,"hK19Bound"),upperResult);
  csame("return.upper_supplier",upperInst.result.replace(/3\s*\+\s*10/g,"13"),upperResult);
  const conditional=implications(X.project(branch.result,[2]),1);
  same("return.large_condition",conditional.guards[0],"ff 18=12 ∨ ff 18=13");
  csame("return.reflected_K19",X.project(conditional.result,[1]),facts.hKBack19);
  csame("return.lower_supplier",lowerInst.result,X.project(conditional.result,[2]));
  has("return.upper_pair",b,"refine ⟨hK19Bound,?_⟩\n  intro hLarge");
  has("return.lower_pair",b,"refine ⟨hKBack19,?_⟩\n  exact OlderHighAdjacentBounds."+lowerName);
  eq("new.full_arguments",upperArgs.length+lowerArgs.length,21);
  ck("new.no_M_phase_split",!span(b,"  intro hSFour","\n  exact OlderHighAdjacentBounds."+lowerName).includes("rcases hMPhase"));
  ck("new.no_M19_back_requirement",!extra.includes("backCarry (columnSum m N) N 19"));
  ck("new.no_unlisted_orbit_guard",!extra.includes("DoubleLowGuard")&&!extra.includes("SelectedFrame")&&!extra.includes("Canonical")&&!extra.includes("Admissible"));
  same("proof.final_supplier_call",b.slice(b.lastIndexOf("  exact OlderHighAdjacentBounds."+lowerName)).trim(),
    "exact OlderHighAdjacentBounds."+lowerName+" "+lowerArgs.join(" "));
  argumentsChecked.push(...apps.filter(x=>x.call.startsWith("OlderHighAdjacentBounds.")).flatMap(x=>x.arguments.map(a=>({call:x.call,...a}))));
  const ar=JSON.parse(F.authorReport);
  eq("author.scope_checks",ar.check_count,132);eq("author.scope_findings",ar.findings_count,15);
  ck("author.no_native",ar.native===0||ar.native===false);
  reuse.push({scope:"Current author structural evidence only; not used as independent proof",reproduction:U.pin(F.authorReproduction),report:U.pin(F.authorReport),executed:false});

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





  prove("derived_strict_room",["27≤n"],"18+1<n ∧ 19<n+1");
  prove("matched_equality_to_bound",["m=3+9*b"],"m≤3+9*b");
  prove("exclude_three_under_large",["f=3","f=12 ∨ f=13"],"0=1");
  prove("exclude_four_under_large",["f=4","f=12 ∨ f=13"],"0=1");
  prove("upper_constant_normalization",[],"3+10=13");
  findings.push(
    {id:"scope",result:"PASS",detail:"Only the new actual24 following-bounds composition is reviewed. Parent610/24 and existing generic69 proofs are reused without execution."},
    {id:"custody",result:"PASS",detail:"Exact selected source, audit, retained parent, author inverse and supplier records are hash-bound. Complete input and checker are saved before this execution."},
    {id:"original24",result:"PASS",detail:"Every original caller and its type remains byte-identical to the parent."},
    {id:"whole_parent",result:"PASS",detail:"The entire parent conclusion is the left conjunct of the new palindrome consequence; the complete source and audit type inverses match."},
    {id:"same_witnesses",result:"PASS",detail:"The eight original witnesses, matchedStop and all existing conclusion-side guards remain unchanged."},
    {id:"clock",result:"PASS",detail:"The palindrome is at the same orbit196(t+7); the new branch has the same eight F guards and S16=4."},
    {id:"aliases",result:"PASS",detail:"All nine forward aliases are exact and refer to the same F/A/E/D/U/R/Q/S/V rows."},
    {id:"canonical_transport",result:"PASS",detail:"Five private helpers and the complete canonical source/map/clock transport are literal parent copies."},
    {id:"strict_room",result:"PASS",detail:"The retained 27≤N gives both the hMK map domain and strict19<N, without a new public room premise."},
    {id:"matched_M18",result:"PASS",detail:"The exact older projection yields M18=3+9*backM18; equality weakens to the required full10 inequality."},
    {id:"upper_application",result:"PASS",detail:"All10 supplier arguments are exact, at i18/B3, giving K19+backM18≤13."},
    {id:"large_branch",result:"PASS",detail:"The retained four correlated rows are split completely. F18=3/4 contradict the large condition; F18=12/13 both provide Kback19=1."},
    {id:"lower_application",result:"PASS",detail:"All11 supplier arguments are exact and yield6≤M19 under the conclusion-side large condition."},
    {id:"phases",result:"PASS",detail:"Both M18=3/12 phases remain; no new value is imposed on reflectedM19."},
    {id:"audit",result:"PASS",detail:"The expanded universal audit preserves all24 callers, applies every argument and retains the fully qualified imported axiom query."},
    {id:"accepted_supplier",result:"PASS",detail:"Exact69 source/audit/object are bound to the existing scoped3-module admission. The enclosing177 batch remains failed; no whole-batch credit is claimed."},
    {id:"math",result:"PASS",detail:"Only five new consumer-level all-Nat implications are independently checked, with exact negated-clause contradiction certificates. No generic supplier reproof."},
    {id:"status",result:"SOURCE_ONLY",detail:"The new actual24 adapter is uncompiled. No native, host, binary intake, source mutation, old suite, graph or census execution occurred."}
  );
  const result={
    schema:"p196-following-bounds-independent-source-review-v1",
    status:"PASS_SOURCE_ONLY",reviewer:"verification_route",
    module:mod,endpoint:n,source:U.pin(F.source),audit:U.pin(F.audit),
    metrics:{checks:checks.length,findings:findings.length,public_endpoints:1,original_explicit_arguments:24,
      new_supplier_calls:2,new_explicit_arguments:21,application_calls:apps.length,
      projections:projections.length,new_affine_implications:mathChecks.length,
      negated_clauses:mathChecks.reduce((z,x)=>z+x.runs.length,0)},
    input_files:Object.fromEntries(Object.entries(I.files).map(([k,v])=>[k,v.pin])),
    checks,findings,types,applications:apps,application_types:callTypes,argument_ledger:argumentsChecked,
    projections,new_mathematics:mathChecks,reused_authorities:reuse,
    retained_M18_phases:phases,retained_older_rows:rows,
    source_corrections:0,native:0,host:0,binary_payload_intake:0,old_suite_replays:0,source_mutations:0
  };
  return result;
}
