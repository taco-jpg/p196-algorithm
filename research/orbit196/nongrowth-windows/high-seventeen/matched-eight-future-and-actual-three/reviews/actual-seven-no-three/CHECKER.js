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

function reviewSevenThreeActualExclusion(I){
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
  eq("current.frozen_source",U.pin(F.source).git_blob,I.source);
  eq("current.frozen_audit",U.pin(F.audit).git_blob,I.audit);
  eq("parent.frozen_source",U.pin(F.parentSource).git_blob,"f0aa53e370dfc158a1bc1a8cd458a551c6813ebe");
  eq("parent.frozen_audit",U.pin(F.parentAudit).git_blob,"95b050d7c62dd159b70dfae7ad92811297029e0d");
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
  eq("parent.correct_complete_conjunction_grouping",X.project(c.pal.result,[1]),pc.pal.result);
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
  eq("audit.query_count",(F.audit.match(/^#print axioms /gm)||[]).length,1);has("audit.qualified_query",F.audit,"#print axioms "+mod+"."+n);
  const parentPeer=JSON.parse(F.parentPeer);
  eq("reuse.parent_checks",parentPeer.metrics.checks,1076);eq("reuse.parent_findings",parentPeer.metrics.findings,24);
  has("reuse.parent_exact_source",F.parentPeer,U.pin(F.parentSource).git_blob);
  has("reuse.parent_exact_audit",F.parentPeer,U.pin(F.parentAudit).git_blob);
  reuse.push({scope:"Closed 1076/24 actual D12 and older-corridor review",reproduction:U.pin(F.parentPeer),replayed:false});
  for(const[id,count,groups,arities]of [["upstream",245,18,[10,23,21]],["downstream",121,16,[32]]]){
    const peer=JSON.parse(F[id+"Peer"]),source=F[id+"Source"],names=publics(source);
    eq("reuse."+id+".checks",peer.checks,count);eq("reuse."+id+".findings",peer.findings,groups);
    eq("reuse."+id+".source",peer.source,U.pin(source));eq("reuse."+id+".audit",peer.audit,U.pin(F[id+"Audit"]));
    eq("reuse."+id+".public_arities",names.map(name=>H.binders(H.signature(source,name).header,name).length),arities);
    reuse.push({scope:id+" exact public APIs",source:U.pin(source),audit:U.pin(F[id+"Audit"]),reproduction:U.pin(F[id+"Peer"]),checks:count,findings:groups,arities,replayed:false,native_credit_added:false});
  }
  types.push({module:mod,endpoint:n,source:U.pin(F.source),audit:U.pin(F.audit),arity:24,callers:bs,complete_result:U.pin(sig.result),expanded_audit_result:U.pin(ax.result),new_result:extra});

  eq("imports.exact",imports(F.source),[
    I.parentModule,"P196.Direct196Nongrowth.SevenThreeForwardObstruction",
    "P196.Direct196Nongrowth.TenTenFutureGuardObstruction",
    "P196.Direct196Nongrowth.HighSeventeenZeroActualGuard",
    "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
  const priv=privates(F.parentSource);eq("helpers.same_inventory",privates(F.source),priv);
  eq("helpers.five",priv.length,5);
  for(const name of priv)eq("helpers.literal."+name,H.block(F.source,name),H.block(F.parentSource,name));
  const oldD12Body=body(F.d12Source,"actual196_older_third_seventeen_one_five_two_seven_no_twelve");
  eq("transport.literal_prior_canonical_setup",
    span(b,"  obtain ⟨z,Z","  have hBa1a :=").trimEnd(),
    span(pb,"  obtain ⟨z,Z","  let ff :=").trimEnd());
  eq("transport.literal_prior_frame_setup",
    span(b,"  have hBa1a :=","  change ss 16=4").trimEnd(),
    span(oldD12Body,"  have hBa1a :=","  obtain ⟨z,Z").trimEnd());
  eq("transport.literal_Q17_ports",span(b,"  have hQPorts","  have hGuards"),span(oldD12Body,"  have hQPorts","  have hSL18"));
  eq("transport.literal_all_guards",span(b,"  have hGuards","  have hExcluded"),span(oldD12Body,"  have hGuards","  have hExcluded"));
  const hist=JSON.parse(F.authorHistory);
  eq("history.current_source",hist.current.source.git_blob,I.source);eq("history.current_audit",hist.current.audit.git_blob,I.audit);
  eq("history.exact_two_source_bytes",U.pin(F.source).bytes-hist.original.source.bytes,2);
  eq("history.exact_two_audit_bytes",U.pin(F.audit).bytes-hist.original.audit.bytes,2);
  function insertionInverse(current,original,id){
    let s=current,edits=[];
    for(const expected of ["(",")"]){
      let p=0;while(p<s.length&&p<original.length&&s[p]===original[p])p++;
      eq(id+".inserted_char."+edits.length,s[p],expected);
      edits.push({offset:p,removed:s[p]});s=s.slice(0,p)+s.slice(p+1);
    }
    eq(id+".whole_inverse",s,original);return edits;
  }
  const sourceEdits=insertionInverse(F.source,F.sourceR0,"history.source");
  const auditEdits=insertionInverse(F.audit,F.auditR0,"history.audit");
  eq("history.source_original_pin",U.pin(F.sourceR0),{bytes:hist.original.source.bytes,sha256:hist.original.source.sha256,git_blob:hist.original.source.git_blob});
  eq("history.audit_original_pin",U.pin(F.auditR0),{bytes:hist.original.audit.bytes,sha256:hist.original.audit.sha256,git_blob:hist.original.audit.git_blob});
  eq("history.proof_unchanged",body(F.sourceR0,n),b);
  eq("history.original_domain_unchanged",H.signature(F.sourceR0,n).binders,sig.binders);
  eq("history.no_native_failure",hist.nativeFailure,false);
  const diag=JSON.parse(F.diagnostic);eq("history.no_original_pass",diag.credit,"NO_PASS");
  has("history.parent_grouping_failure",diag.error,"whole-parent-conclusion");

  const guardNames=["hF17","hF9","hF11One","hF12Four","hF13Five","hF14Two","hF15Ten","hF16Seven"];
  const guardTypes=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4",
    "columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=7"];
  const branchImps=implications(extra,8),branchLets=peelLets(branchImps.result),branch=implications(branchLets.rest,1);
  branchImps.guards.forEach((t,j)=>same("branch.same_guard."+j,t,guardTypes[j]));
  const aliases=["let ff := columnSum f U","let aa := nextColumns ff U","let ee := nextColumns aa (U+1)",
    "let dd := nextColumns ee (U+2)","let uu := nextColumns dd (U+3)","let rr := nextColumns uu (U+3)",
    "let qq := nextColumns rr (U+3)","let ss := nextColumns qq (U+3)","let vv := nextColumns ss ((U+3)+1)"];
  eq("branch.exact_nine_aliases",branchLets.lets,aliases);
  aliases.forEach((t,j)=>has("branch.proof_alias."+j,b,t));
  same("branch.S16_only",branch.guards[0],"ss 16=4");
  const branchEnd=seq(branch.result,2);
  same("branch.exclusion",branchEnd[0],"ff 18≠3");
  const finalRows=disjs(branchEnd[1],3),finalData=[[12,4,12,10,1,1],[4,5,13,11,0,0],[13,5,13,11,1,1]];
  finalRows.forEach((row,j)=>{
    const [fv,av,ev,dv,fl,fb]=finalData[j];
    same("branch.final_row."+j,row,"ff 18="+fv+" ∧ aa 18="+av+" ∧ ee 18="+ev+" ∧ dd 18="+dv+
      " ∧ carry ff 19="+fl+" ∧ backCarry ff U 18="+fb);
  });
  facts.hAdmF=c.stopFields[2];same("parent.admissible_same_F",facts.hAdmF,"Admissible U (columnSum f U)");
  facts.hPrefix7=typedHave(b,"hPrefix7");
  same("parent.exact_prefix7",facts.hPrefix7,
    "[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5,columnSum f U 6]=[18,16,13,5,17,6,9]");
  const d12Parent=recordProjection("existing.D12",pc.pal.result,[1]),
    corridorParent=recordProjection("existing.corridor",d12Parent,[1]),
    widthParent=recordProjection("existing.width",corridorParent,[1]),
    aeeParent=recordProjection("existing.aee",widthParent,[1]),
    ba1aParent=recordProjection("existing.ba1a",aeeParent,[1]);
  facts.hN27=recordProjection("existing.N27",widthParent,[2],"27≤N");
  const e665Parent=recordProjection("existing.e665",ba1aParent,Array(10).fill(1)),
    baseParent=recordProjection("existing.base",e665Parent,[1,1,1]),
    f17Consequence=recordProjection("existing.high17_F8",baseParent,Array(30).fill(1).concat(2));
  const f17imp=implications(f17Consequence,1);
  same("existing.F8_guard",f17imp.guards[0],guardTypes[0]);
  facts.hF8=recordProjection("existing.F8_zero",f17imp.result,[1],"columnSum f U 8=0");
  same("existing.F8_typed",typedHave(b,"hF8"),facts.hF8);
  const stackNeedles=[
    "have hD12Parent := hExisting.1","have hCorridorParent := hD12Parent.1",
    "have hWidthParent := hCorridorParent.1","have hN27 : 27≤N := hWidthParent.2",
    "have hAee := hWidthParent.1","have hBa1a := hAee.1",
    "have hE665 := hBa1a.1.1.1.1.1.1.1.1.1.1","have hBase := hE665.1.1.1"];
  stackNeedles.forEach((v,j)=>has("existing.exact_projection_source."+j,b,v));
  function sevenBranch(id,type){
    const z=implications(type,8),l=peelLets(z.result),g=implications(l.rest,1);
    z.guards.forEach((t,j)=>same(id+".guard."+j,t,guardTypes[j]));
    same(id+".S16",g.guards[0],"ss 16=4");
    l.lets.forEach((t,j)=>same(id+".alias."+j,t,aliases[j]));
    return g.result;
  }
  const olderResult=sevenBranch("older",recordProjection("existing.older_new",pc.pal.result,[2]));
  const noTwelveResult=sevenBranch("noTwelve",recordProjection("existing.noTwelve_new",d12Parent,[2]));
  const corridorResult=sevenBranch("corridor",recordProjection("existing.corridor_new",corridorParent,[2]));
  const no18Result=sevenBranch("no18",recordProjection("existing.no18_new",ba1aParent,[2]));
  const inverse=recordProjection("older.inverse",olderResult,[1]);
  const inverseNames=["_hK18","_hJ18","_hC18","_hB18","hKL19","hJL19","hCL19","hBL19","_hJBackEq","hJB19","_hCEq","_hBEq","_hFEq"];
  const invFacts=tupleFields("older.inverse_fields",inverse,inverseNames);
  Object.assign(facts,invFacts);
  const inverseExpected={
    hKL19:"carry (columnSum k K) 19=0",hJL19:"carry (columnSum j J) 19=1",
    hCL19:"carry (columnSum c C) 19=1",hBL19:"carry (columnSum b B) 19=0",
    hJB19:"backCarry (columnSum j J) (N+1) 19=0"};
  for(const [k,v]of Object.entries(inverseExpected))csame("older.port."+k,facts[k],v);
  facts.M18Offset=recordProjection("older.M18Offset",olderResult,[2,1,1],
    "columnSum m N 18=3+9*backCarry (columnSum m N) N 18");
  facts.M19Carry=recordProjection("older.M19Carry",olderResult,[2,1,2],
    "carry (columnSum m N) 19=backCarry (columnSum m N) N 18");
  facts.M18Phases=recordProjection("older.M18Phases",olderResult,[2,2,1]);
  same("older.both_M18_phases",facts.M18Phases,
    "(columnSum m N 18=3 ∧ carry (columnSum m N) 19=0 ∧ backCarry (columnSum m N) N 18=0) ∨ "+
    "(columnSum m N 18=12 ∧ carry (columnSum m N) 19=1 ∧ backCarry (columnSum m N) N 18=1)");
  const olderRows=disjs(recordProjection("older.four_rows",olderResult,[2,2,2]),4);
  const futureRows=disjs(recordProjection("noTwelve.four_rows",noTwelveResult,[2,2,2]),4);
  const growingResult=recordProjection("corridor.growing",corridorResult,[2,1]);
  const growNames=["_hALower","_hAUpper","_hAD","_hED","hAB18","hAL19","hEB18","hEL19","_hFCarry","_hFBalance","_hFChoices"];
  Object.assign(facts,tupleFields("corridor.growing_fields",growingResult,growNames));
  for(const [k,v]of Object.entries({hAB18:"backCarry aa (U+1) 18=0",hAL19:"carry aa 19=0",
    hEB18:"backCarry ee (U+2) 18=1",hEL19:"carry ee 19=1"}))same("corridor.actual_port."+k,facts[k],v);
  Object.assign(facts,tupleFields("no18.fields",no18Result,["hQ17","hS17","hRBack18","_hSL17","_hVL17"],
    ["qq 17=17","ss 17=11","backCarry rr (U+3) 18=0","carry ss 17=0","carry vv 17=1"]));
  const allType=recordProjection("existing.edbd",ba1aParent,[1,1,2]);
  const ai=implications(allType,8),al=peelLets(ai.result);
  ai.guards.slice(0,7).forEach((t,j)=>same("edbd.common_guard."+j,t,guardTypes[j]));
  same("edbd.six_or_seven",ai.guards[7],"columnSum f U 16=6 ∨ columnSum f U 16=7");
  const nextType=recordProjection("edbd.seven_next",al.rest,[2,2]),ni=implications(nextType,2);
  same("edbd.seven_only",ni.guards[0],"ff 16=7");csame("edbd.seven_alias_same",X.subst(ni.guards[0],{ff:"(columnSum f U)"}),guardTypes[7]);same("edbd.S16",ni.guards[1],"ss 16=4");
  const nextNames=["_hD17","_hU17","_hR17","hDL18","hUL18","hRL18","hDB18","hUB18","_hQCases"];
  Object.assign(facts,tupleFields("edbd.next_fields",ni.result,nextNames,
    ["dd 17=9","uu 17=9","rr 17=18","carry dd 18=0","carry uu 18=0","carry rr 18=1",
      "backCarry dd (U+3) 18=1","backCarry uu (U+3) 18=0","(qq 17=17 ∧ backCarry rr (U+3) 18=0) ∨ (qq 17=18 ∧ backCarry rr (U+3) 18=1)"]));

  const canonicalExpected={
    hmA:"Admissible N (columnSum m N)",hkA:"Admissible (N+1) (columnSum k K)",
    hjA:"Admissible (N+1) (columnSum j J)",hcA:"Admissible (N+1) (columnSum c C)",hbA:"Admissible (N+1) (columnSum b B)",
    hMGrow:"carry (columnSum m N) N=1",
    hKNG:"carry (columnSum k K) (N+1)=0",hJNG:"carry (columnSum j J) (N+1)=0",
    hCNG:"carry (columnSum c C) (N+1)=0",hBNG:"carry (columnSum b B) (N+1)=0",
    hMK:"∀ i, i<N+1 → nextColumns (columnSum m N) N i=(columnSum k K) i",
    hKJ:"∀ i, i<N+1 → nextColumns (columnSum k K) (N+1) i=(columnSum j J) i",
    hJC:"∀ i, i<N+1 → nextColumns (columnSum j J) (N+1) i=(columnSum c C) i",
    hCB:"∀ i, i<N+1 → nextColumns (columnSum c C) (N+1) i=(columnSum b B) i",
    hBF:"∀ i, i<N+1 → nextColumns (columnSum b B) (N+1) i=(columnSum f U) i"};
  for(const [id,t]of Object.entries(canonicalExpected)){
    facts[id]=typedHave(b,id);same("canonical.reused_fact."+id,facts[id],t);
  }
  const frameName="high_seventeen_zero_full_frame",frameSig=H.signature(F.frameSource,frameName),
    frameArgs=["ff","U","hAdmF","(by omega)","hPrefix7","hF17","hF8"];
  apps.push(application("frame.full7",b,"HighSeventeenZeroForwardGuard."+frameName,frameSig,frameArgs));
  const frameType=instantiate(frameSig,frameArgs),frameLets=peelLets(frameType.result);
  const frameExpanded=X.subst(frameLets.rest,{N:"(U+3)",a:"aa",e:"ee",d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv"});
  const frameNames=["_hIter","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG","hAA","hEA","hDA","hUA","hRA","hQA","hSA","hVA","hSNG","_hVNG","_hWNG"];
  const frameExpected=["iterPairs ff U 7=((U+3)+1,ss)","carry ff U=1","carry aa (U+1)=1","carry ee (U+2)=1",
    "carry dd (U+3)=0","carry uu (U+3)=0","carry rr (U+3)=0","carry qq (U+3)=1",
    "Admissible (U+1) aa","Admissible (U+2) ee","Admissible (U+3) dd","Admissible (U+3) uu",
    "Admissible (U+3) rr","Admissible (U+3) qq","Admissible ((U+3)+1) ss","Admissible ((U+3)+1) vv",
    "carry ss ((U+3)+1)=0","carry vv ((U+3)+1)=0","carry (nextColumns vv ((U+3)+1)) ((U+3)+1)=0"];
  Object.assign(facts,tupleFields("frame.fields",frameExpanded,frameNames,frameExpected));
  same("frame.obtain_same19",span(b,"  obtain ⟨_hIter","  change ss 16=4"),"obtain ⟨"+frameNames.join(",")+"⟩ := hFrame");
  same("frame.required_room",frameType.requirements[3],"9≤U");
  csame("frame.required_prefix",X.subst(frameType.requirements[4],{ff:"(columnSum f U)"}),facts.hPrefix7);
  same("frame.required_admissibility",X.subst(frameType.requirements[2],{ff:"(columnSum f U)"}),facts.hAdmF);
  callTypes.push({call:"frame7",requirements:frameType.requirements,result:frameExpanded,reused_math:true});

  const guardName="actual_high_seventeen_zero_all_guards",guardSig=H.signature(F.allGuardsSource,guardName);
  const guardArgs=["t","U","f","(by omega)","hf","(by omega)","hPrefix7"];
  apps.push(application("allguards.full7",b,"HighSeventeenZeroActualGuard."+guardName,guardSig,guardArgs));
  eq("allguards.conclusion_side_arguments",argsAt(b,"HighSeventeenZeroActualGuard."+guardName,10),guardArgs.concat(["hPal","hF17","hF8"]));
  const guardType=instantiate(guardSig,guardArgs),guardImps=implications(guardType.result,3);
  same("allguards.Pal",guardImps.guards[0],c.pal.guards[0]);
  same("allguards.high17",guardImps.guards[1],guardTypes[0]);same("allguards.F8",guardImps.guards[2],facts.hF8);
  same("allguards.canonical_same_F",guardType.requirements[4],bs.find(v=>v.name==="hf").type);
  same("allguards.required_time",guardType.requirements[3],"3≤t");
  same("allguards.required_room",guardType.requirements[5],"9≤U");
  same("allguards.required_prefix",guardType.requirements[6],facts.hPrefix7);
  const guardLets=peelLets(guardImps.result);
  const guardActual=X.subst(guardLets.rest,{N:"(U+3)",a:"aa",e:"ee",d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv"});
  same("allguards.actual_full_statement",guardActual,
    "∀ i, i<(U+3)+1 → _root_.Direct196Nongrowth.DoubleLowGuard (ss i) "+
    "(carry ss i+carry ss ((U+3)+1-1-i)) (carry vv i+carry vv ((U+3)+1-1-i))");
  eq("allguards.single_guard_application",(b.match(/:= hGuardAt \d+/g)||[]),[":= hGuardAt 18"]);
  has("allguards.same18",b,"have hGuard18 := hGuardAt 18 (by omega)");
  facts.hGuard18="_root_.Direct196Nongrowth.DoubleLowGuard (ss 18) "+
    "(carry ss 18+backCarry ss ((U+3)+1) 19) (carry vv 18+backCarry vv ((U+3)+1) 19)";
  facts.hQPorts=typedHave(b,"hQPorts");same("Q17.exact_ports",facts.hQPorts,"carry qq 18=1 ∧ backCarry qq (U+3) 17=1");
  facts.Qlow=recordProjection("Q17.low",facts.hQPorts,[1],"carry qq 18=1");
  facts.Qback=recordProjection("Q17.back",facts.hQPorts,[2],"backCarry qq (U+3) 17=1");
  callTypes.push({call:"allguards7",requirements:guardType.requirements,result:guardActual,used_index:18,reused_math:true});

  same("hypothetical_F3.scope",typedHave(b,"hExcluded"),"ff 18≠3");
  has("hypothetical_F3.introduced_locally",b,"have hExcluded : ff 18≠3 := by\n    intro hThree");
  facts.hThree="ff 18=3";
  facts.hThreeFuture=typedHave(b,"hThreeFuture");
  same("F3.future_exact",facts.hThreeFuture,
    "ff 18=3 ∧ aa 18=4 ∧ ee 18=12 ∧ dd 18=10 ∧ carry ff 19=0 ∧ backCarry ff U 18=0");
  same("F3.future_parent_row",futureRows[0],facts.hThreeFuture);
  const futureNames=["_hF18","hA18","hE18","hD18","hFL19","hFB18"];
  Object.assign(facts,tupleFields("F3.future_fields",facts.hThreeFuture,futureNames));
  same("F3.future_pattern",span(b,"    obtain ⟨_hF18","    have hInverse"),"obtain ⟨"+futureNames.join(",")+"⟩ := hThreeFuture");
  facts.hBack19=typedHave(b,"hBack19");
  same("F3.exact_four_backs",facts.hBack19,
    "backCarry (columnSum k K) (N+1) 19=0 ∧ backCarry (columnSum j J) (N+1) 19=0 ∧ "+
    "backCarry (columnSum c C) (N+1) 19=0 ∧ backCarry (columnSum b B) (N+1) 19=0");
  const rb=seq(facts.hBack19,4);
  recordProjection("F3.backK19",olderRows[0],[2,2,2,2,1],rb[0]);
  csame("F3.backJ19",facts.hJB19,rb[1]);
  recordProjection("F3.backC19",olderRows[0],[2,2,2,2,2,1],rb[2]);
  recordProjection("F3.backB19",olderRows[0],[2,2,2,2,2,2],rb[3]);
  has("F3.back_tuple_projection",b,"exact ⟨hA.2.2.2.2.1,hJB19,hA.2.2.2.2.2.1,hA.2.2.2.2.2.2⟩");
  same("F3.inverse_obtain",span(b,"    obtain ⟨_hK18","    have hBack19"),"obtain ⟨"+inverseNames.join(",")+"⟩ := hInverse");
  same("F3.growing_obtain",span(b,"    obtain ⟨_hALower","    have hNextGrowing"),"obtain ⟨"+growNames.join(",")+"⟩ := hGrowing");
  const livePrimary=[];
  function primary(id,key,name,args){
    const qualified=(key==="upstreamSource"?"SevenThreeForwardObstruction.":"TenTenFutureGuardObstruction.")+name;
    const sig=H.signature(F[key],name),call=application(id,b,qualified,sig,args),ins=instantiate(sig,args),bn=H.binders(sig.header,name);
    apps.push(call);livePrimary.push(call);callTypes.push({call:qualified,requirements:ins.requirements,result:ins.result});
    const byName=Object.fromEntries(bn.map((v,j)=>[v.name,ins.requirements[j]]));
    argumentsChecked.push(...bn.map((v,j)=>({call:qualified,position:j+1,binder:v.name,argument:args[j],required:ins.requirements[j]})));
    return{...ins,byName};
  }
  const a10=["(columnSum m N)","(columnSum k K)","N","19","(backCarry (columnSum m N) N 18)",
    "hmA","⟨by decide,by omega⟩","hMGrow","(hMK 19 (by omega))","⟨hOlder.2.1.1,hOlder.2.1.2,rfl⟩"];
  const t10=primary("new.full10","upstreamSource","growing_matched_three_output_lower",a10);
  csame("new10.admissibility",t10.byName.hq,facts.hmA);
  same("new10.strict_room",t10.byName.hRoom,"0<19 ∧ 19<N");
  csame("new10.growth",t10.byName.hGrow,facts.hMGrow);
  csame("new10.map_same_M_to_K",t10.byName.hMap,"nextColumns (columnSum m N) N 19=(columnSum k K) 19");
  const matchFields=seq(t10.byName.hMatched,3);
  csame("new10.M18_offset",matchFields[0],facts.M18Offset);
  csame("new10.M19_carry",matchFields[1],facts.M19Carry);
  csame("new10.reflected_identity",matchFields[2],"backCarry (columnSum m N) N 18=backCarry (columnSum m N) N 18");
  facts.hKLower=typedHave(b,"hKLower");
  csame("new10.output",t10.result,facts.hKLower);same("new10.lower_bound",facts.hKLower,"2≤columnSum k K 19");
  const a23=["(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","ff","(N+1)","19",
    "hkA","hjA","hcA","hbA","(by omega)","hKNG","hJNG","hCNG","hBNG",
    "(hKJ 19 (by omega))","(hJC 19 (by omega))","(hCB 19 (by omega))","(hBF 19 (by omega))",
    "⟨hKL19,hJL19,hCL19,hBL19⟩","hBack19","hKLower"];
  const t23=primary("new.full23","upstreamSource","four_nongrowing_zero_backs_eighteen",a23);
  for(const [arg,req]of [["hkA","hk"],["hjA","hj"],["hcA","hc"],["hbA","hb"],
    ["hKNG","hKNG"],["hJNG","hJNG"],["hCNG","hCNG"],["hBNG","hBNG"]])csame("new23."+req,t23.byName[req],facts[arg]);
  same("new23.room",t23.byName.hi,"19<(N+1)");
  for(const [req,l,r]of [["hKJ","k K","j J"],["hJC","j J","c C"],["hCB","c C","b B"]])
    csame("new23.same_map."+req,t23.byName[req],"nextColumns (columnSum "+l+") (N+1) 19=(columnSum "+r+") 19");
  csame("new23.same_map.hBF",t23.byName.hBF,"nextColumns (columnSum b B) (N+1) 19=ff 19");
  const low23=seq(t23.byName.hLow,4);
  ["hKL19","hJL19","hCL19","hBL19"].forEach((v,j)=>csame("new23.lower."+j,low23[j],facts[v]));
  csame("new23.actual_backs",t23.byName.hBack,facts.hBack19);
  csame("new23.matched_bound",t23.byName.hK,facts.hKLower);
  facts.hF19=typedHave(b,"hF19");same("new23.result",t23.result,facts.hF19);same("new23.F19_eighteen",facts.hF19,"ff 19=18");
  const a21=["ff","aa","ee","dd","U","19","hAdmF","hAA","hEA","(by decide)","(by omega)",
    "hFG","hAG","hEG","rfl","rfl","rfl","⟨hThree,hA18,hE18⟩","⟨hFL19,hAL19,hEL19⟩","⟨hFB18,hAB18,hEB18⟩","hF19"];
  const t21=primary("new.full21","upstreamSource","three_growing_three_four_twelve_to_ten",a21);
  csame("new21.admissibleF",X.subst(t21.byName.hf,{ff:"(columnSum f U)"}),facts.hAdmF);
  for(const [req,arg]of [["ha","hAA"],["he","hEA"],["hFG","hFG"],["hAG","hAG"],["hEG","hEG"]])csame("new21."+req,t21.byName[req],facts[arg]);
  same("new21.positive_index",t21.byName.hi0,"0<19");same("new21.room",t21.byName.hi,"19<U");
  for(const [req,l,w,r]of [["hFA","ff","U","aa"],["hAE","aa","(U+1)","ee"],["hED","ee","(U+2)","dd"]])
    csame("new21.definitional_map."+req,t21.byName[req],"nextColumns "+l+" "+w+" 19="+r+" 19");
  for(const [req,fs]of [["hPrev",["hThree","hA18","hE18"]],["hLow",["hFL19","hAL19","hEL19"]],["hBackPrev",["hFB18","hAB18","hEB18"]]]){
    const ts=seq(t21.byName[req],3);fs.forEach((v,j)=>csame("new21."+req+"."+j,ts[j],facts[v]));
  }
  same("new21.F19",t21.byName.hF,facts.hF19);
  facts.hD19=recordProjection("new21.D19_result",t21.result,[2,2,1],"dd 19=10");
  same("new21.D19_typed",typedHave(b,"hD19"),facts.hD19);
  has("new21.D19_projection_source",b,"have hD19 : dd 19=10 := hNextGrowing.2.2.1");
  const xs="(carry ss 18+backCarry ss ((U+3)+1) 19)",ys="(carry vv 18+backCarry vv ((U+3)+1) 19)";
  const a32=["dd","uu","rr","qq","ss","(U+3)","18",xs,ys,"hDA","hUA","hRA","hQA","(by decide)","(by omega)",
    "hDNG","hUNG","hRNG","hQG","rfl","rfl","rfl","rfl","rfl","rfl",
    "⟨hDL18,hUL18,hRL18,hQPorts.1⟩","⟨hDB18,hUB18,hRBack18⟩","hD18","hD19","hQ17","hQPorts.2","hGuard18"];
  const t32=primary("new.full32","downstreamSource","ten_ten_current_guard_impossible",a32);
  for(const [req,arg]of [["hd","hDA"],["hu","hUA"],["hr","hRA"],["hq","hQA"],["hDNG","hDNG"],["hUNG","hUNG"],["hRNG","hRNG"],["hQGrow","hQG"]])
    csame("new32."+req,t32.byName[req],facts[arg]);
  same("new32.positive_index",t32.byName.hi0,"0<18");csame("new32.strict_next_room",t32.byName.hRoom,"18+1<(U+3)");
  for(const [req,l,r,at]of [["hDU","dd","uu",18],["hUR","uu","rr",18],["hRQ","rr","qq",18],["hQS","qq","ss",18],["hDUNext","dd","uu",19],["hURNext","uu","rr",19]])
    csame("new32.definitional_map."+req,t32.byName[req],"nextColumns "+l+" (U+3) "+at+"="+r+" "+at);
  for(const [req,fs]of [["hLow",["hDL18","hUL18","hRL18","Qlow"]],["hBack",["hDB18","hUB18","hRBack18"]]]){
    const ts=seq(t32.byName[req],fs.length);fs.forEach((v,j)=>csame("new32."+req+"."+j,ts[j],facts[v]));
  }
  csame("new32.currentD18",t32.byName.hD,facts.hD18);
  csame("new32.nextD19",t32.byName.hDNext,facts.hD19);
  csame("new32.Q17",t32.byName.hQPrevious,facts.hQ17);
  csame("new32.reflectedQ17",t32.byName.hQBackPrevious,facts.Qback);
  const guardDefinition=span(F.guardSource,"def DoubleLowGuard","/--").split(":=")[1].trim();
  same("guard.definition_literal",guardDefinition,
    "a % 5 = 0 ∨ (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨ (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨ "+
    "(a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))");
  const guardUnfolded=X.subst(guardDefinition,{a:"ss 18",s:xs,t:ys});
  same("new32.guard_definitionally_exact",t32.byName.hGuard,guardUnfolded);
  same("new32.contradiction",t32.result,"False");
  eq("new.primary_arities",livePrimary.map(x=>x.arguments.length),[10,23,21,32]);
  eq("new.primary_arguments_total",argumentsChecked.length,86);
  eq("new.primary_application_inventory",[...b.matchAll(/(?:SevenThreeForwardObstruction|TenTenFutureGuardObstruction)\.(\w+)/g)].map(x=>x[1]),
    ["growing_matched_three_output_lower","four_nongrowing_zero_backs_eighteen","three_growing_three_four_twelve_to_ten","ten_ten_current_guard_impossible"]);
  has("new.final_three_row_filter",b,
    "refine ⟨hExcluded,?_⟩\n  rcases hNoTwelve.2.2.2 with hThree | hTwelve | hFour | hThirteen\n"+
    "  · exact False.elim (hExcluded hThree.1)\n  · exact Or.inl hTwelve\n  · exact Or.inr (Or.inl hFour)\n  · exact Or.inr (Or.inr hThirteen)");
  finalRows.forEach((row,j)=>same("new.final_row_retained."+j,row,futureRows[j+1]));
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




  const roomFacts=["27≤n","u=n+1"];
  prove("new_index19_rooms",roomFacts,"19<n ∧ 19<n+1 ∧ 19<u ∧ 19<u+3 ∧ 18<u+4");
  for(const v of [12,4,13])prove("F3_select_excludes_"+v,["f=3","f="+v],"0=1");
  const sourceBind={
    new_index19_rooms:{n:"N",u:"U",evidence:["hN27 : 27≤N","hUN : U=N+1"],
      calls:["full10 strict19<N","full23 index19<N+1","full21 index19<U","full32 next18+1<U+3","S18 guard room"]},
    F3_select:{f:"ff 18",used_at:["hThreeFuture branch selection","hBack19 branch selection"],
      actual_parent_values:[3,12,4,13],non_three_values:[12,4,13]}
  };
  eq("math.only_four_new_implications",mathChecks.length,4);
  same("room.actual_hUN",c.fields[8],"U=N+1");
  same("room.actual_hN27",typedHave(b,"hN27"),"27≤N");
  has("local_future_selection",b,
    "rcases hNoTwelve.2.2.2 with hA | hB | hC | hD\n      · exact hA\n"+
    "      · have hValue := hB.1\n        omega\n      · have hValue := hC.1\n        omega\n"+
    "      · have hValue := hD.1\n        omega");
  has("local_older_selection",b,
    "rcases hOlder.2.2.2 with hA | hB | hC | hD\n"+
    "      · exact ⟨hA.2.2.2.2.1,hJB19,hA.2.2.2.2.2.1,hA.2.2.2.2.2.2⟩\n"+
    "      · have hValue := hB.1\n        omega\n      · have hValue := hC.1\n        omega\n"+
    "      · have hValue := hD.1\n        omega");
  const author=JSON.parse(F.authorReport);
  ck("author.report_current_binding",F.authorReport.includes(I.source)&&F.authorReport.includes(I.audit));
  const reproduction=JSON.parse(F.authorReproduction);
  eq("author.reproduction_module",reproduction.module,I.module);eq("author.reproduction_endpoint",reproduction.endpoint,I.endpoint);
  has("author.history_preserved",F.authorReproduction,U.pin(F.authorHistory).git_blob);
  const framePeer=JSON.parse(F.framePeer),guardsPeer=JSON.parse(F.allGuardsPeer);
  has("reuse.frame_exact",F.framePeer,U.pin(F.frameSource).git_blob);
  has("reuse.allguards_exact",F.allGuardsPeer,U.pin(F.allGuardsSource).git_blob);
  reuse.push({scope:"Exact frame7 and all-guards7 source APIs",frame:{source:U.pin(F.frameSource),reproduction:U.pin(F.framePeer)},
    all_guards:{source:U.pin(F.allGuardsSource),reproduction:U.pin(F.allGuardsPeer)},replayed:false});
  findings.push(
    {id:"F01",result:"The new public theorem preserves all 24 original caller names and complete dependent types."},
    {id:"F02",result:"The complete f0aa parent result is the first conjunct of the same future-palindrome implication. Whole inverse substitution recovers the exact parent type."},
    {id:"F03",result:"All eight canonical witnesses, original width equalities, matchedStop and every pre-existing guard and witness field remain literal."},
    {id:"F04",result:"The expanded imported audit has the complete universal type, explicitly applies all 24 arguments and queries the qualified public axioms."},
    {id:"F05",result:"The unsealed R0 grouping defect is preserved. Exactly one opening and one closing parenthesis were added to each source/audit; proof and original domain are unchanged. R0 receives no pass credit."},
    {id:"F06",result:"All five private canonical helpers and the M→K→J→C→B→F transport are exact copies of the reviewed parent."},
    {id:"F07",result:"The retained N≥27 and U=N+1 imply every newly needed index19 and next-column room. No public time or room premise is added."},
    {id:"F08",result:"The same eight conclusion-side F guards and S16=4 activate the new result; original callers are unchanged."},
    {id:"F09",result:"All nine future aliases are the same nextColumns rows with the same widths, clocks and admissibility supplied by the reused frame7."},
    {id:"F10",result:"Within a local F18=3 contradiction, the retained four-row corridor selects A18=4,E18=12,D18=10,lower F19=0,reflected F18=0."},
    {id:"F11",result:"The same older row and inverse projection give lower K/J/C/B19=0/1/1/0 and reflected K/J/C/B19=0/0/0/0."},
    {id:"F12",result:"The full10 call uses h=reflected M18, the exact M18 offset and lower M19 equality. Both M18=3 and M18=12 phases remain valid."},
    {id:"F13",result:"Every argument of the full10 matched-growing supplier binds the same M→K map at19; its result is K19≥2."},
    {id:"F14",result:"Every argument of full23 binds the same nongrowing K→J→C→B→F maps and actual carries at19, yielding F19=18."},
    {id:"F15",result:"All 21 arguments of the growing supplier use the same previous F/A/E values3/4/12 and previous reflected/current lower001. Its third result gives D19=10."},
    {id:"F16",result:"The downstream contradiction uses D18=10 from the retained row and D19=10 from the new growing call; the two positions and widths are preserved."},
    {id:"F17",result:"All 32 downstream arguments are supplied, including both next-column maps and strict18+1<U+3 room."},
    {id:"F18",result:"The downstream lower D/U/R/Q0011 and reflected D/U/R100 are the actual retained carries. Initially free later reflected bits are not substituted by independent choices."},
    {id:"F19",result:"The existing all-guards theorem supplies exactly S18 with its actual S/V carry sums. The displayed arithmetic guard unfolds to the same DoubleLowGuard. No S19 or S20 guard is used."},
    {id:"F20",result:"The retained F18=3 row is removed by False. The three complete surviving rows are (F,A,E,D,lowerF19,backF18)=(12,4,12,10,1,1),(4,5,13,11,0,0),(13,5,13,11,1,1)."},
    {id:"F21",result:"The entire parent still includes both M18 phases and the prior older correlations. No new value for reflected M19 is asserted."},
    {id:"F22",result:"Only four new consumer arithmetic implications were checked symbolically: index room and distinct-row selection. Generic supplier scalar mathematics was not replayed."},
    {id:"F23",result:"The closed parent1076/24, upstream245/18 and downstream121/16 reports are explicitly reused with exact source/audit bindings."},
    {id:"F24",result:"This is a source/API/composition review. The actual24 and supplier modules retain their uncompiled/source-only status; no native execution, new orbit occurrence or unconditional P196 conclusion is credited."}
  );
  return{
    schema:"p196-seven-no-three-actual24-independent-report-v1",status:"PASS_SOURCE_ONLY_INCREMENTAL_REVIEW",
    targets:types,metrics:{checks:checks.length,findings:findings.length,new_actual_declarations:1,original_callers:24,
      primary_supplier_arguments:86,primary_supplier_arities:[10,23,21,32],parent_arguments:24,frame_arguments:7,all_guards_arguments:7,
      supplier_calls:apps.length,projection_records:projections.length,local_affine_implications:mathChecks.length,
      negated_clauses:mathChecks.reduce((a,b)=>a+b.runs.length,0),generic_scalar_reproofs:0,old_suite_replays:0,author_builder_replays:0,native:0},
    complete_original_type:{endpoint:n,callers:bs,source_result:sig.result,expanded_audit_result:ax.result,new_result:extra},
    applications:apps,explicit_primary_argument_ledger:argumentsChecked,specialized_application_types:callTypes,projections,
    symbolic_math:{scope:"New consumer room and fixed-row selection only",bindings:sourceBind,certificates:mathChecks},
    reuse,checks,findings,author_history:{history:U.pin(F.authorHistory),diagnostic:U.pin(F.diagnostic),
      source_insertions:sourceEdits,audit_insertions:auditEdits,unsealed_R0_credit:"NO_PASS",proof_changed:false,original24_changed:false,native_failure:false},
    review_source_edits:0,review_audit_edits:0,
    qualification:{status:"Source-only actual24 composition; no compiler or realization claim",generic_scalar_reproof:0,old_census:0,
      native:0,host:0,refs:0,activation:0,source_mutation:0,scope:"Only current742060/029b and its new supplier applications",
      custody:"Complete source, audits, selected code/input, reports and retained failure history are bound by the reproduction manifest."}
  };
}
