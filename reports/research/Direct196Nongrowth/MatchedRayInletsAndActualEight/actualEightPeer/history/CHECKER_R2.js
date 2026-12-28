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


function reviewTwelveEightChain(I){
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



 const reuse=[],types=[],callTypes=[],facts={},proofSteps=[];
 for(const[k,v]of Object.entries(I.files)){eq("input."+k,U.pin(v.raw),v.pin);F[k]=v.raw;}
 const names24="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" ");
 function mainUnit(label,source,audit,oldSource,oldAudit,n,pn,mod,pmod){
  const sig=H.signature(source,n),old=H.signature(oldSource,pn),b=body(source,n),pb=body(oldSource,pn),c=contract(sig.result),pc=contract(old.result);
  eq(label+".one_public",publics(source),[n]);eq(label+".arity",H.binders(sig.header,n).length,24);
  eq(label+".literal_domain",sig.binders,old.binders);
  const bs=H.binders(sig.header,n);eq(label+".all_callers",bs.map(x=>x.name),names24);
  const obs=H.binders(old.header,pn);bs.forEach((x,j)=>same(label+".caller."+x.name,x.type,obs[j].type));
  eq(label+".base_conjunct",c.base,pc.base);eq(label+".outer_guards",c.outer.guards,pc.outer.guards);
  eq(label+".same_witnesses",c.ex.binders,pc.ex.binders);
  for(let j=0;j<11;j++)eq(label+".witness_field."+j,c.fields[j],pc.fields[j]);
  eq(label+".inner_guards",c.inner.guards,pc.inner.guards);eq(label+".same_stop",c.stop.binders,pc.stop.binders);
  for(let j=0;j<7;j++)eq(label+".stop_field."+j,c.stopFields[j],pc.stopFields[j]);
  eq(label+".palindrome",c.pal.guards,pc.pal.guards);same(label+".clock",c.pal.guards[0],"Palindrome (orbit 196 (t+7))");
  eq(label+".whole_parent_grouping",X.project(c.pal.result,[1]),pc.pal.result);
  eq(label+".complete_inverse",oneReplace(sig.result,c.palText,pc.palText,label+".inverse"),old.result);
  eq(label+".witness_proof_flow",span(b,"  refine ⟨hParent.1,?_⟩","  intro hPal\n"),span(pb,"  refine ⟨hParent.1,?_⟩","  intro hPal\n"));
  apps.push(application(label+".parent24",b,pmod.split(".").at(-1)+"."+pn,old,names24));
  has(label+".retain_whole_result",b,"have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩");
  eq(label+".options",source.match(/^set_option.*$/gm),oldSource.match(/^set_option.*$/gm));
  eq(label+".opens",source.match(/^open .*$/gm),oldSource.match(/^open .*$/gm));
  has(label+".namespace",source,"namespace "+mod);has(label+".namespace_end",source,"end "+mod);
  ck(label+".no_holes",!/\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac)\b/.test(source));
  eq(label+".source_query_count",(source.match(/^#print axioms /gm)||[]).length,1);has(label+".source_query",source,"#print axioms "+n);
  const ex=auditExamples(audit),pex=auditExamples(oldAudit);
  eq(label+".audit_count",ex.length,1);
  const ax=forallPart(ex[0]),pax=forallPart(pex[0]),ac=contract(ax.result),pac=contract(pax.result);
  same(label+".audit24",ax.binders,sig.binders);eq(label+".audit_literal_domain",ax.binders,pax.binders);
  eq(label+".audit_parent_grouping",X.project(ac.pal.result,[1]),pac.pal.result);
  same(label+".audit_extra",X.project(ac.pal.result,[2]),X.project(c.pal.result,[2]));
  eq(label+".audit_type_inverse",oneReplace(ax.result,ac.palText,pac.palText,label+".audit_inverse"),pax.result);
  let rebuilt=oldAudit.split(pmod).join(mod).split(pn).join(n);
  rebuilt=oneReplace(rebuilt,pac.palText,ac.palText,label+".audit_reconstruction");
  eq(label+".audit_whole_inverse",rebuilt,audit);
  same(label+".audit_all24_applied",ex[0].slice(ax.sig.header.length),":= by intro "+names24.join(" ")+" exact "+mod+"."+n+" "+names24.join(" "));
  eq(label+".audit_query_count",(audit.match(/^#print axioms /gm)||[]).length,1);has(label+".audit_query",audit,"#print axioms "+mod+"."+n);
  const out={n,mod,sig,old,b,pb,c,pc,extra:X.project(c.pal.result,[2])};
  types.push({module:mod,endpoint:n,arity:24,source:U.pin(source),audit:U.pin(audit),arguments:bs,full_result:U.pin(sig.result),new_result:out.extra});
  return out;
 }


 const ni="actual196_older_third_seventeen_one_five_two_twelve_eight_inlet",ne="actual196_older_third_seventeen_one_five_two_twelve_no_eight",
 np="actual196_older_third_seventeen_one_five_two_seven_following_bounds";
 const mi="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoTwelveEightInlet",
 me="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoTwelveNoEight",
 mp="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoSevenFollowingBounds";
 const inlet=mainUnit("inlet",F.inletSource,F.inletAudit,F.parentSource,F.parentAudit,ni,np,mi,mp);
 const excluded=mainUnit("exclusion",F.exclusionSource,F.exclusionAudit,F.inletSource,F.inletAudit,ne,ni,me,mi);
 const il=JSON.parse(F.inletLedger),el=JSON.parse(F.exclusionLedger);
 same("inlet.author_ledger_return",inlet.extra,il.extra);same("exclusion.author_ledger_return",excluded.extra,el.extra);
 const guard8=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=7"];
 const aliasLines=["let ff := columnSum f U","let aa := nextColumns ff U","let ee := nextColumns aa (U+1)","let dd := nextColumns ee (U+2)","let uu := nextColumns dd (U+3)","let rr := nextColumns uu (U+3)","let qq := nextColumns rr (U+3)","let ss := nextColumns qq (U+3)","let vv := nextColumns ss ((U+3)+1)"];
 function extraParts(u){const v=implications(u.extra,8),p=peelLets(v.result);v.guards.forEach((g,j)=>same(u.n+".branch."+j,g,guard8[j]));eq(u.n+".same_aliases",p.lets,aliasLines);aliasLines.forEach(x=>has(u.n+".proof_alias."+x.slice(4,6),u.b,x));return p.rest;}
 const iExtra=implications(extraParts(inlet),3),eExtra=implications(extraParts(excluded),2);
 eq("inlet.conditions",iExtra.guards,["ss 16=4","ff 18=12","ff 19=8 ∨ ff 19=17"]);
 eq("exclusion.conditions",eExtra.guards,["ss 16=4","ff 18=12"]);
 same("exclusion.conclusion",eExtra.result,"ff 19≠8 ∧ ff 19≠17");
 const iReturns=seq(iExtra.result,3);
 const frameFields=["iterPairs ff U 7=((U+3)+1,ss)","carry ff U=1","carry aa (U+1)=1","carry ee (U+2)=1","carry dd (U+3)=0","carry uu (U+3)=0","carry rr (U+3)=0","carry qq (U+3)=1","Admissible (U+1) aa","Admissible (U+2) ee","Admissible (U+3) dd","Admissible (U+3) uu","Admissible (U+3) rr","Admissible (U+3) qq","Admissible ((U+3)+1) ss","Admissible ((U+3)+1) vv","carry ss ((U+3)+1)=0","carry vv ((U+3)+1)=0","carry (nextColumns vv ((U+3)+1)) ((U+3)+1)=0"];
 seq(iReturns[0],19).forEach((t,j)=>same("inlet.frame19."+j,t,frameFields[j]));
 const portFacts=[
 ["hFForm","ff 19=8+9*backCarry ff U 19"],["hFL20","carry ff 20=backCarry ff U 19"],
 ["hA19","aa 19=11"],["hE19","ee 19=6"],["hD19","dd 19=9"],
 ["hAL20","carry aa 20=1"],["hAB19","backCarry aa (U+1) 19=1"],
 ["hEL20","carry ee 20=0"],["hEB19","backCarry ee (U+2) 19=0"],
 ["hDL20","carry dd 20=1"],["hUL20","carry uu 20=0"],
 ["hDB19","backCarry dd (U+3) 19=0"],["hDB20","backCarry dd (U+3) 20=0"],
 ["hUB19","backCarry uu (U+3) 19=0"],["hUB20","backCarry uu (U+3) 20=0"],
 ["hU19","uu 19=9"],["hR19","rr 19=18"],["hRB19","backCarry rr (U+3) 19=1"],
 ["hRL20","carry rr 20=1"],["hQ19","qq 19=16+backCarry rr (U+3) 20"],
 ["hQ18","qq 18=2"],["hS18","ss 18=10"],["hQL19","carry qq 19=0"],
 ["hQB18","backCarry qq (U+3) 18=0"],["hQL20","carry qq 20=1"],
 ["hQB19","backCarry qq (U+3) 19=1"],["hS19","ss 19=9+backCarry rr (U+3) 20"],
 ["hSL20","carry ss 20=1"],["hSL19","carry ss 19=1"],["hRL19","carry rr 19=0"],
 ["hUL19","carry uu 19=0"],["hDL19","carry dd 19=1"]];
 const pf=seq(iReturns[1],32);portFacts.forEach(([n,t],j)=>{
   same("inlet.port32."+n,pf[j],t);facts[n]=t;
   if(j>1)same("inlet.proof_annotation."+n,typedHave(inlet.b,n),t);
 });
 eq("inlet.ledger32",il.inletFacts,portFacts);
 same("inlet.F_ports",typedHave(inlet.b,"hFPorts"),portFacts[0][1]+" ∧ "+portFacts[1][1]);
 has("inlet.F_destructure",inlet.b,"obtain ⟨hFForm,hFL20⟩ := hFPorts");
 same("inlet.final_tuple",inlet.b.slice(inlet.b.lastIndexOf("  exact ⟨hFrame,")),
  "exact ⟨hFrame,⟨"+portFacts.map(x=>x[0]).join(",")+"⟩,hGuardAt⟩");
 const guardType="∀ i, i<(U+3)+1 → _root_.Direct196Nongrowth.DoubleLowGuard (ss i) (carry ss i+backCarry ss ((U+3)+1) (i+1)) (carry vv i+backCarry vv ((U+3)+1) (i+1))";
 same("inlet.all_guards_return",iReturns[2],guardType);same("inlet.all_guards_ledger",iReturns[2],il.allGuards);
 ck("inlet.R20_remains_free",!pf.some(t=>/^backCarry rr .*20\s*=\s*[01]$/.test(t.trim())));
 eq("inlet.private_inventory",privates(F.inletSource),["back_bit","back_step","back_high","back_small","back_nine_step","growing_balance","nongrowing_balance"]);
 for(const n of privates(F.inletSource))eq("inlet.literal_private."+n,H.block(F.inletSource,n),H.block(F.frameSource,n));
 eq("exclusion.no_privates",privates(F.exclusionSource),[]);
 eq("inlet.imports",imports(F.inletSource),[mp,"P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard","P196.Direct196Nongrowth.HighSeventeenZeroActualGuard","P196.Direct196Nongrowth.Double","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
 eq("exclusion.imports",imports(F.exclusionSource),[mi,"P196.Direct196Nongrowth.MatchedEightCurrentPorts","P196.Direct196Nongrowth.MatchedEightFutureObstruction"]);
 reuse.push({scope:"seven literal Foundation helper bodies",source:U.pin(F.frameSource),peer:U.pin(F.framePeer),rerun:false});


 const env={hExisting:inlet.pc.pal.result};
 const projected=[["hNoThreeParent","hExisting",[1]],["hOlderParent","hNoThreeParent",[1]],["hD12Parent","hOlderParent",[1]],["hCorridorParent","hD12Parent",[1]],["hWidthParent","hCorridorParent",[1]],["hAee","hWidthParent",[1]],["hBa1a","hAee",[1]],["hE665","hBa1a",Array(10).fill(1)],["hBase","hE665",[1,1,1]]];
 for(const[n,p,path]of projected){has("projection.source."+n,inlet.b,"have "+n+" := "+p+path.map(x=>"."+x).join(""));env[n]=recordProjection("projection."+n,env[p],path);}
 recordProjection("room.inlet27",env.hWidthParent,[2],"27≤N");
 recordProjection("room.exclusion27",excluded.pc.pal.result,[1,1,1,1,1,1,2],"27≤N");
 same("room.same_U",inlet.c.fields[8],"U=N+1");
 same("room.same_L",inlet.c.fields[9],"L=N+4");
 same("room.original_admissibility",inlet.c.stopFields[2],"Admissible U (columnSum f U)");
 same("prefix.original_six",inlet.c.stopFields[3],"[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5]=[18,16,13,5,17,6]");
 same("prefix.nine_ray",inlet.c.stopFields[4],"∀ i, 6≤i → i<matchedStop → columnSum f U i=9");
 recordProjection("prefix.stop_lower",inlet.c.stopFields[0],[1,1],"7≤matchedStop");
 const f8m=/\(hBase((?:\.[12])+)\s+hF17\)\.1/.exec(inlet.b);
 ck("prefix.F8_literal_projection_present",!!f8m);
 const f8type=recordProjection("prefix.F8_full",env.hBase,f8m[1].split(".").filter(Boolean).map(Number));
 const f8imp=implications(f8type,1);same("prefix.F8_guard",f8imp.guards[0],guard8[0]);
 recordProjection("prefix.F8",f8imp.result,[1],"columnSum f U 8=0");
 has("prefix.six_to_seven",inlet.b,"congrArg (fun xs : List Nat => xs ++ [columnSum f U 6]) hPrefixSix");
 has("prefix.nine_at_six",inlet.b,"hNine 6 (by decide) (by omega)");
 eq("time.literal_parent_prelude",span(inlet.b,"  obtain ⟨z,Z,hz,_hLower,hUpper⟩ :=","  have ht : 8≤t := by omega\n"),
    span(inlet.pb,"  obtain ⟨z,Z,hz,_hLower,hUpper⟩ :=","  have ht : 8≤t := by omega\n"));
 has("time.same_conclusion_inlet",inlet.b,"have ht : 8≤t := by omega");
 has("time.same_conclusion_parent",inlet.pb,"have ht : 8≤t := by omega");
 function applyBranch(id,type,withS=true,lastChoice=false){
  const a=implications(type,8);a.guards.forEach((v,j)=>same(id+".guard."+j,v,lastChoice&&j===7?"columnSum f U 16=6 ∨ columnSum f U 16=7":guard8[j]));
  const p=peelLets(a.result);p.lets.forEach((x,j)=>eq(id+".let."+j,x,aliasLines[j]));
  if(!withS)return p.rest;
  const g=implications(p.rest,1);same(id+".S16",g.guards[0],"ss 16=4");return g.result;
 }
 const nt=applyBranch("inlet.no_three",recordProjection("inlet.no_three_projection",env.hNoThreeParent,[2]));
 const ntRows=disjs(X.project(nt,[2]),3),twelve="ff 18=12 ∧ aa 18=4 ∧ ee 18=12 ∧ dd 18=10 ∧ carry ff 19=1 ∧ backCarry ff U 18=1";
 same("inlet.twelve_row",ntRows[0],twelve);same("inlet.twelve_annotation",typedHave(inlet.b,"hTwelveFrame"),twelve);
 same("inlet.reject_four",X.project(ntRows[1],[1]),"ff 18=4");
 same("inlet.reject_thirteen",X.project(ntRows[2],[1]),"ff 18=13");
 const oldTwelveNames=["hF18","hA18","hE18","hD18","hFL19","hFB18"],oldTwelveFields=seq(twelve,6);
 oldTwelveNames.forEach((n,j)=>facts[n]=oldTwelveFields[j]);
 const corridor=applyBranch("inlet.corridor",recordProjection("inlet.corridor_projection",env.hCorridorParent,[2]));
 const grow=recordProjection("inlet.old_growing_corridor",corridor,[2,1]);
 const gn=["_hALower","_hAUpper","_hAD","_hED","hAB18","hAL19","hEB18","hEL19","_hFCarry","_hFBalance","_hFChoices"],gf=seq(grow,11);
 gn.forEach((n,j)=>{facts[n]=gf[j];projections.push({id:"inlet.old_growing."+n,type:gf[j]});});
 [["hAB18","backCarry aa (U+1) 18=0"],["hAL19","carry aa 19=0"],["hEB18","backCarry ee (U+2) 18=1"],["hEL19","carry ee 19=1"]].forEach(([n,t])=>same("inlet.old_port."+n,facts[n],t));
 const no18=applyBranch("inlet.old_no18",recordProjection("inlet.old_no18_projection",env.hBa1a,[2]));
 const no18names=["hQ17","hS17","hRBack18","_oldSL17","_oldVL17"],no18fields=seq(no18,5);
 no18names.forEach((n,j)=>{facts[n]=no18fields[j];projections.push({id:"inlet.old_no18."+n,type:no18fields[j]});});
 same("inlet.Q17",facts.hQ17,"qq 17=17");same("inlet.S17",facts.hS17,"ss 17=11");same("inlet.Rback18",facts.hRBack18,"backCarry rr (U+3) 18=0");
 const all=applyBranch("inlet.old_all",recordProjection("inlet.old_all_projection",env.hBa1a,[1,1,2]),false,true);
 const allNext=implications(recordProjection("inlet.old_next_projection",all,[2,2]),2);
 same("inlet.old_next_F16",allNext.guards[0],"ff 16=7");same("inlet.old_next_S16",allNext.guards[1],"ss 16=4");
 const nn=["_hD17","_hU17","_hR17","hDL18","hUL18","hRL18","hDB18","hUB18","_hQCases"],nf=seq(allNext.result,9);
 nn.forEach((n,j)=>{facts[n]=closedTerms(nf[j]);projections.push({id:"inlet.old_next."+n,type:facts[n]});});
 [["hDL18","carry dd 18=0"],["hUL18","carry uu 18=0"],["hRL18","carry rr 18=1"],["hDB18","backCarry dd (U+3) 18=1"],["hUB18","backCarry uu (U+3) 18=0"]].forEach(([n,t])=>csame("inlet.old_incoming."+n,facts[n],t));
 has("inlet.same_parent_branch_calls",inlet.b,"hF14Two hF15Ten hF16Seven hSFour");
 has("inlet.six_seven_injection",inlet.b,"hF14Two hF15Ten (Or.inr hF16Seven)");
 has("inlet.select_next_same_row",inlet.b,"have hNext := hAll.2.2 hF16Seven hSFour");


  function termTokens(s){
    const out=[];let p=0;
    while(p<s.length){if(/\s/.test(s[p])){p++;continue;}
      const m=/^(?:[A-Za-z_][A-Za-z0-9_'.]*|\d+|[()→∧∨=≤<≥>≠+*%\-])/.exec(s.slice(p));
      if(!m)throw Error("Unrecognized term token "+s.slice(p,p+50));out.push(m[0]);p+=m[0].length;
    }return out;
  }
  function termParse(s){
    const ts=termTokens(s);let at=0;
    const prec={"→":10,"∨":20,"∧":30,"=":40,"≤":40,"<":40,"≥":40,">":40,"≠":40,"+":50,"-":50,"*":60,"%":60};
    const isAtom=t=>t==="("||/^(?:[A-Za-z_]|\d)/.test(t||"");
    function atom(){const t=ts[at++];if(t==="("){const n=expr(0);if(ts[at++]!==")")throw Error("Term parenthesis");return n;}
      if(/^\d+$/.test(t||""))return["num",String(BigInt(t))];if(/^[A-Za-z_]/.test(t||""))return["id",t];throw Error("Expected term atom "+t);}
    function expr(min){let lhs=atom();for(;;){
      const t=ts[at];if(isAtom(t)&&90>=min){const arg=atom();lhs=lhs[0]==="app"?lhs.concat([arg]):["app",lhs,arg];continue;}
      const pr=prec[t];if(pr===undefined||pr<min)break;at++;
      lhs=["bin",t,lhs,expr(pr+(["→","∧","∨"].includes(t)?0:1))];
    }return lhs;}
    const node=expr(0);if(at!==ts.length)throw Error("Unconsumed term "+ts.slice(at).join(" "));return node;
  }
  function termNorm(t){
    if(t[0]==="num"||t[0]==="id")return t;
    if(t[0]==="app")return["app",...t.slice(1).map(termNorm)];
    const op=t[1],a=termNorm(t[2]),b=termNorm(t[3]);
    if(a[0]==="num"&&b[0]==="num"){
      const x=BigInt(a[1]),y=BigInt(b[1]);let z;
      if(op==="+")z=x+y;if(op==="*")z=x*y;if(op==="-")z=x>=y?x-y:0n;
      if(op==="%")z=y===0n?x:x%y;if(z!==undefined)return["num",String(z)];
    }
    const an=a[0]==="num"?a[1]:null,bn=b[0]==="num"?b[1]:null;
    if(op==="+"&&bn==="0")return a;if(op==="+"&&an==="0")return b;
    if(op==="*"&&(an==="0"||bn==="0"))return["num","0"];
    if(op==="*"&&bn==="1")return a;if(op==="*"&&an==="1")return b;
    if(op==="-"&&bn==="0")return a;
    if(op==="+"&&a[0]==="bin"&&a[1]==="+"&&a[3][0]==="num"&&b[0]==="num")return termNorm(["bin","+",a[2],["num",String(BigInt(a[3][1])+BigInt(b[1]))]]);
    return["bin",op,a,b];
  }
  function termKey(t){return JSON.stringify(termNorm(t));}
  function termPrint(t){
    if(t[0]==="id"||t[0]==="num")return t[1];
    if(t[0]==="app")return "("+t.slice(1).map(termPrint).join(" ")+")";
    return "("+termPrint(t[2])+" "+t[1]+" "+termPrint(t[3])+")";
  }
  function propositionEqual(id,a,b){
    eq(id,termKey(termParse(a)),termKey(termParse(b)));
    propositionChecks.push({id,actual:a,expected:b});
  }
  function rewriteProposition(s,equalities){
    let n=termParse(s);
    for(const eqs of equalities){
      const e=termParse(eqs);if(e[0]!=="bin"||e[1]!=="=")throw Error("Rewrite is not equality");
      const key=termKey(e[2]);
      function go(t){if(termKey(t)===key)return e[3];if(t[0]==="app")return["app",...t.slice(1).map(go)];
        if(t[0]==="bin")return["bin",t[1],go(t[2]),go(t[3])];return t;}
      n=go(n);
    }
    return termPrint(termNorm(n));
  }
  function proofType(env,p){
    p=X.strip(p);
    if(p.startsWith("⟨")&&p.endsWith("⟩")){
      const s=p.slice(1,-1);let pieces=[],start=0,stack=[];
      for(let j=0;j<s.length;j++){if("([{⟨".includes(s[j]))stack.push(s[j]);else if(")]}⟩".includes(s[j]))stack.pop();else if(s[j]===","&&!stack.length){pieces.push(s.slice(start,j));start=j+1;}}
      pieces.push(s.slice(start));return pieces.map(x=>"("+proofType(env,x)+")").join(" ∧ ");
    }
    let symm=false;if(p.endsWith(".symm")){symm=true;p=p.slice(0,-5);}
    const m=/^([A-Za-z_][A-Za-z0-9_']*)((?:\.[12])*)$/.exec(p);
    if(!m||env[m[1]]===undefined)throw Error("Missing proof fact "+p);
    let t=env[m[1]];
    for(const x of m[2].split(".").filter(Boolean))t=X.project(t,[Number(x)]);
    if(symm){const parts=X.split(t,"=");t=parts[1]+"="+parts[0];}
    projections.push({proof:p+(symm?".symm":""),type:t});return t;
  }


 const propositionChecks=[],privateCalls=[],balanceChecks=[];
 function aliasNorm(s){
  s=s.replace(/columnSum f U/g,"ff");
  for(const[a,b]of [["nextColumns ff U","aa"],["nextColumns aa (U+1)","ee"],["nextColumns ee (U+2)","dd"],["nextColumns dd (U+3)","uu"],["nextColumns uu (U+3)","rr"],["nextColumns rr (U+3)","qq"],["nextColumns qq (U+3)","ss"],["nextColumns ss ((U+3)+1)","vv"]])s=s.split(a).join(b);
  return s;
 }
 function normalizeFact(s){return closedTerms(aliasNorm(s));}
 const frameN="high_seventeen_zero_full_frame",frameSig=H.signature(F.frameSource,frameN),
 frameArgs=["ff","U","hAdmF","(by omega)","hPrefix7","hF17","hF8"];
 const frameCall=application("inlet.frame7",inlet.b,"HighSeventeenZeroForwardGuard."+frameN,frameSig,frameArgs);
 apps.push(frameCall);
 const frameInst=instantiate(frameSig,frameArgs),frameRaw=peelLets(frameInst.result);
 const frameMap={N:"(U+3)",a:"aa",e:"ee",d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv"};
 const frameResult=X.subst(frameRaw.rest,frameMap),frameAppliedFields=seq(frameResult,19);
 frameAppliedFields.forEach((s,j)=>csame("inlet.frame_api_return."+j,s,frameFields[j]));
 const frameNames=["_hIter","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG","hAA","hEA","hDA","hUA","hRA","hQA","hSA","hVA","hSNG","_hVNG","_hWNG"];
 frameNames.forEach((n,j)=>facts[n]=frameFields[j]);
 facts.hAdmF="Admissible U ff";facts.hN27="27≤N";facts.hUN="U=N+1";facts.ht="8≤t";
 facts.hPrefix7="[ff 0,ff 1,ff 2,ff 3,ff 4,ff 5,ff 6]=[18,16,13,5,17,6,9]";
 facts.hF17="ff 7=17";facts.hF8="ff 8=0";
 same("inlet.frame_domain_admissible",frameInst.requirements[2],facts.hAdmF);
 same("inlet.frame_domain_prefix",frameInst.requirements[4],facts.hPrefix7);
 same("inlet.frame_domain_F7",frameInst.requirements[5],facts.hF17);
 same("inlet.frame_domain_F8",frameInst.requirements[6],facts.hF8);
 same("inlet.frame_room",frameInst.requirements[3],"9≤U");
 const guardN="actual_high_seventeen_zero_all_guards",guardSig=H.signature(F.allGuardsSource,guardN),
 guardArgs=["t","U","f","(by omega)","hf","(by omega)","hPrefix7"];
 apps.push(application("inlet.all_guards7",inlet.b,"HighSeventeenZeroActualGuard."+guardN,guardSig,guardArgs));
 eq("inlet.all_guards_conclusion_args",argsAt(inlet.b,"HighSeventeenZeroActualGuard."+guardN,10).slice(7),["hPal","hF17","hF8"]);
 const guardInst=instantiate(guardSig,guardArgs),guardImp=implications(guardInst.result,3);
 guardImp.guards.forEach((v,j)=>csame("inlet.all_guards_inherited_condition."+j,v,["Palindrome (orbit 196 (t+7))","columnSum f U 7=17","columnSum f U 8=0"][j]));
 same("inlet.all_guards_canonical",guardInst.requirements[4],H.binders(inlet.sig.header,ni).find(x=>x.name==="hf").type);
 const gRaw=peelLets(guardImp.result),gMap={...frameMap,ff:"ff"};
 const gResult=X.subst(gRaw.rest,gMap);
 same("inlet.all_guards_same_clock_rows",gResult,"∀ i, i<(U+3)+1 → _root_.Direct196Nongrowth.DoubleLowGuard (ss i) (carry ss i+carry ss ((U+3)+1-1-i)) (carry vv i+carry vv ((U+3)+1-1-i))");
 has("inlet.mirror_index_equality",inlet.b,"have hIndex : (U+3)+1-1-i=(U+3)+1-(i+1) := by omega");
 has("inlet.mirror_rewrite",inlet.b,"rw [hIndex] at hg\n    exact hg");
 has("inlet.all_guards_universal_use",inlet.b,"have hg := hGuards i hi");
 const guardDefinition=H.block(F.guardSource,"DoubleLowGuard").split(":=")[1].split("\n/--")[0].trim();
 same("guard.exact_definition",guardDefinition,"a % 5 = 0 ∨ (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨ (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨ (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))");
 eq("inlet.applied_guard_positions",[...inlet.b.matchAll(/(?:have hGuard18 :=|have hg :=) hGuardAt (\d+)/g)].map(x=>Number(x[1])),[18,19]);
 const admissibleByRow={ff:"hAdmF",aa:"hAA",ee:"hEA",dd:"hDA",uu:"hUA",rr:"hRA",qq:"hQA",ss:"hSA",vv:"hVA"};
 const widthByRow={ff:"U",aa:"(U+1)",ee:"(U+2)",dd:"(U+3)",uu:"(U+3)",rr:"(U+3)",qq:"(U+3)",ss:"((U+3)+1)",vv:"((U+3)+1)"};
 const clockByRow={ff:"hFG",aa:"hAG",ee:"hEG",dd:"hDNG",uu:"hUNG",rr:"hRNG",qq:"hQG"};
 const pArity={back_bit:4,back_step:5,back_high:6,back_small:6,back_nine_step:6,growing_balance:7,nongrowing_balance:6};
 const helperSigs={};
 for(const n of Object.keys(pArity)){const blk=H.block(F.inletSource,n),head=blk.slice(0,blk.indexOf(":=")).replace(/^private /,"");helperSigs[n]=H.signature(head+" := by rfl",n);eq("private.header_arity."+n,H.binders(helperSigs[n].header,n).length,pArity[n]);}
 const pMatches=[...inlet.b.matchAll(/\b(back_bit|back_step|back_high|back_small|back_nine_step|growing_balance|nongrowing_balance)\b/g)];
 for(let j=0;j<pMatches.length;j++){
  const m=pMatches[j],n=m[1],tail=inlet.b.slice(m.index),a=argsAt(tail,n,pArity[n]),[row,width,index,ha]=a;
  eq("private."+j+".row_admissibility",ha,admissibleByRow[row]);same("private."+j+".width",width,widthByRow[row]);
  ck("private."+j+".index_domain",["18","19","20"].includes(index));
  const inst=instantiate(helperSigs[n],a);
  propositionEqual("private."+j+".admissibility_type",facts[ha],inst.requirements[3]);
  if(n==="growing_balance"){eq("private."+j+".positive_room",a[4],"(by decide)");eq("private."+j+".interior_room",a[5],"(by omega)");eq("private."+j+".growth",a[6],clockByRow[row]);}
  else if(n==="nongrowing_balance"){eq("private."+j+".room",a[4],"(by omega)");eq("private."+j+".nongrowth",a[5],clockByRow[row]);}
  else if(n!=="back_bit")eq("private."+j+".room",a[4],"(by omega)");
  if(n.endsWith("balance")){
    const cm=/\n\s+change ([\s\S]*?) at he\b/.exec(tail);
    ck("balance."+j+".explicit_change",!!cm);
    const expected=normalizeFact(inst.result);
    propositionEqual("balance."+j+".same_column_equation",cm[1],expected);
    balanceChecks.push({position:m.index,helper:n,args:a,change_type:cm[1],instantiated_result:inst.result});
  }
  privateCalls.push({helper:n,position:m.index,arguments:a,requirements:inst.requirements,result:inst.result,scope:"REUSED_LITERAL_HELPER_EXACT_NEW_APPLICATION"});
 }
 ck("private.nonempty_inventory",privateCalls.length>=30,{calls:privateCalls.length});
 reuse.push({scope:"Frame full7 and all-guards full7",frame_source:U.pin(F.frameSource),frame_peer:U.pin(F.framePeer),allguards_source:U.pin(F.allGuardsSource),allguards_peer:U.pin(F.allGuardsPeer),replayed:false});


 const eFacts={...facts};
 const eFrameNames=["_hIter","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG","hAA","hEA","hDA","hUA","hRA","hQA","_hSA","_hVA","_hSNG","_hVNG","_hWNG"];
 const ePortNames=["hFForm","hFL20","hA19","hE19","_hD19","hAL20","hAB19","hEL20","hEB19","hDL20","hUL20","_hDB19","hDB20","_hUB19","hUB20","_hU19","_hR19","_hRB19","hRL20","hQ19","_hQ18","_hS18","_hQL19","_hQB18","hQL20","hQB19","_hS19","hSL20","_hSL19","_hRL19","_hUL19","_hDL19"];
 function obtainNames(b,target){const re=/obtain ⟨([\s\S]*?)⟩ := ([A-Za-z_][A-Za-z0-9_']*)/g;let m;while((m=re.exec(b)))if(m[2]===target)return m[1].split(",").map(x=>x.trim());throw Error("Missing obtain "+target);}
 eq("exclusion.frame_destructure",obtainNames(excluded.b,"hFrame"),eFrameNames);
 eq("exclusion.port_destructure",obtainNames(excluded.b,"hPorts"),ePortNames);
 eFrameNames.forEach((n,j)=>eFacts[n]=frameFields[j]);ePortNames.forEach((n,j)=>eFacts[n]=pf[j]);
 same("exclusion.inlet_application_type",recordProjection("exclusion.inlet_projection",excluded.pc.pal.result,[2]),inlet.extra);
 eq("exclusion.inlet_condition_arguments",argsAt(excluded.b,"hExisting.2",11),["hF17","hF9","hF11One","hF12Four","hF13Five","hF14Two","hF15Ten","hF16Seven","hSFour","hF18Twelve","hF19Choice"]);
 function commaParts(s){let st=[],out=[],start=0;for(let j=0;j<s.length;j++){const c=s[j];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c))st.pop();else if(c===","&&!st.length){out.push(s.slice(start,j).trim());start=j+1;}}out.push(s.slice(start).trim());return out;}
 function checkArgument(id,want,argument,ctx){
  argument=X.strip(argument);want=normalizeFact(want);
  if(argument.startsWith("⟨")&&argument.endsWith("⟩")){
   const terms=commaParts(argument.slice(1,-1)),types=seq(want,terms.length);
   terms.forEach((p,j)=>checkArgument(id+"."+j,types[j],p,ctx));return;
  }
  if(argument==="rfl"){
   const p=X.split(want,"=");
   propositionEqual(id+".definitional_equality",normalizeFact(p[0]),normalizeFact(p[1]));
  }else if(argument==="by decide"){
   propositionEqual(id+".closed_positive_index",want,"0<20");
  }else if(argument==="by omega"){
   propositionEqual(id+".derived_room",want,"20<U");
  }else propositionEqual(id+".proof_type",proofType(ctx,argument),want);
  argumentsChecked.push({id,argument,expected_type:want});
 }
 const currentN="matched_eight_current_ports",currentSig=H.signature(F.current32Source,currentN),
 currentArgs=["ff","aa","ee","dd","uu","rr","U","20","(backCarry ff U 19)","hAdmF","hAA","hEA","hDA","hUA","hRA","(by decide)","(by omega)","hFG","hAG","hEG","hDNG","hUNG","rfl","rfl","rfl","rfl","rfl","⟨hFForm,hA19,hE19⟩","⟨hFL20,hAL20,hEL20⟩","⟨rfl,hAB19,hEB19⟩","⟨hDL20,hUL20⟩","⟨hDB20,hUB20⟩"];
 eq("exclusion.current32_ledger",el.current32,currentArgs);
 const currentCall=application("exclusion.current32",excluded.b,"MatchedEightCurrentPorts."+currentN,currentSig,currentArgs),currentInst=instantiate(currentSig,currentArgs),cbs=H.binders(currentSig.header,currentN);
 apps.push(currentCall);cbs.forEach((v,j)=>{if(v.type!=="Nat"&&v.type!=="Nat → Nat")checkArgument("current32."+v.name,currentInst.requirements[j],currentArgs[j],eFacts);});
 const currentFields=seq(currentInst.result,11),currentNames=["_hE20","_hD20","_hU20","_hR20","_hEL21","_hEB20","_hDL21","_hUL21","_hDB21","_hUB21","hRBack20"];
 eq("exclusion.current11_destructure",obtainNames(excluded.b,"hCurrent"),currentNames);
 currentNames.forEach((n,j)=>{eFacts[n]=normalizeFact(currentFields[j]);projections.push({id:"exclusion.current."+n,type:eFacts[n]});});
 propositionEqual("exclusion.reflected_R20_type",eFacts.hRBack20,"backCarry rr (U+3) 20=1");
 same("exclusion.Q17_annotation",typedHave(excluded.b,"hQSeventeen"),"qq 19=17");
 has("exclusion.Q17_exact_transport",excluded.b,"hQ19.trans (by rw [hRBack20])");
 eFacts.hQSeventeen="qq 19=17";
 const g20="_root_.Direct196Nongrowth.DoubleLowGuard (ss 20) (carry ss 20+backCarry ss ((U+3)+1) 21) (carry vv 20+backCarry vv ((U+3)+1) 21)";
 eFacts.hGuard20=g20;
 has("exclusion.guard20_same_universal",excluded.b,"have hGuard20 := hGuardAt 20 (by omega)");
 eq("exclusion.guard_positions",[...excluded.b.matchAll(/hGuardAt (\d+)/g)].map(m=>Number(m[1])),[20]);
 const aggregateN="matched_eight_future_impossible",aggregateSig=H.signature(F.aggregateSource,aggregateN),
 aggregateArgs=["ff","aa","ee","dd","uu","rr","qq","ss","U","20","(backCarry ff U 19)","(carry vv 20+backCarry vv ((U+3)+1) 21)","hAdmF","hAA","hEA","hDA","hUA","hRA","hQA","(by decide)","(by omega)","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG","rfl","rfl","rfl","rfl","rfl","rfl","rfl","rfl","rfl","rfl","⟨hFForm,hA19,hE19⟩","⟨hFL20,hAL20,hEL20⟩","⟨rfl,hAB19,hEB19⟩","⟨hDL20,hUL20,hRL20,hQL20⟩","⟨hDB20,hUB20⟩","hQSeventeen","hQB19","hSL20","hGuard20"];
 eq("exclusion.aggregate47_ledger",el.aggregate47,aggregateArgs);
 const aggregateCall=application("exclusion.aggregate47",excluded.b,"MatchedEightFutureObstruction."+aggregateN,aggregateSig,aggregateArgs),aggregateInst=instantiate(aggregateSig,aggregateArgs),aggregateBinders=H.binders(aggregateSig.header,aggregateN);
 apps.push(aggregateCall);aggregateBinders.forEach((v,j)=>{if(v.type!=="Nat"&&v.type!=="Nat → Nat")checkArgument("aggregate47."+v.name,aggregateInst.requirements[j],aggregateArgs[j],eFacts);});
 same("exclusion.aggregate_false",aggregateInst.result,"False");
 eq("exclusion.total_new_supplier_arguments",currentArgs.length+aggregateArgs.length,79);
 has("exclusion.both_disjuncts_eliminated",excluded.b,"exact ⟨fun hEight => hNoChoice (Or.inl hEight),\n    fun hSeventeen => hNoChoice (Or.inr hSeventeen)⟩");
 callTypes.push({callee:"MatchedEightCurrentPorts."+currentN,arity:32,arguments:currentCall.arguments,instantiated_requirements:currentInst.requirements,instantiated_result:currentInst.result},
 {callee:"MatchedEightFutureObstruction."+aggregateN,arity:47,arguments:aggregateCall.arguments,instantiated_requirements:aggregateInst.requirements,instantiated_result:aggregateInst.result});


 const primitives=[];
 for(const n of["column_equation","back_column_equation","carry_bounded","backCarry_bounded","output_bounded"])primitives.push({name:n,source:U.pin(H.block(F.foundation,n)),scope:"Existing exact Foundation API, body not re-executed"});
 same("foundation.carry_recurrence",H.block(F.foundation,"carry").split("\n/--")[0],"def carry (q : Nat → Nat) : Nat → Nat | 0 => 0 | i + 1 => (q i + carry q i) / 10");
 const columnSig=H.signature(F.foundation,"column_equation"),backSig=H.signature(F.foundation,"back_column_equation");
 const colCalls=[...inlet.b.matchAll(/\bcolumn_equation\b/g)];
 for(let j=0;j<colCalls.length;j++){
  const tail=inlet.b.slice(colCalls[j].index),a=argsAt(tail,"column_equation",2),inst=instantiate(columnSig,a),ch=/\n\s+change ([\s\S]*?) at he\b/.exec(tail);
  ck("foundation.column."+j+".change",!!ch);propositionEqual("foundation.column."+j+".exact",ch[1],normalizeFact(inst.result));
  primitives.push({callee:"column_equation",arguments:a,change:ch[1],instantiated_result:inst.result});
 }
 const backCalls=[...inlet.b.matchAll(/\bback_column_equation\b/g)];
 eq("foundation.back_column_calls",backCalls.length,1);
 for(let j=0;j<backCalls.length;j++){
  const tail=inlet.b.slice(backCalls[j].index),a=argsAt(tail,"back_column_equation",5);
  eq("foundation.back_column_args",a,["qq","(U+3)","17","hQA.2.2.2.1","(by omega)"]);
  const ch=/\n\s+change ([\s\S]*?) at hb\b/.exec(tail);ck("foundation.back_column_change",!!ch);
  propositionEqual("foundation.back_column_exact",ch[1],normalizeFact(instantiate(backSig,a).result));
 }
 const boundedCalls=[...inlet.b.matchAll(/\bcarry_bounded\b/g)];
 const expectedBounded=[["qq","(U+3)","hQA.2.2.1","18","(by omega)"],["ss","((U+3)+1)","hSA.2.2.1","18","(by omega)"]];
 eq("foundation.low_bound_inventory",boundedCalls.length,expectedBounded.length);
 boundedCalls.forEach((m,j)=>eq("foundation.low_bound_args."+j,argsAt(inlet.b.slice(m.index),"carry_bounded",5),expectedBounded[j]));
 const reflectedCalls=[...inlet.b.matchAll(/\bbackCarry_bounded\b/g)];
 eq("foundation.reflected_bound_inventory",reflectedCalls.length,1);
 eq("foundation.reflected_bound_args",argsAt(inlet.b.slice(reflectedCalls[0].index),"backCarry_bounded",4),["qq","(U+3)","17","hQA.2.2.1"]);
 const outputCalls=[...inlet.b.matchAll(/\boutput_bounded\b/g)].map(m=>argsAt(inlet.b.slice(m.index),"output_bounded",2));
 eq("foundation.output_bound_args",outputCalls,[["qq","17"],["qq","((U+3)-1-17)"],["ss","17"]]);
 const adDef=H.block(F.foundation,"Admissible").split(":=")[1].split("\n/--")[0].trim();
 const adBound=recordProjection("foundation.admissible_bound",adDef,[2,2,1]);
 const adSym=recordProjection("foundation.admissible_symmetry",adDef,[2,2,2,1]);
 same("foundation.bound_projection",adBound,"∀ i, i < L → q i ≤ 18");
 same("foundation.symmetry_projection",adSym,"∀ i, i < L → q i = q (L - 1 - i)");
 const highSmall=privateCalls.filter(x=>x.helper==="back_high"||x.helper==="back_small");
 eq("inlet.high_small_application_count",highSmall.length,10);
 for(const c of privateCalls.filter(x=>x.helper==="back_nine_step")){
  const n=c.arguments[5],actual=typedHave(inlet.b,n);
  propositionEqual("private.nine_premise."+c.position,actual,normalizeFact(c.requirements[5]));
 }
 for(const[label,target]of [
  ["hQPorts","carry qq 18=1 ∧ backCarry qq (U+3) 17=1"],
  ["hSL18","carry ss 18=1"],
  ["hU18Eq","uu 18=backCarry dd (U+3) 19"],
  ["hR18Eq","rr 18=2*backCarry dd (U+3) 19+backCarry uu (U+3) 19"],
  ["hQ18Eq","qq 18=2*rr 18+1+backCarry rr (U+3) 19"],
  ["hQ18Small","qq 18≤8"],["hS18Eq","ss 18=qq 18+8"],
  ["hDB20Bad","backCarry dd (U+3) 20=1"],["hU19Bad","uu 19=0"],["hUB19Bad","backCarry uu (U+3) 19=0"],
  ["hUL20Bad","carry uu 20=0"],["hR19Small","rr 19≤1"],["hRB19Bad","backCarry rr (U+3) 19=0"],
  ["hUB20Bad","backCarry uu (U+3) 20=1"],["hS18BadEq","ss 18=11+backCarry rr (U+3) 19"],
  ["hS18Twelve","ss 18=12"],["hR19Bad","rr 19=9"],["hRB20Bad","backCarry rr (U+3) 20=0"],
  ["hRL20Bad","carry rr 20=0"],["hQ19Bad","qq 19=18"],["hQB19Bad","backCarry qq (U+3) 19=1"],
  ["hQL20Bad","carry qq 20=1"],["hS19Bad","ss 19=12"],["hSL19Bad","carry ss 19=1"]
 ])same("math.annotation."+label,typedHave(inlet.b,label),target);
 const dbBad=span(inlet.b,"  have hDB19 :","  have hDB20 :"),ubBad=span(inlet.b,"  have hUB19 :","  have hUB20 :");
 eq("inlet.classical_contradiction_count",(inlet.b.match(/apply Classical\.byContradiction/g)||[]).length,3);
 has("inlet.D_bad_guard",dbBad,"have hg := hGuard18\n    unfold _root_.Direct196Nongrowth.DoubleLowGuard at hg\n    rw [hS18Bad] at hg\n    omega");
 has("inlet.U_bad_R_guard",ubBad,"rw [hS18Twelve] at hg\n      omega");
 has("inlet.U_bad_future_guard",ubBad,"have hg := hGuardAt 19 (by omega)\n    unfold _root_.Direct196Nongrowth.DoubleLowGuard at hg\n    rw [hS19Bad] at hg\n    omega");
 ck("inlet.no_unstated_guard",!/\bhGuardAt\s+(?:20|21)\b/.test(inlet.b));
 ck("exclusion.no_S21_guard",!/\bhGuardAt\s+21\b/.test(excluded.b));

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





 const newAffines=[],closedDivisions=[],guardContradictions=[],branchLogic=[];
 function affine(id,label,positive,target,scope="main"){
  if(label)has("math.source_anchor."+id,inlet.b,"have "+label);
  prove(id,positive,target);newAffines.push({id,source_label:label,source_scope:scope,positive,target});
 }
 function quotient(id,label,total,out,positive,target){
  has("quotient.source_anchor."+id,inlet.b,"have "+label);
  prove(id,[...positive,"10*"+out+"≤"+total,total+"≤10*"+out+"+9"],target);
  newAffines.push({id,source_label:label,quotient_semantics:{numerator:total,denominator:10,quotient:out},positive,target});
 }
 function closedDivision(id,label,a,b,want){
  has("closed_division.source."+id,inlet.b,"have "+label);
  ck("closed_division."+id,Math.floor((a+b)/10)===want,{numerator:[a,b],denominator:10,quotient:want});
  closedDivisions.push({id,label,a,b,denominator:10,quotient:want});
 }
 function guardFalse(id,a,low){
  const rem=a%5, inlet=low===null?"x":"("+low+"+x)";
  const positive=[rem+"=0 ∨ ("+rem+"=1 ∧ 2*"+inlet+"+z≤5) ∨ ("+rem+"=2 ∧ "+inlet+"=0 ∧ z≤1) ∨ ("+rem+"=4 ∧ ("+inlet+"=2 ∨ ("+inlet+"=1 ∧ 1≤z)))"];
  prove(id,positive,"0=1");
  guardContradictions.push({id,coefficient:a,residue:rem,incoming_low:low,reflected_next_bit:"x remains arbitrary nonnegative",second_inlet:"z remains arbitrary nonnegative",exact_positive:positive,source_definition:U.pin(F.guardSource)});
 }
 prove("derived_room_from_same_witness",["27≤N","U=N+1"],"9≤U ∧ 18<U ∧ 19<U ∧ 20<U ∧ 21≤U");
 prove("positive_indices",[],"0<18 ∧ 0<19 ∧ 0<20");
 prove("retained_time_to_actual_guard",["8≤t"],"3≤t");
 prove("retained_stop_to_six",["7≤cut"],"6<cut");
 affine("select_twelve_disjunction","hTwelveFrame",["f=12","f=12 ∨ f=4 ∨ f=13"],"f=12");
 affine("Q17_low","hQPorts",["o+10*l=17+x","o≤9","l≤1"],"l=1");
 affine("Q17_back","hQPorts",["o+10*b=17+x","o≤9","b≤1"],"b=1");
 affine("S17_to_low18","hSL18",["o+10*l=11+x","o≤9","l≤1"],"l=1");
 quotient("F19_eight","hFPorts","f+1","l",["f=8","b=0"],"f=8+9*b ∧ l=b");
 quotient("F19_seventeen","hFPorts","f+1","l",["f=17","b=1"],"f=8+9*b ∧ l=b");
 affine("F_to_A19","hA19",["f=8+9*b","l=b","a+10*(l+1)=f+12+1+b"],"a=11");
 closedDivision("A_low20","hAL20",11,0,1);
 affine("A_to_E19","hE19",["e+10*(1+0)=11+4+0+1"],"e=6");
 closedDivision("E_low20","hEL20",6,1,0);
 affine("E_to_D19","hD19",["d+10*(0+1)=6+12+1+0"],"d=9");
 closedDivision("D_low19","hDL19",10,0,1);
 closedDivision("D_low20","hDL20",9,1,1);
 affine("D18_to_U18","hU18Eq",["u+10*(1+1)=2*10+0+d"],"u=d");
 affine("U18_low19","hUL19",["d≤1","u=d","o+10*l=u+0"],"l=0");
 affine("U18_to_R18","hR18Eq",["u=d","r+10*(0+0)=2*u+0+b"],"r=2*d+b");
 affine("R18_low19","hRL19",["d≤1","b≤1","r=2*d+b","o+10*l=r+1"],"l=0");
 affine("R18_to_Q18","hQ18Eq",["q+10*(0+0)=2*r+1+b"],"q=2*r+1+b");
 affine("Q18_upper","hQ18Small",["d≤1","u≤1","r≤1","rv=2*d+u","q=2*rv+1+r"],"q≤8");
 quotient("Q18_low19","hQL19","q+1","l",["q≤8"],"l=0");
 affine("Q18_to_S18","hS18Eq",["s+10*(0+1)=q+17+1+0"],"s=q+8");
 affine("D_reflected_binary","hBad",["b≤1"],"b=0 ∨ b=1","D-back contradiction split");
 affine("D_bad_nine_back","hDB20Bad",["b=1","b=c"],"c=1","D-back=1");
 affine("D_bad_to_Uzero","hU19Bad",["u+10*(1+1)=2*9+1+1"],"u=0","D-back=1");
 closedDivision("D_bad_U_low20","hUL20Bad",0,0,0);
 affine("D_bad_Rsmall","hR19Small",["b≤1","r+10*(0+0)=2*0+0+b"],"r≤1","D-back=1");
 affine("D_bad_R18","hR18Bad",["r=2*1+0"],"r=2","D-back=1");
 affine("D_bad_Q18","hQ18Bad",["q=2*2+1+0"],"q=5","D-back=1");
 affine("D_bad_S18","hS18Bad",["s=5+8"],"s=13","D-back=1");
 guardFalse("D_bad_guard18_residue3",13,null);
 branchLogic.push({id:"D19_reflected_zero",bit_bound:"hDB19Bit",complete_cases:[0,1],rejected:1,rejection:"D_bad_guard18_residue3",conclusion:"backCarry dd (U+3) 19=0"});
 affine("D_next_reflected_zero","hDB20",["b=0","b=c"],"c=0");
 affine("D19_to_Unine","hU19",["u+10*(1+0)=2*9+1+0"],"u=9");
 closedDivision("U_low20","hUL20",9,0,0);
 affine("U_reflected_binary","hBad",["b≤1"],"b=0 ∨ b=1","U-back contradiction split");
 affine("U_bad_next_reflected_one","hUB20Bad",["b=1","b=c"],"c=1","U-back=1");
 affine("U_bad_R18","hR18Bad",["r=2*0+1"],"r=1","U-back=1");
 affine("U_bad_S18_form","hS18BadEq",["q=2*1+1+r","s=q+8"],"s=11+r","U-back=1");
 affine("R_reflected_binary","hRBOne",["b≤1"],"b=0 ∨ b=1","U-back=1, R-back split");
 affine("U_bad_R_one_S12","hS18Twelve",["s=11+1"],"s=12","U-back=1, R-back=1");
 guardFalse("U_bad_R_one_guard18_residue2",12,1);
 branchLogic.push({id:"U_bad_R19_reflected_zero",bit_bound:"hRB19Bit",complete_cases:[0,1],rejected:1,rejection:"U_bad_R_one_guard18_residue2",scope:"U-back=1",conclusion:"backCarry rr (U+3) 19=0"});
 affine("U_bad_R19nine","hR19Bad",["r+10*(0+1)=2*9+0+1"],"r=9","U-back=1");
 affine("U_bad_R20backzero","hRB20Bad",["b=0","b=c"],"c=0","U-back=1");
 closedDivision("U_bad_R_low20","hRL20Bad",9,0,0);
 affine("U_bad_Q19eighteen","hQ19Bad",["q+10*(0+0)=2*9+0+0"],"q=18","U-back=1");
 closedDivision("U_bad_Q_low20","hQL20Bad",18,0,1);
 affine("U_bad_Q18three","hQ18Bad",["q=2*1+1+0"],"q=3","U-back=1");
 affine("U_bad_S18eleven","hS18Bad",["s=3+8"],"s=11","U-back=1");
 affine("U_bad_S19twelve","hS19Bad",["s+10*(1+0)=18+3+0+1"],"s=12","U-back=1");
 closedDivision("U_bad_S_low19","hSL19Bad",11,1,1);
 guardFalse("U_bad_guard19_residue2",12,1);
 branchLogic.push({id:"U19_reflected_zero",bit_bound:"hUB19Bit",complete_cases:[0,1],rejected:1,rejection:"U_bad_guard19_residue2",conclusion:"backCarry uu (U+3) 19=0"});
 affine("U_next_reflected_zero","hUB20",["b=0","b=c"],"c=0");
 affine("U19_to_Reighteen","hR19",["r+10*(0+0)=2*9+0+0"],"r=18");
 closedDivision("R_low20","hRL20",18,0,1);
 affine("R19_to_Qform","hQ19",["q+10*(1+1)=2*18+0+b"],"q=16+b");
 affine("R18zero","hR18",["r=2*0+0"],"r=0");
 affine("Q18two","hQ18",["q=2*0+1+1"],"q=2");
 affine("S18ten","hS18",["s=2+8"],"s=10");
 closedDivision("S_low19","hSL19",10,1,1);
 affine("Q19high","hQB19",["b≤1","q=16+b"],"10≤q ∧ q≤17");
 quotient("Q19_low20","hQL20","q+0","l",["b≤1","q=16+b"],"l=1");
 affine("Q19_to_Sform","hS19",["q=16+b","s+10*(1+0)=q+2+0+1"],"s=9+b");
 quotient("S19_low20","hSL20","s+1","l",["b≤1","s=9+b"],"l=1");
 prove("current32_to_Qseventeen",["q=16+b","b=1"],"q=17");
 for(const b of[0,1])ck("free_R20_local_relaxation."+b,
   Math.floor((16+b)/10)===1&&Math.floor((9+b+1)/10)===1,
   {reflected_R20:b,Q19:16+b,S19:9+b,scope:"Only returned affine inlet equations; no realization or actual orbit existence claim"});


 const expectedPins={inletSource:"1190e1fabb3ba6ccc8cdb34ee5831709111c2866",inletAudit:"b1092e8051ba784fadb2557cc13017763d195448",
 exclusionSource:"9e73ae45a3fe54d25cd84674bcffc0d4b8f8d18a",exclusionAudit:"a1cf1cc55dd198cacf43fff1450eb82628c11f51",
 parentSource:"6c701bf36de894866dd5970dc9bae8ddf8ca777e",parentAudit:"02fe92c6a043056e1e4ec4891f12df4b1da3cc54",
 current32Source:"292f578b3b64a7a825f45ca85ba78b4a588f4b6e",current32Audit:"c822f2e41fdfda238c3001d1a184a13baf6079e5",
 aggregateSource:"b5d9274afa58b7a639de799f727d862b8e760b2f",aggregateAudit:"e37e6ceb0cbb7a95877f3c6af65d217c50466977",
 foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",frameSource:"c0d2df174123fb813e3d20cb49af2764f26a94e4",allGuardsSource:"f9c2e5767211bbf05e3242d9371dbed6648d7689",guardSource:"a10df83304707039c299ff7737d31a057e5f1749"};
 Object.entries(expectedPins).forEach(([k,p])=>eq("frozen."+k,U.pin(F[k]).git_blob,p));
 const ppeer=JSON.parse(F.parentPeer),cpeer=JSON.parse(F.current32Peer),apeer=JSON.parse(F.aggregatePeer),
 pr=JSON.parse(F.parentReport),cr=JSON.parse(F.current32Report),ar=JSON.parse(F.aggregateReport);
 eq("reuse.parent_scope",[ppeer.metrics.checks,ppeer.metrics.findings],[362,18]);
 eq("reuse.current32_scope",[cpeer.metrics.checks,cpeer.metrics.findings],[597,20]);
 eq("reuse.aggregate_scope",[apeer.review.checks,apeer.review.findings],[289,20]);
 [["parent",pr,"parentSource","parentAudit"],["current32",cr,"current32Source","current32Audit"],["aggregate47",ar,"aggregateSource","aggregateAudit"]].forEach(([id,r,s,a])=>{
   eq("reuse."+id+".source",r.source.git_blob,U.pin(F[s]).git_blob);eq("reuse."+id+".audit",r.audit.git_blob,U.pin(F[a]).git_blob);
   reuse.push({scope:id,source:U.pin(F[s]),audit:U.pin(F[a]),reproduction:U.pin(F[id==="aggregate47"?"aggregatePeer":id==="current32"?"current32Peer":"parentPeer"]),report:U.pin(F[id==="aggregate47"?"aggregateReport":id==="current32"?"current32Report":"parentReport"]),rerun:false});
 });
 const ih=JSON.parse(F.inletHistory);eq("history.inlet_source_corrections",ih.sourceCorrections,0);eq("history.inlet_checker_corrections",ih.corrections.length,2);
 ih.corrections.forEach((x,j)=>{eq("history.inlet_kind."+j,x.kind,"AUTHOR_CHECKER_EXPECTATION_ONLY");eq("history.inlet_source_unchanged."+j,x.sourceChanged,false);});
 const ir=JSON.parse(F.inletReport),er=JSON.parse(F.exclusionReport);
 eq("author.inlet_checks",ir.checks.length,373);eq("author.exclusion_checks",er.checks.length,343);
 eq("author.inlet_source",ir.source.git_blob,expectedPins.inletSource);eq("author.exclusion_source",er.source.git_blob,expectedPins.exclusionSource);
 findings.push(
 {id:"original24",finding:"Both declarations preserve all original24 callers and exact domain bytes."},
 {id:"whole_parent",finding:"Each new palindrome result has the complete immediate predecessor as its literal left conjunct; full source-type and imported-audit inverses pass."},
 {id:"same_witnesses",finding:"The eight canonical witnesses, matchedStop, inherited outer/inner guards and t+7 palindrome remain unchanged."},
 {id:"retained_width",finding:"Existing N>=27 and U=N+1 discharge all column18/19/20/21 room requirements internally."},
 {id:"same_prefix",finding:"The retained first-six prefix and same matchedStop nine-ray supply the seven-column frame prefix."},
 {id:"literal_helpers",finding:"All seven inlet private helpers are literal reviewed c0d2 declarations; no old helper or scalar proof was rerun."},
 {id:"frame19",finding:"The exact seven-argument frame supplies the same nine row aliases, all clock flags, eight admissibilities and three nongrowing terminal clocks; all19 fields are preserved."},
 {id:"allguards",finding:"The exact existing all-guards supplier uses original canonical F, t and future palindrome. The mirror-index conversion preserves both actual reflected inlets."},
 {id:"inlet_conditions",finding:"S16=4, F18=12 and F19=8 or17 are conclusion-side conditions, not new theorem callers."},
 {id:"old_twelve",finding:"The literal retained F18=12 row supplies F/A/E/D18=12/4/12/10 and the actual F carry pair; old growing corridor supplies actual A/E carries."},
 {id:"first_growing",finding:"New growing balances at19 yield A19=11,E19=6,D19=9 with exact incoming/outgoing carries."},
 {id:"first_contradiction",finding:"D-reflected19=1 forces S18=13, contradicting the same actual guard. This derives D-reflected19/20=0."},
 {id:"second_contradiction",finding:"U-reflected19=1 first excludes reflectedR19=1 through S18=12 and lowerS18=1, then forces S19=12 with lowerS19=1. The retained S19 guard excludes it."},
 {id:"inlet32",finding:"All32 returned column19 facts are checked against their proof labels, helper applications, exact arithmetic and final tuple order."},
 {id:"free_R20",finding:"The inlet leaves reflectedR20 free. Its Q19=16+reflectedR20 and S19=9+reflectedR20 formulas are retained without choosing the bit."},
 {id:"current32",finding:"All32 exact current-supplier arguments use the same U/20 rows and actual h=reflectedF19. The final returned reflectedR20=1 is projected exactly."},
 {id:"Q19seventeen",finding:"The inlet Q19 formula and current32 reflectedR20=1 give Q19=17 by exact equality transport."},
 {id:"aggregate47",finding:"All47 exact aggregate arguments, ten current/next maps, both incoming triples and the actual second guard inlet match the same index20."},
 {id:"only_S20",finding:"The exclusion applies the retained S20 guard; no S21 guard is requested or inferred."},
 {id:"both_values",finding:"The common disjunctive inlet contradiction separately excludes F19=8 and F19=17."},
 {id:"source_math_only",finding:"Only new consumer affine implications and exact quotient/guard reductions were checked; source peers do not provide Lean compilation or native admission."},
 {id:"history",finding:"Two inlet author-checker expectation corrections remain immutable history; source/audit bytes are unchanged. Historical pending dependency labels are supplemented, not rewritten."},
 {id:"no_replays",finding:"Parent362, current597, aggregate289, frame237 and allguards175 authorities are reused at exact pins. No old mathematical suite, author builder, census or producer was replayed."},
 {id:"scope",finding:"This review supplies no actual196 occurrence, unconditional palindrome exclusion, native execution, identity change, controller action or source mutation."});


 return {
  schema:"p196-independent-twelve-eight-inlet-exclusion-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"verification_route",
  targets:types.map(({module,endpoint,arity,source,audit})=>({module,endpoint,arity,source,audit})),
  metrics:{checks:checks.length,findings:findings.length,public_endpoints:2,original_arities:[24,24],inlet_return_fields:32,frame_fields:19,new_selected_supplier_arguments:79,applications:apps.length,private_applications:privateCalls.length,balance_types:balanceChecks.length,proof_type_checks:propositionChecks.length,projections:projections.length,new_affine_implications:mathChecks.length,negated_clauses:mathChecks.reduce((s,x)=>s+x.runs.length,0),closed_quotients:closedDivisions.length,old_suite_replays:0,native:0},
  input_files:Object.fromEntries(Object.entries(I.files).map(([k,v])=>[k,v.pin])),
  types,applications:apps,application_types:callTypes,argument_ledger:argumentsChecked,private_applications:privateCalls,
  exact_balance_types:balanceChecks,foundation_primitive_applications:primitives,proposition_checks:propositionChecks,projections,
  new_mathematics:{scope:"Only new actual-consumer affine arithmetic; all-natural symbolic implication certificates, no finite old producer replay",method:"Nonnegative integer affine elimination with sound integer rounding; exact negation of every target; closed quotient reductions use decimal carry recurrence",implications:mathChecks,source_links:newAffines,closed_divisions:closedDivisions,guard_contradictions:guardContradictions,complete_binary_branch_logic:branchLogic},
  reused_authorities:reuse,history:{inlet_author_checker:U.pin(F.inletHistory),source_corrections:0,audit_corrections:0,current_dependency_binding:U.pin(F.dependencyPeers)},checks,findings,
  qualifications:{source_only:true,uncompiled_actual_adapters:true,no_new_caller:true,no_new_guard:true,reflected_R20_free_until_current32:true,current32_and_aggregate47_native_not_inferred:true,all_parent_M_phases_retained:true,actual196_occurrence:false,P196:"UNDECIDED"},
  native:0,host:0,old_suite_replays:0,author_builders_executed:0,source_mutations:0,audit_mutations:0,refs:0,activation:0
 };
}
