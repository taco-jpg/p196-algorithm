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

function reviewSevenFourForwardContinuation(I){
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


  const sourceTypes=[],privateCalls=[],scalarContracts=[],propositionChecks=[],reuse=[];
  for(const [id,v]of Object.entries(I.files)){eq("input."+id,U.pin(v.raw),v.pin);F[id]=v.raw;}
  eq("source.identity",U.pin(F.source).git_blob,"f81c109d51124a33a0bf5419de61cb85d277ba7a");
  eq("audit.identity",U.pin(F.audit).git_blob,"2b182533f806f437646f9bf9eaee9a4cd5de3f7f");
  eq("imports.foundation_only",imports(F.source),["P196.Foundations.LychrelDigitSums"]);
  eq("foundation.accepted_source_pin",U.pin(F.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  const module="P196.Direct196Nongrowth.SevenFourForwardContinuation";
  const names=["four_nongrowing_one_back_nine","three_growing_four_five_thirteen_corridor","growing_matched_three_output_two_inverse"];
  const arities=[23,21,11],sigs=names.map(n=>H.signature(F.source,n)),bodies=names.map(n=>body(F.source,n));
  eq("public_inventory",publics(F.source),names);eq("public_arities",sigs.map((s,j)=>H.binders(s.header,names[j]).length),arities);
  has("namespace.open",F.source,"namespace "+module);has("namespace.close",F.source,"end "+module);
  eq("source.opens",F.source.match(/^open .*$/gm),["open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"]);
  ck("source.no_holes_native_or_extra_axioms",!/\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac)\b/.test(F.source));
  eq("source.queries",F.source.match(/^#print axioms .+$/gm),names.map(n=>"#print axioms "+n));
  eq("audit.queries",F.audit.match(/^#print axioms .+$/gm),names.map(n=>"#print axioms "+module+"."+n));
  eq("audit.import",imports(F.audit),[module]);
  const examples=auditExamples(F.audit);eq("audit.complete_example_count",examples.length,3);
  const expectedNames=[
    "k j c b f N i hk hj hc hb hi hKNG hJNG hCNG hBNG hKJ hJC hCB hBF hLow hBack hK",
    "f a e d N i hf ha he hi0 hi hFG hAG hEG hFA hAE hED hPrev hLow hBackPrev hF",
    "q w L i h hq hRoom hGrow hMap hMatched hOutput"
  ];
  const publicSpecs=[
    {
      functions:["k","j","c","b","f"],nats:["N","i"],
      props:[
        ["hk","Admissible N k"],["hj","Admissible N j"],["hc","Admissible N c"],["hb","Admissible N b"],["hi","i<N"],
        ["hKNG","carry k N=0"],["hJNG","carry j N=0"],["hCNG","carry c N=0"],["hBNG","carry b N=0"],
        ["hKJ","nextColumns k N i=j i"],["hJC","nextColumns j N i=c i"],["hCB","nextColumns c N i=b i"],["hBF","nextColumns b N i=f i"],
        ["hLow","carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=0"],
        ["hBack","backCarry k N i=0 ∧ backCarry j N i=0 ∧ backCarry c N i=0 ∧ backCarry b N i=1"],["hK","2≤k i"]
      ],
      result:"c i=9 ∧ b i=9 ∧ f i=9 ∧ carry k (i+1)=0 ∧ carry c (i+1)=1 ∧ carry b (i+1)=0 ∧ "+
        "backCarry j N (i+1)=0 ∧ backCarry c N (i+1)=0 ∧ backCarry b N (i+1)=1 ∧ "+
        "((k i=2 ∧ j i=4 ∧ carry j (i+1)=0 ∧ backCarry k N (i+1)=0) ∨ (k i=4 ∧ j i=9 ∧ carry j (i+1)=1 ∧ backCarry k N (i+1)=1))"
    },
    {
      functions:["f","a","e","d"],nats:["N","i"],
      props:[
        ["hf","Admissible N f"],["ha","Admissible (N+1) a"],["he","Admissible (N+2) e"],
        ["hi0","0<i"],["hi","i<N"],["hFG","carry f N=1"],["hAG","carry a (N+1)=1"],["hEG","carry e (N+2)=1"],
        ["hFA","nextColumns f N i=a i"],["hAE","nextColumns a (N+1) i=e i"],["hED","nextColumns e (N+2) i=d i"],
        ["hPrev","f (i-1)=4 ∧ a (i-1)=5 ∧ e (i-1)=13"],
        ["hLow","carry f i=0 ∧ carry a i=0 ∧ carry e i=1"],
        ["hBackPrev","backCarry f N (i-1)=0 ∧ backCarry a (N+1) (i-1)=0 ∧ backCarry e (N+2) (i-1)=1"],
        ["hF","f i=9"]
      ],
      result:"carry f (i+1)=0 ∧ backCarry a (N+1) i=1 ∧ carry a (i+1)=1 ∧ carry e (i+1)=1 ∧ "+
        "a i=13+backCarry f N i ∧ e i+4=a i ∧ backCarry f N i=backCarry f N (i+1) ∧ "+
        "((a i=13 ∧ e i=9 ∧ d i=3 ∧ backCarry f N i=0 ∧ backCarry e (N+2) i=0 ∧ backCarry e (N+2) (i+1)=0) ∨ "+
        "(a i=13 ∧ e i=9 ∧ d i=4 ∧ backCarry f N i=0 ∧ backCarry e (N+2) i=1 ∧ backCarry e (N+2) (i+1)=1) ∨ "+
        "(a i=14 ∧ e i=10 ∧ d i=5 ∧ backCarry f N i=1 ∧ backCarry e (N+2) i=1))"
    },
    {
      functions:["q","w"],nats:["L","i","h"],
      props:[
        ["hq","Admissible L q"],["hRoom","0<i ∧ i<L"],["hGrow","carry q L=1"],
        ["hMap","nextColumns q L i=w i"],
        ["hMatched","q (i-1)=3+9*h ∧ carry q i=h ∧ backCarry q L (i-1)=h"],["hOutput","w i=2"]
      ],
      result:"h=1 ∧ q i=9 ∧ carry q (i+1)=1 ∧ backCarry q L i=0 ∧ backCarry q L (i+1)=0"
    }
  ];
  const envs=[];
  for(let j=0;j<3;j++){
    const n=names[j],sig=sigs[j],bs=H.binders(sig.header,n),spec=publicSpecs[j],
      expect=spec.functions.map(v=>[v,"Nat → Nat"]).concat(spec.nats.map(v=>[v,"Nat"]),spec.props);
    typecheck("public."+n,F.source,n,expect,spec.result);
    const ax=H.signature(examples[j],"",true);
    same("audit."+n+".domain",ax.binders,sig.binders);same("audit."+n+".complete_result",ax.result,sig.result);
    same("audit."+n+".fully_applied",examples[j].slice(ax.header.length),":= by exact "+module+"."+n+" "+expectedNames[j]);
    sourceTypes.push({module,name:n,arity:arities[j],callers:bs,complete_result:sig.result,complete_imported_example:examples[j]});
    envs.push(Object.fromEntries(bs.map(v=>[v.name,v.type])));
  }
  const oldNames=["back_bit","growing_balance","nongrowing_balance","column_constraints","zero_back_k_lower","zero_back_j_nine","zero_back_c_nine"];
  const newNames=["one_back_b_nine","two_four_kj_inverse","nine_previous_four","thirteen_fourteen_previous_five","nine_ten_previous_thirteen","matched_three_two_inverse"];
  eq("private.exact_inventory",privates(F.source),oldNames.concat(newNames));
  for(const n of oldNames)eq("reuse.literal."+n,H.block(F.source,n),H.block(F.parentSource,n));
  const peer=JSON.parse(F.parentPeer);
  eq("reuse.parent_source",peer.source,U.pin(F.parentSource));eq("reuse.parent_audit",peer.audit,U.pin(F.parentAudit));
  eq("reuse.parent_checks",peer.checks,245);eq("reuse.parent_findings",peer.findings,18);
  reuse.push({scope:"Seven literal private declarations from reviewed upstream54",source:U.pin(F.parentSource),audit:U.pin(F.parentAudit),peer:U.pin(F.parentPeer),checks:245,findings:18,helpers:oldNames,replayed:false});
  const packet=JSON.parse(F.authorPacket),history=JSON.parse(F.authorHistory);
  eq("author.public_arities",packet.publics.map(v=>v.argument_count),arities);
  eq("author.no_source_correction",history.source_corrections,0);eq("author.no_audit_correction",history.audit_corrections,0);
  has("author.history_bound",F.authorPacket,U.pin(F.authorHistory).git_blob);
  eq("author.source_unchanged",packet.source,U.pin(F.source));eq("author.audit_unchanged",packet.audit,U.pin(F.audit));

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
  function declarationSig(name){return psig(F.source,name);}
  function callPrivate(j,label,name,args,env){
    const text=bodies[j],offset=label==="$final"?text.indexOf("  exact "+name):text.indexOf("have "+label);
    if(offset<0)throw Error("Missing call label "+label);
    const sig=declarationSig(name),call=application(names[j]+"."+label,text.slice(offset),name,sig,args),inst=instantiate(sig,args),
      bs=H.binders(sig.header,name);
    bs.forEach((v,k)=>{
      if(v.type==="Nat"||v.type==="Nat → Nat")return;
      propositionEqual("call."+names[j]+"."+label+"."+v.name,proofType(env,args[k]),inst.requirements[k]);
    });
    if(label!=="$final")env[label]=inst.result;
    privateCalls.push({public:names[j],label,callee:name,arity:args.length,arguments:call.arguments,requirements:inst.requirements,result:inst.result,
      proof_scope:oldNames.includes(name)?"REUSED_LITERAL":"NEW_SCALAR_VERIFIED"});
    return inst.result;
  }
  function tupleInto(env,type,names,id){
    const fields=seq(type,names.length);names.forEach((n,j)=>{env[n]=fields[j];projections.push({id:id+"."+n,type:fields[j]});});
  }
  function checkRcCases(j,env,original,labels){
    has("destructure."+names[j]+"."+original,bodies[j],"rcases "+original+" with ⟨"+labels.join(",")+"⟩");
    tupleInto(env,env[original],labels,names[j]+"."+original);
  }
  function rewriteAt(j,env,label,equalities){
    has("rewrite."+names[j]+"."+label,bodies[j],"rw ["+equalities.join(",")+"] at "+label);
    env[label]=rewriteProposition(env[label],equalities.map(e=>proofType(env,e)));
  }
  function simpaFact(j,env,label,proof,rewrites){
    const stated=typedHave(bodies[j],label),start=bodies[j].indexOf("have "+label+" :"),
      end=bodies[j].indexOf("\n  have ",start+1),chunk=bodies[j].slice(start,end<0?undefined:end);
    has("simpa.source."+names[j]+"."+label,chunk,"using "+proof);
    has("simpa.allowed."+names[j]+"."+label,chunk,"simpa only [");
    const ns=(/simpa only \[([^\]]+)\]/.exec(chunk)||[])[1];
    if(ns===undefined)throw Error("Missing simpa list "+label);
    const used=ns.split(",").map(x=>x.trim()),actualRewrite=used.filter(x=>!x.startsWith("Nat."));
    eq("simpa.rewrite_inventory."+names[j]+"."+label,actualRewrite,rewrites);
    for(const x of used.filter(x=>x.startsWith("Nat.")))ck("simpa.Nat_lemma."+names[j]+"."+label+"."+x,
      ["Nat.add_zero","Nat.zero_add","Nat.mul_zero","Nat.mul_one"].includes(x));
    const actual=rewriteProposition(proofType(env,proof),rewrites.map(x=>proofType(env,x)));
    propositionEqual("simpa.type."+names[j]+"."+label,stated,actual);env[label]=stated;
  }
  function finalTuple(j,env,proofs){
    const target=seq(sigs[j].result,proofs.length);
    proofs.forEach((p,k)=>propositionEqual("return."+names[j]+"."+k,proofType(env,p),target[k]));
    has("return.source."+names[j],bodies[j],"exact ⟨"+proofs.slice(0,Math.min(proofs.length,6)).join(","));
  }

  const e0=envs[0],e1=envs[1],e2=envs[2];
  checkRcCases(0,e0,"hLow",["hKL","hJL","hCL","hBL"]);
  checkRcCases(0,e0,"hBack",["hKB","hJB","hCBk","hBB"]);
  for(const [q,Q,hAdm,hNG]of [["k","K","hk","hKNG"],["j","J","hj","hJNG"],["c","C","hc","hCNG"],["b","B","hb","hBNG"]]){
    callPrivate(0,"h"+Q+"Col","column_constraints",[q,"N","i",hAdm,"hi"],e0);
    callPrivate(0,"e"+Q,"nongrowing_balance",[q,"N","i",hAdm,"hi",hNG],e0);
  }
  for(const[label,eqs]of [["eK",["hKJ","hKL","hKB"]],["eJ",["hJC","hJL","hJB"]],
    ["eC",["hCB","hCL","hCBk"]],["eB",["hBF","hBL","hBB"]]])rewriteAt(0,e0,label,eqs);
  for(const[label,proof,rw]of [
    ["kLo","hKCol.2.2.2.2.2.1",["hKL"]],["kHi","hKCol.2.2.2.2.2.2.1",["hKL"]],
    ["kBack","hKCol.2.2.2.2.2.2.2.2",["hKB"]],["eK'","eK",[]]
  ])simpaFact(0,e0,label,proof,rw);
  callPrivate(0,"kRow","zero_back_k_lower",
    ["(k i)","(j i)","(carry k (i+1))","(backCarry k N (i+1))","hK","hKCol.2.2.2.2.1","kBack","kLo","kHi","eK'"],e0);
  for(const[label,proof,rw]of [
    ["jLo","hJCol.2.2.2.2.2.1",["hJL"]],["jHi","hJCol.2.2.2.2.2.2.1",["hJL"]],
    ["jBack","hJCol.2.2.2.2.2.2.2.2",["hJB"]],["cBack","hCCol.2.2.2.2.2.2.2.2",["hCBk"]],["eJ'","eJ",[]]
  ])simpaFact(0,e0,label,proof,rw);
  callPrivate(0,"jRow","zero_back_j_nine",
    ["(j i)","(c i)","(carry j (i+1))","(backCarry j N (i+1))","(backCarry c N (i+1))",
      "kRow.2","hJCol.2.2.2.2.1","hCCol.2.2.2.2.1","jBack","cBack","jLo","jHi","eJ'"],e0);
  for(const[label,proof,rw]of [
    ["cLo","hCCol.2.2.2.2.2.1",["hCL"]],["cHi","hCCol.2.2.2.2.2.2.1",["hCL"]],["eC'","eC",[]]
  ])simpaFact(0,e0,label,proof,rw);
  callPrivate(0,"cRow","zero_back_c_nine",
    ["(c i)","(b i)","(carry c (i+1))","(backCarry c N (i+1))","jRow.2.2","hCCol.2.2.2.2.1","cBack","cLo","cHi","eC'"],e0);
  for(const[label,proof,rw]of [
    ["bLo","hBCol.2.2.2.2.2.1",["hBL"]],["bHi","hBCol.2.2.2.2.2.2.1",["hBL"]],
    ["bBack","hBCol.2.2.2.2.2.2.2.1",["hBB"]],["eB'","eB",[]]
  ])simpaFact(0,e0,label,proof,rw);
  callPrivate(0,"bRow","one_back_b_nine",
    ["(b i)","(f i)","(carry b (i+1))","(backCarry b N (i+1))","cRow.2.2","hBCol.2.2.2.2.1","bBack","bLo","bHi","eB'"],e0);
  simpaFact(0,e0,"kEq","eK'",["kRow.1"]);
  callPrivate(0,"kjRow","two_four_kj_inverse",
    ["(k i)","(j i)","(carry j (i+1))","(backCarry k N (i+1))","jRow.1","hKCol.2.2.2.2.1","kEq","jLo","jHi"],e0);
  finalTuple(0,e0,["jRow.2.2","cRow.2.2","bRow.2.2","kRow.1","cRow.1","bRow.1","jRow.2.1","cRow.2.1","bRow.2.1","kjRow"]);
  ck("fourNG.public_body_no_broad_omega",!/\bomega\b/.test(bodies[0]));

  checkRcCases(1,e1,"hPrev",["hFP","hAP","hEP"]);
  checkRcCases(1,e1,"hLow",["hFL","hAL","hEL"]);
  checkRcCases(1,e1,"hBackPrev",["hFBP","hABP","hEBP"]);
  for(const [label,t,proof]of [["hiA","i<N+1","Nat.lt_trans hi (Nat.lt_succ_self N)"],
    ["hiE","i<N+2","Nat.lt_trans hiA (Nat.lt_succ_self (N+1))"]]){
    e1[label]=typedHave(bodies[1],label);same("growing.width."+label,e1[label],t);
    has("growing.width_proof."+label,bodies[1],"have "+label+" : "+t+" := "+proof);
  }
  for(const[q,Q,w,ha,hi,hg]of [["f","F","N","hf","hi","hFG"],["a","A","(N+1)","ha","hiA","hAG"],["e","E","(N+2)","he","hiE","hEG"]]){
    callPrivate(1,"h"+Q+"Col","column_constraints",[q,w,"i",ha,hi],e1);
    callPrivate(1,"e"+Q,"growing_balance",[q,w,"i",ha,"hi0",hi,hg],e1);
  }
  for(const[label,eqs]of [["eF",["hFA","hFP","hFL","hFBP"]],["eA",["hAE","hAP","hAL","hABP"]],["eE",["hED","hEP","hEL","hEBP"]]])rewriteAt(1,e1,label,eqs);
  for(const[label,proof,rw]of [["fLo","hFCol.2.2.2.2.2.1",["hFL"]],["fHi","hFCol.2.2.2.2.2.2.1",["hFL"]],["eF'","eF",[]]])simpaFact(1,e1,label,proof,rw);
  callPrivate(1,"fRow","nine_previous_four",
    ["(f i)","(a i)","(carry f (i+1))","(backCarry f N i)","(backCarry f N (i+1))",
    "hF","hFCol.2.2.2.1","hFCol.2.2.2.2.1","fLo","fHi","hFCol.2.2.2.2.2.2.2.1","hFCol.2.2.2.2.2.2.2.2","eF'"],e1);
  e1.hABound=typedHave(bodies[1],"hABound");same("growing.A_bound_type",e1.hABound,"13≤a i ∧ a i≤14");
  has("growing.A_bound_direct_proof",bodies[1],
    "rw [fRow.2.2]\n    exact ⟨Nat.add_le_add_left (Nat.zero_le _) 13,\n      Nat.add_le_add_left hFCol.2.2.2.1 13⟩");
  propositionEqual("growing.A_bound_eq",proofType(e1,"fRow.2.2"),"a i=13+backCarry f N i");
  propositionEqual("growing.A_bound_bit",proofType(e1,"hFCol.2.2.2.1"),"backCarry f N i≤1");
  for(const[label,proof,rw]of [["aLo","hACol.2.2.2.2.2.1",["hAL"]],["aHi","hACol.2.2.2.2.2.2.1",["hAL"]],["eA'","eA",[]]])simpaFact(1,e1,label,proof,rw);
  callPrivate(1,"aRow","thirteen_fourteen_previous_five",
    ["(a i)","(e i)","(carry a (i+1))","(backCarry a (N+1) i)","(backCarry a (N+1) (i+1))",
    "hABound","hACol.2.2.2.1","hACol.2.2.2.2.1","aLo","aHi","hACol.2.2.2.2.2.2.2.1","hACol.2.2.2.2.2.2.2.2","eA'"],e1);
  for(const[label,proof,rw]of [["eLo","hECol.2.2.2.2.2.1",["hEL"]],["eHi","hECol.2.2.2.2.2.2.1",["hEL"]]])simpaFact(1,e1,label,proof,rw);
  callPrivate(1,"eRow","nine_ten_previous_thirteen",
    ["(e i)","(d i)","(carry e (i+1))","(backCarry e (N+2) i)","(backCarry e (N+2) (i+1))",
    "aRow.2.2.2","hECol.2.2.2.1","hECol.2.2.2.2.1","eLo","eHi","hECol.2.2.2.2.2.2.2.1","hECol.2.2.2.2.2.2.2.2","eE"],e1);
  e1.hCases=typedHave(bodies[1],"hCases");
  const growEnd=seq(sigs[1].result,8);
  propositionEqual("growing.cases_exact_public",e1.hCases,growEnd[7]);
  const scalarERows=disjs(proofType(e1,"eRow.2"),3),physicalRows=disjs(e1.hCases,3);
  const casesData=[
    {A:13,E:9,D:3,FB:0,EB:0,EBN:0},
    {A:13,E:9,D:4,FB:0,EB:1,EBN:1},
    {A:14,E:10,D:5,FB:1,EB:1}
  ];
  for(let j=0;j<3;j++){
    const row=casesData[j],env={...e1,hCase:scalarERows[j],hA:"a i="+row.A,hFB:"backCarry f N i="+row.FB};
    const outputFields=seq(physicalRows[j],j===2?5:6),proofs=j===2?["hA","hCase.1","hCase.2.1","hFB","hCase.2.2"]:
      ["hA","hCase.1","hCase.2.1","hFB","hCase.2.2.1","hCase.2.2.2"];
    propositionEqual("growing.case."+j+".A_equation",proofType(e1,"aRow.2.2.1"),"e i+4=a i");
    propositionEqual("growing.case."+j+".F_equation",proofType(e1,"fRow.2.2"),"a i=13+backCarry f N i");
    proofs.forEach((p,k)=>propositionEqual("growing.case."+j+".field."+k,proofType(env,p),outputFields[k]));
  }
  has("growing.exact_three_case_split",bodies[1],"rcases eRow.2 with hCase | hCase | hCase");
  eq("growing.cancellation_count",(bodies[1].match(/exact Nat\.add_left_cancel hEq/g)||[]).length,3);
  eq("growing.A_symmetric_projection_count",(bodies[1].match(/simpa only \[hCase\.1\] using aRow\.2\.2\.1\.symm/g)||[]).length,3);
  eq("growing.F_symmetric_projection_count",(bodies[1].match(/simpa only \[hA\] using fRow\.2\.2\.symm/g)||[]).length,3);
  has("growing.exact_first_case_pack",bodies[1],"exact Or.inl ⟨hA,hCase.1,hCase.2.1,hFB,hCase.2.2.1,hCase.2.2.2⟩");
  has("growing.exact_second_case_pack",bodies[1],"exact Or.inr (Or.inl ⟨hA,hCase.1,hCase.2.1,hFB,hCase.2.2.1,hCase.2.2.2⟩)");
  has("growing.exact_third_case_pack",bodies[1],"exact Or.inr (Or.inr ⟨hA,hCase.1,hCase.2.1,hFB,hCase.2.2⟩)");
  finalTuple(1,e1,["fRow.1","aRow.2.1","aRow.1","eRow.1","fRow.2.2","aRow.2.2.1","fRow.2.1","hCases"]);
  ck("growing.public_body_no_broad_omega",!/\bomega\b/.test(bodies[1]));
  ck("growing.A_after_free",!sigs[1].result.includes("backCarry a (N+1) (i+1)"));
  ck("growing.E_after_free_when_ten",!physicalRows[2].includes("backCarry e (N+2) (i+1)"));

  checkRcCases(2,e2,"hMatched",["hPrev","hLow","hPrevBack"]);
  callPrivate(2,"hCol","column_constraints",["q","L","i","hq","hRoom.2"],e2);
  callPrivate(2,"hEq","growing_balance",["q","L","i","hq","hRoom.1","hRoom.2","hGrow"],e2);
  rewriteAt(2,e2,"hEq",["hMap","hOutput","hPrev","hLow","hPrevBack"]);
  simpaFact(2,e2,"hH","hCol.2.1",["hLow"]);
  simpaFact(2,e2,"hLo","hCol.2.2.2.2.2.1",["hLow"]);
  const inverseFinal=callPrivate(2,"$final","matched_three_two_inverse",
    ["(q i)","h","(carry q (i+1))","(backCarry q L i)","(backCarry q L (i+1))",
      "hH","hCol.2.2.1","hLo","hCol.2.2.2.2.2.2.2.2","hEq"],e2);
  propositionEqual("matched_inverse.complete_return",inverseFinal,sigs[2].result);
  ck("matched_inverse.public_body_no_broad_omega",!/\bomega\b/.test(bodies[2]));
  eq("all_private_applications",privateCalls.length,25);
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




  const specs={
    one_back_b_nine:{
      vars:"b f bn bb",
      props:[["_hB","b=9"],["_hBB","bb≤1"],["_hBack","10≤b+bb"],
        ["_hLo","10*bn≤b"],["_hHi","b≤10*bn+9"],["_hEq","f+10*(bn+1)=2*b+bb"]],
      result:"bn=0 ∧ bb=1 ∧ f=9"
    },
    two_four_kj_inverse:{
      vars:"k j jn kb",
      props:[["_hJ","j=4 ∨ j=9"],["_hKB","kb≤1"],["_hEq","j=2*k+kb"],
        ["_hLo","10*jn≤j+1"],["_hHi","j+1≤10*jn+9"]],
      result:"(k=2 ∧ j=4 ∧ jn=0 ∧ kb=0) ∨ (k=4 ∧ j=9 ∧ jn=1 ∧ kb=1)"
    },
    nine_previous_four:{
      vars:"f a fn fb fbn",
      props:[["_hF","f=9"],["_hFB","fb≤1"],["_hFBN","fbn≤1"],
        ["_hLo","10*fn≤f"],["_hHi","f≤10*fn+9"],
        ["_hBackLo","10*fb≤f+fbn"],["_hBackHi","f+fbn≤10*fb+9"],
        ["_hEq","a+10*fn=f+4+fb"]],
      result:"fn=0 ∧ fb=fbn ∧ a=13+fb"
    },
    thirteen_fourteen_previous_five:{
      vars:"a e an ab abn",
      props:[["_hA","13≤a ∧ a≤14"],["_hAB","ab≤1"],["_hABN","abn≤1"],
        ["_hLo","10*an≤a"],["_hHi","a≤10*an+9"],
        ["_hBackLo","10*ab≤a+abn"],["_hBackHi","a+abn≤10*ab+9"],
        ["_hEq","e+10*an=a+5+ab"]],
      result:"an=1 ∧ ab=1 ∧ e+4=a ∧ (e=9 ∨ e=10)"
    },
    nine_ten_previous_thirteen:{
      vars:"e d en eb ebn",
      props:[["_hE","e=9 ∨ e=10"],["_hEB","eb≤1"],["_hEBN","ebn≤1"],
        ["_hLo","10*en≤e+1"],["_hHi","e+1≤10*en+9"],
        ["_hBackLo","10*eb≤e+ebn"],["_hBackHi","e+ebn≤10*eb+9"],
        ["_hEq","d+10*(en+1)=e+13+1+eb"]],
      result:"en=1 ∧ ((e=9 ∧ d=3 ∧ eb=0 ∧ ebn=0) ∨ (e=9 ∧ d=4 ∧ eb=1 ∧ ebn=1) ∨ (e=10 ∧ d=5 ∧ eb=1))"
    },
    matched_three_two_inverse:{
      vars:"m h mn mb mbn",
      props:[["_hH","h≤1"],["_hMN","mn≤1"],["_hLo","10*mn≤m+h"],
        ["_hBackHi","m+mbn≤10*mb+9"],
        ["_hEq","2+10*(mn+h)=m+(3+9*h)+h+mb"]],
      result:"h=1 ∧ m=9 ∧ mn=1 ∧ mb=0 ∧ mbn=0"
    }
  };
  eq("scalar.exact_inventory",Object.keys(specs),newNames);
  for(const [name,spec]of Object.entries(specs)){
    const raw=H.block(F.source,name).replace(/^private /,"");
    const exp=spec.vars.split(" ").map(v=>[v,"Nat"]).concat(spec.props);
    const tc=typecheck("new_scalar."+name,raw,name,exp,spec.result);
    scalarContracts.push({name,source_declaration:U.pin(H.block(F.source,name)),
      variables:spec.vars.split(" "),hypotheses:spec.props.map(([name,type])=>({name,type})),
      result:spec.result,arity:tc.binders.length,scope:"ALL_NAT"});
  }
  const positives=n=>specs[n].props.map(x=>x[1]);
  prove("new_one_back_b_nine",positives("one_back_b_nine"),specs.one_back_b_nine.result);
  const kjBranches=disjs(specs.two_four_kj_inverse.result,2);
  prove("new_two_four_kj_j4",positives("two_four_kj_inverse").concat("j=4"),kjBranches[0]);
  prove("new_two_four_kj_j9",positives("two_four_kj_inverse").concat("j=9"),kjBranches[1]);
  has("math.source.kj_partition",H.block(F.source,"two_four_kj_inverse"),"rcases _hJ with hJ | hJ");
  prove("new_nine_previous_four",positives("nine_previous_four"),specs.nine_previous_four.result,["fb"]);
  has("math.source.F_binary_partition",H.block(F.source,"nine_previous_four"),"have hBits : fb=0 ∨ fb=1 := by omega");
  prove("new_thirteen_fourteen_case_cover",["13≤a","a≤14"],"a=13 ∨ a=14");
  for(const [a,e]of [[13,9],[14,10]])
    prove("new_thirteen_fourteen_a"+a,positives("thirteen_fourteen_previous_five").concat("a="+a),
      "an=1 ∧ ab=1 ∧ e+4=a ∧ e="+e);
  has("math.source.A_partition",H.block(F.source,"thirteen_fourteen_previous_five"),
    "have hCases : a=13 ∨ a=14 := by omega\n  rcases hCases with hCases | hCases <;> omega");
  prove("new_nine_ten_lower",positives("nine_ten_previous_thirteen"),"en=1");
  prove("new_nine_ten_back_bit_cover",["eb≤1"],"eb=0 ∨ eb=1");
  const eTarget=seq(specs.nine_ten_previous_thirteen.result,2),eCases=disjs(eTarget[1],3);
  for(const [j,premises]of [[0,["e=9","eb=0"]],[1,["e=9","eb=1"]],[2,["e=10"]]])
    prove("new_nine_ten_case_"+j,positives("nine_ten_previous_thirteen").concat(premises),
      eTarget[0]+" ∧ ("+eCases[j]+")");
  has("math.source.E_value_partition",H.block(F.source,"nine_ten_previous_thirteen"),"rcases _hE with hE | hE");
  has("math.source.E_back_partition",H.block(F.source,"nine_ten_previous_thirteen"),"have hBits : eb=0 ∨ eb=1 := by omega");
  prove("new_matched_three_two_inverse",positives("matched_three_two_inverse"),specs.matched_three_two_inverse.result,["h"]);
  has("math.source.M_phase_partition",H.block(F.source,"matched_three_two_inverse"),"have hBits : h=0 ∨ h=1 := by omega");
  prove("new_growing_A_bound",["a=13+fb","fb≤1"],"13≤a ∧ a≤14");
  for(const [j,row]of casesData.entries())
    prove("new_growing_case_lift_"+j,["e="+row.E,"e+4=a","a=13+fb"],"a="+row.A+" ∧ fb="+row.FB);
  prove("new_growing_shifted_rooms",["i<n"],"i<n+1 ∧ i<n+2");
  eq("math.implication_count",mathChecks.length,18);
  const mathCoverage=[
    {helper:"one_back_b_nine",implications:["new_one_back_b_nine"],partition:"No added partition"},
    {helper:"two_four_kj_inverse",implications:["new_two_four_kj_j4","new_two_four_kj_j9"],partition:"Exact declared j=4 or j=9 hypothesis"},
    {helper:"nine_previous_four",implications:["new_nine_previous_four"],partition:"Actual declared reflected bit fb<=1"},
    {helper:"thirteen_fourteen_previous_five",implications:["new_thirteen_fourteen_case_cover","new_thirteen_fourteen_a13","new_thirteen_fourteen_a14"],partition:"Integer interval13<=a<=14"},
    {helper:"nine_ten_previous_thirteen",implications:["new_nine_ten_lower","new_nine_ten_back_bit_cover","new_nine_ten_case_0","new_nine_ten_case_1","new_nine_ten_case_2"],partition:"Declared e9/e10, then actual eb<=1 only in e9 branch"},
    {helper:"matched_three_two_inverse",implications:["new_matched_three_two_inverse"],partition:"Actual declared incoming phase h<=1"}
  ];
  eq("math.coverage_helpers",mathCoverage.map(x=>x.helper),newNames);
  for(const row of mathCoverage)for(const id of row.implications)ck("math.covered."+row.helper+"."+id,mathChecks.some(x=>x.id===id));
  ck("math.A_after_preserved_free",!/\babn\b/.test(specs.thirteen_fourteen_previous_five.result));
  ck("math.E_ten_after_preserved_free",!/\bebn\b/.test(eCases[2]));
  findings.push(
    "All three public declarations retain the complete explicit23/21/11 arguments and exact returns.",
    "All three imported examples are fully applied and followed by fully qualified public axiom queries; total public argument count55.",
    "The import is only the exact accepted Foundation source; no additional actual-orbit module is needed.",
    "All seven old private helpers are byte-identical to the independently reviewed upstream54 source; their proofs and old scalar suite are not replayed.",
    "The first endpoint uses the SAME four nongrowing maps, lower carry0110 and current reflected carry0001, with only its stated K>=2 bound.",
    "The nongrowing conclusion C=B=F=9 is retained with all stated outgoing lower and reflected carries.",
    "Both correlated K/J rows2/4 and4/9 retain their distinct outgoing lowerJ and reflectedK bits.",
    "The second endpoint uses the SAME three growing maps at widthsN,N+1,N+2 and previous columns4/5/13.",
    "Its incoming lower001 and previous reflected001 assumptions are unchanged; rooms for the shifted widths are derived internally.",
    "Current F=9 forces its next lower carry0 and equality of its current and next reflected carries.",
    "The outgoing reflected A carry remains free; the proof does not introduce a hidden value for that bit.",
    "The complete A/E/D alternatives13/9/3,13/9/4,14/10/5 are checked with all correlated reflectedF and reflectedE values.",
    "The E=10 branch leaves the outgoing reflected E carry free, as required by the exact source contract.",
    "All25 private applications have exact argument ledgers and proposition types checked after source rewrites and conjunction projections.",
    "The three physical-row lifts use the stated scalar equalities, exact symmetric projections and Nat addition cancellation.",
    "The matched inverse retains the strict0<i<L room, the SAME growing map and actual incoming matched phase; output2 forces phase1/currentM9/nextlower1/currentback0/nextback0.",
    "The matched scalar implication is verified under its exact weaker Nat hypotheses without adding a current-reflected-bit bound.",
    "Eighteen new exact all-Nat affine implications are checked by contradiction with integral rounding and complete justified partitions; no bounded valuation sample supplies proof credit.",
    "The unchanged source and audit preserve all author checker, serialization and packet metadata correction history separately.",
    "This is an independent source/API/mathematics result only: no Lean elaboration, object, imported audit execution, actual196 occurrence, global exclusion or native admission is claimed."
  );
  return {
    schema:"p196-support240-independent-source-report-v1",
    status:"PASS_SOURCE_ONLY_NEW_SCOPE",
    source:U.pin(F.source),audit:U.pin(F.audit),module,
    complete_public_types:sourceTypes,
    metrics:{checks:checks.length,findings:findings.length,public_endpoints:3,
      public_arities:arities,full_argument_total:55,literal_reused_helpers:7,
      new_scalar_helpers:6,private_calls:privateCalls.length,
      projections:projections.length,proposition_checks:propositionChecks.length,
      new_affine_implications:mathChecks.length,
      negated_clauses:mathChecks.reduce((s,x)=>s+x.runs.length,0),
      old_suite_replays:0,author_builder_replays:0,native:0},
    scalar_contracts:scalarContracts,scalar_coverage:mathCoverage,
    private_applications:privateCalls,proof_argument_types:propositionChecks,
    projections,symbolic_math:mathChecks,reuse,checks,findings,
    history:{author_history:U.pin(F.authorHistory),author_selection:U.pin(F.authorSelection),author_reproduction:U.pin(F.authorReproduction)},
    source_corrections:0,audit_corrections:0,
    qualification:{source_only:true,native:0,host:0,actual24_edits:0,
      old_graph:0,old_census:0,actual196_occurrence:false,P196:"UNDECIDED",new_scope_only:true}
  };
}
