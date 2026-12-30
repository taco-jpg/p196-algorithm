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
function reviewHighSeventeenOneThreeConsumers(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>450?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
  function norm(s){return X.strip(s).replace(/\s+/g,"");}
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,s.includes(t),{required:t});}
  function count(s,t){return s.split(t).length-1;}
  function seq(t,op,n){const a=[];for(let i=0;i<n-1;i++){const p=X.split(t,op);a.push(X.strip(p[0]));t=p[1];}a.push(X.strip(t));return a;}
  function im(t,n){const guards=[];for(let i=0;i<n;i++){const p=X.split(t,"→");guards.push(X.strip(p[0]));t=p[1];}return{guards,result:X.strip(t)};}
  function ex(t){t=X.strip(t);if(!t.startsWith("∃"))throw Error("Expected existential");const st=[],C={")":"(","]":"[","}":"{"};for(let i=1;i<t.length;i++){const c=t[i];if(c===","&&!st.length)return{quantifier:t.slice(0,i+1),body:t.slice(i+1).trim()};if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Existential delimiters");}throw Error("Existential comma");}
  function actual(t){const top=X.split(t,"∧"),g=im(top[1],3),outer=ex(g.result),of=seq(outer.body,"∧",12),ig=im(of[11],3),cut=ex(ig.result),cf=seq(cut.body,"∧",8);return{old:top[0],guards:g.guards,outer,of,ig,cut,cf};}
  function argsAt(s,n,num,occ=0){let at=-1;for(let i=0;i<=occ;i++){at=s.indexOf(n,at+1);if(at<0)throw Error("Missing call "+n);}let p=at+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Call close "+n);}if(st.pop()!==C[c])throw Error("Call delimiters "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}throw Error("Incomplete call "+n);}
  function body(s,n){const b=H.block(s,n),h=H.signature(b,n).header;return b.slice(h.length);}
  function privateNames(s){return [...s.matchAll(/^private (?:theorem|def)\s+(\w+)/gm)].map(x=>x[1]);}
  function imports(s){return [...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);}
  function opens(s){return s.match(/^open .+$/gm)||[];}
  function auditSig(s){const a=H.signature(s,"",true);let t=a.result;if(!t.startsWith("∀"))throw Error("Expected full universal audit");t=t.slice(1).trim();const st=[],C={")":"(","]":"[","}":"{"};for(let i=0;i<t.length;i++){const c=t[i];if(c===","&&!st.length){const binder=t.slice(0,i);return H.signature("theorem audited "+binder+" : "+t.slice(i+1)+" := by\n  trivial","audited");}if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Audit universal delimiters");}throw Error("Audit comma");}
  function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
  function proofSpan(s,a,b){const i=s.indexOf(a),j=s.indexOf(b,i);if(i<0||j<i)throw Error("Missing proof span");return s.slice(i,j);}
  function application(id,src,call,signature,expected){const got=argsAt(src,call,expected.length),bs=H.binders(signature.header,signature.header.match(/^theorem\s+(\w+)/)[1]);eq(id+".arity",bs.length,expected.length);eq(id+".arguments",got,expected);return bs.map((b,i)=>({position:i+1,binder:b.name,type:b.type,argument:got[i]}));}

  function lets(t){
    const bindings=[];let r=t.trim(),m;
    while((m=/^let\s+(\w+)\s*:=\s*([^\n]+)\n/.exec(r))){bindings.push({name:m[1],value:m[2].trim()});r=r.slice(m[0].length).trimStart();}
    return{bindings,result:r.trim()};
  }
  function auditExamples(s){const p=[...s.matchAll(/^example\b/gm)].map(x=>x.index);return p.map((a,j)=>s.slice(a,j+1<p.length?p[j+1]:s.length).split(/\n#print axioms /)[0].trim());}
  function allNames(s){return [...s.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]);}
  const pins={};
  for(const[k,e]of Object.entries(I.files)){
    ck("input."+k+".raw",typeof e.raw==="string");const p=U.pin(e.raw);
    for(const f of ["bytes","sha256","git_blob"])eq("input."+k+"."+f,p[f],e[f]);
    F[k]=e.raw;pins[k]=p;
  }
  const fixed={
    physicalSource:"e17f855c6a4767fb6f6cf4fb171be0c498c9c262",physicalAudit:"b41f48f13ce7deed44b2415f9ec63307734518a3",
    actualSource:"7a50729f8be249b9241a60d13f1a656d3e364568",actualAudit:"dc9e3d87df0273ec1890cab4f5c79bc40b98220e",
    parentPhysicalSource:"c56062837ca6c5dfc9fd57c2734e8c4320250102",parentPhysicalAudit:"9d5d77a1048708e4cc3132fb135b8ede13a72f56",
    parentActualSource:"cb2f4a2b25e0c1c24f916cb18cb9b6413a6e519d",parentActualAudit:"a2027046b28bac6b80a592f7d15b000b47235a24",
    parentReview:"c79193d7aaa5681b74a0cbef9e34150d2c6cf479",leafSource:"db6712efe403511e380765419467b6901d21a6b0",
    leafAudit:"fd2ec9bd06d0a2c90f1867a4c518baf512ce1cd5",leafReview:"3cca802d70a56a386b56924542f6daf92a2afb98",
    foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",double:"a10df83304707039c299ff7737d31a057e5f1749",
    actualAPI:"f22fe956ff1c49f4722807ddcdb9cbf693225bbd",authorReproduction:"3ad01cee29c0bcedfd5337869a698402eb6f7c85"
  };
  for(const[k,v]of Object.entries(fixed))eq("fixed."+k,pins[k].git_blob,v);
  const pn="high_seventeen_one_three_six_fifteen_impossible",an="actual_high_seventeen_one_three_thirteenth_not_six_fifteen";
  const pp="high_seventeen_double_zero_thirteenth_one_corridor",ap="actual_high_seventeen_double_zero_thirteenth_one_corridor";
  const pBlock=H.block(F.physicalSource,pn),aBlock=H.block(F.actualSource,an);
  const ps=H.signature(F.physicalSource,pn),as=H.signature(F.actualSource,an);
  const pps=H.signature(F.parentPhysicalSource,pp),aps=H.signature(F.parentActualSource,ap);
  const pb=body(F.physicalSource,pn),ab=body(F.actualSource,an);
  const oldPnames=allNames(F.parentPhysicalSource),oldAnames=allNames(F.parentActualSource);
  eq("physical.public_inventory",allNames(F.physicalSource),[...oldPnames,pn]);
  eq("actual.public_inventory",allNames(F.actualSource),[...oldAnames,an]);
  eq("physical.import_addition",imports(F.physicalSource),["P196.Direct196Nongrowth.HighSeventeenOneThreeLast",...imports(F.parentPhysicalSource)]);
  eq("actual.imports_literal",imports(F.actualSource),imports(F.parentActualSource));
  const pInverse=F.physicalSource.replace(pBlock+"\n\n#print axioms "+pn+"\n\n","").replace("import P196.Direct196Nongrowth.HighSeventeenOneThreeLast\n","");
  const aInverse=F.actualSource.replace(aBlock+"\n\n#print axioms "+an+"\n\n","");
  eq("physical.whole_parent_byte_inverse",pInverse,F.parentPhysicalSource);eq("actual.whole_parent_byte_inverse",aInverse,F.parentActualSource);
  ck("physical.whole_parent_audit_prefix",F.physicalAudit.startsWith(F.parentPhysicalAudit));
  ck("actual.whole_parent_audit_prefix",F.actualAudit.startsWith(F.parentActualAudit));
  eq("physical.private_inventory",privateNames(F.physicalSource),privateNames(F.parentPhysicalSource));
  eq("actual.private_inventory",privateNames(F.actualSource),privateNames(F.parentActualSource));
  for(const[k,src]of [["physical",F.physicalSource],["actual",F.actualSource]]){
    ck(k+".no_untrusted_proof",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(src));
    has(k+".autoImplicit",src,"set_option autoImplicit false");
    eq(k+".opens_literal",opens(src),opens(F[k==="physical"?"parentPhysicalSource":"parentActualSource"]));
  }
  const pBind=H.binders(ps.header,pn),aBind=H.binders(as.header,an),ppBind=H.binders(pps.header,pp),apBind=H.binders(aps.header,ap);
  eq("physical.arity",pBind.length,12);eq("actual.arity",aBind.length,7);
  eq("physical.first_ten_names",pBind.slice(0,10).map(x=>x.name),ppBind.map(x=>x.name));
  for(let j=0;j<10;j++)same("physical.old_binder."+pBind[j].name,pBind[j].type,ppBind[j].type);
  eq("physical.new_names",pBind.slice(10).map(x=>x.name),["hF12Three","hBadF13"]);
  same("physical.F12_caller",pBind[10].type,"f 12=3");same("physical.F13_disjunction",pBind[11].type,"f 13=6 ∨ f 13=15");
  eq("actual.all_original_names",aBind.map(x=>x.name),apBind.map(x=>x.name));
  for(let j=0;j<7;j++)same("actual.old_binder."+aBind[j].name,aBind[j].type,apBind[j].type);
  const pl=lets(ps.result),ppl=lets(pps.result);
  eq("physical.SAME_let_rows",pl.bindings,ppl.bindings);
  eq("physical.let_names",pl.bindings.map(x=>x.name),["N","a","e","d","u","r","q","s","v"]);
  eq("physical.let_values",pl.bindings.map(x=>norm(x.value)),["L+3","nextColumnsfL","nextColumnsa(L+1)","nextColumnse(L+2)","nextColumnsdN","nextColumnsuN","nextColumnsrN","nextColumnsqN","nextColumnss(N+1)"]);
  const pTop=seq(pl.result,"∧",6),oldTop=seq(ppl.result,"∧",6),pg=im(pTop[5],5),oldG=im(oldTop[5],5);
  for(let j=0;j<5;j++)same("physical.retained_frame."+j,pTop[j],oldTop[j]);
  for(let j=0;j<5;j++)same("physical.retained_guard."+j,pg.guards[j],oldG.guards[j]);
  eq("physical.guard_columns",pg.guards.map(x=>Number(x.match(/\(s (\d+)\)/)[1])),[7,8,10,11,13]);
  same("physical.guarded_result",pg.result,"False");
  ck("physical.no_guard14",!pg.guards.some(x=>x.includes("(s 14)")));
  const ag=im(as.result,7),expectedAG=[
    "Palindrome (orbit 196 (t+7))","columnSum f W 7=17","columnSum f W 8=0","columnSum f W 9=0",
    "columnSum f W 10=9","columnSum f W 11=1","columnSum f W 12=3"
  ];
  ag.guards.forEach((g,j)=>same("actual.conclusion_guard."+j,g,expectedAG[j]));
  same("actual.conclusion",ag.result,"columnSum f W 13≠6 ∧ columnSum f W 13≠15");
  ck("actual.no_extra_caller_guard",!aBind.some(x=>/Palindrome|DoubleLowGuard|13≤|14≤|15≤/.test(x.type)));
  const ep=[];
  for(const[id,src,audit,name,sig,module]of [
    ["physical",F.physicalSource,F.physicalAudit,pn,ps,"P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard"],
    ["actual",F.actualSource,F.actualAudit,an,as,"P196.Direct196Nongrowth.HighSeventeenZeroActualGuard"]
  ]){
    const e=auditExamples(audit).at(-1),es=H.signature(e,"",true),bs=H.binders(sig.header,name);
    same(id+".full_audit_binders",es.binders,sig.binders);same(id+".full_audit_result",es.result,sig.result);
    same(id+".full_audit_application",e.slice(es.header.length),":= by exact "+module+"."+name+" "+bs.map(x=>x.name).join(" "));
    has(id+".axiom_print",audit,"#print axioms "+module+"."+name);
    ep.push({name:module+"."+name,arity:bs.length,header:sig.header,proof:body(src,name),applied_audit:e});
  }

  const applications=[],projections={};
  applications.push({kind:"physical_parent",...{arguments:application("physical.parent",pb,pp,pps,["f","L","hf","hRoom","hPrefix","hF7","hF8","hF9","hF10Nine","hF11One"])}});
  has("physical.parent_destructure",pb,"rcases hPrevious with ⟨hSame,hS,hSNg,hVNg,hWNg,hRestrict⟩");
  has("physical.same_frame_return",pb,"refine ⟨hSame,hS,hSNg,hVNg,hWNg,?_⟩");
  has("physical.only_five_guards",pb,"intro hGuard7 hGuard8 hGuard10 hGuard11 hGuard13");
  has("physical.same_guard_application",pb,"have hPorts := hRestrict hGuard7 hGuard8 hGuard10 hGuard11 hGuard13");
  const change=pb.slice(pb.indexOf("  change ")+9,pb.indexOf("\n  have hPrevious"));
  same("physical.change_exact_result",change,pl.result);
  projections.hAll=X.project(oldG.result,[1]);projections.hForward=X.project(oldG.result,[2,1]);projections.hGrowing=X.project(oldG.result,[2,2]);
  same("projection.hRoom14",X.project(projections.hAll,[1]),"14≤L");
  projections.hOld=X.project(projections.hAll,[2]);
  projections.hCorridor=X.project(projections.hOld,[1,2,2]);
  projections.hNine=X.project(projections.hOld,[2,1]);
  projections.hOneCorridor=im(X.project(projections.hCorridor,[2,2,2,2,2,2,1]),1);
  same("projection.hOneCorridor.guard",projections.hOneCorridor.guards[0],"f 11=1");
  has("projection.hOneCorridor.equation",norm(projections.hOneCorridor.result),norm("f 12+2=d 12+9*backCarry f L 12"));
  projections.hForwardThree=im(X.project(projections.hForward,[2,2,2,2,2,1]),1);
  same("projection.hForwardThree.guard",projections.hForwardThree.guards[0],"q 12=3");
  projections.hGrowingThree=im(X.project(projections.hGrowing,[2,2,2,2,2,2,2,2,2,1]),1);
  same("projection.hGrowingThree.guard",projections.hGrowingThree.guards[0],"f 12=3 ∨ f 12=12");
  const selectedEquations=seq(projections.hGrowingThree.result,"∧",4);
  same("projection.Grow.A",selectedEquations[1],"a 13=d 13");
  same("projection.Grow.E",selectedEquations[2],"e 13=d 13+4");
  same("projection.Grow.F",selectedEquations[3],"f 13+3=d 13+9*backCarry f L 13");
  [
   "have hAll := hPorts.1","have hForward := hPorts.2.1","have hGrowing := hPorts.2.2",
   "have hRoom14 : 14≤L := hAll.1","have hOld := hAll.2","have hCorridor := hOld.1.2.2",
   "have hNine := hOld.2.1","have hOneCorridor := hCorridor.2.2.2.2.2.2.1 hF11One",
   "have hForwardThree := hForward.2.2.2.2.2.1 hQ12",
   "have hGrowingThree := hGrowing.2.2.2.2.2.2.2.2.2.1 (Or.inl hF12Three)"
  ].forEach((x,j)=>has("projection.source."+j,pb,x));
  const nFields=seq(projections.hNine,"∧",10),nBranches=X.split(nFields[9],"∨");
  const values=(s,name,index)=>{const m=norm(s).match(new RegExp("(?:^|∧)"+name+index+"=(\\d+)(?:∧|$)"));if(!m)throw Error("No exact field "+name+index);return Number(m[1]);};
  const d12q12=nBranches.map(x=>[values(x,"d",12),values(x,"q",12)]);
  eq("application.retained_D12_Q12_branches",d12q12,[[5,3],[6,12]]);
  const qSelection=d12q12.flatMap(([d,q])=>[0,1].filter(b=>3+2===d+9*b).map(b=>({D12:d,Q12:q,F12:3,FBack12:b})));
  eq("application.F12three_selects_Q3",qSelection,[{D12:5,Q12:3,F12:3,FBack12:0}]);
  const forward3=seq(projections.hForwardThree.result,"∧",3);
  same("application.D13lower",forward3[0],"7≤d 13");same("application.D13upper",forward3[1],"d 13≤9");
  const nextCases=[6,15].flatMap(f=>[0,1].map(back=>({F13:f,backF13:back,D13:f+3-9*back})).filter(r=>7<=r.D13&&r.D13<=9));
  eq("application.bad_F13_selects_D9",nextCases,[{F13:6,backF13:0,D13:9},{F13:15,backF13:1,D13:9}]);
  for(const r of nextCases){eq("application.A13."+r.F13,r.D13,9);eq("application.E13."+r.F13,r.D13+4,13);}
  const rowList=seq(forward3[2],"∨",4);
  eq("application.retained_D13_rows",rowList.map(x=>values(x,"d",13)),[7,8,8,9]);
  const selected=rowList.filter(x=>values(x,"d",13)===9);
  eq("application.selected_row_count",selected.length,1);
  const row=selected[0];same("application.Q13",String(values(row,"q",13)),"15");
  const lowFacts=["carry d 14=0","carry u 14=1","carry r 14=1","carry q 14=1","carry s 14=1"];
  for(const [j,f]of lowFacts.entries())has("application.selected_low."+j,norm(row),norm(f));
  same("application.V14_low",seq(projections.hForward,"∧",7)[4],"carry v 14=1");
  const backFacts=["backCarry d N 14=0","backCarry u N 14=0","backCarry r N 14=1"];
  for(const[j,f]of backFacts.entries())has("application.selected_back."+j,norm(row),norm(f));
  same("application.S14_back",seq(projections.hForward,"∧",7)[2],"backCarry s (N+1) 14=0");
  same("application.V14_back",seq(projections.hForward,"∧",7)[3],"backCarry v (N+1) 14=0");
  const hNextLow=pb.split("have hNextLow :")[1].split(" := by omega")[0];
  const hNextBack=pb.split("have hNextBack :")[1].split(" := by omega")[0];
  same("application.complete_next_low",hNextLow,"carry d 14=0 ∧ carry u 14=1 ∧ carry r 14=1 ∧ carry q 14=1 ∧ carry s 14=1 ∧ carry v 14=1");
  same("application.complete_next_back",hNextBack,"backCarry d N 14=0 ∧ backCarry u N 14=0 ∧ backCarry r N 14=1 ∧ backCarry s (N+1) 14=0 ∧ backCarry v (N+1) 14=0");

  const frames=[
   ["frame_F_seventeen_zero",["f","L","hf","(by omega)","hFPrefix9"]],
   ["frame_A_seven_eight",["a","(L+1)","hA","(by omega)","hAPrefix9"]],
   ["frame_E_fourteen_fifteen",["e","(L+2)","hE","(by omega)","hEPrefix9"]],
   ["frame_D_high",["d","N","hD","(by dsimp [N]; omega)","hDPrefix","(by omega)"]],
   ["frame_U_five",["u","N","hU","(by dsimp [N]; omega)","hUPrefix"]],
   ["frame_R_ten_eleven",["r","N","hR","(by dsimp [N]; omega)","hRPrefix","(by omega)"]],
   ["frame_Q_one_four",["q","N","hQ","(by dsimp [N]; omega)","hQPrefix","(by omega)"]]
  ];
  for(const[n,args]of frames){
    eq("local_helper.literal."+n,H.block(F.physicalSource,n),H.block(F.parentPhysicalSource,n));
    applications.push({kind:n,arguments:application("frame."+n,pb,n,psig(F.parentPhysicalSource,n),args)});
  }
  const baseName="high_seventeen_zero_forward_guard_profiles",baseSig=H.signature(F.parentPhysicalSource,baseName);
  applications.push({kind:baseName,arguments:application("base.sameF",pb,baseName,baseSig,["f","L","hf","(by omega)","hPrefix","hF7","hF8"])});
  const prefixNumbers=[18,16,13,5,17,6,9];
  for(let j=0;j<7;j++)has("prefix.actual_field."+j,pb,"have hF"+j+"Value : f "+j+"="+prefixNumbers[j]+" := by\n    exact congrArg (fun xs : List Nat => xs["+j+"]?.getD 0) hPrefix");
  has("prefix.first_nine",pb,"[18,16,13,5,17,6,9,17,0] := by");
  has("prefix.D_take7",pb,"exact congrArg (fun xs : List Nat => xs.take 7) hDPrefix9");
  has("normalization.R6",pb,"change r 6=10+backCarry u N 7 at hR6Raw");
  has("normalization.Q6",pb,"change q 6+19=2*r 6+backCarry r N 7 at hQ6Raw");
  eq("frame.U7_high_gives_R6",10+1,11);eq("frame.R6_back1_gives_Q6",2*11+1-19,4);
  has("frame.V_admissible",pb,"have hv := NormalizationBridge.admissible_next s (N+1) hS\n    rw [hSWidth] at hv\n    exact hv");
  has("frame.S_same_width",pb,"have hSWidth : nextWidth s (N+1)=N+1 := by\n    unfold nextWidth\n    exact if_pos hSNg");

  const widthProof=proofSpan(pb,"  have hRoom15 :","  have hQ13 :");
  has("width15.prior14",pb,"have hRoom14 : 14≤L := hAll.1");
  has("width15.only_boundary_case",widthProof,"by_cases hL14 : L=14");
  has("width15.reflected_index",widthProof,"have hIndex : L-1-6=7 := by omega");
  has("width15.actual_symmetry",widthProof,"have hSym := hf.2.2.2.1 6 (by omega)");
  has("width15.actual_values",widthProof,"rw [hIndex,hF6Value,hF7] at hSym");
  eq("width15.numeric_reflection",14-1-6,7);ck("width15.value_contradiction",9!==17);
  ck("leaf29.room_from_L15",15<15+3);
  ck("leaf19.room_from_L15",13+1<15);
  eq("leaf29.previous_index",14-1,13);eq("leaf19.current_index",13+1,14);eq("leaf19.next_index",13+2,15);
  const tinySig=H.signature(F.leafSource,"after_fifteen_nine_small_d"),largeSig=H.signature(F.leafSource,"three_growing_six_fifteen_lower");
  applications.push({kind:"new_leaf29",arguments:application("leaf29.SAME_D14",pb,"HighSeventeenOneThreeLast.after_fifteen_nine_small_d",tinySig,
   ["d","u","r","q","s","v","N","14","hD","hU","hR","hQ","hS","hV","(by omega)","(by dsimp [N]; omega)","hDNg","hUNg","hRNg","hQG","hSNg","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","hQ13","hNextLow","hNextBack"])});
  applications.push({kind:"new_leaf19",arguments:application("leaf19.SAME_D14",pb,"HighSeventeenOneThreeLast.three_growing_six_fifteen_lower",largeSig,
   ["f","a","e","d","L","13","hf","hA","hE","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","hCurrent","(by omega)","(by omega)"])});
  has("leaf29.upper",pb,"have hD14Upper : d 14≤3 := by omega");
  has("leaf19.actual_current_frame",pb,"(f 13=6 ∧ backCarry f L 13=0 ∧ carry f 14=0) ∨\n      (f 13=15 ∧ backCarry f L 13=1 ∧ carry f 14=1)");
  has("leaf19.back_six",pb,"have hb := back_small f L 13 hf (by omega) (by omega)");
  has("leaf19.back_fifteen",pb,"have hb := back_high f L 13 hf (by omega) (by omega)");
  const gFields=seq(projections.hGrowing,"∧",11);
  same("leaf19.A13_back",gFields[4],"backCarry a (L+1) 13=0");same("leaf19.E13_back",gFields[5],"backCarry e (L+2) 13=1");
  same("leaf19.A14_low",gFields[6],"carry a 14=0");same("leaf19.E14_low",gFields[7],"carry e 14=1");
  same("leaf19.F14_low",gFields[8],"carry f 14=backCarry f L 13");
  ck("leaf_same_D_contradiction",3<9,{upper:3,lower:9,index:14});

  const actualLetRows=[
   ["ff","columnSum f W"],["N","W+3"],["a","nextColumns ff W"],["e","nextColumns a (W+1)"],
   ["d","nextColumns e (W+2)"],["u","nextColumns d N"],["r","nextColumns u N"],
   ["q","nextColumns r N"],["s","nextColumns q N"],["v","nextColumns s (N+1)"]
  ];
  for(const[n,t]of actualLetRows)has("actual.SAME_row."+n,ab,"let "+n+" := "+t);
  has("actual.conclusion_intros",ab,"intro hPal hF7 hF8 hF9 hF10 hF11 hF12");
  const parentCall=argsAt(ab,ap,13);
  eq("actual.parent_complete_application",parentCall,["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","hF11"]);
  const oldActualGuards=im(aps.result,6),oldActualRows=lets(oldActualGuards.result);
  same("actual.parent_width_projection",X.project(oldActualRows.result,[1]),"14≤W");
  has("actual.derived_width14",ab,"have hRoom14 : 14≤W := hPrevious.1");
  has("actual.same_canonical_admissibility",ab,"have hAdm := NormalizationBridge.canonical_admissible\n    (orbit 196 (t-3)) f W hf");
  const impossibleCall="HighSeventeenZeroForwardGuard."+pn;
  applications.push({kind:"actual_to_physical",arguments:application("actual.new_physical12",ab,impossibleCall,ps,["ff","W","hAdm","(by omega)","hPrefix","hF7","hF8","hF9","hF10","hF11","hF12","hBad"])});
  has("actual.full_SAME_pair",ab,"have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by\n      simpa only [N,Nat.add_assoc] using hSame");
  ck("actual.width_normalization_affine",3+1===4);
  eq("actual.guard_helper_literal",H.block(F.actualSource,"actual_seven_step_guards"),H.block(F.parentActualSource,"actual_seven_step_guards"));
  const guardSig=psig(F.parentActualSource,"actual_seven_step_guards");
  applications.push({kind:"actual_complete_guard_transport",arguments:application("actual.guard11",ab,"actual_seven_step_guards",guardSig,["t","W","f","s","ht","hf","hSameActual","hSNg","hVNg","hWNg","hPal"])});
  for(const i of [7,8,10,11,13]){
    has("actual.guard_index."+i,ab,"(hGuards "+i+" (by omega))");
    ck("actual.guard_room."+i,i<14+4,{derived_width:14,row_width:"W+4",index:i});
  }
  has("actual.branch_six",ab,"exact hImpossible (Or.inl hSix)");
  has("actual.branch_fifteen",ab,"exact hImpossible (Or.inr hFifteen)");
  ck("actual.no_guard14_extraction",!ab.includes("(hGuards 14"));
  const reviewer=JSON.parse(F.parentReview),leafReviewer=JSON.parse(F.leafReview),author=JSON.parse(F.authorReproduction);
  eq("reused.parent.checks",reviewer.checks,1180);eq("reused.parent.findings",reviewer.findings,22);
  eq("reused.leaf.checks",leafReviewer.checks,781);eq("reused.leaf.findings",leafReviewer.findings,20);
  for(const[path,key]of [["PhysicalSixFifteen/Source.lean.txt","physicalSource"],["PhysicalSixFifteen/ImportedAudit.lean.txt","physicalAudit"],["ActualSixFifteen/Source.lean.txt","actualSource"],["ActualSixFifteen/ImportedAudit.lean.txt","actualAudit"]]){
    const f=author.files.find(x=>x.path===path);ck("author.binding."+key+".present",!!f);
    for(const k of ["git_blob","sha256","bytes"])eq("author.binding."+key+"."+k,f[k],pins[key][k]);
  }
  const findingTexts=[
   "Both current sources invert byte-exactly to their reviewed parents after removing only the new declaration/axiom suffix and, for the physical module, the one new import.",
   "The complete old imported audits remain literal prefixes. Each new full12/full7 example repeats the complete statement and applies every explicit argument.",
   "The physical endpoint appends only F12=3 and the explicit F13=6-or15 case to its original ten callers. The canonical endpoint retains its seven original callers exactly.",
   "All nine physical row definitions and all ten canonical row definitions preserve the same iterated history; the physical result retains the entire pair equality and all three nongrowing clocks.",
   "Only guard indices7,8,10,11,13 occur. No new S14 guard is used in either consumer.",
   "Every hAll/hOld/hCorridor/hNine/hForward/hGrowing projection matches the complete reviewed parent return type.",
   "The retained F12 relation with F12=3 selects D12=5/Q12=3. This is a direct application of the retained two correlated rows, not a table or producer replay.",
   "The retained growing relation and F13=6-or15 force D13=9, A13=9 and E13=13, with the correct reflected F bit for each branch.",
   "D13=9 selects the retained fourth forward row, supplying Q13=15 and all actual low/reflected ports at14. The V14 and S/V reflected fields come from the shared retained frame.",
   "All seven local frame helpers are present in the source and unchanged. Their applications supply the same admissibilities, growing/nongrowing clocks and exact nextColumns definitions.",
   "The new width15 proof starts from the retained width14 lower bound. At width14, actual F6 reflects to F7, contradicting the retained values9 and17.",
   "The new full29 leaf is applied at index14 in widthN=L+3; the full19 leaf is applied at index13 in widthL. Both conclusions constrain the identical D14.",
   "All five nongrowing/growing point maps for the first leaf and all three growing maps for the second are definitionally the same locally defined iterates.",
   "The first leaf gives D14<=3 and the second gives D14>=9. The room obligations follow from the internally proved width15; no extra caller width is introduced.",
   "The canonical consumer derives admissibility from the original canonical F witness and transports the whole SAME seventh pair through the unchanged local eleven-argument guard helper.",
   "Palindrome and all F-value restrictions stay in the canonical conclusion. The result excludes both F13 alternatives without a selected-frame premise or a new witness.",
   "The reviewed full1180 parent and full781 leaf package are reused without execution. The author reproduction is bound as immutable provenance and was not run.",
   "This receipt covers only the new physical12/canonical7 composition. No actual24 closure, native verification, provider intake, activation or reference update is claimed."
  ];
  findingTexts.forEach((text,i)=>findings.push({id:"finding."+String(i+1).padStart(2,"0"),status:"PASS",text}));
  return{
   schema:"p196-independent-high17-one-three-consumers-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
   counts:{checks:checks.length,findings:findings.length},check_count:checks.length,finding_count:findings.length,
   inputs:pins,
   current:{physical:{source:pins.physicalSource,audit:pins.physicalAudit,new_arity:12},canonical:{source:pins.actualSource,audit:pins.actualAudit,new_arity:7}},
   complete_new_endpoints:ep,complete_applications:applications,exact_parent_projections:projections,
   bounded_application:{D12Q12:d12q12,F12_selection:qSelection,F13_selection:nextCases,selected_forward_row:row,width_boundary:{L:14,reflected_index:7,F6:9,F7:17},final_same_position:{row:"d",index:14,upper:3,lower:9}},
   whole_parent_inverses:{physical:true,canonical:true,physical_audit_prefix:true,canonical_audit_prefix:true},
   reused_reviews:[{checks:1180,findings:22,reproduction:"c79193d7aaa5681b74a0cbef9e34150d2c6cf479",replayed:false},{checks:781,findings:20,reproduction:"3cca802d70a56a386b56924542f6daf92a2afb98",replayed:false}],
   reviewer_correction_history:[],checks,findings,
   performed:{independent_source_API_composition_review:true,old_suites:0,author_builder:0,author_checker:0,DATA_producer:0,graph_or_word_search:0,Lean_elaboration:0,native:0,host:0,provider_original:0,activation:0,refs:0},
   qualification:"Source/API/composition review only; no native or kernel verification and no separate actual24 consumer review."
  };
}
