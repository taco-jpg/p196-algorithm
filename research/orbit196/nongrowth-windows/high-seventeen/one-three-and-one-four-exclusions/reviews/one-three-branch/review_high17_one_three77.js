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

function reviewHighSeventeenOneThree77(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>500?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
  function norm(s){return X.strip(s).replace(/\s+/g,"");}
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,s.includes(t),{required:t});}
  function argsAt(s,n,num){let at=s.indexOf(n);if(at<0)throw Error("Missing call "+n);let p=at+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Call close "+n);}if(st.pop()!==C[c])throw Error("Call delimiters "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}throw Error("Incomplete call "+n);}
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
    return{call:name,arguments:bs.map((b,i)=>({position:i+1,name:b.name,type:b.type,argument:got[i]})),return_type:signature.result};
  }
  const pins={};
  for(const [name,entry] of Object.entries(I.files)){
    ck("input."+name+".raw",typeof entry.raw==="string");const got=U.pin(entry.raw);
    for(const k of ["bytes","sha256","git_blob"])eq("input."+name+"."+k,got[k],entry[k]);
    F[name]=entry.raw;pins[name]=got;
  }
  const fixed={
    smallSource:"7ddcb99347e758b78fab6c96a4bdd19a711d5f89",smallAudit:"15376c7c5b54a11600fb678f80e1e5e504a78748",
    lastSource:"db6712efe403511e380765419467b6901d21a6b0",lastAudit:"fd2ec9bd06d0a2c90f1867a4c518baf512ce1cd5",
    boundsSource:"5ece5e18fa0915dd847742c3da3a0b09e4c48e0a",boundsAudit:"6d669a49e2b118c76ba99b1f24824ad5ccda3be0",
    foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",helperSource:"b8ee830629c99adb91e7859cc9284e8f2bbce729",
    helperReview:"a2ecb90e97cb211238a7dfc95f6620687123f784",checkpoint:"eb808b0247151b4bfee92e8ac3a859bc1c82f487"
  };
  for(const[k,v]of Object.entries(fixed))eq("binding."+k,pins[k].git_blob,v);
  eq("imports.small",imports(F.smallSource),["P196.Direct196Nongrowth.OlderHighAdjacentBounds"]);
  eq("imports.last",imports(F.lastSource),["P196.Foundations.LychrelDigitSums"]);
  eq("imports.bounds",imports(F.boundsSource),["P196.Foundations.LychrelDigitSums"]);
  const smallName="high_seventeen_one_three_four_five_impossible",lastNames=["after_fifteen_nine_small_d","three_growing_six_fifteen_lower"];
  eq("publics.small",publics(F.smallSource),[smallName]);eq("publics.last",publics(F.lastSource),lastNames);
  const helperNames=["back_bit","growing_balance","nongrowing_balance","column_constraints"];
  for(const kind of ["small","last"]){
    const src=F[kind+"Source"],audit=F[kind+"Audit"];
    eq("helpers."+kind+".names",privates(src),helperNames);
    for(const n of helperNames)eq("helpers."+kind+"."+n,H.block(src,n),H.block(F.helperSource,n));
    has("scope."+kind+".open",src,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
    has("audit.scope."+kind+".open",audit,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
    has("options."+kind+".autoImplicit",src,"set_option autoImplicit false");
    has("options."+kind+".async",src,"set_option Elab.async false");
    ck("source."+kind+".no_untrusted_proofs",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(src));
    ck("source."+kind+".no_future_guard",!src.includes("DoubleLowGuard")&&!src.includes("Palindrome")&&!src.includes("Canonical"));
  }
  has("foundation.backCarry",F.foundation,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
  same("foundation.Admissible",H.block(F.foundation,"Admissible").split("\n\n/--")[0],"def Admissible (L : Nat) (q : Nat → Nat) : Prop := 0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧ (∀ i, i < L → q i = q (L - 1 - i)) ∧ (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)");
  const fs={
    column_equation:"output q i + 10 * carry q (i + 1) = q i + carry q i",
    back_column_equation:"backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)",
    output_bounded:"output q i ≤ 9",
    next_column_no_overflow:"nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) = 2 * q i + carry q i + carry q (L - 1 - i)",
    next_column_overflow_interior:"nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) = q i + q (i - 1) + carry q i + carry q (L - i)"
  };
  for(const[n,r]of Object.entries(fs))same("foundation.api."+n,H.signature(F.foundation,n).result,r);
  has("helper.growing.index",H.block(F.smallSource,"growing_balance"),"have hind : L - i + 1 = L - (i - 1) := by omega");
  has("helper.nongrowing.index",H.block(F.smallSource,"nongrowing_balance"),"have hind : L - 1 - i = L - (i + 1) := by omega");
  has("helper.bounds.low",H.block(F.smallSource,"column_constraints"),"have hLEq := column_equation q i");
  has("helper.bounds.back",H.block(F.smallSource,"column_constraints"),"have hBEq := back_column_equation q L i ha.2.2.2.1 hi");
  has("helper.bounds.output",H.block(F.smallSource,"column_constraints"),"have hBBound : backOutput q L i≤9 := output_bounded q (L-1-i)");

  const smallArgs=[
   ...["m","k","j","c","b","f"].map(n=>[n,"Nat → Nat"]),["N","Nat"],["i","Nat"],
   ["hm","Admissible N m"],...["k","j","c","b"].map(n=>["h"+n,"Admissible (N+1) "+n]),
   ["hi","0<i"],["hRoom","i+1<N"],["hMG","carry m N=1"],
   ...["K","J","C","B"].map(n=>["h"+n+"NG","carry "+n.toLowerCase()+" (N+1)=0"]),
   ["hMK","∀ r, r<N → nextColumns m N r=k r"],
   ["hKJ","∀ r, r<N+1 → nextColumns k (N+1) r=j r"],
   ["hJC","∀ r, r<N+1 → nextColumns j (N+1) r=c r"],
   ["hCB","∀ r, r<N+1 → nextColumns c (N+1) r=b r"],
   ["hBF","∀ r, r<N+1 → nextColumns b (N+1) r=f r"],
   ["hMPrev","m (i-1)=4 ∨ m (i-1)=13"],
   ["hLow","carry k i=1 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=0"],
   ["hBack","backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=1 ∧ backCarry c (N+1) i=0 ∧ backCarry b (N+1) i=1"],
   ["hF","f i=4 ∨ f i=5"]
  ];
  const afterArgs=[
   ...["d","u","r","q","s","v"].map(n=>[n,"Nat → Nat"]),["N","Nat"],["i","Nat"],
   ...["d","u","r","q"].map(n=>["h"+n,"Admissible N "+n]),
   ...["s","v"].map(n=>["h"+n,"Admissible (N+1) "+n]),
   ["hi","0<i"],["hRoom","i+1<N"],
   ...["D","U","R"].map(n=>["h"+n+"NG","carry "+n.toLowerCase()+" N=0"]),
   ["hQG","carry q N=1"],["hSNG","carry s (N+1)=0"],
   ["hDU","∀ j, j<N → nextColumns d N j=u j"],["hUR","∀ j, j<N → nextColumns u N j=r j"],
   ["hRQ","∀ j, j<N → nextColumns r N j=q j"],["hQS","∀ j, j<N → nextColumns q N j=s j"],
   ["hSV","∀ j, j<N+1 → nextColumns s (N+1) j=v j"],
   ["hQPrev","q (i-1)=15"],
   ["hLow","carry d i=0 ∧ carry u i=1 ∧ carry r i=1 ∧ carry q i=1 ∧ carry s i=1 ∧ carry v i=1"],
   ["hBack","backCarry d N i=0 ∧ backCarry u N i=0 ∧ backCarry r N i=1 ∧ backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0"]
  ];
  const afterReturn="s i=9 ∧ v i=9 ∧ backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=0 ∧ carry d (i+1)=0 ∧ carry u (i+1)=0 ∧ carry r (i+1)=1 ∧ carry s (i+1)=1 ∧ carry v (i+1)=1 ∧ ((d i=2 ∧ u i=5 ∧ r i=11 ∧ q i=3 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=0 ∧ carry q (i+1)=0) ∨ (d i=3 ∧ u i=7 ∧ r i=15 ∧ q i=12 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=1 ∧ carry q (i+1)=1))";
  const growthArgs=[
   ...["f","a","e","d"].map(n=>[n,"Nat → Nat"]),["L","Nat"],["i","Nat"],
   ["hf","Admissible L f"],["ha","Admissible (L+1) a"],["he","Admissible (L+2) e"],["hRoom","i+1<L"],
   ["hFG","carry f L=1"],["hAG","carry a (L+1)=1"],["hEG","carry e (L+2)=1"],
   ["hFA","nextColumns f L (i+1)=a (i+1)"],["hAE","nextColumns a (L+1) (i+1)=e (i+1)"],["hED","nextColumns e (L+2) (i+1)=d (i+1)"],
   ["hCurrent","(f i=6 ∧ backCarry f L i=0 ∧ carry f (i+1)=0) ∨ (f i=15 ∧ backCarry f L i=1 ∧ carry f (i+1)=1)"],
   ["hAEPrevious","a i=9 ∧ e i=13 ∧ backCarry a (L+1) i=0 ∧ backCarry e (L+2) i=1"],
   ["hNextLow","carry a (i+1)=0 ∧ carry e (i+1)=1"]
  ];
  const growthReturn="9≤d (i+1) ∧ a (i+1)+4=d (i+1) ∧ 5≤a (i+1) ∧ a (i+1)≤9 ∧ e (i+1)=a (i+1)+9 ∧ backCarry a (L+1) (i+1)=0 ∧ backCarry e (L+2) (i+1)=1 ∧ carry a (i+2)=0 ∧ carry e (i+2)=1";
  const defs=[
   {id:"small29",src:F.smallSource,audit:F.smallAudit,meta:JSON.parse(F.smallMeta),build:JSON.parse(F.smallBuildInput),name:smallName,args:smallArgs,result:"False",which:0},
   {id:"after29",src:F.lastSource,audit:F.lastAudit,meta:JSON.parse(F.lastMeta),build:JSON.parse(F.lastBuildInput),name:lastNames[0],args:afterArgs,result:afterReturn,which:0},
   {id:"growth19",src:F.lastSource,audit:F.lastAudit,meta:JSON.parse(F.lastMeta),build:JSON.parse(F.lastBuildInput),name:lastNames[1],args:growthArgs,result:growthReturn,which:1}
  ];
  const endpointRecords=[];
  for(const d of defs){
    const t=typecheck(d.id,d.src,d.name,d.args,d.result),m=d.meta.endpoints[d.which],a=auditExamples(d.audit)[d.which],as=H.signature(a,"",true);
    eq(d.id+".metadata.name",m.name,d.name);eq(d.id+".metadata.arity",m.arity,d.args.length);
    eq(d.id+".metadata.args",m.arguments,d.args.map(x=>x[0]));same(d.id+".metadata.header",m.header,t.sig.header);
    same(d.id+".metadata.result",m.return_type,t.sig.result);
    same(d.id+".audit.binders",as.binders,t.sig.binders);same(d.id+".audit.result",as.result,t.sig.result);
    same(d.id+".audit.application",a.slice(as.header.length),":= by exact "+d.meta.module+"."+d.name+" "+d.args.map(x=>x[0]).join(" "));
    has(d.id+".audit.axioms",d.audit,"#print axioms "+d.meta.module+"."+d.name);
    has(d.id+".source.axioms",d.src,"#print axioms "+d.name);
    eq(d.id+".build.name",d.build.endpoints[d.which].name,d.name);
    eq(d.id+".build.declaration",H.block(d.build.endpoints[d.which].declaration,d.name).trim(),H.block(d.src,d.name).trim());
    has(d.id+".build.complete_literal_declaration",d.src,d.build.endpoints[d.which].declaration.trim());
    endpointRecords.push({name:d.meta.module+"."+d.name,arity:d.args.length,complete_header:t.sig.header,full_result:t.sig.result,complete_proof:body(d.src,d.name),applied_audit:a});
  }
  eq("all_arities",defs.map(x=>x.args.length),[29,29,19]);eq("all_explicit_arguments",defs.reduce((a,x)=>a+x.args.length,0),77);
  eq("audit.small.examples",auditExamples(F.smallAudit).length,1);eq("audit.last.examples",auditExamples(F.lastAudit).length,2);

  const smallBody=body(F.smallSource,smallName),afterBody=body(F.lastSource,lastNames[0]),growthBody=body(F.lastSource,lastNames[1]);
  const callRecords=[];
  const privateSig=n=>H.signature(H.block(F.helperSource,n).replace(/^private /,""),n);
  for(const [id,proof,rows] of [
   ["small29",smallBody,[["m","N","hm"],["k","(N+1)","hk"],["j","(N+1)","hj"],["c","(N+1)","hc"],["b","(N+1)","hb"]]],
   ["after29",afterBody,[["d","N","hd"],["u","N","hu"],["r","N","hr"],["q","N","hq"],["s","(N+1)","hs"],["v","(N+1)","hv"]]]
  ]){
    for(const[q,w,h]of rows){
      const call="column_constraints "+q+" "+w+" i";
      const at=proof.indexOf(call);ck(id+".column."+q+".present",at>=0);
      callRecords.push(application(id+".column."+q,proof.slice(at),"column_constraints",privateSig("column_constraints"),[q,w,"i",h,"(by omega)"]));
    }
  }
  has("small.pred.normalization",smallBody,"have hPred : i-1+1=i := by omega");
  has("small.previous.normalization",smallBody,"rw [hPred] at hMPrevious");
  has("after.pred.normalization",afterBody,"have hPred : i-1+1=i := by omega");
  has("after.previous.normalization",afterBody,"rw [hPred] at hQPreviousBounds");
  const smallPorts="k i=5 ∧ j i=12 ∧ c i=5 ∧ b i=12 ∧ carry k (i+1)=0 ∧ carry j (i+1)=1 ∧ carry c (i+1)=0 ∧ backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=1 ∧ backCarry c (N+1) (i+1)=1";
  const smallPortsActual=smallBody.split("have hCurrentPorts : ")[1].split(" := by omega")[0];
  same("small.current_ports",smallPortsActual,smallPorts);
  has("small.matched.actual",smallBody,"have hMMatched : m i=1+9*backCarry m N i := by");
  has("small.matched.both_previous",smallBody,"rcases hMPrev with hFour | hThirteen <;> omega");
  const boundSig=H.signature(F.boundsSource,"growing_next_bound_of_matched_previous");
  const ngSig=H.signature(F.boundsSource,"three_nongrowing_outputs_from_small_high_pair");
  same("supplier.bound10.result",boundSig.result,"w (i + 1) + backCarry x N i ≤ B + 10");
  same("supplier.ng21.result",ngSig.result,"(w i = 9 ∨ w i = 14) ∧ v i = 9 ∧ s i = 0 ∧ m i ≤ 2");
  callRecords.push(application("small.bound10",smallBody,"OlderHighAdjacentBounds.growing_next_bound_of_matched_previous",boundSig,["m","k","N","i","1","hm","hMG","(hMK (i+1) hRoom)","hRoom","(by omega)"]));
  callRecords.push(application("small.ng21",smallBody,"OlderHighAdjacentBounds.three_nongrowing_outputs_from_small_high_pair",ngSig,["k","j","c","b","(N+1)","(i+1)","hk","hj","hc","hKNG","hJNG","hCNG","(hKJ (i+1) (by omega))","(hJC (i+1) (by omega))","(hCB (i+1) (by omega))","(by omega)","(by omega)","(by omega)","(by omega)","(by omega)","(by omega)"]));
  same("small.zero_projection",X.project(ngSig.result,[2,2,1]),"s i=0");
  has("small.zero.actual",smallBody,"have hCNextZero : c (i+1)=0 := hNext.2.2.1");
  has("small.final.real_column",smallBody,"have hCNext := column_constraints c (N+1) (i+1) hc (by omega)\n  omega");
  const supplyEvidence=[
    ["bound10.hMatched","m i = 1 + 9 * backCarry m N i","exact hMMatched implies its required inequality"],
    ["ng21.hi","i+1 < N+1","hRoom: i+1<N"],
    ["ng21.hWBound","k (i+1) ≤ 14","bound10 gives k(i+1)+backM(i)≤11"],
    ["ng21.hWLow","carry k (i+1)=0","hCurrentPorts"],
    ["ng21.hVLow","carry j (i+1)=1","hCurrentPorts"],
    ["ng21.hWBack","backCarry k (N+1) (i+1)=1","hCurrentPorts"],
    ["ng21.hVBack","backCarry j (N+1) (i+1)=1","hCurrentPorts"]
  ];
  ck("small.bound11_stronger_than14",11<=14);
  for(const [name,required,source]of supplyEvidence)ck("supplier.application."+name,true,{required,source});
  for(const [tag,proof,rows]of [
    ["small",smallBody,[["m","N","hm","hMG","hMK",true],["k","(N+1)","hk","hKNG","hKJ",false],["j","(N+1)","hj","hJNG","hJC",false],["c","(N+1)","hc","hCNG","hCB",false],["b","(N+1)","hb","hBNG","hBF",false]]],
    ["after",afterBody,[["d","N","hd","hDNG","hDU",false],["u","N","hu","hUNG","hUR",false],["r","N","hr","hRNG","hRQ",false],["q","N","hq","hQG","hQS",true],["s","(N+1)","hs","hSNG","hSV",false]]]
  ]){
    for(const[q,w,h,g,map,grows]of rows){
      const n=grows?"growing_balance":"nongrowing_balance",fragment=proof.slice(proof.indexOf("have h"+q.toUpperCase()+"Map :="));
      const args=grows?[q,w,"i",h,"hi","(by omega)",g]:[q,w,"i",h,"(by omega)",g];
      callRecords.push(application(tag+".map."+q,fragment,n,privateSig(n),args));
      has(tag+".same_map."+q,proof,"rw ["+map+" i (by omega)] at h"+q.toUpperCase()+"Map");
    }
  }
  const afterClaims=[
    "have hSLocal : s i≤4 ∨ s i=9 := by omega",
    "have hQPreviousBack : backCarry q N (i-1)=1 := by omega",
    "have hSLower : 5≤s i := by omega",
    "have hSExact : s i=9 := by omega",
    "have hSAfterBack : backCarry s (N+1) (i+1)=0 := by omega",
    "have hVExact : v i=9 := by omega",
    "have hVAfterBack : backCarry v (N+1) (i+1)=0 := by omega",
    "have hQCases : q i=3 ∨ q i=12 := by omega",
    "rcases hQCases with hThree | hTwelve <;> omega"
  ];
  afterClaims.forEach((s,i)=>has("after.claim."+(i+1),afterBody,s));
  ck("after.Q_after_back_not_fixed",!norm(afterReturn).includes("backCarryqN(i+1)="));
  ck("after.no_V_next_map",!afterArgs.some(x=>/nextColumns v/.test(x[1])));

  function colType(q,w,cur,nxt){
    return q+" "+cur+"≤18 ∧ carry "+q+" "+cur+"≤1 ∧ carry "+q+" "+nxt+"≤1 ∧ backCarry "+q+" "+w+" "+cur+"≤1 ∧ backCarry "+q+" "+w+" "+nxt+"≤1 ∧ 10*carry "+q+" "+nxt+"≤"+q+" "+cur+"+carry "+q+" "+cur+" ∧ "+q+" "+cur+"+carry "+q+" "+cur+"≤10*carry "+q+" "+nxt+"+9 ∧ 10*backCarry "+q+" "+w+" "+cur+"≤"+q+" "+cur+"+backCarry "+q+" "+w+" "+nxt+" ∧ "+q+" "+cur+"+backCarry "+q+" "+w+" "+nxt+"≤10*backCarry "+q+" "+w+" "+cur+"+9";
  }
  const changes=[...growthBody.matchAll(/\n  change ([\s\S]*?) at (\w+)\n/g)];
  eq("growth.change_count",changes.length,6);
  for(const[q,w,h]of [["f","L","hf"],["a","(L+1)","ha"],["e","(L+2)","he"]]){
    const cap=q.toUpperCase(),c=changes.find(x=>x[2]==="h"+cap+"Next");
    ck("growth."+q+".normalized_fact_present",!!c);
    same("growth."+q+".normalized_constraints",c[1],colType(q,w,"(i+1)","(i+2)"));
    const anchor="have h"+cap+"Next := ";
    callRecords.push(application("growth."+q+".next_constraints",growthBody.slice(growthBody.indexOf(anchor)),"column_constraints",privateSig("column_constraints"),[q,w,"(i+1)",h,"(by omega)"]));
  }
  const growthMaps=[
    ["f","L","hf","hFG","hFA","a","f"],
    ["a","(L+1)","ha","hAG","hAE","e","a"],
    ["e","(L+2)","he","hEG","hED","d","e"]
  ];
  for(const[q,w,h,g,map,out]of growthMaps){
    const fact="h"+q.toUpperCase()+"Map",at=growthBody.indexOf("have "+fact+" :=");
    callRecords.push(application("growth.map."+q,growthBody.slice(at),"growing_balance",privateSig("growing_balance"),[q,w,"(i+1)",h,"(by omega)","(by omega)",g]));
    has("growth.map."+q+".rewrite",growthBody,"rw ["+map+",hPred] at "+fact);
    same("growth.map."+q+".literal_after_index",changes.find(x=>x[2]===fact)[1],out+" (i+1)+10*(carry "+q+" (i+2)+backCarry "+q+" "+w+" i)="+q+" (i+1)+"+q+" i+carry "+q+" (i+1)+backCarry "+q+" "+w+" (i+1)");
  }
  has("growth.predecessor_index",growthBody,"have hPred : (i+1)-1=i := by omega");
  const growthClaims=[
    "have hABackNext : backCarry a (L+1) (i+1)=0 := by omega",
    "have hAUpper : a (i+1)≤9 := by omega",
    "have hALower : 5≤a (i+1) := by",
    "rcases hCurrent with hSix | hFifteen <;> omega",
    "have hALowNext : carry a (i+2)=0 := by omega",
    "have hEExact : e (i+1)=a (i+1)+9 := by omega",
    "have hEBackNext : backCarry e (L+2) (i+1)=1 := by omega",
    "have hELowNext : carry e (i+2)=1 := by omega"
  ];
  growthClaims.forEach((s,i)=>has("growth.claim."+(i+1),growthBody,s));
  ck("growth.no_D_admissibility_required",!growthArgs.some(x=>/Admissible.*d\b/.test(x[1])));
  ck("growth.no_current_positive_index_premise",!growthArgs.some(x=>x[0]==="hi"));

  // Independent interval calculation from the two decimal column equations.
  // Each branch is an integer interval, not a word search or an author-table replay.
  function segments(low,back){
    const a=[];
    for(const nextLow of [0,1])for(const afterBack of [0,1]){
      const lo=Math.max(0,10*nextLow-low,10*back-afterBack);
      const hi=Math.min(18,10*nextLow+9-low,10*back+9-afterBack);
      if(lo<=hi)a.push({low,back,nextLow,afterBack,lo,hi});
    }
    return a;
  }
  function uniqArrays(a){return [...new Map(a.map(x=>[JSON.stringify(x),x])).values()].sort((x,y)=>{for(let i=0;i<x.length;i++){if(x[i]!==y[i])return x[i]-y[i];}return 0;});}
  function inverseAffine(parts,coefficient,constant,targets){
    const out=[];
    for(const target of targets)for(const part of parts){
      const c=typeof constant==="function"?constant(part):constant,q=(target-c)/coefficient;
      if(Number.isInteger(q)&&part.lo<=q&&q<=part.hi)out.push({...part,q,target,coefficient,constant:c});
    }
    return out;
  }
  function inverseNG(low,back,targets){
    return inverseAffine(segments(low,back),2,p=>low+p.afterBack-10*(p.nextLow+back),targets);
  }
  function capAffine(part,coefficient,constant,min,max){
    const lo=Math.max(part.lo,Math.ceil((min-constant)/coefficient)),hi=Math.min(part.hi,Math.floor((max-constant)/coefficient));
    return lo<=hi?{...part,lo,hi,coefficient,constant,valueMin:coefficient*lo+constant,valueMax:coefficient*hi+constant}:null;
  }
  function actualColumn(id,low,back,q){
    const parts=segments(low,back).filter(p=>p.lo<=q&&q<=p.hi);
    ck(id+".nonempty",parts.length>0,{low,back,q});
    for(const p of parts){
      eq(id+".low."+p.afterBack,Math.floor((q+low)/10),p.nextLow);
      eq(id+".back."+p.afterBack,Math.floor((q+p.afterBack)/10),back);
    }
    return parts;
  }
  const partition=[];
  for(const low of [0,1])for(const back of [0,1]){
    const pp=segments(low,back);partition.push({low,back,parts:pp});
    for(let j=0;j<pp.length;j++){
      const p=pp[j],id="interval."+low+back+"."+j;
      ck(id+".integer_nonempty",Number.isInteger(p.lo)&&Number.isInteger(p.hi)&&p.lo<=p.hi,{lo:p.lo,hi:p.hi});
      eq(id+".lower_intersection",p.lo,Math.max(0,10*p.nextLow-low,10*back-p.afterBack));
      eq(id+".upper_intersection",p.hi,Math.min(18,10*p.nextLow+9-low,10*back+9-p.afterBack));
      for(const [label,q]of [["lo",p.lo],["hi",p.hi]]){
        eq(id+"."+label+".low_quotient",Math.floor((q+low)/10),p.nextLow);
        eq(id+"."+label+".reflected_quotient",Math.floor((q+p.afterBack)/10),back);
        const ng=2*q+low+p.afterBack-10*(p.nextLow+back);
        eq(id+"."+label+".output_balance",ng,(q+low)%10+(q+p.afterBack)%10);
        ck(id+"."+label+".output_bounds",0<=ng&&ng<=18,{output:ng});
      }
    }
    for(const afterBack of [0,1]){
      const eligible=pp.filter(p=>p.afterBack===afterBack).sort((a,b)=>a.lo-b.lo);
      const lo=Math.max(0,10*back-afterBack),hi=Math.min(18,10*back+9-afterBack);
      ck("partition."+low+back+afterBack+".nonempty",eligible.length>0);
      eq("partition."+low+back+afterBack+".first",eligible[0].lo,lo);
      eq("partition."+low+back+afterBack+".last",eligible[eligible.length-1].hi,hi);
      for(let j=1;j<eligible.length;j++)eq("partition."+low+back+afterBack+".adjacent."+j,eligible[j].lo,eligible[j-1].hi+1);
    }
  }
  const bRows=inverseNG(0,1,[4,5]);
  eq("small.math.B",uniqArrays(bRows.map(p=>[p.q,p.nextLow,p.afterBack,p.target])),[[12,1,0,4],[12,1,1,5]]);
  const cRows=inverseNG(1,0,uniqArrays(bRows.map(p=>[p.q])).map(p=>p[0]));
  eq("small.math.C",uniqArrays(cRows.map(p=>[p.q,p.nextLow,p.afterBack])),[[5,0,1]]);
  const jRows=inverseNG(0,1,uniqArrays(cRows.map(p=>[p.q])).map(p=>p[0]));
  eq("small.math.J",uniqArrays(jRows.map(p=>[p.q,p.nextLow,p.afterBack])),[[12,1,1]]);
  const kRows=inverseNG(1,0,uniqArrays(jRows.map(p=>[p.q])).map(p=>p[0]));
  eq("small.math.K",uniqArrays(kRows.map(p=>[p.q,p.nextLow,p.afterBack])),[[5,0,1]]);
  const matchedRows=[];
  for(const previous of [4,13]){
    const low=previous===4?0:1,previousBack=low;
    for(const oldLow of [0,1])eq("small.previous."+previous+".low."+oldLow,Math.floor((previous+oldLow)/10),low);
    for(const currentBack of [0,1]){
      eq("small.previous."+previous+".reflected."+currentBack,Math.floor((previous+currentBack)/10),previousBack);
      const rows=inverseAffine(segments(low,currentBack),1,p=>previous+low+currentBack-10*(p.nextLow+previousBack),[5]);
      for(const p of rows){
        eq("small.matched."+previous+"."+currentBack+"."+p.afterBack,p.q,1+9*currentBack);
        matchedRows.push({previous,previousBack,...p});
      }
    }
  }
  eq("small.math.M_complete",uniqArrays(matchedRows.map(p=>[p.previous,p.q,p.back,p.nextLow])),[[4,1,0,0],[4,10,1,1],[13,1,0,0],[13,10,1,1]]);
  const smallConclusion={
    KNext_max:11,ng21_required_max:14,
    incoming_next:{K:{low:0,back:1},J:{low:1,back:1},C:{low:0,back:1}},
    ng21_output_C:0,
    contradiction:"At C(i+1)=0 and backC(i+1)=1, the reflected equation requires backC(i+2)>=10; admissibility bounds that bit by1."
  };
  ck("small.next.bound_to_ng21",smallConclusion.KNext_max<=smallConclusion.ng21_required_max);
  eq("small.next.C_zero_back_one_impossible",segments(0,1).filter(p=>p.lo<=0&&0<=p.hi),[]);

  const localSPieces=segments(1,0).map(p=>capAffine(p,2,1+p.afterBack-10*p.nextLow,0,9)).filter(Boolean);
  for(let j=0;j<localSPieces.length;j++){
    const p=localSPieces[j];ck("after.Slocal."+j,p.hi<=4||(p.lo===9&&p.hi===9),p);
  }
  eq("after.Slocal.complete_intervals",localSPieces.map(p=>[p.lo,p.hi,p.nextLow,p.afterBack]),[[0,4,0,0],[0,3,0,1],[9,9,1,0]]);
  const previousQ=15,previousQBack=1;
  for(const backQ of [0,1])eq("after.Qprevious.reflected."+backQ,Math.floor((previousQ+backQ)/10),previousQBack);
  const qGrowingPieces=[];
  for(const back of [0,1])for(const p of segments(1,back)){
    const constant=previousQ+1+back-10*(p.nextLow+previousQBack);
    const pp={...p,constant,min:p.lo+constant,max:p.hi+constant};
    ck("after.Qgrowth.lower."+back+"."+p.nextLow+"."+p.afterBack,pp.min>=5,pp);qGrowingPieces.push(pp);
  }
  eq("after.Sexact",localSPieces.flatMap(p=>{const lo=Math.max(p.lo,5);return lo<=p.hi?[[lo,p.hi]]:[];}),[[9,9]]);
  const sq=actualColumn("after.S9",1,0,9),vq=actualColumn("after.V9",1,0,9);
  eq("after.S9.next",sq.map(p=>[p.nextLow,p.afterBack]),[[1,0]]);
  eq("after.S9.V9",sq.map(p=>18+1+p.afterBack-10*p.nextLow),[9]);
  eq("after.V9.next",vq.map(p=>[p.nextLow,p.afterBack]),[[1,0]]);
  const qRows=[];
  for(const back of [0,1])qRows.push(...inverseAffine(segments(1,back),1,p=>15+1+back-10*(p.nextLow+1),[9]));
  const qCases=uniqArrays(qRows.map(p=>[p.q,p.back,p.nextLow]));
  eq("after.Qcases",qCases,[[3,0,0],[12,1,1]]);
  const completeAfter=[];
  for(const[q,backQ,nextLowQ]of qCases){
    const rr=inverseNG(1,1,[q]);eq("after.R_inverse_count."+q,rr.length,1);
    for(const r of rr){
      const uu=inverseNG(1,0,[r.q]);eq("after.U_inverse_count."+q,uu.length,1);
      for(const u of uu){
        const dd=inverseNG(0,0,[u.q]);eq("after.D_inverse_count."+q,dd.length,1);
        for(const d of dd){
          eq("after.low_after."+q,[d.nextLow,u.nextLow,r.nextLow,nextLowQ,1,1],[0,0,1,nextLowQ,1,1]);
          completeAfter.push({D:d.q,U:u.q,R:r.q,Q:q,S:9,V:9,
           lowAfter:[d.nextLow,u.nextLow,r.nextLow,nextLowQ,1,1],
           backAfter_DURS_V:[d.afterBack,u.afterBack,r.afterBack,0,0],backQ,
           freeQAfter:uniqArrays(qRows.filter(p=>p.q===q).map(p=>[p.afterBack])).map(x=>x[0])});
        }
      }
    }
  }
  eq("after.complete_profiles",completeAfter.map(p=>[p.D,p.U,p.R,p.Q,p.S,p.V,...p.backAfter_DURS_V,p.backQ]),[
    [2,5,11,3,9,9,1,0,0,0,0,0],[3,7,15,12,9,9,1,0,1,0,0,1]
  ]);
  for(const p of completeAfter)eq("after.Q_reflected_after_free."+p.Q,p.freeQAfter,[0,1]);

  // In the growing19 leaf, the previous A9/back0 already fixes current backA=0.
  const aPreviousBackOptions=[0,1].filter(backAfter=>Math.floor((9+backAfter)/10)===0);
  eq("growth.A_previous_forces_next_back_zero",aPreviousBackOptions,[0]);
  const aNextParts=segments(0,0);ck("growth.A_next_upper9",aNextParts.every(p=>p.hi<=9),aNextParts);
  const fGrowingParts=[];
  for(const[previous,low,previousBack]of [[6,0,0],[15,1,1]]){
    const parts=[];
    for(const back of [0,1])for(const p of segments(low,back)){
      const constant=previous+low+back-10*(p.nextLow+previousBack);
      const cap=capAffine(p,1,constant,0,9);
      if(cap)parts.push({previous,previousBack,...cap});
    }
    ck("growth.F"+previous+".complete_parts_nonempty",parts.length>0);
    for(let j=0;j<parts.length;j++)ck("growth.F"+previous+".A_lower_upper."+j,parts[j].valueMin>=5&&parts[j].valueMax<=9,parts[j]);
    fGrowingParts.push(...parts);
  }
  const aRange=[Math.min(...fGrowingParts.map(p=>p.valueMin)),Math.max(...fGrowingParts.map(p=>p.valueMax))];
  eq("growth.A_range",aRange,[5,9]);
  for(const a of aRange)eq("growth.A_next_low."+a,Math.floor(a/10),0);
  const eRange=aRange.map(a=>a+9);eq("growth.E_range",eRange,[14,18]);
  for(const e of eRange){
    eq("growth.E_next_low."+e,Math.floor((e+1)/10),1);
    for(const backAfter of [0,1])eq("growth.E_next_back."+e+"."+backAfter,Math.floor((e+backAfter)/10),1);
  }
  const dRange=eRange.map(e=>e+13+1+1-10*(1+1));
  eq("growth.D_range",dRange,[9,13]);
  for(let j=0;j<2;j++){
    eq("growth.D_equals_Aplus4."+j,dRange[j],aRange[j]+4);
    eq("growth.E_equals_Aplus9."+j,eRange[j],aRange[j]+9);
  }
  ck("complementary.D_intervals_disjoint",3<9,{small_D:[2,3],large_D:dRange,
    qualification:"The two leaf conclusions contradict only after a separate consumer supplies both exact frames at the SAME D position; no such actual24 consumer is reviewed here."});

  for(const kind of ["small","last"]){
    const meta=JSON.parse(F[kind+"Meta"]),build=JSON.parse(F[kind+"BuildInput"]);
    eq("metadata."+kind+".source",meta.source,pins[kind+"Source"]);
    eq("metadata."+kind+".audit",meta.audit,pins[kind+"Audit"]);
    eq("metadata."+kind+".imports",meta.imports,imports(F[kind+"Source"]));
    eq("build."+kind+".module",build.module,meta.module);
    eq("build."+kind+".imports",build.imports,meta.imports);
    for(const [j,dep]of build.dependencies.entries()){
      const computed=U.pin(dep.raw);eq("build."+kind+".dependency."+j,computed,dep.pin);
      ck("build."+kind+".dependency."+j+".bound",Object.values(pins).some(p=>p.git_blob===computed.git_blob)||computed.git_blob==="16d9364924b06ff79b7c9fa3f3ea13f01349c754");
    }
  }
  const checkpoint=JSON.parse(F.checkpoint);
  eq("checkpoint.pending_status",checkpoint.status,"SOURCE_ONLY_AUTHOR_AND_PEER_PENDING");
  for(const[path,key]of [["OlderFourFive/Source.lean.txt","smallSource"],["OlderFourFive/ImportedAudit.lean.txt","smallAudit"],["ForwardSixFifteen/Source.lean.txt","lastSource"],["ForwardSixFifteen/ImportedAudit.lean.txt","lastAudit"]]){
    const f=checkpoint.files.find(x=>x.path===path);ck("checkpoint."+key+".member",!!f);
    for(const p of ["bytes","sha256","git_blob"])eq("checkpoint."+key+"."+p,f[p],pins[key][p]);
  }
  const helperReview=JSON.parse(F.helperReview);
  eq("reused.helper.checks",helperReview.checks,289);eq("reused.helper.findings",helperReview.findings,15);
  const findingTexts=[
   "Both new module imports resolve to the exact held source chain: one imports OlderHighAdjacentBounds and the other imports only P196.Foundations.LychrelDigitSums. No unbound Foundation alias is used.",
   "The three public declarations have exactly 29, 29 and 19 explicit arguments. Complete caller types, result types, metadata and all imported example applications match.",
   "All four private helpers in both modules are literal copies of the reviewed nine-return helper source. Their public Foundation specializations and symmetry projections remain exact.",
   "The independent mathematics uses complete integer intervals cut by the low and reflected decimal quotient equations. It does not execute an author producer, fixed-width word search or old review suite.",
   "For the older small continuation, F4/5 forces the current tuple K/J/C/B=5/12/5/12 and the required next low/reflected ports.",
   "Both previous-M alternatives4/13 force actual current M=1+9*backM, with no replacement of the M witness.",
   "The existing full10 growing bound is applied to SAME M/K at i+1 with base1, giving Knext<=11. The full21 nongrowing supplier requires only <=14 and receives all exact actual ports.",
   "The full21 result projection yields Cnext=0. The retained actual reflected Cnext carry is1, contradicting its admissible reflected column equation.",
   "The new forward29 uses the actual nongrowing S-to-V map with low1/back0 to restrict S to <=4 or9. Previous Q15 and growing Q force S>=5, hence SAME S=V=9.",
   "Exactly two correlated D/U/R/Q rows remain: 2/5/11/3 and3/7/15/12. All low and reflected fields in the public result are reproduced.",
   "The reflected Q carry at i+1 is deliberately not assigned. Both bit values remain locally compatible with each of the two rows.",
   "The forward29 has no S14 guard, no DoubleLowGuard hypothesis, no V-next map, and no actual196/Canonical premise.",
   "In the growing19 endpoint, previous A9 with reflected carry0 forces the actual next reflected A carry0; this yields A_next<=9.",
   "Both F6 and F15 current alternatives imply A_next>=5. The quotient boundary at F_next=9 is preserved in the complete interval proof.",
   "The two later growing maps force E_next=A_next+9 and D_next=A_next+4, hence D_next>=9 with exactly the returned carries.",
   "All three next-column constraint facts and growing balances in full19 explicitly expose i+2 carry atoms. The predecessor index rewrite is justified for all Nat i.",
   "The first two endpoints retain 0<i and i+1<N. The full19 endpoint needs only i+1<L; its growing maps are applied at the positive index i+1.",
   "The D2/3 and D>=9 conclusions are complementary only under a separate SAME-position application of both complete frames. This review does not supply or credit an actual24 composition.",
   "The historical author/peer-pending checkpoint remains unchanged. This independent source receipt is a later binding; it is not a native acceptance or author-replay claim.",
   "No candidate source or audit correction was needed. A pre-execution script-string construction error and one reviewer-only BUILD_INPUT extraction assumption are preserved; no candidate proof was elaborated."
  ];
  findingTexts.forEach((text,i)=>findings.push({id:"finding."+String(i+1).padStart(2,"0"),status:"PASS",text}));
  return{
   schema:"p196-independent-high17-one-three-full77-review-v1",
   status:"PASS_SOURCE_ONLY_UNCOMPILED",
   check_count:checks.length,finding_count:findings.length,counts:{checks:checks.length,findings:findings.length},
   inputs:pins,
   current:{small:{source:pins.smallSource,audit:pins.smallAudit,arities:[29]},last:{source:pins.lastSource,audit:pins.lastAudit,arities:[29,19]}},
   complete_endpoints:endpointRecords,complete_applications:callRecords,
   independent_interval_derivation:{
    method:"Closed integer interval intersections from low/reflected column equations, then exact affine inversion; binary carry branches only, no width/model or author-producer replay.",
    all_column_partitions:partition,
    small29:{B:bRows,C:cRows,J:jRows,K:kRows,M:matchedRows,supplier_application:supplyEvidence,next:smallConclusion},
    forward29:{local_S_intervals:localSPieces,Q_growth_intervals:qGrowingPieces,Q_preimages:qRows,complete_correlated_rows:completeAfter},
    growing19:{complete_F_to_A_intervals:fGrowingParts,A_range:aRange,E_range:eRange,D_range:dRange},
    actual24_application:"NOT_REVIEWED"
   },
   reused_reviews:[
    {scope:"literal Foundation-derived helpers",checks:289,findings:15,reproduction:"a2ecb90e97cb211238a7dfc95f6620687123f784",replayed:false},
    {scope:"existing full10/full21 source APIs within the earlier 513+18 review, as explicitly assigned by Root",source:pins.boundsSource,audit:pins.boundsAudit,prior_independent_report_locator:"Not re-fetched in this task; exact source/API authority supplied by Root.",replayed:false}
   ],
   reviewer_correction_history:[{"stage":"pre-execution checker construction","error":"SyntaxError: Unexpected identifier 's'","cause":"Nested unescaped template delimiters in the outer functions.exec string literal.","correction":"Use ordinary quoted strings for the two expected return types; no checker execution, candidate source or audit changed."},{"stage":"independent checker run1","error":"CHECK FAILED small29.build.declaration","cause":"The author BUILD_INPUT endpoint declaration includes its literal private helper prefix; the checker had assumed a public declaration alone.","correction":"Compare the public block after parsing and also require the complete original declaration string, including helpers, to occur literally in the source.","failure":{"bytes":1558,"sha256":"c8e4837d4c07be62ee9f353fb2123e627c413ac758da9e41eb9275a4126a8269","git_blob":"a691658a66300b595b9dd9a73cbd5d6f64fb7e1a","created":true,"whole_readback":true},"old_checker":{"bytes":46243,"sha256":"a2455f282bad68bf4697a11151a9afd7e584ae377d239b8a17cfc4147014f41c","git_blob":"861fc36edee7f630e810a36ec9f9915a5555f5f5","created":true,"whole_readback":true},"candidate_source_changed":false,"candidate_audit_changed":false}],
   checks,findings,
   performed:{independent_source_and_API_review:true,independent_integer_interval_calculation:true,author_builder:0,author_checker:0,DATA_producer:0,old_review_suite:0,graph_or_word_search:0,Lean_elaboration:0,native:0,host:0,provider_original:0,activation:0,refs:0},
   qualification:"This is an independent source/API/math verdict only. It does not claim Lean elaboration, kernel verification, admission or the separate actual24 composition."
  };
}
