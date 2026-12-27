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

function reviewHighSeventeenOneFour79(I){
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
  for(const [name,entry]of Object.entries(I.files)){
    ck("input."+name+".raw",typeof entry.raw==="string");const got=U.pin(entry.raw);
    for(const k of ["bytes","sha256","git_blob"])eq("input."+name+"."+k,got[k],entry[k]);
    F[name]=entry.raw;pins[name]=got;
  }
  const fixed={
    forwardSource:"c460bbdc4ec726d9c95193dc9f7eefc7f5194faa",forwardAudit:"58c959d7d0d3c0b2f5bc76b50ed1ca07fede0cf2",
    olderSource:"34aecfa2665f4765e670a024805d178ffb4a8d4f",olderAudit:"de577bf9504cf3857dfb01a56e37bdfeea1173d1",
    olderOriginal:"bd6c7055698fe865afd909f5a15da0b4ddec8700",olderCorrection:"08a24c9171758b7595e970d87b10aa65b5b4bf70",
    raySource:"1e52b86fcf4ed3fa3b2e5081fe8d3433174dd903",rayAudit:"92b19e0125af1be75d3f3c3792b5fa8a29d59de5",
    rayPriorReview:"06cc6e25dda987be3d7051172fdfc603ec6d7898",rayReferenceReproduction:"1ef0869738e6e978ac8b78f1f7e07919a15331c4",
    foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",helperSource:"b8ee830629c99adb91e7859cc9284e8f2bbce729",
    boundsSource:"5ece5e18fa0915dd847742c3da3a0b09e4c48e0a",boundsAudit:"6d669a49e2b118c76ba99b1f24824ad5ccda3be0",
    helperReviewReproduction:"a2ecb90e97cb211238a7dfc95f6620687123f784",previous77Reproduction:"3cca802d70a56a386b56924542f6daf92a2afb98"
  };
  for(const[k,p]of Object.entries(fixed))eq("fixed."+k,pins[k].git_blob,p);
  eq("scope.arities",I.target_arities,[29,20,30]);eq("scope.total",I.target_total_arguments,79);
  const forwardNames=["after_six_nine_two_profiles","three_growing_four_thirteen_next_candidates"],olderName="high_seventeen_one_four_thirteen_impossible";
  const forwardNS="P196.Direct196Nongrowth.HighSeventeenOneFourFollowing",olderNS="P196.Direct196Nongrowth.HighSeventeenOneFourThirteen";
  eq("forward.imports",imports(F.forwardSource),["P196.Foundations.LychrelDigitSums"]);
  eq("older.imports",imports(F.olderSource),["P196.Direct196Nongrowth.OlderHighAdjacentBounds","P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay"]);
  eq("forward.publics",publics(F.forwardSource),forwardNames);eq("older.publics",publics(F.olderSource),[olderName]);
  const helperNames=["back_bit","growing_balance","nongrowing_balance","column_constraints"];
  for(const label of ["forward","older"]){
    const s=F[label+"Source"];eq(label+".private_closure",privates(s),helperNames);
    has(label+".opens",s,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
    for(const n of helperNames)eq(label+".literal_helper."+n,H.block(s,n),H.block(F.helperSource,n));
    for(const op of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])has(label+".option."+op,s,op);
    ck(label+".no_bypass",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b|by_contra/.test(s));
  }
  for(const n of ["carry_bounded","next_column_overflow_interior","next_column_no_overflow","column_equation","output_bounded","back_column_equation"])
    ck("foundation.public."+n,new RegExp("^(?:theorem|def)\\s+"+n+"\\b","m").test(F.foundation));
  const afterB=[
   ...["d","u","r","q","s","v"].map(n=>[n,"Nat → Nat"]),["N","Nat"],["i","Nat"],
   ["hd","Admissible N d"],["hu","Admissible N u"],["hr","Admissible N r"],["hq","Admissible N q"],
   ["hs","Admissible (N+1) s"],["hv","Admissible (N+1) v"],["hi","0<i"],["hRoom","i+1<N"],
   ["hDNG","carry d N=0"],["hUNG","carry u N=0"],["hRNG","carry r N=0"],["hQG","carry q N=1"],["hSNG","carry s (N+1)=0"],
   ["hDU","∀ j, j<N → nextColumns d N j=u j"],["hUR","∀ j, j<N → nextColumns u N j=r j"],["hRQ","∀ j, j<N → nextColumns r N j=q j"],
   ["hQS","∀ j, j<N → nextColumns q N j=s j"],["hSV","∀ j, j<N+1 → nextColumns s (N+1) j=v j"],
   ["hQPrev","q (i-1)=6"],
   ["hLow","carry d i=1 ∧ carry u i=0 ∧ carry r i=0 ∧ carry q i=0 ∧ carry s i=1 ∧ carry v i=1"],
   ["hBack","backCarry d N i=1 ∧ backCarry u N i=0 ∧ backCarry r N i=0 ∧ backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0"]
  ];
  const afterR="s i=9 ∧ v i=9 ∧ backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=0 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧ carry s (i+1)=1 ∧ carry v (i+1)=1 ∧ ((d i=9 ∧ u i=0 ∧ r i=1 ∧ q i=3 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=0 ∧ carry q (i+1)=0) ∨ (d i=11 ∧ u i=3 ∧ r i=6 ∧ q i=12 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=1 ∧ carry q (i+1)=1))";
  const growthB=[
   ...["f","a","e","d"].map(n=>[n,"Nat → Nat"]),["L","Nat"],["i","Nat"],
   ["hf","Admissible L f"],["ha","Admissible (L+1) a"],["he","Admissible (L+2) e"],["hRoom","i+1<L"],
   ["hFG","carry f L=1"],["hAG","carry a (L+1)=1"],["hEG","carry e (L+2)=1"],
   ["hFA","nextColumns f L (i+1)=a (i+1)"],["hAE","nextColumns a (L+1) (i+1)=e (i+1)"],["hED","nextColumns e (L+2) (i+1)=d (i+1)"],
   ["hCurrent","(f i=4 ∧ backCarry f L i=0 ∧ carry f (i+1)=0) ∨ (f i=13 ∧ backCarry f L i=1 ∧ carry f (i+1)=1)"],
   ["hAEPrevious","a i=8 ∧ e i=13 ∧ backCarry a (L+1) i=0 ∧ backCarry e (L+2) i=1"],
   ["hNextLow","carry a (i+1)=0 ∧ carry e (i+1)=1"],["hDNext","d (i+1)=9 ∨ d (i+1)=11"]
  ];
  const growthR="(f (i+1)=2 ∨ f (i+1)=4 ∨ f (i+1)=11 ∨ f (i+1)=13) ∧ (a (i+1)=6 ∨ a (i+1)=8) ∧ e (i+1)=a (i+1)+8 ∧ d (i+1)=a (i+1)+3 ∧ backCarry a (L+1) (i+1)=0 ∧ backCarry e (L+2) (i+1)=1 ∧ carry a (i+2)=0 ∧ carry e (i+2)=1 ∧ carry f (i+2)=backCarry f L (i+1)";
  const olderB=[
   ...["m","k","j","c","b","f"].map(n=>[n,"Nat → Nat"]),["N","Nat"],["i","Nat"],
   ["hm","Admissible N m"],["hk","Admissible (N+1) k"],["hj","Admissible (N+1) j"],["hc","Admissible (N+1) c"],["hb","Admissible (N+1) b"],
   ["hi","0<i"],["hRoom","i+1<N"],["hMG","carry m N=1"],["hKNG","carry k (N+1)=0"],["hJNG","carry j (N+1)=0"],["hCNG","carry c (N+1)=0"],["hBNG","carry b (N+1)=0"],
   ["hMK","∀ r, r<N → nextColumns m N r=k r"],["hKJ","∀ r, r<N+1 → nextColumns k (N+1) r=j r"],
   ["hJC","∀ r, r<N+1 → nextColumns j (N+1) r=c r"],["hCB","∀ r, r<N+1 → nextColumns c (N+1) r=b r"],["hBF","∀ r, r<N+1 → nextColumns b (N+1) r=f r"],
   ["hMPrev","m (i-1)=4 ∨ m (i-1)=13"],
   ["hLow","carry k i=1 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=0"],
   ["hBack","backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=1 ∧ backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=0"],
   ["hF","f i=13"],["hNextF","f (i+1)=2 ∨ f (i+1)=4 ∨ f (i+1)=11 ∨ f (i+1)=13"]
  ];
  const afterT=typecheck("forward29",F.forwardSource,forwardNames[0],afterB,afterR),growthT=typecheck("growth20",F.forwardSource,forwardNames[1],growthB,growthR),olderT=typecheck("older30",F.olderSource,olderName,olderB,"False");
  const endpoints=[{module:forwardNS,name:forwardNames[0],arity:29,...afterT},{module:forwardNS,name:forwardNames[1],arity:20,...growthT},{module:olderNS,name:olderName,arity:30,...olderT}],applications=[];
  for(const[label,ns,names,types]of [["forward",forwardNS,forwardNames,[afterT,growthT]],["older",olderNS,[olderName],[olderT]]]){
    const audit=F[label+"Audit"],exs=auditExamples(audit);eq(label+".audit.example_count",exs.length,names.length);
    eq(label+".audit.imports",imports(audit),[ns]);has(label+".audit.lexical_opens",audit,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
    for(let j=0;j<names.length;j++){
      const e=H.signature(exs[j],"",true),t=types[j];same(label+".audit."+j+".complete_type",e.type,t.sig.type);
      applications.push(application(label+".audit."+j,exs[j],ns+"."+names[j],t.sig,t.binders.map(b=>b.name)));
      eq(label+".audit."+j+".only_exact_body",exs[j].slice(e.header.length).trim(),":= by\n  exact "+ns+"."+names[j]+" "+t.binders.map(b=>b.name).join(" "));
      has(label+".audit."+j+".axioms",audit,"#print axioms "+ns+"."+names[j]);has(label+".source."+j+".axioms",F[label+"Source"],"#print axioms "+names[j]);
    }
  }
  const correction=JSON.parse(F.olderCorrection),addition="  change k (i+2) + backCarry m N (i+1) ≤ 10 at hKLastBound\n";
  eq("repair.exact_addition",correction.exact_addition,addition);eq("repair.one_occurrence",F.olderSource.split(addition).length-1,1);
  eq("repair.whole_source_inverse",F.olderSource.replace(addition,""),F.olderOriginal);eq("repair.public_header_literal",olderT.sig.header,H.signature(F.olderOriginal,olderName).header);
  eq("repair.after_source_pin",correction.after.source,pins.olderSource);eq("repair.before_source_pin",correction.before.source,pins.olderOriginal);
  eq("repair.audit_before_after",correction.before.audit,correction.after.audit);eq("repair.current_audit_pin",correction.after.audit,pins.olderAudit);
  eq("repair.native_failure_not_claimed",correction.native_failure_observed,false);eq("repair.bytes_added",pins.olderSource.bytes-pins.olderOriginal.bytes,61);

  const afterBody=body(F.forwardSource,forwardNames[0]),growthBody=body(F.forwardSource,forwardNames[1]),olderBody=body(F.olderSource,olderName);
  const boundName="growing_next_bound_of_matched_previous",rayName="growing_matched_nine_ray_impossible";
  const boundSig=H.signature(F.boundsSource,boundName),raySig=H.signature(F.raySource,rayName);
  same("bound10.exact_type",boundSig.type,"(x w : Nat → Nat) (N i B : Nat) (hx : Admissible N x) (hGrow : carry x N=1) (hMap : nextColumns x N (i+1)=w (i+1)) (hRoom : i+1<N) (hMatched : x i≤B+9*backCarry x N i) : w (i+1)+backCarry x N i≤B+10");
  same("ray14.exact_type",raySig.type,"(m k : Nat → Nat) (N i : Nat) (hm : Admissible N m) (hk : Admissible (N+1) k) (hGrow : carry m N=1) (hMap : ∀ r,r<N → nextColumns m N r=k r) (hi : i<N) (hM : m i=9) (hK : k i=9) (hLow : carry m i=0) (hBackM : backCarry m N i=1) (hBackK : backCarry k (N+1) i=1) : False");
  eq("ray.reused_peer_scope",JSON.parse(F.rayPriorReview).counts,{consumer_author:43,ray_independent_source:72});
  applications.push(application("older.bound_current",olderBody,"OlderHighAdjacentBounds."+boundName,boundSig,
   ["m","k","N","i","3","hm","hMG","(hMK (i+1) hRoom)","hRoom","(by omega)"]));
  applications.push(application("older.bound_following",olderBody.slice(olderBody.indexOf("have hKLastBound")),"OlderHighAdjacentBounds."+boundName,boundSig,
   ["m","k","N","(i+1)","0","hm","hMG","(hMK (i+2) hAfterRoom)","hAfterRoom","(by omega)"]));
  applications.push(application("older.exact_ray",olderBody,"GrowingMatchedNineFiniteRay."+rayName,raySig,
   ["m","k","N","(i+2)","hm","hk","hMG","hMK","hAfterRoom","hMNine","hKNine","hMLowAfter","(by omega)","(by omega)"]));
  function bounds(q,W,cur,next){
   return q+" "+cur+"≤18 ∧ carry "+q+" "+cur+"≤1 ∧ carry "+q+" "+next+"≤1 ∧ "+
    "backCarry "+q+" "+W+" "+cur+"≤1 ∧ backCarry "+q+" "+W+" "+next+"≤1 ∧ "+
    "10*carry "+q+" "+next+"≤"+q+" "+cur+"+carry "+q+" "+cur+" ∧ "+
    q+" "+cur+"+carry "+q+" "+cur+"≤10*carry "+q+" "+next+"+9 ∧ "+
    "10*backCarry "+q+" "+W+" "+cur+"≤"+q+" "+cur+"+backCarry "+q+" "+W+" "+next+" ∧ "+
    q+" "+cur+"+backCarry "+q+" "+W+" "+next+"≤10*backCarry "+q+" "+W+" "+cur+"+9";
  }
  function changeMap(s){const out={};for(const m of s.matchAll(/\n  change ([\s\S]*?) at (\w+)\n/g)){if(out[m[2]])throw Error("Duplicate change "+m[2]);out[m[2]]=m[1];}return out;}
  const growthChanges=changeMap(growthBody),olderChanges=changeMap(olderBody);
  eq("growth.changes.names",Object.keys(growthChanges),["hFNext","hANext","hENext","hFMap","hAMap","hEMap"]);
  for(const[q,W,key]of [["f","L","hFNext"],["a","(L+1)","hANext"],["e","(L+2)","hENext"]]){
   same("growth."+key+".explicit_i2",growthChanges[key],bounds(q,W,"(i+1)","(i+2)"));
   has("growth."+key+".specialization",growthBody,"have "+key+" := column_constraints "+q+" "+W+" (i+1) h"+q+" (by omega)");
  }
  const growingMap=(out,q,W)=>out+" (i+1)+10*(carry "+q+" (i+2)+backCarry "+q+" "+W+" i)="+q+" (i+1)+"+q+" i+carry "+q+" (i+1)+backCarry "+q+" "+W+" (i+1)";
  same("growth.hFMap",growthChanges.hFMap,growingMap("a","f","L"));same("growth.hAMap",growthChanges.hAMap,growingMap("e","a","(L+1)"));same("growth.hEMap",growthChanges.hEMap,growingMap("d","e","(L+2)"));
  for(const[q,W,hyp,map,fact]of [["f","L","hFG","hFA","hFMap"],["a","(L+1)","hAG","hAE","hAMap"],["e","(L+2)","hEG","hED","hEMap"]]){
   has("growth.call."+fact,growthBody,"have "+fact+" := growing_balance "+q+" "+W+" (i+1) h"+q+" (by omega) (by omega) "+hyp);
   has("growth.rewrite."+fact,growthBody,"rw ["+map+",hPred] at "+fact);
  }
  has("growth.predecessor_index",growthBody,"have hPred : (i+1)-1=i := by omega");
  for(const[q,W,adm]of [["d","N","hd"],["u","N","hu"],["r","N","hr"],["q","N","hq"],["s","(N+1)","hs"],["v","(N+1)","hv"]])
   has("after.column."+q,afterBody,"column_constraints "+q+" "+W+" i "+adm+" (by omega)");
  for(const[q,W,adm,hng,map,fact]of [["d","N","hd","hDNG","hDU","hDMap"],["u","N","hu","hUNG","hUR","hUMap"],["r","N","hr","hRNG","hRQ","hRMap"],["s","(N+1)","hs","hSNG","hSV","hSMap"]]){
   has("after.balance."+q,afterBody,"have "+fact+" := nongrowing_balance "+q+" "+W+" i "+adm+" (by omega) "+hng);
   has("after.map."+q,afterBody,"rw ["+map+" i (by omega)] at "+fact);
  }
  has("after.Q.growing",afterBody,"have hQMap := growing_balance q N i hq hi (by omega) hQG");
  has("after.Q.map",afterBody,"rw [hQS i (by omega)] at hQMap");
  has("after.Q.previous",afterBody,"have hQPreviousBounds := column_constraints q N (i-1) hq (by omega)");
  has("after.Q.normalization",afterBody,"rw [hPred] at hQPreviousBounds");
  has("after.pred_identity",afterBody,"have hPred : i-1+1=i := by omega");
  for(const[q,W,key]of [["m","N","hMNext"],["k","(N+1)","hKNext"],["j","(N+1)","hJNext"],["c","(N+1)","hCNext"],["b","(N+1)","hBNext"]]){
   same("older."+key+".explicit_i2",olderChanges[key],bounds(q,W,"(i+1)","(i+2)"));
   has("older."+key+".specialization",olderBody,"have "+key+" := column_constraints "+q+" "+W+" (i+1) h"+q+" (by omega)");
  }
  for(const[q,W,key]of [["k","(N+1)","hKLast"],["m","N","hMLast"]])
   same("older."+key+".explicit_i3",olderChanges[key],bounds(q,W,"(i+2)","(i+3)"));
  same("older.hMGNext",olderChanges.hMGNext,growingMap("k","m","N"));
  for(const[q,out,key]of [["k","j","hKGNext"],["j","c","hJGNext"],["c","b","hCGNext"],["b","f","hBGNext"]])
   same("older."+key+".NG_next",olderChanges[key],out+" (i+1)+10*(carry "+q+" (i+2)+backCarry "+q+" (N+1) (i+1))=2*"+q+" (i+1)+carry "+q+" (i+1)+backCarry "+q+" (N+1) (i+2)");
  same("older.hMGLast",olderChanges.hMGLast,"k (i+2)+10*(carry m (i+3)+backCarry m N (i+1))=m (i+2)+m (i+1)+carry m (i+2)+backCarry m N (i+2)");
  same("older.hKLastBound.typed",olderChanges.hKLastBound,"k (i+2)+backCarry m N (i+1)≤10");
  eq("older.normalization_count",Object.keys(olderChanges).length,14);
  has("older.previous_normalized",olderBody,"rw [hPred] at hMPrevious");
  has("older.room.boundary",olderBody,"have hAfterRoom : i+2<N := by\n    by_cases hEnd : i+2=N\n    · rw [hEnd] at hMLowAfter\n      omega\n    · omega");
  has("older.matched_M",olderBody,"have hMMatched : m i=3+9*backCarry m N i ∧\n      carry m (i+1)=backCarry m N i := by");
  has("older.ray_M_value",olderBody,"have hMNine : m (i+2)=9 := by omega");
  has("older.ray_K_value",olderBody,"have hKNine : k (i+2)=9 := by omega");
  ck("after.no_extra_guard",!/(?:DoubleLowGuard|Canonical|Palindrome|Selected)/.test(afterT.sig.type));
  ck("growth.no_extra_guard",!/(?:DoubleLowGuard|Canonical|Palindrome|Selected)/.test(growthT.sig.type));
  ck("older.explicit_F_future",olderT.binders.some(b=>b.name==="hNextF"));
  ck("after.Q_after_back_unassigned",!norm(afterT.sig.result).includes("backCarryqN(i+1)"));
  ck("older.ray_source_public",!/^private theorem growing_matched_nine_ray_impossible/m.test(F.raySource));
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

  const sLocal=segments(1,0).map(p=>capAffine(p,2,1+p.afterBack-10*p.nextLow,0,9)).filter(Boolean);
  eq("after.S_local_intervals",sLocal.map(p=>[p.lo,p.hi,p.nextLow,p.afterBack]),[[0,4,0,0],[0,3,0,1],[9,9,1,0]]);
  for(const back of [0,1])eq("after.Qprevious6.back."+back,Math.floor((6+back)/10),0);
  const qIntervals=[];
  for(const back of [0,1])for(const p of segments(0,back)){
    const constant=6+back-10*p.nextLow,z={...p,constant,min:p.lo+constant,max:p.hi+constant};
    ck("after.Q_growth_lower."+qIntervals.length,z.min>=6,z);qIntervals.push(z);
  }
  eq("after.S_exact9",sLocal.flatMap(p=>Math.max(6,p.lo)<=p.hi?[[Math.max(6,p.lo),p.hi]]:[]),[[9,9]]);
  const sNine=actualColumn("after.S9",1,0,9),vNine=actualColumn("after.V9",1,0,9);
  eq("after.S9.after",sNine.map(p=>[p.nextLow,p.afterBack]),[[1,0]]);
  eq("after.S9.outputV",sNine.map(p=>18+1+p.afterBack-10*p.nextLow),[9]);
  eq("after.V9.after",vNine.map(p=>[p.nextLow,p.afterBack]),[[1,0]]);
  const qRows=[];for(const back of [0,1])qRows.push(...inverseAffine(segments(0,back),1,p=>6+back-10*p.nextLow,[9]));
  const qCases=uniqArrays(qRows.map(p=>[p.q,p.back,p.nextLow]));eq("after.Q_cases",qCases,[[3,0,0],[12,1,1]]);
  const afterRows=[];
  for(const [q,backQ,nextLowQ]of qCases){
    const rr=inverseNG(0,0,[q]);eq("after.R_unique."+q,rr.length,1);
    for(const r of rr){
      const uu=inverseNG(0,0,[r.q]);eq("after.U_unique."+q,uu.length,1);
      for(const u of uu){
        const dd=inverseNG(1,1,[u.q]);eq("after.D_unique."+q,dd.length,1);
        for(const d of dd){
          const row={D:d.q,U:u.q,R:r.q,Q:q,S:9,V:9,lowerAfter:[d.nextLow,u.nextLow,r.nextLow,nextLowQ,1,1],backAfter_DURS_V:[d.afterBack,u.afterBack,r.afterBack,0,0],backQ,freeQAfter:uniqArrays(qRows.filter(p=>p.q===q).map(p=>[p.afterBack])).map(p=>p[0])};
          eq("after.lower_fields."+q,row.lowerAfter,[1,0,0,nextLowQ,1,1]);eq("after.Q_after_free."+q,row.freeQAfter,[0,1]);afterRows.push(row);
        }
      }
    }
  }
  eq("after.complete_rows",afterRows.map(p=>[p.D,p.U,p.R,p.Q,p.S,p.V,...p.backAfter_DURS_V,p.backQ]),[
    [9,0,1,3,9,9,1,1,1,0,0,0],[11,3,6,12,9,9,0,0,0,0,0,1]
  ]);
  const fInitialPieces=[];
  for(const[previous,low,previousBack]of [[4,0,0],[13,1,1]]){
    for(const back of [0,1])for(const p of segments(low,back)){
      const constant=previous+low+back-10*(p.nextLow+previousBack),z={previous,previousBack,...p,constant,min:p.lo+constant,max:p.hi+constant};
      ck("growth.F_to_A_global_upper."+fInitialPieces.length,z.max<=14,z);fInitialPieces.push(z);
    }
  }
  const eCandidates=[];
  for(const back of [0,1])eCandidates.push(...inverseAffine(segments(1,back),1,p=>13+1+back-10*(p.nextLow+1),[9,11]));
  eq("growth.complete_E_candidates",uniqArrays(eCandidates.map(p=>[p.q,p.target,p.back,p.nextLow])),[[5,9,0,0],[7,11,0,0],[14,9,1,1],[16,11,1,1]]);
  const aeCandidates=[],growingRows=[];
  for(const e of eCandidates){
    const aa=[];for(const back of [0,1])aa.push(...inverseAffine(segments(0,back),1,p=>8+back-10*p.nextLow,[e.q]));
    if(e.q===5||e.q===7)eq("growth.low_E_has_no_A_preimage."+e.q+"."+e.afterBack,aa.length,0);
    for(const a of aa){
      aeCandidates.push({A:a.q,E:e.q,D:e.target,backA:a.back,lowAAfter:a.nextLow,backE:e.back,lowEAfter:e.nextLow});
      for(const[previous,low,previousBack]of [[4,0,0],[13,1,1]]){
        const ff=[];for(const back of [0,1])ff.push(...inverseAffine(segments(low,back),1,p=>previous+low+back-10*(p.nextLow+previousBack),[a.q]));
        if(a.q>=15)eq("growth.high_A_excluded."+a.q+"."+previous+"."+a.afterBack+"."+e.afterBack,ff.length,0);
        for(const f of ff){
          const row={previousF:previous,F:f.q,A:a.q,E:e.q,D:e.target,backF:f.back,lowFAfter:f.nextLow,backA:a.back,lowAAfter:a.nextLow,backE:e.back,lowEAfter:e.nextLow,afterBackF:f.afterBack,afterBackA:a.afterBack,afterBackE:e.afterBack};
          ck("growth.complete_row."+growingRows.length,
            [2,4,11,13].includes(row.F)&&[6,8].includes(row.A)&&row.E===row.A+8&&row.D===row.A+3&&
            row.backA===0&&row.backE===1&&row.lowAAfter===0&&row.lowEAfter===1&&row.lowFAfter===row.backF,row);
          growingRows.push(row);
        }
      }
    }
  }
  eq("growth.AE_candidates_before_F_bound",uniqArrays(aeCandidates.map(p=>[p.A,p.E,p.D])),[[6,14,9],[8,16,11],[15,14,9],[17,16,11]]);
  eq("growth.nonvacuous_F_values",uniqArrays(growingRows.map(p=>[p.F])),[[2],[4],[11],[13]]);
  const expectedGrowing=[];for(const previousF of [4,13])for(const[F,A]of [[2,6],[4,8],[11,6],[13,8]])expectedGrowing.push([previousF,F,A,A+8,A+3,F>=10?1:0,F>=10?1:0,0,0,1,1]);
  eq("growth.all_correlated_projections",uniqArrays(growingRows.map(p=>[p.previousF,p.F,p.A,p.E,p.D,p.backF,p.lowFAfter,p.backA,p.lowAAfter,p.backE,p.lowEAfter])),uniqArrays(expectedGrowing));
  ck("growth.A_upper9_sound",growingRows.every(p=>p.A<=9));

  const currentB=inverseNG(0,0,[13]),currentC=inverseNG(1,1,uniqArrays(currentB.map(p=>[p.q])).map(p=>p[0])),currentJ=inverseNG(0,1,uniqArrays(currentC.map(p=>[p.q])).map(p=>p[0])),currentK=inverseNG(1,0,uniqArrays(currentJ.map(p=>[p.q])).map(p=>p[0]));
  eq("older.currentB",currentB.map(p=>[p.q,p.nextLow,p.afterBack]),[[6,0,1]]);
  eq("older.currentC",currentC.map(p=>[p.q,p.nextLow,p.afterBack]),[[12,1,1]]);
  eq("older.currentJ",currentJ.map(p=>[p.q,p.nextLow,p.afterBack]),[[16,1,0]]);
  eq("older.currentK",currentK.map(p=>[p.q,p.nextLow,p.afterBack]),[[7,0,1]]);
  const mMatched=[];
  for(const previous of [4,13]){
    const low=previous===4?0:1,previousBack=low;
    for(const oldLow of [0,1])eq("older.previousM_low."+previous+"."+oldLow,Math.floor((previous+oldLow)/10),low);
    for(const back of [0,1]){
      eq("older.previousM_back."+previous+"."+back,Math.floor((previous+back)/10),previousBack);
      for(const p of inverseAffine(segments(low,back),1,z=>previous+low+back-10*(z.nextLow+previousBack),[7])){
        eq("older.currentM_matched."+previous+"."+back+"."+p.afterBack,[p.q,p.nextLow],[3+9*back,back]);mMatched.push({previous,previousBack,...p});
      }
    }
  }
  eq("older.currentM_rows",uniqArrays(mMatched.map(p=>[p.previous,p.q,p.back,p.nextLow])),[[4,3,0,0],[4,12,1,1],[13,3,0,0],[13,12,1,1]]);
  const nextNG=[];
  for(const Fnext of [2,4,11,13]){
    for(const b of inverseNG(0,1,[Fnext]))for(const c of inverseNG(1,1,[b.q]))
      for(const j of inverseNG(1,0,[c.q]))for(const k of inverseNG(0,1,[j.q]))
        nextNG.push({F:Fnext,K:k.q,J:j.q,C:c.q,B:b.q,KLow:k.nextLow,JLow:j.nextLow,CLow:c.nextLow,BLow:b.nextLow,KBack:k.afterBack,JBack:j.afterBack,CBack:c.afterBack,BBack:b.afterBack});
  }
  eq("older.complete_next_NG",nextNG.map(p=>[p.F,p.K,p.J,p.C,p.B,p.KBack,p.JBack,p.CBack,p.BBack]),[
    [2,13,7,15,11,1,0,0,0],[4,13,7,15,12,1,0,1,0],[11,14,8,17,15,0,0,0,1],[13,14,8,17,16,0,0,1,1]
  ]);
  const nextBoundRows=[],nextMatched=[];
  for(const n of nextNG)for(const mm of mMatched){
    if(n.K+mm.back>13)continue;
    nextBoundRows.push({next:n,previous:mm});
    eq("older.bound_forces_current_M3."+nextBoundRows.length,[mm.q,mm.back,mm.nextLow,n.K],[3,0,0,13]);
    for(const back of [0,1])for(const p of inverseAffine(segments(mm.nextLow,back),1,z=>mm.q+mm.nextLow+back-10*(z.nextLow+mm.back),[n.K])){
      const row={...n,currentM:mm.q,currentMBack:mm.back,MNext:p.q,MNextBack:back,MLowAfter:p.nextLow,MBackAfter:p.afterBack};
      eq("older.MNext_exact."+nextMatched.length,[row.MNext,row.MNextBack,row.MLowAfter,row.MBackAfter],[9,1,0,1]);nextMatched.push(row);
    }
  }
  eq("older.bound_surviving_next_F",uniqArrays(nextMatched.map(p=>[p.F])),[[2],[4]]);
  eq("older.reflected_KLast_is_one",uniqArrays(nextMatched.map(p=>[p.KBack])),[[1]]);
  const strictRoom={given:"i+1<N",natural_consequence:"i+2<=N",boundary:"If i+2=N, carry m N=carry m(i+2)=0 contradicts carry m N=1.",conclusion:"i+2<N"};
  ck("older.strict_room_zero_vs_growth",nextMatched.length>0&&nextMatched.every(p=>p.MLowAfter===0));
  const lastKParts=segments(1,1).map(p=>({...p,hi:Math.min(p.hi,9)})).filter(p=>p.lo<=p.hi);
  eq("older.Klast_from_bound_and_back",uniqArrays(lastKParts.map(p=>[p.lo,p.hi])),[[9,9]]);
  const lastM=inverseAffine(segments(0,1),1,p=>9+0+1-10*(p.nextLow+1),[9]);
  eq("older.Mlast_exact",lastM.map(p=>[p.q,p.nextLow,p.afterBack]),[[9,0,1]]);
  const rayFrame={cursor:"i+2",width_M:"N",width_K:"N+1",M:9,K:9,lowM:0,backM:1,backK:1,strict_room:true,same_hMK:true,conclusion:"False via the existing public14 theorem"};
  eq("older.ray_low_is_actual_incoming",uniqArrays(nextMatched.map(p=>[p.MLowAfter])),[[0]]);
  const findingTexts=[
   "The review covers exactly new29/new20/new30, totaling79 explicit arguments. The actual24 attachment and all native execution remain outside scope.",
   "The forward module imports the exact Foundation module. The older module imports only the exact existing bounds and finite-ray providers; all four private helper bodies are literal copies of previously reviewed Foundation-derived helpers.",
   "Both complete public source declarations in the forward module and the complete older30 declaration match the fully expanded imported audits. Every example supplies every argument explicitly.",
   "The older30 successor34aec inserts only one explicit change for k(i+2)+backCarry m N(i+1)<=10. Its entire inverse is bd6c and the public header/audit remain byte-identical. This is preventive source normalization, not a native failure.",
   "The arithmetic review uses complete integer intervals defined by the low and reflected quotient equations, followed by exact affine inversion. It does not replay author tables, graph searches or fixed-width words.",
   "For forward29, lowS1/backS0 and the SAME S-to-V nongrowing relation restrict S to <=4 or9. The retained previous Q6 and growing Q force S>=6, hence S=V9.",
   "The forward29 result has exactly the two D/U/R/Q profiles9/0/1/3 and11/3/6/12 with every returned lower/reflected carry checked.",
   "The reflected Q carry at i+1 remains free in both forward29 profiles. No new S guard, DoubleLowGuard, canonical-time or global-orbit premise is introduced.",
   "For growing20, the two current F4/F13 modes imply the next A coefficient is at most14. The three exact growing balances and explicit Dnext9/11 then eliminate A15/17 and force A6/8.",
   "The complete growing20 result is Fnext2/4/11/13, Enext=Anext+8 and Dnext=Anext+3, with actual lower/reflected carry correlations intact. The Dnext9/11 condition remains an explicit input.",
   "For older30, the exact nongrowing current frame forces K/J/C/B=7/16/12/6 and the returned next ports.",
   "Both Mprevious4/13 alternatives yield actual current M=3+9*backM and lowMnext=backM. No alternate M witness or growth clock is substituted.",
   "The first reused bound10 call is at the SAME cursor with base3. Together with the explicit Fnext alternatives, it excludes Knext14 and forces current M3 and Knext13.",
   "The exact growing M relation then gives Mnext9, lowMafter0 and both reflected M carries1, while Jnext7/Cnext15/Bnext11-or12/Fnext2-or4 remain correlated.",
   "The stronger ray room i+2<N is derived internally: equality i+2=N would equate the actual global growing carry1 with the derived lower carry0.",
   "The second bound10 call at i+1 has base0 and a fully normalized i+2 result. Combined with the actual K reflected carry1, it forces K(i+2)=9.",
   "The final M growing balance gives M(i+2)=9 and the exact low0/back1 frame, allowing the existing public14 finite-ray theorem on the SAME M/K and SAME N.",
   "Every next/final low and reflected atom used by omega is explicitly normalized to i+2 or i+3. All predecessor-index rewrites and room conditions are checked at their actual applications.",
   "The prior72 finite-ray peer and prior513 bounds scope are reused without re-execution. The reference reproduction's separate author43 count is not promoted to independent coverage.",
   "All findings are source/API/math conclusions only. No Lean elaboration, kernel replay, native admission, provider-original action or actual24 closure is asserted."
  ];
  findingTexts.forEach((text,i)=>findings.push({id:"finding."+String(i+1).padStart(2,"0"),status:"PASS",text}));
  return{
   schema:"p196-independent-high17-one-four-full79-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
   check_count:checks.length,finding_count:findings.length,counts:{checks:checks.length,findings:findings.length},
   inputs:pins,current:{forward:{source:pins.forwardSource,audit:pins.forwardAudit,arities:[29,20]},older:{source:pins.olderSource,audit:pins.olderAudit,arities:[30]}},
   complete_endpoints:endpoints,complete_applications:applications,
   independent_interval_derivation:{
    method:"Complete integer carry intervals and affine inverse equations; no author producer or word/width search.",
    all_column_partitions:partition,forward29:{S_intervals:sLocal,Q_growth_intervals:qIntervals,Q_preimages:qRows,complete_rows:afterRows},
    growing20:{F_to_A_intervals:fInitialPieces,E_candidates:eCandidates,A_candidates:aeCandidates,all_correlated_local_rows:growingRows},
    older30:{current:{B:currentB,C:currentC,J:currentJ,K:currentK,M:mMatched},next_complete_NG:nextNG,next_after_bound:nextBoundRows,next_M:nextMatched,strict_room:strictRoom,Klast_intervals:lastKParts,Mlast:lastM,ray_application:rayFrame}
   },
   source_correction_history:I.source_corrections,reviewer_correction_history:[],
   reused_reviews:I.prior_authorities,checks,findings,
   performed:{independent_source_API_math:true,author_builder:0,author_checker:0,old_review_suite:0,DATA_producer:0,graph_or_word_search:0,Lean_elaboration:0,native:0,host:0,provider_original:0,activation:0,refs:0},
   qualification:"Independent source/API/math verdict only. The existing providers are reused. This review does not claim kernel verification, admission or an actual24 attachment."
  };
}
