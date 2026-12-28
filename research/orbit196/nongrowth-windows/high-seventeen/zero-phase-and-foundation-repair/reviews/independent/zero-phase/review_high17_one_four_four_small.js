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


function reviewHighSeventeenOneFourFourSmall(I){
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
  for(const[k,e]of Object.entries(I.files)){ck("input."+k+".raw",typeof e.raw==="string");const p=U.pin(e.raw);for(const n of ["bytes","sha256","git_blob"])eq("input."+k+"."+n,p[n],e[n]);F[k]=e.raw;pins[k]=p;}
  const fixed={source:"cbc2635041cdc038f43c630e3150878fcb6aa4e6",audit:"6bd5a0ff61d60bc496bbcae2091d37b33f4d1122",raySource:"ad3d3555417ceeebee040853d685087109029643",rayAudit:"c5d97d5945455d5afe7c19b1c483142a06694bd0",metadata:"db7c08923092bdbac259990626b597ab4873ffab",buildInput:"341884ad4b42b52e02e1c4044e2fd35d93d27544",authorReport:"39774f98b8a2a50dd9af3cdde7253862d4898dad",authorReproduction:"0ae4f6d70fc5cd18f998ea82866ef59ca8315ab1",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",helperSource:"b8ee830629c99adb91e7859cc9284e8f2bbce729",boundsSource:"5ece5e18fa0915dd847742c3da3a0b09e4c48e0a",boundsAudit:"6d669a49e2b118c76ba99b1f24824ad5ccda3be0",olderTemplate:"34aecfa2665f4765e670a024805d178ffb4a8d4f",prior79Review:"f62e22f2fb9ad3c3fe1611fa6cc942a3dfed8492"};
  for(const[k,v]of Object.entries(fixed))eq("fixed."+k,pins[k].git_blob,v);
  const name="high_seventeen_one_four_four_small_impossible",ns="P196.Direct196Nongrowth.HighSeventeenOneFourFourSmall",sig=H.signature(F.source,name),sb=body(F.source,name);
  const expected=[
   ...["m","k","j","c","b","f"].map(n=>[n,"Nat → Nat"]),["N","Nat"],["i","Nat"],
   ["hm","Admissible N m"],["hk","Admissible (N+1) k"],["hj","Admissible (N+1) j"],["hc","Admissible (N+1) c"],["hb","Admissible (N+1) b"],
   ["hi","0<i"],["hRoom","i+2<N"],["hMG","carry m N=1"],["hKNG","carry k (N+1)=0"],["hJNG","carry j (N+1)=0"],["hCNG","carry c (N+1)=0"],["hBNG","carry b (N+1)=0"],
   ["hMK","∀ r, r<N+1 → nextColumns m N r=k r"],["hKJ","∀ r, r<N+1 → nextColumns k (N+1) r=j r"],
   ["hJC","∀ r, r<N+1 → nextColumns j (N+1) r=c r"],["hCB","∀ r, r<N+1 → nextColumns c (N+1) r=b r"],["hBF","∀ r, r<N+1 → nextColumns b (N+1) r=f r"],
   ["hMPrev","m (i-1)=4 ∨ m (i-1)=13"],["hLow","carry k i=1 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=0"],
   ["hBack","backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=1 ∧ backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=0"],
   ["hF","f i=4"],["hNextF","f (i+1)=2 ∨ f (i+1)=4"]
  ];
  const endpoint=typecheck("new30",F.source,name,expected,"False"),bs=endpoint.binders;
  eq("public_inventory",publics(F.source),[name]);eq("imports",imports(F.source),["P196.Direct196Nongrowth.OlderHighAdjacentBounds","P196.Direct196Nongrowth.GrowingMatchedNineZeroRay"]);
  ck("no_one_ray_substitution",!F.source.includes("GrowingMatchedNineFiniteRay"));
  const helpers=["back_bit","growing_balance","nongrowing_balance","column_constraints"];eq("private_closure",privates(F.source),helpers);
  for(const n of helpers)eq("literal_helper."+n,H.block(F.source,n),H.block(F.helperSource,n));
  has("lexical_scope",F.source,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
  for(const op of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])has("option."+op,F.source,op);
  ck("no_unchecked_proof",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b|by_contra/.test(F.source));
  const exs=auditExamples(F.audit);eq("audit.example_count",exs.length,1);eq("audit.import",imports(F.audit),[ns]);
  has("audit.lexical_scope",F.audit,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
  const exSig=H.signature(exs[0],"",true);same("audit.complete_type",exSig.type,sig.type);
  const applications=[application("audit.full30",exs[0],ns+"."+name,sig,bs.map(x=>x.name))];
  eq("audit.complete_application_body",exs[0].slice(exSig.header.length).trim(),":= by\n  exact "+ns+"."+name+" "+bs.map(x=>x.name).join(" "));
  has("audit.print",F.audit,"#print axioms "+ns+"."+name);has("source.print",F.source,"#print axioms "+name);
  const rayName="growing_matched_nine_zero_ray_impossible",raySig=H.signature(F.raySource,rayName);
  same("zero_ray.full14_type",raySig.type,"(m k : Nat → Nat) (N i : Nat) (hm : Admissible N m) (hk : Admissible (N+1) k) (hi : i<N) (hGrow : carry m N=1) (hMK : ∀ r,r<N+1 → nextColumns m N r=k r) (hMNine : m i=9) (hKNine : k i=9) (hLow : carry m i=1) (hMBack : backCarry m N i=0) (hKBack : backCarry k (N+1) i=0) : False");
  const boundName="growing_next_bound_of_matched_previous",boundSig=H.signature(F.boundsSource,boundName);
  same("bound10.type",boundSig.type,"(x w : Nat → Nat) (N i B : Nat) (hx : Admissible N x) (hGrow : carry x N=1) (hMap : nextColumns x N (i+1)=w (i+1)) (hRoom : i+1<N) (hMatched : x i≤B+9*backCarry x N i) : w (i+1)+backCarry x N i≤B+10");
  applications.push(application("source.bound10",sb,"OlderHighAdjacentBounds."+boundName,boundSig,["m","k","N","i","3","hm","hMG","(hMK (i+1) (by omega))","(by omega)","(by omega)"]));
  applications.push(application("source.zero_ray14",sb,"GrowingMatchedNineZeroRay."+rayName,raySig,["m","k","N","(i+2)","hm","hk","hAfterRoom","hMG","hMK","hBothNine.1","hBothNine.2","(by omega)","(by omega)","(by omega)"]));
  has("strict_room_forwarded",sb,"have hAfterRoom : i+2<N := hRoom");
  same("boundary_map_forwarded",bs.find(x=>x.name==="hMK").type,H.binders(raySig.header,rayName).find(x=>x.name==="hMK").type);
  ck("ray_pending_not_admitted",I.reused_authorities.some(x=>x.source===pins.raySource.git_blob&&x.native_status==="PENDING_FROZEN177_NOT_ADMITTED"));
  const meta=JSON.parse(F.metadata),build=JSON.parse(F.buildInput),author=JSON.parse(F.authorReproduction);
  eq("metadata.source",meta.source,pins.source);eq("metadata.audit",meta.audit,pins.audit);eq("metadata.status",meta.status,"SOURCE_ONLY_UNCOMPILED");
  eq("metadata.endpoint_count",meta.endpoints.length,1);eq("metadata.endpoint.name",meta.endpoints[0].name,name);
  eq("metadata.arity",meta.endpoints[0].arity,30);eq("metadata.arguments",meta.endpoints[0].arguments,bs.map(x=>x.name));eq("metadata.header",meta.endpoints[0].header,sig.header);same("metadata.return",meta.endpoints[0].return_type,"False");
  eq("build.endpoint_count",build.endpoints.length,1);eq("build.arity",build.endpoints[0].arity,30);
  eq("build.public_declaration",H.block(build.endpoints[0].declaration,name),H.block(F.source,name));has("build.complete_literal_declaration",F.source,build.endpoints[0].declaration);
  for(const[role,key]of [["existing_bounds69","boundsSource"],["source_reviewed_zero_ray14_pending_native177","raySource"],["previous_one_four_thirteen_symbolic_template","olderTemplate"]]){
    const d=build.dependencies.find(x=>x.role===role);ck("build.dependency."+role+".present",!!d);eq("build.dependency."+role+".raw",d.raw,F[key]);eq("build.dependency."+role+".pin",d.pin,pins[key]);
  }
  eq("author.current_source",author.source,pins.source);eq("author.current_audit",author.audit,pins.audit);eq("author.native",author.native,0);eq("author.zero_ray_pending",author.zero_ray_native_status,"PENDING_FROZEN177");
  eq("author.zero_ray_source",author.zero_ray_source,pins.raySource.git_blob);eq("author.report_pin",author.author.report,pins.authorReport);


  // Check the new local source proof and exact index specializations.
  const localTypes={
    hCurrentPorts:"k i=7 ∧ j i=15 ∧ c i=10 ∧ b i=2 ∧ carry k (i+1)=0 ∧ carry j (i+1)=1 ∧ carry c (i+1)=1 ∧ carry b (i+1)=0 ∧ backCarry k (N+1) (i+1)=0 ∧ backCarry j (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=0",
    hMMatched:"m i=3+9*backCarry m N i ∧ carry m (i+1)=backCarry m N i",
    hNextExact:"m i=12 ∧ m (i+1)=9 ∧ k (i+1)=2 ∧ j (i+1)=4 ∧ c (i+1)=10 ∧ (b (i+1)=1 ∨ b (i+1)=2) ∧ carry m (i+1)=1 ∧ backCarry m N (i+1)=0 ∧ carry m (i+2)=1 ∧ backCarry m N (i+2)=0 ∧ backCarry k (N+1) (i+2)=0",
    hBothNine:"m (i+2)=9 ∧ k (i+2)=9"
  };
  for(const[n,t]of Object.entries(localTypes)){
    const re=new RegExp("have\\s+"+n+"\\s*:\\s*([\\s\\S]*?)\\s*:=\\s*by"),m=sb.match(re);
    ck("local."+n+".exists",!!m);same("local."+n+".type",m[1],t);
  }
  has("M_previous_both_cases",sb,"rcases hMPrev with hFour | hThirteen <;> omega");
  has("predecessor_index_current",sb,"have hPred : i-1+1=i := by omega");
  has("predecessor_index_rewrite",sb,"rw [hPred] at hMPrevious");
  has("predecessor_index_next",sb,"have hPredNext : (i+1)-1=i := by omega");
  has("predecessor_index_last",sb,"have hPredLast : (i+2)-1=i+1 := by omega");
  function localCall(fact,callee,args){
    const at=sb.indexOf("have "+fact+" ");
    ck("call."+fact+".exists",at>=0);
    const got=argsAt(sb.slice(at),callee,args.length);
    got.forEach((v,j)=>same("call."+fact+".arg."+(j+1),v,args[j]));
    return{fact,callee,args:got};
  }
  const localCalls=[];
  for(const[q,L,h]of [["m","N","hm"],["k","(N+1)","hk"],["j","(N+1)","hj"],["c","(N+1)","hc"],["b","(N+1)","hb"]]){
    localCalls.push(localCall("h"+q.toUpperCase(),"column_constraints",[q,L,"i",h,"(by omega)"]));
    localCalls.push(localCall("h"+q.toUpperCase()+"Next","column_constraints",[q,L,"(i+1)",h,"(by omega)"]));
  }
  localCalls.push(localCall("hMPrevious","column_constraints",["m","N","(i-1)","hm","(by omega)"]));
  localCalls.push(localCall("hKLast","column_constraints",["k","(N+1)","(i+2)","hk","(by omega)"]));
  localCalls.push(localCall("hMLast","column_constraints",["m","N","(i+2)","hm","hAfterRoom"]));
  for(const[fact,pos,positive,room]of [["hMMap","i","hi","(by omega)"],["hMGNext","(i+1)","(by omega)","(by omega)"],["hMGLast","(i+2)","(by omega)","hAfterRoom"]])
    localCalls.push(localCall(fact,"growing_balance",["m","N",pos,"hm",positive,room,"hMG"]));
  for(const[q,target,h,clock,map]of [["k","j","hk","hKNG","hKJ"],["j","c","hj","hJNG","hJC"],["c","b","hc","hCNG","hCB"],["b","f","hb","hBNG","hBF"]]){
    localCalls.push(localCall("h"+q.toUpperCase()+"Map","nongrowing_balance",[q,"(N+1)","i",h,"(by omega)",clock]));
    localCalls.push(localCall("h"+q.toUpperCase()+"GNext","nongrowing_balance",[q,"(N+1)","(i+1)",h,"(by omega)",clock]));
    has("rewrite."+map+".current",sb,"rw ["+map+" i (by omega)] at h"+q.toUpperCase()+"Map");
    has("rewrite."+map+".next",sb,"rw ["+map+" (i+1) (by omega)] at h"+q.toUpperCase()+"GNext");
  }
  has("rewrite.M.current",sb,"rw [hMK i (by omega)] at hMMap");
  has("rewrite.M.next",sb,"rw [hMK (i+1) (by omega),hPredNext] at hMGNext");
  has("rewrite.M.last",sb,"rw [hMK (i+2) (by omega),hPredLast] at hMGLast");
  function constraintType(q,L,p,a){return q+" ("+p+")≤18 ∧ carry "+q+" ("+p+")≤1 ∧ carry "+q+" ("+a+")≤1 ∧ backCarry "+q+" "+L+" ("+p+")≤1 ∧ backCarry "+q+" "+L+" ("+a+")≤1 ∧ 10*carry "+q+" ("+a+")≤"+q+" ("+p+")+carry "+q+" ("+p+") ∧ "+q+" ("+p+")+carry "+q+" ("+p+")≤10*carry "+q+" ("+a+")+9 ∧ 10*backCarry "+q+" "+L+" ("+p+")≤"+q+" ("+p+")+backCarry "+q+" "+L+" ("+a+") ∧ "+q+" ("+p+")+backCarry "+q+" "+L+" ("+a+")≤10*backCarry "+q+" "+L+" ("+p+")+9";}
  const expectedChanges={};
  for(const q of ["m","k","j","c","b"])expectedChanges["h"+q.toUpperCase()+"Next"]=constraintType(q,q==="m"?"N":"(N+1)","i+1","i+2");
  expectedChanges.hKLast=constraintType("k","(N+1)","i+2","i+3");
  expectedChanges.hMLast=constraintType("m","N","i+2","i+3");
  expectedChanges.hMGNext="k (i+1)+10*(carry m (i+2)+backCarry m N i)=m (i+1)+m i+carry m (i+1)+backCarry m N (i+1)";
  expectedChanges.hMGLast="k (i+2)+10*(carry m (i+3)+backCarry m N (i+1))=m (i+2)+m (i+1)+carry m (i+2)+backCarry m N (i+2)";
  for(const[q,target]of [["k","j"],["j","c"],["c","b"],["b","f"]])expectedChanges["h"+q.toUpperCase()+"GNext"]=target+" (i+1)+10*(carry "+q+" (i+2)+backCarry "+q+" (N+1) (i+1))=2*"+q+" (i+1)+carry "+q+" (i+1)+backCarry "+q+" (N+1) (i+2)";
  const actualChanges=[...sb.matchAll(/\bchange\s+([\s\S]*?)\s+at\s+(h\w+)/g)].map(x=>({fact:x[2],type:x[1]}));
  eq("normalized_change_count",actualChanges.length,13);eq("normalized_change_inventory",actualChanges.map(x=>x.fact).sort(),Object.keys(expectedChanges).sort());
  for(const x of actualChanges)same("normalized."+x.fact,x.type,expectedChanges[x.fact]);
  same("Foundation.low_equation",H.signature(F.foundation,"column_equation").type,"(q : Nat → Nat) (i : Nat) : output q i+10*carry q (i+1)=q i+carry q i");
  same("Foundation.reflected_equation",H.signature(F.foundation,"back_column_equation").type,"(q : Nat → Nat) (L i : Nat) (hs : ∀ j,j<L→q j=q (L-1-j)) (hi : i<L) : backOutput q L i+10*backCarry q L i=q i+backCarry q L(i+1)");
  const nextNGType="(q : Nat → Nat) (L i : Nat) (hi : i<L) (hs : ∀ j,j<L→q j=q (L-1-j)) (hc : carry q L=0) : nextColumns q L i+10*(carry q (i+1)+carry q (L-i))=2*q i+carry q i+carry q (L-1-i)";
  same("Foundation.nongrowing_equation",H.signature(F.foundation,"next_column_no_overflow").type,nextNGType);
  same("Foundation.growing_equation",H.signature(F.foundation,"next_column_overflow_interior").type,"(q : Nat → Nat) (L i : Nat) (hi0 : 0<i) (hi : i<L) (hs : ∀ j,j<L→q j=q (L-1-j)) (hc : carry q L=1) : nextColumns q L i+10*(carry q (i+1)+carry q (L-i+1))=q i+q(i-1)+carry q i+carry q (L-i)");
  has("Foundation.carry_definition",F.foundation,"| i + 1 => (q i + carry q i) / 10");
  has("Foundation.back_definition",F.foundation,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
  has("Foundation.next_definition",F.foundation,"if carry q L = 0 then columnSum (output q) L i\n  else columnSum (extended q L) (L + 1) i");
  const roomProof={
    premises:["0<i","i+2<N"],
    consequences:["i-1<N","i<N","i+1<N","i+2<N","i+3<=N","i+2<N+1"],
    previous_equalities:["i-1+1=i","(i+1)-1=i","(i+2)-1=i+1"],
    reason:"For natural i>0 write i=u+1; i+2<N gives N=i+3+v for some v>=0. Each listed inequality and subtraction identity follows by these substitutions.",
    boundary_map:"The given map is defined for every r<N+1 and is passed unchanged to zero-ray14."
  };
  const rayAuditExamples=auditExamples(F.rayAudit);eq("reused_ray.audit_count",rayAuditExamples.length,1);
  same("reused_ray.audit_complete_type",H.signature(rayAuditExamples[0],"",true).type,raySig.type);
  ck("no_actual_time_or_palindrome_premise",!bs.some(x=>/Canonical|Palindrome|orbit|actual196/.test(x.type)));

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

  function inverseChain(FValue,lows,backs){
    const out=[];
    for(const B of inverseNG(lows[3],backs[3],[FValue]))
    for(const C of inverseNG(lows[2],backs[2],[B.q]))
    for(const J of inverseNG(lows[1],backs[1],[C.q]))
    for(const K of inverseNG(lows[0],backs[0],[J.q]))
      out.push({F:FValue,K,J,C,B});
    return out;
  }
  function chainProjection(x){return [x.F,x.K.q,x.J.q,x.C.q,x.B.q,...["K","J","C","B"].map(n=>x[n].nextLow),...["K","J","C","B"].map(n=>x[n].afterBack)];}
  const currentNG=inverseChain(4,[1,0,1,0],[0,1,1,0]);
  eq("current.complete_NG_profile",uniqArrays(currentNG.map(chainProjection)),[[4,7,15,10,2,0,1,1,0,0,0,1,0]]);
  ck("current.NG_nonempty",currentNG.length>0);
  const currentM=[];
  for(const previous of [4,13])for(const previousLow of [0,1])for(const previousBack of [0,1]){
    const previousParts=segments(previousLow,previousBack).filter(p=>p.lo<=previous&&previous<=p.hi);
    for(const pp of previousParts){
      eq("M.previous_low."+previous+"."+previousLow+"."+previousBack+"."+pp.afterBack,pp.nextLow,previous===4?0:1);
      eq("M.previous_back."+previous+"."+previousLow+"."+previousBack+"."+pp.afterBack,previousBack,previous===4?0:1);
      const cs=inverseAffine(segments(pp.nextLow,pp.afterBack),1,p=>previous+pp.nextLow+pp.afterBack-10*(p.nextLow+previousBack),[7]);
      for(const m of cs){
        const row={previous,previousLow,previousBack,previousAfterBack:pp.afterBack,...m};
        eq("M.current_matched."+currentM.length,[row.q,row.nextLow],[3+9*row.back,row.back]);
        eq("M.current_actual_back_join."+currentM.length,row.back,pp.afterBack);
        currentM.push(row);
      }
    }
  }
  eq("M.both_previous_phases",uniqArrays(currentM.map(p=>[p.previous])),[[4],[13]]);
  eq("M.both_current_phases",uniqArrays(currentM.map(p=>[p.q,p.back,p.nextLow])),[[3,0,0],[12,1,1]]);
  const nextNG=[...inverseChain(2,[0,1,1,0],[0,0,1,0]),...inverseChain(4,[0,1,1,0],[0,0,1,0])];
  eq("next.complete_NG_profiles",uniqArrays(nextNG.map(chainProjection)),[
    [2,2,4,10,1,0,0,1,0,0,1,0,0],
    [4,2,4,10,2,0,0,1,0,0,1,1,0]
  ]);
  const growthAttempts=[],nextMatched=[];
  for(const n of nextNG)for(const m of currentM){
    ck("bound10.at_next."+growthAttempts.length,n.K.q+m.back<=13,{Knext:n.K.q,currentMBack:m.back,bound:13});
    const candidates=inverseAffine(segments(m.nextLow,m.afterBack),1,p=>m.q+m.nextLow+m.afterBack-10*(p.nextLow+m.back),[n.K.q]);
    const attempt={Fnext:n.F,previousM:m.previous,currentM:m.q,currentMBack:m.back,currentMAfterBack:m.afterBack,candidates};
    growthAttempts.push(attempt);
    if(m.q===3)eq("growth.current_M3_no_next."+growthAttempts.length,candidates.length,0);
    for(const p of candidates){
      const row={Fnext:n.F,Bnext:n.B.q,Knext:n.K.q,Jnext:n.J.q,Cnext:n.C.q,Mprevious:m.previous,Mcurrent:m.q,currentMBack:m.back,Mnext:p.q,MnextLow:p.low,MnextBack:p.back,MLowAfter:p.nextLow,MBackAfter:p.afterBack,KLowAfter:n.K.nextLow,KBackAfter:n.K.afterBack,previousLow:m.previousLow};
      eq("growth.actual_M_reflected_join."+nextMatched.length,p.back,m.afterBack);
      eq("growth.actual_M_lower_join."+nextMatched.length,p.low,m.nextLow);
      eq("growth.next_exact."+nextMatched.length,
        [row.Mcurrent,row.Mnext,row.Knext,row.Jnext,row.Cnext,row.MnextLow,row.MnextBack,row.MLowAfter,row.MBackAfter,row.KBackAfter],
        [12,9,2,4,10,1,0,1,0,0]);
      eq("growth.B_F_next_correlation."+nextMatched.length,[row.Bnext,row.Fnext],row.Fnext===2?[1,2]:[2,4]);
      nextMatched.push(row);
    }
  }
  ck("growth.next_nonempty",nextMatched.length>0);
  eq("growth.previous_M_alternatives_retained",uniqArrays(nextMatched.map(p=>[p.Mprevious])),[[4],[13]]);
  eq("growth.Fnext_alternatives_retained",uniqArrays(nextMatched.map(p=>[p.Fnext])),[[2],[4]]);
  eq("growth.no_hidden_previous_low_choice",uniqArrays(nextMatched.map(p=>[p.previousLow])),[[0],[1]]);
  const lastMIntervals=segments(1,0).map(p=>capAffine(p,1,10-10*p.nextLow,0,9)).filter(Boolean);
  eq("last.growing_M_interval",lastMIntervals.map(p=>[p.lo,p.hi,p.nextLow,p.afterBack,p.valueMin,p.valueMax]),[[9,9,1,0,9,9]]);
  const lastKIntervals=segments(0,0).filter(p=>p.lo<=9&&9<=p.hi);
  eq("last.K_current_and_ports",lastKIntervals.map(p=>[9,p.nextLow,p.afterBack]),[[9,0,0]]);
  const finalFrame={cursor:"i+2",M:9,K:9,M_incoming_low:1,M_reflected:0,K_reflected:0,room:"i+2<N supplied as hRoom",M_width:"N",K_width:"N+1",growing_map:"same hMK for every r<N+1"};
  eq("last.lower_M_is_actual_previous_output",uniqArrays(nextMatched.map(p=>[p.MLowAfter])),[[1]]);
  eq("last.back_M_is_actual_previous_output",uniqArrays(nextMatched.map(p=>[p.MBackAfter])),[[0]]);
  eq("last.back_K_is_actual_previous_output",uniqArrays(nextMatched.map(p=>[p.KBackAfter])),[[0]]);
  const findingsText=[
    "This review covers exactly the new full30 public theorem and its complete applied imported audit; it does not review or assert an actual24 attachment.",
    "All30 explicit callers are preserved. The M-to-K map includes the boundary r<N+1, and strict room i+2<N is a public generic premise.",
    "The four private helper bodies are literal copies of previously reviewed Foundation-derived helpers. Their low, reflected and growing/nongrowing equations are checked against the exact Foundation source.",
    "The current K/J/C/B coefficients are uniquely7/15/10/2, with outgoing lower0/1/1/0 and reflected0/0/1/0. The independent calculation uses complete integer quotient intervals.",
    "Both supplied Mprevious4/13 alternatives yield actual Mcurrent3 or12, with Mcurrent=3+9*backM and outgoing lowM=backM. No alternate M witness or growth clock is substituted.",
    "The reused bound10 is correctly instantiated at the same cursor/base3 and has a valid i+1<N obligation. Its bound is consistent with both retained previous-M branches.",
    "The next F2/4 alternatives give exact K/J/C=2/4/10 and B=1/2, with all actual outgoing carry fields retained.",
    "Cross-column reflected carries are joined exactly: the current M outgoing reflected carry is the next M incoming reflected carry. No independent free port is substituted at that join.",
    "The exact growing M balance eliminates current M3 and forces Mcurrent12, Mnext9, incoming Mnext low1/back0, and outgoing M lower1/back0.",
    "Both previous-M4/13 and both next-F2/4 alternatives remain in the consistent local records. The proof does not silently select one of these modes.",
    "At i+2 the reflected K carry0 bounds K by9. The growing M balance with previous M9 and incoming low1/back0 then forces M=K9.",
    "The final frame is the zero-ray frame lowM1/backM0/backK0. The admitted one-ray frame is not substituted.",
    "Strict room is forwarded literally as hAfterRoom:=hRoom. It is not inferred from the growing carry1, which would not exclude the boundary in this zero phase.",
    "All13 next/final change statements explicitly normalize every carry and reflected atom to i+2 or i+3. Predecessor subtraction rewrites and all room obligations are checked.",
    "The final public14 zero-ray application supplies every exact argument, uses the SAME M/K/N and the complete boundary-inclusive hMK, and receives the derived actual carry fields.",
    "The zero-ray dependency ad3d is source-reviewed and remains pending in frozen native177; this review does not promote it to admitted or kernel-verified status.",
    "The arithmetic check is a new bounded interval derivation for this theorem. It does not run the author's builder/checker, an old review suite, any graph/census producer, or a width/word search.",
    "The full source, audit, complete input and checker were saved remotely before execution. Two fresh deterministic report runs and whole-file publication are required separately; no Lean/native/host/ref action is performed."
  ];
  findingsText.forEach((text,i)=>findings.push({id:"finding."+String(i+1).padStart(2,"0"),status:"PASS",text}));
  return {
    schema:"p196-independent-one-four-four-zero-phase-full30-review-v1",
    status:"PASS_SOURCE_ONLY_UNCOMPILED",
    check_count:checks.length,finding_count:findings.length,counts:{checks:checks.length,findings:findings.length},
    inputs:pins,current:{source:pins.source,audit:pins.audit,arity:30},
    complete_endpoints:[endpoint],complete_applications:applications,private_local_calls:localCalls,
    explicit_index_normalizations:actualChanges,room_obligations:roomProof,
    independent_interval_derivation:{
      method:"Complete integer carry quotient intervals and exact affine inversion; no old producer or word search.",
      all_column_partitions:partition,current_NG:currentNG,current_M:currentM,next_NG:nextNG,
      exact_growing_attempts:growthAttempts,next_M_correlations:nextMatched,
      final_M_intervals:lastMIntervals,final_K_intervals:lastKIntervals,zero_ray_frame:finalFrame
    },
    reused_authorities:I.reused_authorities,reviewer_correction_history:I.reviewer_history||[],
    checks,findings,
    performed:{independent_source_API_math:true,author_builder:0,author_checker:0,old_review_suite:0,DATA_producer:0,graph_or_word_search:0,Lean_elaboration:0,native:0,host:0,provider_original:0,activation:0,refs:0},
    qualification:"Source/API/math review only. The zero-ray provider remains source-reviewed pending native177, not admitted. No actual24 consequence or native success is inferred."
  };
}
