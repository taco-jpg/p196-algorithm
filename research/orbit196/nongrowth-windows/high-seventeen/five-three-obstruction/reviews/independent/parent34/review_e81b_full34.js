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

function reviewHighSeventeenFourteenSmallThirteenth(I){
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

  function seq(s,n){const out=[];for(let i=0;i<n-1;i++){const p=X.split(s,"∧");out.push(X.strip(p[0]));s=p[1];}out.push(X.strip(s));return out;}
  function peelLets(s){const lets=[];s=s.trim();while(s.startsWith("let ")){const end=s.indexOf("\n");if(end<0)throw Error("Unterminated let");lets.push(s.slice(0,end).trim());s=s.slice(end+1).trim();}return{lets,rest:s};}
  function implications(s,n){const guards=[];for(let i=0;i<n;i++){const z=X.split(s,"→");guards.push(X.strip(z[0]));s=z[1];}return{guards,result:X.strip(s)};}
  function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
  function span(s,a,b){const x=s.indexOf(a),y=s.indexOf(b,x);if(x<0||y<x)throw Error("Missing span");return s.slice(x,y);}
  function specialized(s,i){s=X.subst(s,{i:String(i)});for(let j=0;j<3;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,op,b)=>String(op==="+"?Number(a)+Number(b):Math.max(Number(a)-Number(b),0)));return s;}

  ck("input.schema",I.schema==="p196-independent-e81b-full34-input-v1");
  ck("input.source_only",I.status==="SOURCE_ONLY_UNCOMPILED");
  for(const [role,v]of Object.entries(I.files)){
    F[role]=v.raw;const p=U.pin(v.raw);
    for(const k of["bytes","sha256","git_blob"])eq("file."+role+"."+k,p[k],v[k]);
  }
  const name="high_seventeen_fourteen_thirteenth_not_two_three",
    oldName="high_seventeen_nine_thirteenth_small",
    module="P196.Direct196Nongrowth.HighSeventeenFourteenSmallThirteenth",
    src=F.targetSource,audit=F.targetAudit,old=F.old33Source,
    sig=H.signature(src,name),oldSig=H.signature(old,oldName),
    expected=[
      ...["m","k","j","c","b","f"].map(n=>[n,"Nat → Nat"]),["N","Nat"],["i","Nat"],
      ["hm","Admissible N m"],["hk","Admissible (N+1) k"],["hj","Admissible (N+1) j"],["hc","Admissible (N+1) c"],["hb","Admissible (N+1) b"],
      ["hi","0<i"],["hRoom","i+2<N"],["hMG","carry m N=1"],["hKNG","carry k (N+1)=0"],["hJNG","carry j (N+1)=0"],["hCNG","carry c (N+1)=0"],["hBNG","carry b (N+1)=0"],
      ["hMK","∀ r, r<N → nextColumns m N r=k r"],["hKJ","∀ r, r<N+1 → nextColumns k (N+1) r=j r"],["hJC","∀ r, r<N+1 → nextColumns j (N+1) r=c r"],["hCB","∀ r, r<N+1 → nextColumns c (N+1) r=b r"],["hBF","∀ r, r<N+1 → nextColumns b (N+1) r=f r"],
      ["hMPrev","m (i-1)=6 ∨ m (i-1)=15"],["hLow","carry k i=0 ∧ carry j i=1 ∧ carry c i=0 ∧ carry b i=1"],
      ["hBack","backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=0 ∧ backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=1"],
      ["hF","f i=0"],["hNext","f (i+1)=9 ∨ f (i+1)=18"],["hThird","f (i+2)=0 ∨ f (i+2)=1 ∨ f (i+2)=9"],
      ["hRoomNext","i+3<N"],["hRoomAfter","i+4<N"],["hRoomFar","i+5<N"]
    ];
  const bs=H.binders(sig.header,name),obs=H.binders(oldSig.header,oldName);
  eq("public.count",publics(src),[name]);eq("public.arity",bs.length,34);eq("public.argument_names",bs.map(b=>b.name),expected.map(b=>b[0]));
  bs.forEach((b,i)=>same("public.binder."+b.name,b.type,expected[i][1]));
  eq("parent.arity",obs.length,33);eq("parent.names_retained",bs.slice(0,33).map(b=>b.name),obs.map(b=>b.name));
  obs.forEach((b,i)=>eq("parent.literal_binder."+b.name,bs[i].type,b.type));
  const results=X.split(sig.result,"∧");
  eq("parent.whole_literal_result",X.strip(results[0]),X.strip(oldSig.result));
  const newResult="f (i+2)=9 → f (i+3)=14 → f (i+4)≠2 ∧ f (i+4)≠3";
  same("public.new_consequence",results[1],newResult);
  const publicImplication=implications(results[1],2);
  eq("public.guards",publicImplication.guards.map(norm),["f(i+2)=9","f(i+3)=14"]);
  eq("public.no_new_canonical_or_width_claim",/Canonical|Palindrome|iterPairs/.test(sig.header),false);
  eq("source.direct_imports",imports(src),["P196.Direct196Nongrowth.HighSeventeenNineThirteenthSmall","P196.Direct196Nongrowth.OlderHighAdjacentBounds"]);
  eq("source.no_private_helpers",privates(src),[]);
  for(const[role,t]of[["source",src],["audit",audit]]){
    for(const line of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000","open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"])has(role+".scope."+line,t,line);
    ck(role+".no_proof_bypass",!/\b(sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(t));
  }
  const meta=JSON.parse(F.targetMetadata),ometa=JSON.parse(F.old33Metadata);
  eq("metadata.module",meta.module,module);eq("metadata.endpoint_count",meta.endpoints.length,1);
  eq("metadata.names",meta.endpoints[0].arguments,expected.map(b=>b[0]));eq("metadata.arity",meta.endpoints[0].arity,34);
  same("metadata.complete_type",meta.endpoints[0].complete_type,"∀ "+sig.binders.trim()+", "+sig.result);
  for(const[role,pin]of[["source",U.pin(src)],["audit",U.pin(audit)],["parent",U.pin(old)],["bounds",U.pin(F.boundsSource)]])for(const k of["bytes","sha256","git_blob"])eq("metadata."+role+"."+k,meta[role][k],pin[k]);
  same("parent.metadata_complete_type",ometa.endpoints[0].complete_type,"∀ "+oldSig.binders.trim()+", "+oldSig.result);
  const examples=auditExamples(audit);eq("audit.example_count",examples.length,1);
  const asig=H.signature(examples[0],"",true),abs=H.binders(asig.header,"example");
  eq("audit.arity",abs.length,34);eq("audit.all_binders",abs,bs);eq("audit.literal_result",asig.result,sig.result);
  eq("audit.direct_import",imports(audit),[module]);
  same("audit.complete_application",examples[0].slice(asig.header.length),":= by exact "+module+"."+name+" "+bs.map(b=>b.name).join(" "));
  eq("audit.axiom_suffix",(audit.match(/^#print axioms .+$/gm)||[]),["#print axioms "+module+"."+name]);
  eq("source.axiom_suffix",(src.match(/^#print axioms .+$/gm)||[]),["#print axioms "+name]);
  const oldAuditSig=H.signature(auditExamples(F.old33Audit)[0],"",true);
  eq("parent.audit_complete_result",oldAuditSig.result,oldSig.result);
  const pb=body(src,name),applications=[],projections=[],normalizations=[];
  applications.push(application("parent.call",pb,"HighSeventeenNineThirteenthSmall."+oldName,oldSig,obs.map(b=>b.name)));
  has("proof.retains_whole_parent",pb,"refine ⟨hOld,?_⟩");
  has("proof.new_guard_introduction",pb,"intro hNine hFourteen");
  const kChoiceSchema=X.project(oldSig.result,[1,2]),kChoice=implications(kChoiceSchema,3);
  same("projection.Kchoice_guard1",kChoice.guards[0],"f (i+2)=9");
  same("projection.Kchoice_guard2",kChoice.guards[1],"f (i+3)=14 ∨ f (i+3)=15");
  const future="f (i+4)=2 ∨ f (i+4)=3 ∨ f (i+4)=4 ∨ f (i+4)=11 ∨ f (i+4)=12 ∨ f (i+4)=13";
  same("projection.Kchoice_guard3",kChoice.guards[2],future);
  const kChoiceBranches=X.split(kChoice.result,"∨");
  same("projection.Kchoice_small",kChoiceBranches[0],"k (i+2)=10");
  const largeFourteenConflict=X.project(kChoiceBranches[1],[2,1]);
  same("projection.Kchoice_large_value",largeFourteenConflict,"f (i+3)=15");
  projections.push({expression:"hOld.1.2",type:kChoiceSchema},{expression:"hLarge.2.1",type:largeFourteenConflict});
  has("proof.Kchoice_exact_call",pb,"hOld.1.2 hNine (Or.inl hFourteen) hFuture");
  has("proof.Kchoice_complete_split",pb,"rcases hRows with hSmall | hLarge");
  has("proof.future_small_constructors",pb,"exact Or.inl hTwo");
  has("proof.future_three_constructor",pb,"exact Or.inr (Or.inl hThree)");

  const rowSchema=X.project(oldSig.result,[2]),rows=implications(rowSchema,5),rowFields=seq(rows.result,4);
  same("projection.rows_guard1",rows.guards[0],"f (i+2)=9");
  same("projection.rows_guard2",rows.guards[1],"f (i+3)=14 ∨ f (i+3)=15");
  same("projection.rows_guard3",rows.guards[2],"f (i+3)=14 → "+future);
  same("projection.rows_guard4",rows.guards[3],"f (i+3)=15 → f (i+4)=2 ∨ f (i+4)=3 ∨ f (i+4)=11 ∨ f (i+4)=12");
  same("projection.rows_guard5",rows.guards[4],"k (i+2)=10");
  same("projection.Mlow",rowFields[0],"carry m (i+5)=backCarry m N (i+4)");
  same("projection.Mformula",rowFields[1],"m (i+4)+5=k (i+4)+9*backCarry m N (i+4)");
  has("proof.row_exact_call",pb,"hOld.2 hNine (Or.inl hFourteen) hFourteenFuture hFifteenFuture hKTen");
  has("proof.row_exact_unpack",pb,"obtain ⟨_hMLow,hMFormula,_hMNine,hRows⟩");
  const rowBranches=X.split(rowFields[3],"∨"),fourteen=seq(rowBranches[0],3),fifteen=seq(rowBranches[1],3);
  same("projection.rows14_value",fourteen[0],"f (i+3)=14");same("projection.rows15_value",fifteen[0],"f (i+3)=15");
  same("projection.rows14_lows",fourteen[1],"carry k (i+5)=0 ∧ carry j (i+5)=1 ∧ carry c (i+5)=0 ∧ carry b (i+5)=1");
  const case14=[];let rem=fourteen[2];for(let i=0;i<3;i++){const p=X.split(rem,"∨");case14.push(X.strip(p[0]));rem=p[1];}case14.push(X.strip(rem));
  eq("projection.rows14_count",case14.length,4);
  const caseFields=case14.map((r,i)=>seq(r,[8,9,9,8][i]));
  const expectedF=["f (i+4)=2+backCarry b (N+1) (i+5)","f (i+4)=4","f (i+4)=11","f (i+4)=12+backCarry b (N+1) (i+5)"];
  caseFields.forEach((fs,i)=>same("projection.row14_"+i+"_F",fs[4],expectedF[i]));
  const needed="k (i+4)=5 ∧ carry k (i+5)=0 ∧ carry j (i+5)=1 ∧ backCarry k (N+1) (i+5)=1 ∧ backCarry j (N+1) (i+5)=1 ∧ backCarry c (N+1) (i+5)=1";
  const neededSource=/have hNeeded\s*:\s*([\s\S]*?)\s*:= by/.exec(pb)[1];
  same("proof.needed_type",neededSource,needed);
  has("proof.all_four_cases",pb,"rcases hCases with hA | hB | hC | hD <;> omega");
  has("proof.fifteen_case_value",pb,"have hWrong := hFifteenRows.1");
  projections.push({expression:"hOld.2",type:rowSchema},{expression:"hMFormula",type:rowFields[1]},{expression:"hRows",type:rowFields[3]});
  const growthName="growing_next_bound_of_matched_previous",ngName="three_nongrowing_outputs_from_small_high_pair",
    growthSig=H.signature(F.boundsSource,growthName),ngSig=H.signature(F.boundsSource,ngName);
  eq("bounds.module_import",imports(F.boundsSource),["P196.Foundations.LychrelDigitSums"]);
  eq("bounds.growing_arity",H.binders(growthSig.header,growthName).length,10);
  eq("bounds.NG_arity",H.binders(ngSig.header,ngName).length,21);
  applications.push(application("bounds.growing_call",pb,"OlderHighAdjacentBounds."+growthName,growthSig,["m","k","N","(i+4)","0","hm","hMG","(hMK (i+5) hRoomFar)","hRoomFar","hMatched"]));
  const growingExpected="k (i+5)+backCarry m N (i+4)≤0+10";
  has("proof.growing_normalization",pb,"change "+growingExpected+" at hKBound");
  const growthRaw=X.subst(growthSig.result,{x:"m",w:"k",N:"N",i:"(i+4)",B:"0"});
  same("bounds.growing_specialized_raw",growthRaw,"k ((i+4)+1)+backCarry m N (i+4)≤0+10");
  normalizations.push({id:"growing_bound",from:growthRaw,to:growingExpected,reason:"Nat addition by literal successors: (i+4)+1=i+5; explicit change"});
  const needPaths=[[2,1],[2,2,1],[2,2,2,1],[2,2,2,2,1],[2,2,2,2,2]];
  const needTypes=["carry k (i+5)=0","carry j (i+5)=1","backCarry k (N+1) (i+5)=1","backCarry j (N+1) (i+5)=1","backCarry c (N+1) (i+5)=1"];
  needPaths.forEach((p,i)=>{same("projection.needed_"+p.join("."),X.project(needed,p),needTypes[i]);projections.push({expression:"hNeeded."+p.join("."),type:X.project(needed,p)});});
  applications.push(application("bounds.NG_call",pb,"OlderHighAdjacentBounds."+ngName,ngSig,["k","j","c","b","(N+1)","(i+5)","hk","hj","hc","hKNG","hJNG","hCNG","(hKJ (i+5) (by omega))","(hJC (i+5) (by omega))","(hCB (i+5) (by omega))","(by omega)","(by omega)","hNeeded.2.1","hNeeded.2.2.1","hNeeded.2.2.2.1","hNeeded.2.2.2.2.1"]));
  const ngMap={w:"k",v:"j",s:"c",m:"b",N:"(N+1)",i:"(i+5)"},ngReturn=X.subst(ngSig.result,ngMap);
  same("bounds.NG_specialized_return",ngReturn,"(k (i+5)=9 ∨ k (i+5)=14) ∧ j (i+5)=9 ∧ c (i+5)=0 ∧ b (i+5)≤2");
  const cZero=X.project(ngReturn,[2,2,1]);same("projection.NG_C_zero",cZero,"c (i+5)=0");
  has("proof.C_zero_projection",pb,"have hCZero : c (i+5)=0 := hNext.2.2.1");
  const ngbs=H.binders(ngSig.header,ngName),specializedNg=ngbs.map(b=>({name:b.name,type:X.subst(b.type,ngMap)}));
  same("bounds.NG_width",specializedNg.find(b=>b.name==="hi").type,"(i+5)<(N+1)");
  same("bounds.NG_smallness",specializedNg.find(b=>b.name==="hWBound").type,"k (i+5)≤14");
  ["hWLow","hVLow","hWBack","hVBack"].forEach((n,j)=>same("bounds.NG_port_"+n,specializedNg.find(b=>b.name===n).type,needTypes[j]));
  projections.push({expression:"hNext.2.2.1",type:cZero});
  const backSig=H.signature(F.foundation,"back_column_equation");
  applications.push(application("foundation.back_equation",pb,"back_column_equation",backSig,["c","(N+1)","(i+5)","hc.2.2.2.1","(by omega)"]));
  const beRaw=X.subst(backSig.result,{q:"c",L:"(N+1)",i:"(i+5)"});
  same("foundation.back_equation_specialized",beRaw,"backOutput c (N+1) (i+5)+10*backCarry c (N+1) (i+5)=c (i+5)+backCarry c (N+1) ((i+5)+1)");
  const backEq="backOutput c (N+1) (i+5)+10*backCarry c (N+1) (i+5)=c (i+5)+backCarry c (N+1) (i+6)";
  const changeEq=/change (backOutput[\s\S]*?) at hEquation/.exec(pb)[1];
  same("foundation.back_equation_explicit_change",changeEq,backEq);
  normalizations.push({id:"back_column",from:beRaw,to:backEq,reason:"(i+5)+1=i+6 definitionally; explicit change"});
  const adm=H.block(F.foundation,"Admissible").split("\n\n/--")[0],admResult=adm.slice(adm.indexOf(":=")+2).trim();
  same("foundation.admissibility_bound_projection",X.project(admResult,[2,2,1]),"∀ i, i < L → q i ≤ 18");
  same("foundation.admissibility_symmetry_projection",X.project(admResult,[2,2,2,1]),"∀ i, i < L → q i=q (L-1-i)");
  same("foundation.carry_bound_signature",H.signature(F.foundation,"carry_bounded").result,"∀ i, i≤L → carry q i≤1");
  eq("foundation.carry_bound_exact_args",argsAt(pb,"carry_bounded",5).map(norm),["c","(N+1)","hc.2.2.1","((N+1)-(i+6))","(Nat.sub_le _ _)"].map(norm));
  same("foundation.backCarry_def",H.block(F.foundation,"backCarry").split("\n\n/--")[0],"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
  has("proof.next_reflected_bit",pb,"have hNextBack : backCarry c (N+1) (i+6)≤1");
  has("proof.complete_not_two",pb,"exact hBadImpossible (Or.inl hTwo)");
  has("proof.complete_not_three",pb,"exact hBadImpossible (Or.inr hThree)");
  const old1083=JSON.parse(F.earlier1083Report);
  ck("history.1083_explicitly_excluded_parent_proof",old1083.scope.parent34_scope==="AUTHOR_ONLY_IN_HELD_SCOPE");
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

  
  const atoms=[];
  for(const row of["m","k","j","c","b","f"]){
    const width=row==="m"?"N":"(N+1)";
    for(let off=0;off<=6;off++){
      const idx=off===0?"i":"(i+"+off+")",tag=row.toUpperCase()+off;
      atoms.push({term:row+" "+idx,name:tag},{term:"carry "+row+" "+idx,name:"L"+tag},
        {term:"backCarry "+row+" "+width+" "+idx,name:"B"+tag},
        {term:"backOutput "+row+" "+width+" "+idx,name:"O"+tag});
    }
  }
  function abstractPoint(raw){let s=raw.replace(/\s+/g,"");for(const a of atoms.slice().sort((a,b)=>b.term.replace(/\s+/g,"").length-a.term.replace(/\s+/g,"").length))s=s.split(a.term.replace(/\s+/g,"")).join(a.name);return s;}
  const mathematicalImplications=[];
  function proveImplication(id,positive,target,negative=[]){
    const expressions=[...positive,target,...negative].map(abstractPoint);
    const vars=[...new Set(expressions.flatMap(s=>s.match(/[A-Za-z_][A-Za-z0-9_]*/g)||[]))].sort();
    const hyps=positive.map(s=>formula(abstractPoint(s),vars)),negs=negative.map(s=>formula(abstractPoint(s),vars)),goal=formula(abstractPoint(target),vars);
    let clauses=[[]];for(const h of hyps)clauses=dnfJoin(clauses,asDNF(h,true));for(const h of negs)clauses=dnfJoin(clauses,asDNF(h,false));clauses=dnfJoin(clauses,asDNF(goal,false));
    const naturals=vars.map((v,i)=>{const p=constantPoly(vars,0);p[i]=1n;return p;}),runs=[];
    for(let ci=0;ci<clauses.length;ci++){
      const raw=[...naturals,...clauses[ci]],proof=proveInfeasible(raw,vars);
      ck("math."+id+"."+ci,proof.proved,{counterexample_clause:ci,contradiction:proof.contradiction,steps:proof.steps.length});
      runs.push({counterexample_clause:ci,initial:canonicalPolys(raw).map(p=>showPoly(p,vars)),...proof});
    }
    mathematicalImplications.push({id,positive,negative,target,variables:vars,runs});
  }
  const bad="f (i+4)=2 ∨ f (i+4)=3";
  proveImplication("bad_values_imply_forward_domain",[bad],future);
  proveImplication("fourteen_excludes_large_K_branch",["f (i+3)=14",largeFourteenConflict],"0=1");
  proveImplication("fourteen_excludes_fifteen_guard",["f (i+3)=14","f (i+3)=15"],"0=1");
  proveImplication("all_parent_rows_force_needed",["f (i+3)=14",bad,rowFields[3]],needed);
  proveImplication("matched_previous_zero_base",[rowFields[1],needed],"m (i+4)≤0+9*backCarry m N (i+4)");
  proveImplication("growing_bound_supplies_NG_smallness",[growingExpected],"k (i+5)≤14");
  proveImplication("strict_room_supplies_growing_map",["i+5<N"],"(i+4)+1<N");
  proveImplication("strict_room_supplies_all_NG_maps",["i+5<N"],"i+5<N+1");
  proveImplication("strict_room_supplies_back_equation",["i+5<N"],"i+5<N+1");
  proveImplication("next_reflected_index_within_width",["i+5<N"],"i+6≤N+1");
  proveImplication("final_reflected_contradiction",[cZero,needTypes[4],backEq,"backCarry c (N+1) (i+6)≤1"],"0=1");
  const cZeroNegative={C5:0,BC5:0,BC6:0,OC5:0},noBitNegative={C5:0,BC5:1,BC6:10,OC5:0};
  function evalPoly(p,vars,values){return p.slice(0,-1).reduce((s,c,i)=>s+c*BigInt(values[vars[i]]||0),p[p.length-1]);}
  function truth(p,vars,values){if(p.op==="∧")return truth(p.left,vars,values)&&truth(p.right,vars,values);if(p.op==="∨")return truth(p.left,vars,values)||truth(p.right,vars,values);const a=evalPoly(p.left,vars,values),b=evalPoly(p.right,vars,values);return p.op==="="?a===b:p.op==="≤"?a<=b:a<b;}
  const negVars=["C5","BC5","BC6","OC5"],eqFormula=formula(abstractPoint(backEq),negVars);
  ck("negative_control.reflected_one_is_needed",truth(eqFormula,negVars,cZeroNegative)&&cZeroNegative.BC6<=1&&cZeroNegative.C5===0);
  ck("negative_control.next_bit_bound_is_needed",truth(eqFormula,negVars,noBitNegative)&&noBitNegative.C5===0&&noBitNegative.BC5===1&&noBitNegative.BC6>1);
  const sourceFacts=[
    ["whole_parent_return","All33 inherited callers and the entire exact return are retained; only i+5<N is added."],
    ["full_type_audit","The full34 source signature, metadata and imported example agree, including all34 explicit application arguments and the axiom-print suffix."],
    ["same_rows","The proof uses the same m/k/j/c/b/f, width N and index i; it introduces no canonical-history witness or future-prefix assumption."],
    ["parent_row_selection","Under F(i+2)=9 and F(i+3)=14, the retained alternate K branch would force F(i+3)=15, so the exact K10 parent consequence applies."],
    ["fourteen_port_selection","Complete retained parent rows under F(i+4)=2 or3 force K(i+4)=5, next low K/J=0/1 and next reflected K/J/C=1/1/1."],
    ["no_missing_B_bound","The excluded K6 final row has F=12+Nat carry, so nonnegativity alone removes it; this proof does not require the additional B-bit premise needed by the different later35 repair."],
    ["matched_bound","The actual inherited M balance m+5=K+9*backM and K5 give the zero-base matched bound. The exact public10 call gives Knext+backM<=10."],
    ["three_NG_call","Every one of the public21 arguments is supplied. Its W<=14 premise follows from the stronger Knext bound; its low/back ports are exact projections."],
    ["strict_room","The sole new i+5<N room provides the growing next map and every needed interior NG/back-column equation. No hidden boundary extension is used."],
    ["final_contradiction","The public21 result gives Cnext=0 while the retained reflected C carry is1. The exact Foundation back equation plus next carry<=1 yields the contradiction."],
    ["index_normalization","Both specialized source equations use explicit change statements to normalize literal successor indices before omega; their definitional identities are checked."],
    ["universal_arithmetic","Independent integer-linear implication checking exhausts complete Boolean counterexample clauses over arbitrary nonnegative variables, with exact integer rounding; it does not sample widths or replay a census."],
    ["dependency_qualification","Root69 prior source review is reused by exact5ece source. The held old33 provider has author607+16; no separate independent33 receipt is claimed by this report."],
    ["earlier_scope_preserved","Earlier1083 explicitly left e81b proof author-only. This new receipt closes the new34 proof scope separately and does not rewrite any earlier report."],
    ["source_only","No Lean elaboration, kernel replay, native object, actual24 attachment, provider acquisition, controller activation or repository-ref mutation is performed or credited."],
    ["complete_reproduction","The checker and complete input are saved before execution; reports must be generated twice and compared in their entirety by the external execution receipt."]
  ];
  sourceFacts.forEach(([id,text])=>findings.push({id,status:"PASS",text}));
  return{
    schema:"p196-independent-e81b-full34-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    check_count:checks.length,finding_count:findings.length,
    counts:{public_endpoints:1,explicit_arguments:34,new_implications:mathematicalImplications.length,counterexample_clauses:mathematicalImplications.reduce((s,x)=>s+x.runs.length,0),supplier_applications:applications.length},
    selected:{source:U.pin(src),audit:U.pin(audit),metadata:U.pin(F.targetMetadata)},
    inputs:Object.fromEntries(Object.entries(F).map(([k,raw])=>[k,U.pin(raw)])),
    complete_endpoint:{name,binders:bs,result:sig.result,imported_example:examples[0]},
    complete_applications:applications,complete_projections:projections,index_normalizations:normalizations,
    mathematical_implications:mathematicalImplications,
    negative_controls:{removed_reflected_one:cZeroNegative,removed_next_bit_bound:noBitNegative},
    dependency_scope:I.reused_scopes,
    earlier_report_unchanged:U.pin(F.earlier1083Report),
    source_corrections:0,reviewer_history:[...I.reviewer_history,{"kind":"REVIEWER_ONLY_EXPECTED_CONJUNCTION_LENGTH","old_checker":{"bytes":39183,"sha256":"60eae8a0c602f3eb176319274f4fd81098205d84fcbee2fff53113d3b1906292","git_blob":"fe1ba02f6f61f2c861f552909aa72cd8be251b3a","created":true,"whole_readback":true},"failure":{"bytes":1059,"sha256":"9b4e4de0057991b49caa75ba221bc3f155b5ef62e0298ce69314715086ab2c36","git_blob":"dc84e1b950759a951b3317374c96a11ae44444dd","created":true,"whole_readback":true},"correction":"The fourth retained fourteen-family row has8 conjuncts; it does not contain the optional last B-back field. Use exact counts[8,9,9,8]. No source, audit, mathematical premise or goal changed."}],
    performed:{independent_checker:true,Lean:false,host:false,author_builder:false,author_checker:false,old_review_replay:false,graph_or_census:false,native:false,ref_mutation:false},
    checks,findings
  };
}
