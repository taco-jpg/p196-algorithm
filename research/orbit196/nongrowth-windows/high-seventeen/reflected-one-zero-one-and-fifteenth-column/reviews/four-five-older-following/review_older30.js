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

function reviewHighSeventeenOneFiveFourteenOlder30(I){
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

  ck("input.schema",I.schema==="p196-independent-one-five-fourteen-older30-input-v1");
  for(const[role,v]of Object.entries(I.files)){F[role]=v.raw;for(const k of["bytes","sha256","git_blob"])eq("file."+role+"."+k,U.pin(v.raw)[k],v[k]);}
  const name="high_seventeen_one_five_fourteen_refined",module="P196.Direct196Nongrowth.HighSeventeenOneFiveFourteenRefined",src=F.source,audit=F.audit;
  const expected=[...["m","k","j","c","b","f"].map(n=>[n,"Nat → Nat"]),["N","Nat"],["i","Nat"],
    ["hm","Admissible N m"],["hk","Admissible (N+1) k"],["hj","Admissible (N+1) j"],["hc","Admissible (N+1) c"],["hb","Admissible (N+1) b"],
    ["hi","0<i"],["hRoom","i+2<N"],["hMG","carry m N=1"],["hKNG","carry k (N+1)=0"],["hJNG","carry j (N+1)=0"],["hCNG","carry c (N+1)=0"],["hBNG","carry b (N+1)=0"],
    ["hMK","∀ r, r<N → nextColumns m N r=k r"],["hKJ","∀ r, r<N+1 → nextColumns k (N+1) r=j r"],["hJC","∀ r, r<N+1 → nextColumns j (N+1) r=c r"],["hCB","∀ r, r<N+1 → nextColumns c (N+1) r=b r"],["hBF","∀ r, r<N+1 → nextColumns b (N+1) r=f r"],
    ["hMPrev","m (i-1)=4 ∨ m (i-1)=13"],["hLow","carry k i=1 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=0"],
    ["hBack","backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=1 ∧ backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=0"],
    ["hF","f i=5 ∨ f i=14"],["hNextF","f (i+1)=2 ∨ f (i+1)=3 ∨ f (i+1)=11 ∨ f (i+1)=12"]];
  const result="(f i=5 → f (i+1)=2 ∨ f (i+1)=11 ∨ f (i+1)=12) ∧ (f i=14 → f (i+1)=2 ∨ f (i+1)=3)";
  const checked=typecheck("public",src,name,expected,result),sig=checked.sig,bs=checked.binders,meta=JSON.parse(F.metadata);
  eq("public.count",publics(src),[name]);eq("source.imports",imports(src),["P196.Direct196Nongrowth.OlderHighAdjacentBounds","P196.Direct196Nongrowth.ThreeNongrowingHighZeroZeroBound"]);
  eq("source.private_inventory",privates(src),["back_bit","growing_balance","nongrowing_balance","column_constraints"]);
  for(const n of privates(src))eq("helper.exact_copy_"+n,H.block(src,n),H.block(F.helperDonor,n));
  eq("metadata.names",meta.endpoints[0].arguments,bs.map(b=>b.name));eq("metadata.arity",meta.endpoints[0].arity,30);eq("metadata.header",meta.endpoints[0].header,sig.header);
  eq("metadata.result",meta.endpoints[0].return_type,sig.result);eq("metadata.module",meta.module,module);
  for(const[r,raw]of[["source",src],["audit",audit]])for(const k of["bytes","sha256","git_blob"])eq("metadata."+r+"."+k,meta[r][k],U.pin(raw)[k]);
  const examples=auditExamples(audit);eq("audit.count",examples.length,1);const asig=H.signature(examples[0],"",true);
  eq("audit.full_binders",H.binders(asig.header,"example"),bs);same("audit.full_result",asig.result,sig.result);
  same("audit.complete_application",examples[0].slice(asig.header.length),":= by exact "+module+"."+name+" "+bs.map(b=>b.name).join(" "));
  eq("audit.import",imports(audit),[module]);eq("audit.axioms",(audit.match(/^#print axioms .+$/gm)||[]),["#print axioms "+module+"."+name]);
  for(const[r,raw]of[["source",src],["audit",audit]]){has(r+".scope",raw,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");has(r+".autoimplicit",raw,"set_option autoImplicit false");ck(r+".no_bypass",!/\b(sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(raw));}
  ck("public.no_future_guard_or_ray",!/Palindrome|Canonical|Selected|ray|guard/i.test(sig.header));
  const pointPeer=JSON.parse(F.pointPeerReport);eq("point.peer_status",pointPeer.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("point.peer_count",pointPeer.check_count,273);
  eq("point.peer_exact_source",pointPeer.selected.source.git_blob,U.pin(F.pointSource).git_blob);eq("point.peer_exact_audit",pointPeer.selected.audit.git_blob,U.pin(F.pointAudit).git_blob);
  const pb=body(src,name),applications=[],normalizations=[],projections=[];
  const constr=psig(src,"column_constraints"),ng=psig(src,"nongrowing_balance"),grow=psig(src,"growing_balance");
  const primitiveFields=seq(constr.result,9);
  function atPoint(s,row,width,idx){return X.subst(s,{q:row,L:width,i:idx});}
  function indexNorm(s){return norm(s).replace(/\(\(i\+(\d+)\)\+(\d+)\)/g,(_,a,b)=>"(i+"+(Number(a)+Number(b))+")");}
  const constraintCalls=[
    ["hM","m","N","i","hm"],["hMPrevious","m","N","(i-1)","hm"],["hK","k","(N+1)","i","hk"],["hJ","j","(N+1)","i","hj"],["hC","c","(N+1)","i","hc"],["hB","b","(N+1)","i","hb"],
    ["hMNext","m","N","(i+1)","hm"],["hKNext","k","(N+1)","(i+1)","hk"],["hJNext","j","(N+1)","(i+1)","hj"],["hCNext","c","(N+1)","(i+1)","hc"],["hBNext","b","(N+1)","(i+1)","hb"],
    ["hBLast","b","(N+1)","(i+2)","hb"]
  ];
  for(const[label,q,L,i,adm]of constraintCalls){
    const sub=pb.slice(pb.indexOf("have "+label+" :="));
    applications.push(application("constraints."+label,sub,"column_constraints",constr,[q,L,i,adm,"(by omega)"]));
  }
  for(const[label,q,L,i,adm]of constraintCalls.filter(x=>x[0].endsWith("Next"))){
    const start=pb.indexOf("have "+label+" :="),end=pb.indexOf(" at "+label,start);
    const text=pb.slice(start,end),change=text.slice(text.indexOf("  change ")+9),raw=atPoint(constr.result,q,L,i);
    eq("normalized_constraints."+label,indexNorm(change),indexNorm(raw));
    normalizations.push({id:label,raw_specialization:raw,explicit_change:change,reason:"(i+1)+1=i+2 by numeral addition; every low/back atom is explicit."});
  }
  has("previous.index_equality",pb,"have hPred : i-1+1=i := by omega");has("previous.rewrite",pb,"rw [hPred] at hMPrevious");
  const currentBalances=[
    ["hMMap","growing_balance",grow,"m","N","i","hm",["hi","(by omega)","hMG"],"hMK","k"],
    ["hKMap","nongrowing_balance",ng,"k","(N+1)","i","hk",["(by omega)","hKNG"],"hKJ","j"],
    ["hJMap","nongrowing_balance",ng,"j","(N+1)","i","hj",["(by omega)","hJNG"],"hJC","c"],
    ["hCMap","nongrowing_balance",ng,"c","(N+1)","i","hc",["(by omega)","hCNG"],"hCB","b"],
    ["hBMap","nongrowing_balance",ng,"b","(N+1)","i","hb",["(by omega)","hBNG"],"hBF","f"]
  ];
  for(const[label,callee,ss,q,L,i,adm,extra,map,out]of currentBalances){
    const sub=pb.slice(pb.indexOf("have "+label+" :="));applications.push(application("current_balance."+label,sub,callee,ss,[q,L,i,adm,...extra]));
    has("current_map."+label,pb,"rw ["+map+" i (by omega)] at "+label);
  }
  const nextBalances=[
    ["hMGNext","growing_balance",grow,"m","N","hm",["(by omega)","(by omega)","hMG"],"hMK","k"],
    ["hKGNext","nongrowing_balance",ng,"k","(N+1)","hk",["(by omega)","hKNG"],"hKJ","j"],
    ["hJGNext","nongrowing_balance",ng,"j","(N+1)","hj",["(by omega)","hJNG"],"hJC","c"],
    ["hCGNext","nongrowing_balance",ng,"c","(N+1)","hc",["(by omega)","hCNG"],"hCB","b"],
    ["hBGNext","nongrowing_balance",ng,"b","(N+1)","hb",["(by omega)","hBNG"],"hBF","f"]
  ];
  for(const[label,callee,ss,q,L,adm,extra,map,out]of nextBalances){
    const start=pb.indexOf("have "+label+" :="),end=pb.indexOf(" at "+label,start);
    const sub=pb.slice(start);applications.push(application("next_balance."+label,sub,callee,ss,[q,L,"(i+1)",adm,...extra]));
    const changeStart=pb.indexOf("  change ",start),changeEnd=pb.indexOf(" at "+label,changeStart),change=pb.slice(changeStart+9,changeEnd);
    let raw=atPoint(ss.result,q,L,"(i+1)").replace("nextColumns "+q+" "+L+" (i+1)",out+" (i+1)");
    if(q==="m")raw=raw.replaceAll("((i+1) - 1)","i");
    eq("normalized_balance."+label,indexNorm(change),indexNorm(raw));normalizations.push({id:label,raw_specialization:raw,explicit_change:change});
  }
  has("next.previous_index",pb,"have hPredNext : (i+1)-1=i := by omega");

  const growthName="growing_next_bound_of_matched_previous",growthSig=H.signature(F.boundsSource,growthName),
    ngName="three_nongrowing_outputs_from_small_high_pair",ngSig=H.signature(F.boundsSource,ngName),
    pointName="three_nongrowing_high_zero_zero_bound",pointSig=H.signature(F.pointSource,pointName);
  applications.push(application("bound.current",pb,"OlderHighAdjacentBounds."+growthName,growthSig,["m","k","N","i","3","hm","hMG","(hMK (i+1) (by omega))","(by omega)","(by omega)"]));
  const fiveBody=pb.slice(pb.indexOf("  · intro hFive"),pb.indexOf("\n  · intro hFourteen")),fourteenBody=pb.slice(pb.indexOf("\n  · intro hFourteen"));
  const currentFive=/have hCurrentPorts\s*:\s*([\s\S]*?)\s*:= by omega/.exec(fiveBody)[1],
    currentFourteen=/have hCurrentPorts\s*:\s*([\s\S]*?)\s*:= by omega/.exec(fourteenBody)[1],
    nextFive=/have hNextPorts\s*:\s*([\s\S]*?)\s*:= by omega/.exec(fiveBody)[1],
    matched=/have hMMatched\s*:\s*([\s\S]*?)\s*:= by/.exec(pb)[1],
    matchedNext=/have hMNextMatched\s*:\s*([\s\S]*?)\s*:= by omega/.exec(fiveBody)[1];
  same("public.current_K_claim",/have hKSeven\s*:\s*([\s\S]*?)\s*:= by/.exec(pb)[1],"k i=7");
  same("public.matched_current",matched,"m i=3+9*backCarry m N i ∧ carry m (i+1)=backCarry m N i");
  same("public.matched_next",matchedNext,"m (i+1)=9*backCarry m N (i+1)");
  const portsFive="k i=7 ∧ j i=15 ∧ c i=10 ∧ b i=2 ∧ carry k (i+1)=0 ∧ carry j (i+1)=1 ∧ carry c (i+1)=1 ∧ carry b (i+1)=0 ∧ backCarry k (N+1) (i+1)=0 ∧ backCarry j (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=1";
  const portsFourteen="k i=7 ∧ j i=16 ∧ c i=13 ∧ b i=7 ∧ carry k (i+1)=0 ∧ carry j (i+1)=1 ∧ carry c (i+1)=1 ∧ carry b (i+1)=0 ∧ backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=1 ∧ backCarry c (N+1) (i+1)=0 ∧ backCarry b (N+1) (i+1)=0";
  const portsNext="k (i+1)=3 ∧ j (i+1)=7 ∧ c (i+1)=15 ∧ b (i+1)=11 ∧ carry k (i+2)=0 ∧ carry j (i+2)=0 ∧ carry c (i+2)=1 ∧ carry b (i+2)=1 ∧ backCarry k (N+1) (i+2)=1 ∧ backCarry j (N+1) (i+2)=0 ∧ backCarry c (N+1) (i+2)=0 ∧ backCarry b (N+1) (i+2)=1";
  same("ports.current_five",currentFive,portsFive);same("ports.current_fourteen",currentFourteen,portsFourteen);same("ports.next_five_three",nextFive,portsNext);
  applications.push(application("bound.next",fiveBody,"OlderHighAdjacentBounds."+growthName,growthSig,["m","k","N","(i+1)","0","hm","hMG","(hMK (i+1+1) (by omega))","(by omega)","(by omega)"]));
  has("bound.next_explicit_change",fiveBody,"change k (i+2)+backCarry m N (i+1)≤10 at hKLastBound");
  const lowLast=/have hLowLast\s*:\s*([\s\S]*?)\s*:= by omega/.exec(fiveBody)[1],
    backLast=/have hBackLast\s*:\s*([\s\S]*?)\s*:= by omega/.exec(fiveBody)[1];
  same("point19.low_exact",lowLast,"carry k (i+2)=0 ∧ carry j (i+2)=0 ∧ carry c (i+2)=1");
  same("point19.back_exact",backLast,"backCarry k (N+1) (i+2)=1 ∧ backCarry j (N+1) (i+2)=0 ∧ backCarry c (N+1) (i+2)=0");
  applications.push(application("point19.full_application",fiveBody,"ThreeNongrowingHighZeroZeroBound."+pointName,pointSig,["k","j","c","b","(N+1)","(i+2)","hk","hj","hc","(by omega)","hKNG","hJNG","hCNG","(hKJ (i+2) (by omega))","(hJC (i+2) (by omega))","(hCB (i+2) (by omega))","(by omega)","hLowLast","hBackLast"]));
  const pointRet=X.subst(pointSig.result,{L:"(N+1)",i:"(i+2)"});
  same("point19.output_projection",X.project(pointRet,[2,2,2]),"b (i+2)≤8");
  has("point19.source_projection",fiveBody,"have hBLastUpper : b (i+2)≤8 := hLast.2.2.2");
  applications.push(application("old21.full_application",fourteenBody,"OlderHighAdjacentBounds."+ngName,ngSig,["k","j","c","b","(N+1)","(i+1)","hk","hj","hc","hKNG","hJNG","hCNG","(hKJ (i+1) (by omega))","(hJC (i+1) (by omega))","(hCB (i+1) (by omega))","(by omega)","(by omega)","(by omega)","(by omega)","(by omega)","(by omega)"]));
  const old21Ret=X.subst(ngSig.result,{w:"k",v:"j",s:"c",m:"b",N:"(N+1)",i:"(i+1)"});
  same("old21.output_projection",X.project(old21Ret,[2,2,2]),"b (i+1)≤2");
  has("old21.source_projection",fourteenBody,"have hBTwo : b (i+1)≤2 := hSmall.2.2.2");
  projections.push({name:"hLast.2.2.2",type:X.project(pointRet,[2,2,2])},{name:"hSmall.2.2.2",type:X.project(old21Ret,[2,2,2])});
  has("five.guarded_case",fiveBody,"by_cases hThree : f (i+1)=3");
  has("five.last_lower",fiveBody,"have hBLastLower : 9≤b (i+2) := by omega");
  has("fourteen.last_low",fourteenBody,"have hBLastLow : carry b (i+2)=0 := by omega");
  has("fourteen.next_upper",fourteenBody,"have hNextUpper : f (i+1)≤5 := by omega");
  ck("source.no_ray_application",!/GrowingMatched|nine_ray|ZeroRay/.test(src));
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
  for(const q of["m","k","j","c","b","f"]){
    const w=q==="m"?"N":"(N+1)";
    for(let n=0;n<=3;n++){const ix=n===0?"i":"(i+"+n+")",tag=q.toUpperCase()+n;atoms.push({term:q+" "+ix,name:tag},{term:"carry "+q+" "+ix,name:"L"+tag},{term:"backCarry "+q+" "+w+" "+ix,name:"B"+tag});}
    for(const[t,name]of[[q+" (i-1)",q.toUpperCase()+"Prev"],["carry "+q+" (i-1)","L"+q.toUpperCase()+"Prev"],["backCarry "+q+" "+w+" (i-1)","B"+q.toUpperCase()+"Prev"]])atoms.push({term:t,name});
  }
  function abstractPoint(raw){let s=indexNorm(raw);for(const a of atoms.slice().sort((x,y)=>norm(y.term).length-norm(x.term).length))s=s.split(norm(a.term)).join(a.name);return s;}
  const mathChecks=[];
  function proveImplication(id,positive,target,bits=[]){
    const es=[...positive,target].map(abstractPoint),vars=[...new Set(es.flatMap(s=>s.match(/[A-Za-z_][A-Za-z0-9_]*/g)||[]))].sort();
    let clauses=[[]];for(const h of positive)clauses=dnfJoin(clauses,asDNF(formula(abstractPoint(h),vars),true));clauses=dnfJoin(clauses,asDNF(formula(abstractPoint(target),vars),false));
    const actualBits=bits.map(abstractPoint);for(const b of actualBits)ck("math."+id+".binary_bound_"+b,positive.some(h=>abstractPoint(h)===b+"≤1"),{variable:b});
    let cases=[{}];for(const b of actualBits)cases=cases.flatMap(c=>[{...c,[b]:0},{...c,[b]:1}]);
    const naturals=vars.map((_,i)=>{const p=constantPoly(vars,0);p[i]=1n;return p;}),runs=[];
    for(const choice of cases)for(let ci=0;ci<clauses.length;ci++){
      const raw=[...naturals,...clauses[ci]].map(p=>{const r=p.slice();for(const[v,val]of Object.entries(choice)){const j=vars.indexOf(v);r[r.length-1]+=r[j]*BigInt(val);r[j]=0n;}return r;}),proof=proveInfeasible(raw,vars);
      ck("math."+id+"."+runs.length,proof.proved,{binary_case:choice,counterexample_clause:ci,contradiction:proof.contradiction,steps:proof.steps.length});
      runs.push({binary_case:choice,counterexample_clause:ci,initial:canonicalPolys(raw).map(p=>showPoly(p,vars)),...proof});
    }
    mathChecks.push({id,positive,target,complete_binary_partition:actualBits,variables:vars,runs});
  }
  const scalarConstraints=["x≤18","l≤1","n≤1","b≤1","bn≤1","10*n≤x+l","x+l≤10*n+9","10*b≤x+bn","x+bn≤10*b+9"],
    scalarNG="y+10*(n+b)=2*x+l+bn";
  const abstractPrimitive=X.subst(constr.result,{q:"row"});
  const literalScalarConstraints=primitiveFields.map(s=>s.replaceAll("q (i+1)","rowAfter").replaceAll("carry q (i+1)","unused"));
  function scalarizePrimitive(s){
    return s.replace(/\s+/g,"").replaceAll("backCarryqL(i+1)","bn").replaceAll("backCarryqLi","b").replaceAll("carryq(i+1)","n").replaceAll("carryqi","l").replaceAll("qi","x");
  }
  primitiveFields.forEach((s,i)=>same("math.scalar_primitive_"+i,scalarizePrimitive(s),scalarConstraints[i]));
  const scalarNGFromSource=ng.result.replace(/\s+/g,"").replaceAll("nextColumnsqLi","y").replaceAll("backCarryqL(i+1)","bn").replaceAll("backCarryqLi","b").replaceAll("carryq(i+1)","n").replaceAll("carryqi","l").replaceAll("qi","x");
  same("math.scalar_NG_definition",scalarNGFromSource,scalarNG);
  const inverseRows=[
    {id:"five_B",row:"b",offset:0,output:5,low:0,back:0,value:2,nextLow:0,nextBack:1},
    {id:"five_C",row:"c",offset:0,output:2,low:1,back:1,value:10,nextLow:1,nextBack:1},
    {id:"five_J",row:"j",offset:0,output:10,low:0,back:1,value:15,nextLow:1,nextBack:0},
    {id:"five_K",row:"k",offset:0,output:15,low:1,back:0,value:7,nextLow:0,nextBack:0},
    {id:"fourteen_B",row:"b",offset:0,output:14,low:0,back:0,value:7,nextLow:0,nextBack:0},
    {id:"fourteen_C",row:"c",offset:0,output:7,low:1,back:1,value:13,nextLow:1,nextBack:0},
    {id:"fourteen_J",row:"j",offset:0,output:13,low:0,back:1,value:16,nextLow:1,nextBack:1},
    {id:"fourteen_K",row:"k",offset:0,output:16,low:1,back:0,value:7,nextLow:0,nextBack:1},
    {id:"next_three_B",row:"b",offset:1,output:3,low:0,back:1,value:11,nextLow:1,nextBack:1},
    {id:"next_three_C",row:"c",offset:1,output:11,low:1,back:1,value:15,nextLow:1,nextBack:0},
    {id:"next_three_J",row:"j",offset:1,output:15,low:1,back:0,value:7,nextLow:0,nextBack:0},
    {id:"next_three_K",row:"k",offset:1,output:7,low:0,back:0,value:3,nextLow:0,nextBack:1}
  ];
  for(const r of inverseRows)proveImplication("local_inverse_"+r.id,[...scalarConstraints,scalarNG,"l="+r.low,"b="+r.back,"y="+r.output],"x="+r.value+" ∧ n="+r.nextLow+" ∧ bn="+r.nextBack,["n","bn"]);
  function portText(rs){
    const order=["k","j","c","b"],at=(q,n)=>q+" "+(n===0?"i":"(i+"+n+")");
    return [...order.map(q=>{const r=rs.find(x=>x.row===q);return at(q,r.offset)+"="+r.value;}),...order.map(q=>{const r=rs.find(x=>x.row===q);return"carry "+at(q,r.offset+1)+"="+r.nextLow;}),...order.map(q=>{const r=rs.find(x=>x.row===q);return"backCarry "+q+" (N+1) (i+"+(r.offset+1)+")="+r.nextBack;})].join(" ∧ ");
  }
  same("math.current_five_whole_ports",portText(inverseRows.slice(0,4)),currentFive);
  same("math.current_fourteen_whole_ports",portText(inverseRows.slice(4,8)),currentFourteen);
  same("math.next_five_three_whole_ports",portText(inverseRows.slice(8,12)),nextFive);
  for(const[r,low,back]of[["k",1,0],["j",0,1],["c",1,1],["b",0,0]]){
    has("inlet.low_"+r,expected[26][1],"carry "+r+" i="+low);
    has("inlet.back_"+r,expected[27][1],"backCarry "+r+" (N+1) i="+back);
  }
  proveImplication("old_M_four_carries",[...scalarConstraints,"x=4"],"n=0 ∧ b=0");
  proveImplication("old_M_thirteen_carries",[...scalarConstraints,"x=13"],"n=1 ∧ b=1");
  const scalarGrowing="7+10*(n+bp)=x+xp+l+b";
  for(const[xp,l,bp]of[[4,0,0],[13,1,1]]){
    proveImplication("matched_M_phase_"+xp,[...scalarConstraints,scalarGrowing,"xp="+xp,"l="+l,"bp="+bp],"x=3+9*b ∧ n=b",["n","b"]);
  }
  proveImplication("matched_zero_after_K_three",["M0=3+9*BM0","LM1=BM0","3+10*(LM2+BM0)=M1+M0+LM1+BM1"],"M1+BM1=10*LM2");
  proveImplication("next_M_zero_matched",[...scalarConstraints,"x+b=10*n"],"x=9*b",["n","b"]);
  proveImplication("current_growth_bound",["k (i+1)+backCarry m N i≤13"],"k (i+1)≤14");
  proveImplication("last_growth_bound",["k (i+2)+backCarry m N (i+1)≤10"],"k (i+2)≤10");
  proveImplication("last_B_reflected_lower",["10≤b (i+2)+backCarry b (N+1) (i+3)","backCarry b (N+1) (i+3)≤1"],"9≤b (i+2)");
  proveImplication("last_B_contradiction",["9≤b (i+2)","b (i+2)≤8"],"0=1");
  proveImplication("small_B_low",["b (i+1)≤2","10*carry b (i+2)≤b (i+1)"],"carry b (i+2)=0");
  proveImplication("fourteen_forward_small",["b (i+1)≤2","f (i+1)=2*b (i+1)+backCarry b (N+1) (i+2)","backCarry b (N+1) (i+2)≤1"],"f (i+1)≤5");
  proveImplication("fourteen_final_values",[expected[29][1],"f (i+1)≤5"],"f (i+1)=2 ∨ f (i+1)=3");
  proveImplication("five_final_values",[expected[29][1],"f (i+1)<3 ∨ 3<f (i+1)"],"f (i+1)=2 ∨ f (i+1)=11 ∨ f (i+1)=12");
  proveImplication("room_M_next",["i+2<N"],"i+1<N");
  proveImplication("room_M_last",["i+2<N"],"(i+1)+1<N");
  proveImplication("room_NG_next_last",["i+2<N"],"i+1<N+1 ∧ i+2<N+1");

  const currentGrow=atPoint(grow.result,"m","N","i").replace("nextColumns m N i","7");
  const growAbstract=X.subst(abstractPoint(currentGrow),{LM1:"n",BMPrev:"bp",M0:"x",MPrev:"xp",LM0:"l",BM0:"b"});
  same("math.source_growing_balance",growAbstract,scalarGrowing);
  const nextGrow=atPoint(grow.result,"m","N","(i+1)").replace("nextColumns m N (i+1)","3").replaceAll("((i+1) - 1)","i");
  same("math.source_next_growing",abstractPoint(nextGrow),"3+10*(LM2+BM0)=M1+M0+LM1+BM1");
  const pointNeedLow="carry k (i+2)=0 ∧ carry j (i+2)=0 ∧ carry c (i+2)=1",
    pointNeedBack="backCarry k (N+1) (i+2)=1 ∧ backCarry j (N+1) (i+2)=0 ∧ backCarry c (N+1) (i+2)=0";
  const nextFields=seq(nextFive,12);
  same("math.point_low_projection",[nextFields[4],nextFields[5],nextFields[6]].join(" ∧ "),pointNeedLow);
  same("math.point_back_projection",[nextFields[8],nextFields[9],nextFields[10]].join(" ∧ "),pointNeedBack);
  same("math.last_B_back_projection",nextFields[11],"backCarry b (N+1) (i+2)=1");
  const f14Fields=seq(currentFourteen,12);
  same("math.old21_lowK",f14Fields[4],"carry k (i+1)=0");same("math.old21_lowJ",f14Fields[5],"carry j (i+1)=1");
  same("math.old21_backK",f14Fields[8],"backCarry k (N+1) (i+1)=1");same("math.old21_backJ",f14Fields[9],"backCarry j (N+1) (i+1)=1");
  same("math.old21_Blow",f14Fields[7],"carry b (i+1)=0");same("math.old21_Bback",f14Fields[11],"backCarry b (N+1) (i+1)=0");
  proveImplication("fourteen_B_simplified_equation",["f (i+1)+10*(carry b (i+2)+backCarry b (N+1) (i+1))=2*b (i+1)+carry b (i+1)+backCarry b (N+1) (i+2)",f14Fields[7],f14Fields[11],"carry b (i+2)=0"],"f (i+1)=2*b (i+1)+backCarry b (N+1) (i+2)");
  const texts=[
    "All30 public callers and the complete two guarded implications agree with the metadata and the fully applied imported audit.",
    "The result keeps Fcurrent5/14 and nextF2/3/11/12 as explicit generic hypotheses. No actual196 applicability or automatically available forward set is inferred.",
    "Four primitive helpers are exact copies from cbc263; the new proof imports only Root69 and the current source-reviewed point19, with no ray import or invocation.",
    "Twelve small row-inverse implications reconstruct the source's exact current-five, current-fourteen and five/three-next tuples from Foundation quotient intervals and actual NG balances.",
    "The local inversion verification partitions only explicitly binary carry variables and discharges every complete counterexample clause over arbitrary remaining natural variables; no saved DATA producer or old table is replayed.",
    "Both M predecessor phases4/13 force the exact current low/back inlet, then the growing K7 equation yields M=3+9backM and matched next low.",
    "For Fcurrent5/Fnext3, the exact next ports are K3/J7/C15/B11, next lows0011 and reflected ports1001. The actual M next balance forces Mnext=9backMnext.",
    "The next exact public10 bound gives Klast<=10. Every one of the public19 arguments is supplied at SAME i+2 and widthN+1 from these ports.",
    "Point19 gives Blast<=8, while the retained B reflected carry1 and actual next reflected-bit bound force Blast>=9. This removes only the Fnext3 case from the five branch.",
    "For Fcurrent14, the exact current ports supply the existing public21 low01/back11 pair. The growing bound is <=13, sufficient for its <=14 premise.",
    "The public21 result Bnext<=2, actual B low/back zeros and the next NG equation yield Fnext<=5; the explicit four-value input then leaves2/3.",
    "The public room i+2<N supplies both growing interior calls and every next/last NG map. No boundary-inclusive extension, extra width or future guard is inserted.",
    "All five next-column constraint blocks and all five next balance equations explicitly normalize carry/back atoms to i+2. The final B-only bound uses a consistent symbolic next index.",
    "All tuple projections, exact Root10/21 and point19 applications, complete audit arguments and namespace visibility are checked separately from arithmetic.",
    "The exact point19 peer273 and earlier primitive/Root69 source reviews are bound without rerunning their checkers or producers.",
    "No source or audit edits, Lean invocation, native object, kernel replay, admission, host action, actual24 mutation or repository-ref mutation is credited."
  ];
  texts.forEach((text,i)=>findings.push({id:"finding."+String(i+1).padStart(2,"0"),status:"PASS",text}));
  return{schema:"p196-independent-one-five-fourteen-older30-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,finding_count:findings.length,
    counts:{public_endpoints:1,explicit_arguments:30,local_inverse_implications:inverseRows.length,universal_implications:mathChecks.length,counterexample_clauses:mathChecks.reduce((n,c)=>n+c.runs.length,0),complete_calls:applications.length},
    selected:{source:U.pin(src),audit:U.pin(audit)},inputs:Object.fromEntries(Object.entries(F).map(([k,v])=>[k,U.pin(v)])),
    complete_endpoint:{name,binders:bs,result:sig.result,imported_example:examples[0]},complete_applications:applications,normalized_equations:normalizations,projections,
    scalar_model:{constraints:scalarConstraints,nongrowing_balance:scalarNG,growing_balance:scalarGrowing},
    exact_local_inverse_targets:inverseRows,independent_implications:mathChecks,reused_scope:I.reused_scopes,
    source_corrections:0,audit_corrections:0,reviewer_history:I.reviewer_history,checks,findings,
    performed:{Lean:false,host:false,native:false,author_builder:false,author_checker:false,old_review:false,DATA_producer:false,ref_mutation:false}};
}
