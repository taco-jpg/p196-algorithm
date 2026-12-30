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
function reviewOneFiveTwoSmall(I){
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


  const applications=[],normalizations=[],projections=[],mathChecks=[],reusedImplications=[];
  for(const[k,v]of Object.entries(I.files)){const p=U.pin(v.raw);for(const field of["bytes","sha256","git_blob"])eq("identity."+k+"."+field,p[field],v.pin[field]);F[k]=v.raw;}
  const src=F.source,audit=F.audit,old=F.oldSource,name="high_seventeen_one_five_two_small",module="P196.Direct196Nongrowth.HighSeventeenOneFiveTwoSmall";
  const before=F.sourceBeforeScopeRepair,from="    by_contra hNotZero",to="    apply Classical.byContradiction\n    intro hNotZero";
  eq("scope.repair.unique_original",before.split(from).length-1,1);
  eq("scope.repair.exact_source",before.replace(from,to),src);
  eq("scope.repair.inverse",src.replace(to,from),before);
  eq("scope.repair.bytes",U.pin(src).bytes-U.pin(before).bytes,32);
  eq("construction.indent_only",F.sourceV0.replace("\n have hPred :","\n  have hPred :"),before);
  const correction=JSON.parse(F.scopeCorrection);
  eq("scope.repair.prior_pin",correction.prior.source.git_blob,U.pin(before).git_blob);
  eq("scope.repair.current_pin",correction.current.source.git_blob,U.pin(src).git_blob);
  eq("scope.repair.audit_pin",correction.current.audit.git_blob,U.pin(audit).git_blob);
  eq("scope.repair.audit_unchanged",correction.prior.audit.git_blob,correction.current.audit.git_blob);
  same("scope.repair.public_type",H.signature(src,name).type,H.signature(before,name).type);
  const expected=[...["m","k","j","c","b","f"].map(n=>[n,"Nat → Nat"]),["N","Nat"],["i","Nat"],
    ["hm","Admissible N m"],["hk","Admissible (N+1) k"],["hj","Admissible (N+1) j"],["hc","Admissible (N+1) c"],["hb","Admissible (N+1) b"],
    ["hi","0<i"],["hRoom","i+3<N"],["hMG","carry m N=1"],["hKNG","carry k (N+1)=0"],["hJNG","carry j (N+1)=0"],["hCNG","carry c (N+1)=0"],["hBNG","carry b (N+1)=0"],
    ["hMK","∀ r, r<N → nextColumns m N r=k r"],["hKJ","∀ r, r<N+1 → nextColumns k (N+1) r=j r"],["hJC","∀ r, r<N+1 → nextColumns j (N+1) r=c r"],["hCB","∀ r, r<N+1 → nextColumns c (N+1) r=b r"],["hBF","∀ r, r<N+1 → nextColumns b (N+1) r=f r"],
    ["hMPrev","m (i-1)=4 ∨ m (i-1)=13"],["hLow","carry k i=1 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=0"],
    ["hBack","backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=1 ∧ backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=0"],
    ["hF","f i=5"],["hNextF","f (i+1)=2"]];
  const result="m (i+1)=0 ∧ backCarry m N (i+1)=0 ∧ carry m (i+2)=0 ∧ m (i+2)=9 ∧ backCarry m N (i+2)=1 ∧ k (i+2)=10 ∧ j (i+2)=0 ∧ c (i+2)≤1 ∧ 1≤b (i+2) ∧ b (i+2)≤4 ∧ 3≤f (i+2) ∧ f (i+2)≤10";
  const checked=typecheck("public30",src,name,expected,result),sig=checked.sig,pb=body(src,name);
  eq("source.imports",imports(src),["P196.Direct196Nongrowth.OlderHighAdjacentBounds","P196.Direct196Nongrowth.ThreeNongrowingHighZeroZeroBound","P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay"]);
  eq("source.publics",publics(src),[name]);
  eq("source.private_closure",privates(src),["back_bit","growing_balance","nongrowing_balance","column_constraints","narrow_matched_ten","narrow_nine_map"]);
  for(const n of["back_bit","growing_balance","nongrowing_balance","column_constraints"])eq("primitive.literal."+n,H.block(src,n),H.block(old,n));
  for(const x of[src,audit])has("scope.lexical."+U.pin(x).git_blob,x,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
  for(const bad of[/\bsorry\b/,/\badmit\b/,/\bnative_decide\b/,/\bby_contra\b/,/^axiom\s/m])ck("source.no_"+bad.toString(),!bad.test(src));
  const oldSig=H.signature(old,"high_seventeen_one_five_fourteen_refined"),oldBs=H.binders(oldSig.header,"high_seventeen_one_five_fourteen_refined");
  eq("old_domain.arity",oldBs.length,30);
  for(let j=0;j<30;j++)if(![14,28,29].includes(j)){same("old_domain.unchanged_type."+j,oldBs[j].type,expected[j][1]);eq("old_domain.unchanged_name."+j,oldBs[j].name,expected[j][0]);}
  const opb=body(old,"high_seventeen_one_five_fourteen_refined");
  eq("old_prefix.initial_facts",span(pb,"  have hPred","  have hKSeven"),span(opb,"  have hPred","  have hKSeven"));
  eq("old_prefix.M_and_next_maps",span(pb,"  have hMMatched","  have hCurrentPorts"),span(opb,"  have hMMatched","  constructor"));
  has("new.K_seven_specialization",pb,"have hKSeven : k i=7 := by omega");
  const pr=JSON.parse(F.priorReview),rr=JSON.parse(F.priorReport),pp=JSON.parse(F.point19Review);
  eq("prior.receipt_exact_old_source",pr.selected.source.git_blob,U.pin(old).git_blob);
  eq("prior.receipt_exact_report",pr.files["REPORT.json"].git_blob,U.pin(F.priorReport).git_blob);
  eq("prior.reused_count",rr.check_count,843);eq("prior.reused_findings",rr.finding_count,16);
  eq("point19.exact_source",pp.selected.source.git_blob,U.pin(F.point19Source).git_blob);
  eq("point19.review_count",pp.expected.checks,273);
  function reuse(id,positive,target){
    const item=rr.independent_implications.find(x=>x.id===id);ck("reuse.present."+id,!!item);
    eq("reuse.premises."+id,item.positive.map(norm),positive.map(norm));same("reuse.target."+id,item.target,target);
    ck("reuse.completed."+id,item.runs.length>0&&item.runs.every(r=>r.proved===true));
    reusedImplications.push({id,positive:item.positive,target:item.target,source_report:I.files.priorReport.pin,rerun:false});
  }
  const constr=psig(src,"column_constraints"),ng=psig(src,"nongrowing_balance"),grow=psig(src,"growing_balance");
  const bound=H.signature(F.boundsSource,"growing_next_bound_of_matched_previous"),point=H.signature(F.point19Source,"three_nongrowing_high_zero_zero_bound"),ray=H.signature(F.raySource,"growing_matched_nine_ray_impossible");
  const nten=psig(src,"narrow_matched_ten"),nmap=psig(src,"narrow_nine_map");
  function atPoint(s,row,width,idx){return X.subst(s,{q:row,L:width,i:idx});}
  function indexNorm(s){
    s=norm(s);
    for(let n=0;n<3;n++)s=s.replace(/\(\(i\+(\d+)\)\+(\d+)\)/g,(_,a,b)=>"(i+"+(Number(a)+Number(b))+")")
      .replace(/\(\(i\+(\d+)\)-1\)/g,(_,a)=>Number(a)===1?"i":"(i+"+(Number(a)-1)+")");
    return s;
  }
  function typedHave(s,label){const p=s.indexOf("have "+label+" :");if(p<0)throw Error("Missing typed have "+label);const a=s.indexOf(":",p),b=s.indexOf(":=",a);return s.slice(a+1,b).trim();}
  const constraints=[
    ["hM","m","N","i","hm"],["hMPrevious","m","N","(i-1)","hm"],["hK","k","(N+1)","i","hk"],["hJ","j","(N+1)","i","hj"],["hC","c","(N+1)","i","hc"],["hB","b","(N+1)","i","hb"],
    ...["m","k","j","c","b"].map(q=>["h"+q.toUpperCase()+"Next",q,q==="m"?"N":"(N+1)","(i+1)","h"+q]),
    ["hMAtLast","m","N","(i+2)","hm"],["hKAtLast","k","(N+1)","(i+2)","hk"],
    ["hKAfter","k","(N+1)","(i+3)","hk"],["hMAfter","m","N","(i+3)","hm"],
    ...["j","c","b"].map(q=>["h"+q.toUpperCase()+"AtLast",q,"(N+1)","(i+2)","h"+q])
  ];
  for(const[label,q,L,idx,adm]of constraints){
    applications.push(application("constraint."+label,pb.slice(pb.indexOf("have "+label+" :=")),"column_constraints",constr,[q,L,idx,adm,"(by omega)"]));
    if(label.endsWith("Next")||["hMAtLast","hKAtLast"].includes(label)){
      const start=pb.indexOf("have "+label+" :="),stop=pb.indexOf(" at "+label,start),chunk=pb.slice(start,stop),change=chunk.slice(chunk.indexOf("change ")+7);
      const spec=atPoint(constr.result,q,L,idx);eq("constraint.normalized."+label,indexNorm(change),indexNorm(spec));
      normalizations.push({name:label,raw:spec,explicit:change,kind:"literal next index"});
    }
  }
  const primitiveFields=seq(constr.result,9);
  for(let j=0;j<9;j++)same("primitive.projection."+j,X.project(constr.result,j===8?Array(8).fill(2):[...Array(j).fill(2),1]),primitiveFields[j]);
  const balanceSpecs=[];
  for(const offset of[0,1,2]){
    const idx=offset===0?"i":"(i+"+offset+")";
    for(const[row,out,map,adm,clock,label]of[
      ["m","k","hMK","hm","hMG",offset===0?"hMMap":offset===1?"hMGNext":"hMGLast"],
      ["k","j","hKJ","hk","hKNG",offset===0?"hKMap":offset===1?"hKGNext":"hKGLast"],
      ["j","c","hJC","hj","hJNG",offset===0?"hJMap":offset===1?"hJGNext":"hJGLast"],
      ["c","b","hCB","hc","hCNG",offset===0?"hCMap":offset===1?"hCGNext":"hCGLast"],
      ["b","f","hBF","hb","hBNG",offset===0?"hBMap":offset===1?"hBGNext":"hBGLast"]
    ])balanceSpecs.push({offset,idx,row,out,map,adm,clock,label});
  }
  balanceSpecs.push({offset:3,idx:"(i+3)",row:"m",out:"k",map:"hMK",adm:"hm",clock:"hMG",label:"hMGAfter"});
  for(const z of balanceSpecs){
    const growing=z.row==="m",fun=growing?"growing_balance":"nongrowing_balance",signature=growing?grow:ng,L=growing?"N":"(N+1)";
    const args=[z.row,L,z.idx,z.adm,...(growing?[z.offset===0?"hi":"(by omega)","(by omega)",z.clock]:["(by omega)",z.clock])];
    const start=pb.indexOf("have "+z.label+" :="),chunk=pb.slice(start);
    applications.push(application("balance."+z.label,chunk,fun,signature,args));
    has("balance.same_map."+z.label,chunk,"rw ["+z.map+" "+z.idx+" (by omega)");
    if(z.offset===1||z.label==="hMGLast"||z.label==="hKGLast"||z.label==="hMGAfter"){
      const changeStart=pb.indexOf("change ",start),stop=pb.indexOf(" at "+z.label,changeStart),change=pb.slice(changeStart+7,stop);
      let spec=signature.result.replace("nextColumns q L i",z.out+" i");spec=atPoint(spec,z.row,L,z.idx);
      eq("balance.normalized."+z.label,indexNorm(change),indexNorm(spec));
      normalizations.push({name:z.label,raw:spec,explicit:change,kind:"same nextColumns map and predecessor identity"});
    }
  }
  for(const[n,l]of[["hPred","i-1+1=i"],["hPredNext","(i+1)-1=i"],["hPredTwo","(i+2)-1=i+1"],["hPredThree","(i+3)-1=i+2"]])same("index."+n,typedHave(pb,n),l);
  const currentPorts="k i=7 ∧ j i=15 ∧ c i=10 ∧ b i=2 ∧ carry k (i+1)=0 ∧ carry j (i+1)=1 ∧ carry c (i+1)=1 ∧ carry b (i+1)=0 ∧ backCarry k (N+1) (i+1)=0 ∧ backCarry j (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=1";
  const nextPorts="k (i+1)=3 ∧ j (i+1)=7 ∧ c (i+1)=15 ∧ b (i+1)=11 ∧ carry k (i+2)=0 ∧ carry j (i+2)=0 ∧ carry c (i+2)=1 ∧ carry b (i+2)=1 ∧ backCarry k (N+1) (i+2)=1 ∧ backCarry j (N+1) (i+2)=0 ∧ backCarry c (N+1) (i+2)=0 ∧ backCarry b (N+1) (i+2)=0";
  same("ports.current",typedHave(pb,"hCurrentPorts"),currentPorts);
  same("ports.current_old",typedHave(opb,"hCurrentPorts"),currentPorts);
  same("ports.next_two",typedHave(pb,"hNextPorts"),nextPorts);
  same("ports.next_delta_only_B_bit",typedHave(opb,"hNextPorts").replace("backCarry b (N+1) (i+2)=1","backCarry b (N+1) (i+2)=0"),nextPorts);
  for(const[label,idx,B,mapIx]of[["hKNextBound","i","3","(i+1)"],["hKLastBound","(i+1)","0","(i+1+1)"],["hKAfterBound","(i+2)","0","(i+2+1)"]]){
    applications.push(application("external.bound10."+label,pb.slice(pb.indexOf("have "+label+" :=")),"OlderHighAdjacentBounds.growing_next_bound_of_matched_previous",bound,["m","k","N",idx,B,"hm","hMG","(hMK "+mapIx+" (by omega))","(by omega)","(by omega)"]));
  }
  applications.push(application("external.point19",pb.slice(pb.indexOf("have hLast :=")),"ThreeNongrowingHighZeroZeroBound.three_nongrowing_high_zero_zero_bound",point,
    ["k","j","c","b","(N+1)","(i+2)","hk","hj","hc","(by omega)","hKNG","hJNG","hCNG","(hKJ (i+2) (by omega))","(hJC (i+2) (by omega))","(hCB (i+2) (by omega))","(by omega)","hLowLast","hBackLast"]));
  const pointResult=X.subst(point.result,{k:"k",j:"j",c:"c",b:"b",L:"(N+1)",i:"(i+2)"});
  const lastFields=seq(pointResult,4);
  for(let z=0;z<4;z++){const path=z===3?[2,2,2]:[...Array(z).fill(2),1];same("point19.projection."+z,X.project(pointResult,path),lastFields[z]);projections.push({supplier:"point19",path,result:lastFields[z]});}
  same("point19.K_ten",lastFields[0],"k (i+2)=10");same("point19.J_bound",lastFields[1],"j (i+2)≤1");
  applications.push(application("scalar.first_matched_ten",pb.slice(pb.indexOf("have hMNine :=")),"narrow_matched_ten",nten,
    ["(m (i+2))","(carry m (i+3))","(backCarry m N (i+2))","(backCarry m N (i+3))","hMAtLast.1","hMAtLast.2.2.2.1","hMGLastSmall","hMAtLast.2.2.2.2.2.2.2.2"]));
  applications.push(application("scalar.nine_map",pb.slice(pb.indexOf("have hMNormalized :=")),"narrow_nine_map",nmap,
    ["(m (i+3))","(carry m (i+4))","(backCarry m N (i+3))","hMGAfterSmall"]));
  applications.push(application("scalar.second_matched_ten",pb.slice(pb.indexOf("have hMAfterNine :=")),"narrow_matched_ten",nten,
    ["(m (i+3))","(carry m (i+4))","(backCarry m N (i+3))","(backCarry m N (i+3+1))","hMAfter.1","hMAfter.2.2.2.1","hMNormalized","hMAfter.2.2.2.2.2.2.2.2"]));
  const rayArgs=["m","k","N","(i+3)","hm","hk","hMG","hMK","(by omega)","hMAfterNine.1","hKAfterNine","hMNine.2.1","hMAfterNine.2.2","hKBackAfter"];
  applications.push(application("external.same_matched_one_ray",pb,"GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible",ray,rayArgs));
  const rayTypes=H.binders(ray.header,"growing_matched_nine_ray_impossible").map(b=>b.type),rayExpected=[
    "Nat → Nat","Nat → Nat","Nat","Nat","Admissible N m","Admissible (N+1) k","carry m N=1","∀ r, r<N → nextColumns m N r=k r","i<N","m i=9","k i=9","carry m i=0","backCarry m N i=1","backCarry k (N+1) i=1"
  ];
  rayTypes.forEach((t,j)=>same("ray.exact_input."+j,t,rayExpected[j]));
  same("ray.False",ray.result,"False");
  ck("ray.strict_domain_in_public",norm(expected[14][1])==="i+3<N");
  has("ray.classical_proof_only",pb,to);
  const mtFields=seq(nten.result,3);
  same("matched_ten.value_projection",X.project(nten.result,[1]),"x=9");
  same("matched_ten.low_projection",X.project(nten.result,[2,1]),"n=0");
  same("matched_ten.back_projection",X.project(nten.result,[2,2]),"b=1");
  same("first_ray_low_source",X.subst(mtFields[1],{n:"carry m (i+3)"}),"carry m (i+3)=0");
  same("second_ray_back_source",X.subst(mtFields[2],{b:"backCarry m N (i+3)"}),"backCarry m N (i+3)=1");
  has("last.normalized_map",pb,"simpa only [hLast.1,hMPreviousZero.1,hMPreviousZero.2,hMLowLast,Nat.add_zero] using hMGLast");
  has("after.normalized_map",pb,"simpa only [hKAfterNine,hMNine.1,hMNine.2.1,hMNine.2.2,Nat.add_zero] using hMGAfter");
  const finalRefs=["hMPreviousZero.1","hMPreviousZero.2","hMLowLast","hMNine.1","hMNine.2.2","hLast.1","hJZero","hCOne","hBBounds.1","hBBounds.2","hFBounds.1","hFBounds.2"];
  same("public.complete_tuple",pb.slice(pb.lastIndexOf("  exact ")), "exact ⟨"+finalRefs.join(",")+"⟩");
  const resultFields=seq(sig.result,12);
  const finalTypes=[
    X.project(typedHave(pb,"hMPreviousZero"),[1]),X.project(typedHave(pb,"hMPreviousZero"),[2]),typedHave(pb,"hMLowLast"),
    X.subst(mtFields[0],{x:"m (i+2)"}),X.subst(mtFields[2],{b:"backCarry m N (i+2)"}),lastFields[0],typedHave(pb,"hJZero"),typedHave(pb,"hCOne"),
    X.project(typedHave(pb,"hBBounds"),[1]),X.project(typedHave(pb,"hBBounds"),[2]),X.project(typedHave(pb,"hFBounds"),[1]),X.project(typedHave(pb,"hFBounds"),[2])
  ];
  finalTypes.forEach((t,j)=>{same("public.final_projection."+j,t,resultFields[j]);projections.push({argument:finalRefs[j],type:t,result:resultFields[j]});});
  const exs=auditExamples(audit);eq("audit.count",exs.length,1);const ex=H.signature(exs[0],"",true);
  same("audit.complete_binders",ex.binders,sig.binders);same("audit.complete_result",ex.result,sig.result);
  same("audit.all30_applied",exs[0].slice(ex.header.length),":= by exact "+module+"."+name+" "+expected.map(x=>x[0]).join(" "));
  eq("audit.import",imports(audit),[module]);has("audit.axioms",audit,"#print axioms "+module+"."+name);
  const meta=JSON.parse(F.metadata);eq("metadata.full30",meta.endpoints[0].arity,30);same("metadata.header",meta.endpoints[0].header,sig.header);same("metadata.result",meta.endpoints[0].return_type,sig.result);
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


  const scalarConstraints=["x≤18","l≤1","n≤1","b≤1","bn≤1","10*n≤x+l","x+l≤10*n+9","10*b≤x+bn","x+bn≤10*b+9"],scalarNG="y+10*(n+b)=2*x+l+bn";
  function scalarize(s){return norm(s).replaceAll("nextColumnsqLi","y").replaceAll("backCarryqL(i+1)","bn").replaceAll("backCarryqLi","b").replaceAll("carryq(i+1)","n").replaceAll("carryqi","l").replaceAll("qi","x");}
  primitiveFields.forEach((f,j)=>same("scalar.primitive."+j,scalarize(f),scalarConstraints[j]));
  same("scalar.same_NG",scalarize(ng.result),scalarNG);
  const reusedRows=[
    ["local_inverse_five_B",0,0,5,2,0,1],["local_inverse_five_C",1,1,2,10,1,1],
    ["local_inverse_five_J",0,1,10,15,1,0],["local_inverse_five_K",1,0,15,7,0,0],
    ["local_inverse_next_three_C",1,1,11,15,1,0],["local_inverse_next_three_J",1,0,15,7,0,0],
    ["local_inverse_next_three_K",0,0,7,3,0,1]
  ];
  for(const[id,l,b,y,x,n,bn]of reusedRows)reuse(id,[...scalarConstraints,scalarNG,"l="+l,"b="+b,"y="+y],"x="+x+" ∧ n="+n+" ∧ bn="+bn);
  for(const[x,l,bp]of[[4,0,0],[13,1,1]]){
    reuse("old_M_"+(x===4?"four":"thirteen")+"_carries",[...scalarConstraints,"x="+x],"n="+l+" ∧ b="+bp);
    reuse("matched_M_phase_"+x,[...scalarConstraints,"7+10*(n+bp)=x+xp+l+b","xp="+x,"l="+l,"bp="+bp],"x=3+9*b ∧ n=b");
  }
  reuse("matched_zero_after_K_three",["M0=3+9*BM0","LM1=BM0","3+10*(LM2+BM0)=M1+M0+LM1+BM1"],"M1+BM1=10*LM2");
  reuse("next_M_zero_matched",[...scalarConstraints,"x+b=10*n"],"x=9*b");
  prove("domain.stronger_room",["i+3<N"],"i+2<N");
  prove("domain.current_specialization",["F0=5"],"F0=5 ∨ F0=14");
  prove("domain.next_specialization",["F1=2"],"F1=2 ∨ F1=3 ∨ F1=11 ∨ F1=12");
  prove("next_two_B",[...scalarConstraints,scalarNG,"l=0","b=1","y=2"],"x=11 ∧ n=1 ∧ bn=0",["n","bn"]);
  const mt=H.binders(nten.header,"narrow_matched_ten"),mtVars=mt.filter(b=>norm(b.type)==="Nat"),mtProps=mt.filter(b=>norm(b.type)!=="Nat");
  eq("matched_ten.vars",mtVars.map(b=>b.name),["x","n","b","bn"]);eq("matched_ten.premise_count",mtProps.length,4);
  const mtExpected=["x≤18","b≤1","10+10*n=x+b","x+bn≤10*b+9"];
  mtProps.forEach((b,j)=>same("matched_ten.premise."+j,b.type,mtExpected[j]));
  same("matched_ten.result",nten.result,"x=9 ∧ n=0 ∧ b=1");
  ck("matched_ten.actual_proposition_names",mtProps.length===4&&mtProps.every(b=>b.name.startsWith("_")));
  prove("narrow_matched_ten_low",mtProps.map(b=>b.type),"n=0",["b"]);
  prove("narrow_matched_ten",[...mtProps.map(b=>b.type),"n=0"],nten.result,["b"]);
  const nm=H.binders(nmap.header,"narrow_nine_map"),nmProps=nm.filter(b=>norm(b.type)!=="Nat");
  eq("nine_map.vars",nm.filter(b=>norm(b.type)==="Nat").map(b=>b.name),["x","n","b"]);eq("nine_map.prop_count",nmProps.length,1);
  same("nine_map.premise",nmProps[0].type,"9+10*(n+1)=x+9+b");same("nine_map.result",nmap.result,"10+10*n=x+b");
  ck("nine_map.proposition_underscored",nmProps[0].name.startsWith("_"));
  prove("narrow_nine_map",nmProps.map(b=>b.type),nmap.result);
  prove("last.point19_bound",["K2+BM1≤10"],"K2≤10");
  prove("last.previous_M_zero",["K2=10","K2+BM1≤10","M1=9*BM1"],"M1=0 ∧ BM1=0");
  prove("last.low_M_zero",["M1=0","LM1≤1","10*LM2≤M1+LM1"],"LM2=0");
  prove("last.growing_normalization",["K2+10*(LM3+BM1)=M2+M1+LM2+BM2","K2=10","M1=0","BM1=0","LM2=0"],"10+10*LM3=M2+BM2");
  prove("ray.nonzero_case_one",["J2≤1","1≤J2"],"J2=1");
  prove("ray.current_K_low",[...scalarConstraints,"x=10","l=0"],"n=1");
  prove("ray.K_back_after_one",["J2=1","J2+10*(LK3+1)=20+BK3","BK3≤1"],"LK3=1 ∧ BK3=1");
  prove("ray.bound_matched_input",["M2=9","BM2=1"],"M2≤9*BM2");
  prove("ray.next_K_nine",["K3+BM2≤10","BM2=1","BK3=1","10*BK3≤K3+BK4","BK4≤1"],"K3=9");
  prove("ray.growing_normalization",["K3+10*(LM4+BM2)=M3+M2+LM3+BM3","K3=9","BM2=1","M2=9","LM3=0"],"9+10*(LM4+1)=M3+9+BM3");
  prove("tail.J_after_low_zero",[...scalarConstraints,"x=0","l=0"],"n=0");
  prove("tail.C_at_most_one",["J2=0","LJ2=0","BJ2=0","LJ3=0","BJ3≤1","C2+10*(LJ3+BJ2)=2*J2+LJ2+BJ3"],"C2≤1");
  prove("tail.C_after_low_zero",["C2≤1","10*LC3≤C2+1"],"LC3=0");
  prove("tail.B_interval",["C2≤1","BC3≤1","B2=2*C2+1+BC3"],"1≤B2 ∧ B2≤4");
  prove("tail.B_after_low_zero",["B2≤4","10*LB3≤B2+1"],"LB3=0");
  prove("tail.F_interval",["1≤B2","B2≤4","BB3≤1","F2=2*B2+1+BB3"],"3≤F2 ∧ F2≤10");
  prove("room.all_strict_calls",["0<i","i+3<N"],"0<i+1 ∧ i+1<N ∧ 0<i+2 ∧ i+2<N ∧ 0<i+3 ∧ i+3<N ∧ i+3<N+1 ∧ i+4≤N");
  const atoms=[];
  for(const q of["m","k","j","c","b","f"]){
    const w=q==="m"?"N":"(N+1)";
    for(let n=0;n<=4;n++){const ix=n===0?"i":"(i+"+n+")",tag=q.toUpperCase()+n;atoms.push({term:q+" "+ix,name:tag},{term:"carry "+q+" "+ix,name:"L"+tag},{term:"backCarry "+q+" "+w+" "+ix,name:"B"+tag});}
  }
  function abstractPoint(raw){let s=indexNorm(raw).replace(/\(i\+(\d+)\+(\d+)\)/g,(_,a,b)=>"(i+"+(Number(a)+Number(b))+")");for(const a of atoms.slice().sort((a,b)=>norm(b.term).length-norm(a.term).length))s=s.split(norm(a.term)).join(a.name);return s;}
  const typedFacts=[
    ["hMNextMatched","M1=9*BM1"],["hMPreviousZero","M1=0 ∧ BM1=0"],["hMLowLast","LM2=0"],["hMGLastSmall","10+10*LM3=M2+BM2"],
    ["hJOne","J2=1"],["hKBackAfter","BK3=1"],["hKAfterNine","K3=9"],["hMGAfterSmall","9+10*(LM4+1)=M3+9+BM3"],
    ["hJZero","J2=0"],["hCOne","C2≤1"],["hBBounds","1≤B2 ∧ B2≤4"],["hFBounds","3≤F2 ∧ F2≤10"]
  ];
  typedFacts.forEach(([label,expected])=>same("new_derived_type."+label,abstractPoint(typedHave(pb,label)),expected));
  const currentFields=seq(currentPorts,12),nextFields=seq(nextPorts,12);
  eq("ports.current_coefficients",currentFields.slice(0,4).map(abstractPoint),["K0=7","J0=15","C0=10","B0=2"]);
  eq("ports.next_coefficients",nextFields.slice(0,4).map(abstractPoint),["K1=3","J1=7","C1=15","B1=11"]);
  eq("ports.next_low",nextFields.slice(4,8).map(abstractPoint),["LK2=0","LJ2=0","LC2=1","LB2=1"]);
  eq("ports.next_back",nextFields.slice(8,12).map(abstractPoint),["BK2=1","BJ2=0","BC2=0","BB2=0"]);
  same("point19.low_from_next",typedHave(pb,"hLowLast"),nextFields.slice(4,7).join(" ∧ "));
  same("point19.back_from_next",typedHave(pb,"hBackLast"),nextFields.slice(8,11).join(" ∧ "));
  ck("reuse.no_three_output_B_mismatch",!reusedImplications.some(x=>x.id==="local_inverse_next_three_B"));
  ck("scope.no_canonical_actual_assumption",!sig.type.includes("Canonical")&&!sig.type.includes("Palindrome"));
  ck("scope.no_added_F_admissibility",!checked.binders.some(b=>/Admissible.*f\b/.test(b.type)));
  ck("scope.current_source_not_admitted",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.execution.native===0);
  findings.push(
    {id:"F01",text:"The selected source is e2158, with the explicit Classical.byContradiction repair. Original3970 and the earlier one-space construction correction are preserved; no native failure is claimed."},
    {id:"F02",text:"The full30 header and complete imported audit are unchanged by the scope repair. Every audit argument is explicitly applied."},
    {id:"F03",text:"The stronger strict room i+3<N is a public premise. It is used at the SAME matched-ray start and is not silently derived from an actual24 caller."},
    {id:"F04",text:"All unchanged caller positions and the inherited current/next column prelude match the earlier843 source exactly. The changed F inputs are strict specializations."},
    {id:"F05",text:"Thirteen previously sealed arithmetic implications are reused by exact report/source pins without executing the old suite."},
    {id:"F06",text:"The new F-next2 inverse changes the following B reflected bit to0; the old F-next3 B inverse is explicitly excluded from reuse."},
    {id:"F07",text:"The SAME next K/J/C/B values are3/7/15/11, next low0011 and reflected1000. All source fields and proof uses are checked."},
    {id:"F08",text:"The existing bound10 is applied three times with the exact SAME M/K maps and the required strict domains."},
    {id:"F09",text:"The exact point19 application supplies K=10 and J≤1 at i+2 with low001/reflected100. Its prior273 source review is reused; current native custody is not rechecked."},
    {id:"F10",text:"K=10 plus the matched upper bound forces previous M=0/back0, then lowM(i+2)=0."},
    {id:"F11",text:"Both new scalar helpers are proved for all natural inputs by independent exact affine elimination. No domain sampling or author producer is used."},
    {id:"F12",text:"The growing equation at i+2 forces M=9, current reflected1 and next low0."},
    {id:"F13",text:"The J=1 subcase forces reflected K(i+3)=1 and K(i+3)=9. The growing map then supplies M(i+3)=9 and reflected M(i+3)=1."},
    {id:"F14",text:"The full14 matched-one ray receives SAME m/k/N, strict i+3<N, actual lowM(i+3)=0 and both reflected bits1. No boundary-inclusive extension or zero-ray substitution is used."},
    {id:"F15",text:"Once J(i+2)=0, the actual J/C/B maps imply C≤1, B∈[1,4] and F∈[3,10], preserving all incoming actual carry correlations."},
    {id:"F16",text:"Every final conjunction projection is checked against its exact producing type, including lowM from the first narrow helper rather than the later carry."},
    {id:"F17",text:"Explicit normalized i+2/i+3 balance types and the typed i+4 scalar arguments are checked separately. Tail constraints use their own consistent next-index atoms."},
    {id:"F18",text:"Both M predecessor phases4/13 remain in the interface. No extra future guard, canonical witness, F admissibility premise, or F15nine/ten conclusion is introduced."},
    {id:"F19",text:"The new actual N≥17 consequence is outside this source. Root-reported admission of supporting leaves does not constitute a new custody review here."},
    {id:"F20",text:"This is source/API/math review only. No native, host, source-builder, author-checker, prior-suite, DATA-producer or ref operation occurred."}
  );
  return{schema:"p196.independent.one-five-two-small.review.v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:U.pin(src),audit:U.pin(audit),check_count:checks.length,finding_count:findings.length,checks,findings,
    full_endpoint:{module,name,arity:30,binders:expected,result:sig.result},complete_applications:applications,normalizations,projections,
    universal_math:mathChecks,reused_implications:reusedImplications,reused_reviews:I.reused,scope_correction:I.files.scopeCorrection.pin,
    source_review_identified_corrections:1,reviewer_history:I.reviewer_history,execution_restrictions:I.execution};
}
