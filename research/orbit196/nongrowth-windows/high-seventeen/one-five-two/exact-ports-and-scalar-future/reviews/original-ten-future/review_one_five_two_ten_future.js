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
function reviewOneFiveTwoTenFuture(I){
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


  const apps=[],mathChecks=[],projections=[],pointContracts=[],normalized=[];
  for(const[k,v]of Object.entries(I.files)){const p=U.pin(v.raw);for(const t of["bytes","sha256","git_blob"])eq("identity."+k+"."+t,p[t],v.pin[t]);F[k]=v.raw;}
  const s=F.source,a=F.audit,module="P196.Direct196Nongrowth.OneFiveTwoTenFuture";
  const names=["three_growing_ten_small_profiles","reflected_fifteen_small_guard_impossible","two_nongrowing_zero_zero_one_bound"],arities=[21,27,15],helpers=["back_bit","growing_balance","nongrowing_balance","column_constraints"];
  eq("source.selected",U.pin(s).git_blob,"3413e5115c9d731cc4becdbfd5b0a839b055ad22");
  eq("source.import",imports(s),["P196.Foundations.LychrelDigitSums"]);eq("audit.import",imports(a),[module]);
  eq("source.publics",publics(s),names);eq("source.privates",privates(s),helpers.concat(["narrow_ten_output"]));
  for(const n of helpers)eq("primitive.literal."+n,H.block(s,n),H.block(F.primitiveDonor,n));
  eq("foundation.pin",U.pin(F.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  const oldPeer=JSON.parse(F.primitivePeer);eq("reuse.source",oldPeer.selected.source.git_blob,U.pin(F.primitiveDonor).git_blob);eq("reuse.checks",oldPeer.expected.checks,843);eq("reuse.findings",oldPeer.expected.findings,16);
  for(const raw of[s,a])has("scope."+U.pin(raw).git_blob,raw,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
  ck("source.no_escape",!/\b(sorry|admit|native_decide|unsafe|implemented_by|by_contra)\b|^axiom\s/m.test(s));
  for(const t of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])has("option."+t,s,t);
  let inverse=s;for(const[n,v]of[["Seven",7],["Eight",8]]){
    const old="by rw [h"+n+"]; decide",now="by simpa only [h"+n+"] using (show "+v+" % 5 = "+(v%5)+" from by decide)";
    eq("repair.unique_new."+n,s.split(now).length-1,1);inverse=inverse.replace(now,old);
  }
  eq("repair.whole_inverse",inverse,F.sourceR0);
  const correction=JSON.parse(F.correction);eq("repair.current_pin",correction.source,U.pin(s));eq("repair.old_pin",correction.previous,U.pin(F.sourceR0));eq("repair.audit",correction.audit,U.pin(a));eq("repair.two_edits",correction.changes,2);
  names.forEach(n=>eq("repair.public_header_literal."+n,H.signature(s,n).header,H.signature(F.sourceR0,n).header));
  const firstBase=[["f","Nat → Nat"],["a","Nat → Nat"],["e","Nat → Nat"],["d","Nat → Nat"],["N","Nat"],["i","Nat"],
    ["hf","Admissible N f"],["ha","Admissible (N+1) a"],["he","Admissible (N+2) e"],["hi0","0<i"],["hi","i<N"],
    ["hFG","carry f N=1"],["hAG","carry a (N+1)=1"],["hEG","carry e (N+2)=1"],
    ["hFA","nextColumns f N i=a i"],["hAE","nextColumns a (N+1) i=e i"],["hED","nextColumns e (N+2) i=d i"],
    ["hPrev","f(i-1)=10 ∧ a(i-1)=3 ∧ e(i-1)=10"],["hLow","carry f i=1 ∧ carry a i=0 ∧ carry e i=1"],
    ["hBackPrev","backCarry f N(i-1)=1 ∧ backCarry a(N+1)(i-1)=0 ∧ backCarry e(N+2)(i-1)=1"],["hF","f i≤11"]];
  const secondBase=[["d","Nat → Nat"],["u","Nat → Nat"],["r","Nat → Nat"],["q","Nat → Nat"],["s","Nat → Nat"],["N","Nat"],["i","Nat"],
    ["hd","Admissible N d"],["hu","Admissible N u"],["hr","Admissible N r"],["hq","Admissible N q"],["hi0","0<i"],["hi","i<N"],
    ["hDNG","carry d N=0"],["hUNG","carry u N=0"],["hRNG","carry r N=0"],["hQG","carry q N=1"],
    ["hDU","nextColumns d N i=u i"],["hUR","nextColumns u N i=r i"],["hRQ","nextColumns r N i=q i"],["hQS","nextColumns q N i=s i"],
    ["hD","d i≤9"],["hLow","carry d i=0 ∧ carry u i=1 ∧ carry r i=1 ∧ carry q i=1"],
    ["hBack","backCarry d N i=1 ∧ backCarry u N i=1 ∧ backCarry r N i=0"],
    ["hQPrev","q(i-1)=15"],["hQBackPrev","backCarry q N(i-1)=1"],["hResidue","s i%5≠2 ∧ s i%5≠3"]];
  const thirdBase=[["d","Nat → Nat"],["u","Nat → Nat"],["r","Nat → Nat"],["N","Nat"],["i","Nat"],["hd","Admissible N d"],["hu","Admissible N u"],["hr","Admissible N r"],["hi","i<N"],
    ["hDNG","carry d N=0"],["hUNG","carry u N=0"],["hDU","nextColumns d N i=u i"],["hUR","nextColumns u N i=r i"],["hLow","carry d i=0 ∧ carry u i=1"],
    ["hBack","backCarry d N i=0 ∧ backCarry u N i=0 ∧ backCarry r N i=1"]];
  const rowValues=[[6,7,10,2,0,1,1],[7,8,11,3,0,1,1],[8,9,12,4,0,1,1],[9,0,3,4,1,0,0]];
  const rowTypes=rowValues.map(([f,a,e,d,nf,ne,be])=>"f i="+f+" ∧ a i="+a+" ∧ e i="+e+" ∧ d i="+d+" ∧ carry f(i+1)="+nf+" ∧ carry e(i+1)="+ne+" ∧ backCarry e(N+2)i="+be);
  const results=["a i≤9 ∧ e i≤13 ∧ d i≤9 ∧ carry a(i+1)=0 ∧ (2≤d i ∧ d i≤4 → backCarry f N i=0 ∧ backCarry a(N+1)i=0 ∧ ("+rowTypes.map(x=>"("+x+")").join(" ∨ ")+"))","False","2≤d i ∧ d i≤4"];
  const domains=[firstBase,secondBase,thirdBase],metadata=JSON.parse(F.metadataR0),examples=auditExamples(a),signatures=[];
  eq("metadata.historical_source",metadata.source,U.pin(F.sourceR0));eq("metadata.current_audit",metadata.audit,U.pin(a));eq("metadata.arities",metadata.endpoints.map(x=>x.arity),arities);eq("audit.count",examples.length,3);
  names.forEach((n,t)=>{
    const sig=typecheck("public."+n,s,n,domains[t],results[t]).sig;signatures.push(sig);
    const ex=H.signature(examples[t],"",true);same("audit.domain."+n,ex.binders,sig.binders);same("audit.result."+n,ex.result,sig.result);
    apps.push(application("audit.application."+n,examples[t],module+"."+n,sig,domains[t].map(x=>x[0])));
    same("audit.whole_application."+n,examples[t].slice(ex.header.length),":= by exact "+module+"."+n+" "+domains[t].map(x=>x[0]).join(" "));
    eq("metadata.header."+n,metadata.endpoints[t].header,sig.header);eq("metadata.arguments."+n,metadata.endpoints[t].arguments,domains[t].map(x=>x[0]));eq("metadata.result."+n,metadata.endpoints[t].return_type,sig.result);
    has("audit.print."+n,a,"#print axioms "+module+"."+n);
  });
  const narrow={vars:["x","y","n","b","bn"],props:[["_hX","x≤17"],["_hN","n≤1"],["_hB","b≤1"],["_hBN","bn≤1"],["_hLowLo","10*n≤x+1"],["_hLowHi","x+1≤10*n+9"],["_hBackLo","10*b≤x+bn"],["_hBackHi","x+bn≤10*b+9"],["_hMap","y+10*n=x+1+b"]],result:"y≤9"};
  typecheck("private.narrow_ten_output",H.block(s,"narrow_ten_output").replace(/^private /,""),"narrow_ten_output",narrow.vars.map(x=>[x,"Nat"]).concat(narrow.props),narrow.result);
  same("private.narrow_proof",body(H.block(s,"narrow_ten_output").replace(/^private /,""),"narrow_ten_output"),":= by omega");
  ck("private.proof_labels",narrow.props.length===9&&narrow.props.every(x=>x[0].startsWith("_h")));
  const cc=psig(s,"column_constraints"),ng=psig(s,"nongrowing_balance"),gg=psig(s,"growing_balance");
  same("primitive.CC",cc.result,"q i≤18 ∧ carry q i≤1 ∧ carry q(i+1)≤1 ∧ backCarry q L i≤1 ∧ backCarry q L(i+1)≤1 ∧ 10*carry q(i+1)≤q i+carry q i ∧ q i+carry q i≤10*carry q(i+1)+9 ∧ 10*backCarry q L i≤q i+backCarry q L(i+1) ∧ q i+backCarry q L(i+1)≤10*backCarry q L i+9");
  same("primitive.NG",ng.result,"nextColumns q L i+10*(carry q(i+1)+backCarry q L i)=2*q i+carry q i+backCarry q L(i+1)");
  same("primitive.G",gg.result,"nextColumns q L i+10*(carry q(i+1)+backCarry q L(i-1))=q i+q(i-1)+carry q i+backCarry q L i");
  same("Foundation.low",H.signature(F.foundation,"column_equation").result,"output q i+10*carry q(i+1)=q i+carry q i");
  same("Foundation.back",H.signature(F.foundation,"back_column_equation").result,"backOutput q L i+10*backCarry q L i=q i+backCarry q L(i+1)");
  const schemas=[
    [["f","N","hf","hi","hFG","hFA","a","G"],["a","(N+1)","ha","(by omega)","hAG","hAE","e","G"],["e","(N+2)","he","(by omega)","hEG","hED","d","G"]],
    [["d","N","hd","hi","hDNG","hDU","u","NG"],["u","N","hu","hi","hUNG","hUR","r","NG"],["r","N","hr","hi","hRNG","hRQ","q","NG"],["q","N","hq","hi","hQG","hQS","s","G"]],
    [["d","N","hd","hi","hDNG","hDU","u","NG"],["u","N","hu","hi","hUNG","hUR","r","NG"],["r","N","hr","hi",null,null,null,null]]
  ];
  const cols=[{}, {}, {}],maps=[{}, {}, {}];
  function absPoint(raw,row,width,out,grow){
    const m={};m[norm("backCarry "+row+" "+width+"(i+1)")]="z"+row;m[norm("backCarry "+row+" "+width+"(i-1)")]="p"+row;m[norm("backCarry "+row+" "+width+" i")]="b"+row;
    m[norm("carry "+row+"(i+1)")]="n"+row;m[norm("carry "+row+" i")]="l"+row;m[norm(row+"(i-1)")]="P"+row;m[norm(row+" i")]=row.toUpperCase();
    if(out)m[norm(out+" i")]=out.toUpperCase();
    let z=norm(raw);for(const[k,v]of Object.entries(m).sort((a,b)=>b[0].length-a[0].length))z=z.split(k).join(v);return z;
  }
  schemas.forEach((rows,t)=>{
    const bd=body(s,names[t]);
    for(const[row,width,adm,room,grow,map,out,mode]of rows){
      const label="h"+row.toUpperCase()+"C",line=bd.slice(bd.indexOf("have "+label+" :="));
      apps.push(application(names[t]+".CC."+row,line,"column_constraints",cc,[row,width,"i",adm,room]));
      const c=X.subst(cc.result,{q:row,L:width});cols[t][label]=c;
      const ac=absPoint(c,row,width);const Q=row.toUpperCase();
      same("abstraction."+t+"."+row+".CC",ac,Q+"≤18 ∧ l"+row+"≤1 ∧ n"+row+"≤1 ∧ b"+row+"≤1 ∧ z"+row+"≤1 ∧ 10*n"+row+"≤"+Q+"+l"+row+" ∧ "+Q+"+l"+row+"≤10*n"+row+"+9 ∧ 10*b"+row+"≤"+Q+"+z"+row+" ∧ "+Q+"+z"+row+"≤10*b"+row+"+9");
      let am=null;
      if(mode){
        const ml="h"+row.toUpperCase()+"M",mline=bd.slice(bd.indexOf("have "+ml+" :=")),helper=mode==="G"?"growing_balance":"nongrowing_balance",ds=mode==="G"?gg:ng;
        apps.push(application(names[t]+"."+mode+"."+row,mline,helper,ds,mode==="G"?[row,width,"i",adm,"hi0",room,grow]:[row,width,"i",adm,room,grow]));
        has("rewrite."+t+"."+row,bd,"rw ["+map+"] at "+ml);
        const raw=X.subst(ds.result,{q:row,L:width}).replace("nextColumns "+row+" "+width+" i",out+" i");maps[t][ml]=raw;am=absPoint(raw,row,width,out,mode==="G");
        const expected=mode==="G"?out.toUpperCase()+"+10*(n"+row+"+p"+row+")="+Q+"+P"+row+"+l"+row+"+b"+row:out.toUpperCase()+"+10*(n"+row+"+b"+row+")=2*"+Q+"+l"+row+"+z"+row;
        same("abstraction."+t+"."+row+".map",am,expected);
      }
      pointContracts.push({endpoint:names[t],row,width,column:c,abstract_column:ac,map:mode?maps[t]["h"+row.toUpperCase()+"M"]:null,abstract_map:am});
    }
  });
  function typed(b,label){const p=b.indexOf("have "+label+" :");if(p<0)throw Error("Missing typed "+label);const at=b.indexOf(":",p),end=b.indexOf(":=",at);return b.slice(at+1,end).trim();}
  const b1=body(s,names[0]),b2=body(s,names[1]),b3=body(s,names[2]);
  const firstTyped=[
    ["hFN","a i+10*carry f(i+1)=f i+1+backCarry f N i"],
    ["hAN","e i+10*carry a(i+1)=a i+3+backCarry a(N+1)i"],
    ["hEN","d i+10*carry e(i+1)=e i+1+backCarry e(N+2)i"],
    ["hANextZero","carry a(i+1)=0"],["hEBounds","3≤e i ∧ e i≤13"],["hEValues","e i=3 ∨ e i=10 ∨ e i=11 ∨ e i=12"]];
  firstTyped.forEach(([label,t])=>{same("typed.first."+label,typed(b1,label),t);normalized.push({endpoint:names[0],label,type:t});});
  const nSig=psig(s,"narrow_ten_output");
  for(const[label,row,out,width,col,last]of[["hAUpper","f","a","N","hFC","hFN"],["hDUpper","e","d","(N+2)","hEC","hEN"]]){
    const callsrc=b1.slice(b1.indexOf("have "+label+" :="));
    const args=["("+row+" i)","("+out+" i)","(carry "+row+" (i+1))","(backCarry "+row+" "+width+" i)","(backCarry "+row+" "+width+" (i+1))","(by omega)",col+".2.2.1",col+".2.2.2.1",col+".2.2.2.2.1","(by omega)","(by omega)",col+".2.2.2.2.2.2.2.1",col+".2.2.2.2.2.2.2.2",last];
    apps.push(application("narrow.call."+label,callsrc,"narrow_ten_output",nSig,args));
    for(const[path,want]of[[[2,2,1],"carry "+row+"(i+1)≤1"],[[2,2,2,1],"backCarry "+row+" "+width+" i≤1"],[[2,2,2,2,1],"backCarry "+row+" "+width+"(i+1)≤1"],[[2,2,2,2,2,2,2,1],"10*backCarry "+row+" "+width+" i≤"+row+" i+backCarry "+row+" "+width+"(i+1)"],[[2,2,2,2,2,2,2,2],row+" i+backCarry "+row+" "+width+"(i+1)≤10*backCarry "+row+" "+width+" i+9"]]){
      const got=X.project(cols[0][col],path);same("narrow.projection."+label+"."+path.join(""),got,want);projections.push({label:col,path,type:got});
    }
  }
  has("first.final_common",b1,"refine ⟨hAUpper,hEBounds.2,hDUpper,hANextZero,?_⟩");
  has("first.conditional_only",b1,"intro hD");same("first.four_branch_split",b1.slice(b1.indexOf("rcases hEValues")),"rcases hEValues with hThree | hTen | hEleven | hTwelve <;> omega");
  const secondTyped=[["hDNine","d i=9 ∧ carry d(i+1)=0 ∧ backCarry d N(i+1)=1"],["hUNine","u i=9 ∧ carry u(i+1)=1 ∧ backCarry u N(i+1)=1"],["hRZero","r i=0 ∧ carry r(i+1)=0"],["hQSmall","(q i=1 ∨ q i=2) ∧ carry q(i+1)=0 ∧ backCarry q N i=0"],["hSBad","s i=7 ∨ s i=8"]];
  secondTyped.forEach(([label,t])=>{same("typed.second."+label,typed(b2,label),t);normalized.push({endpoint:names[1],label,type:t});});
  for(const[n,v,res,proj]of[["Seven",7,2,1],["Eight",8,3,2]]){
    eq("closed_mod."+v,Number(BigInt(v)%5n),res);
    has("closed_mod.proof."+v,b2,"exact hResidue."+proj+" (by simpa only [h"+n+"] using (show "+v+" % 5 = "+res+" from by decide))");
    same("closed_mod.guard."+v,X.project(secondBase.find(x=>x[0]==="hResidue")[1],[proj]),"s i%5≠"+res);
  }
  ck("third.no_residue_caller",!thirdBase.some(x=>x[0]==="hResidue"));ck("third.no_residue_proof",!/%|hResidue/.test(b3));
  same("third.final",b3.trim().split("\n").at(-1),"omega");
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


  function atoms(t){const p=splitMaybe(t,"∧");return p?[...atoms(p[0]),...atoms(p[1])]:[X.strip(t)];}
  function abstractAll(raw,t){
    const pairs=[];
    for(const[row,width]of schemas[t]){
      for(const[x,y]of[
        ["backCarry "+row+" "+width+"(i+1)","z"+row],["backCarry "+row+" "+width+"(i-1)","p"+row],["backCarry "+row+" "+width+" i","b"+row],
        ["carry "+row+"(i+1)","n"+row],["carry "+row+" i","l"+row],[row+"(i-1)","P"+row],[row+" i",row.toUpperCase()]
      ])pairs.push([norm(x),y]);
    }
    for(const out of t===0?["d"]:t===1?["s"]:[])pairs.push([norm(out+" i"),out.toUpperCase()]);
    let z=norm(raw);for(const[x,y]of pairs.sort((a,b)=>b[0].length-a[0].length))z=z.split(x).join(y);return z;
  }
  const factSets=[new Set(),new Set(),new Set()];
  function add(set,p){for(const x of atoms(p))set.add(norm(x));return p;}
  for(let t=0;t<3;t++){
    for(const p of pointContracts.filter(x=>x.endpoint===names[t])){
      add(factSets[t],p.abstract_column);if(p.abstract_map)add(factSets[t],p.abstract_map);
    }
    for(const[h,prop]of domains[t])if(["hPrev","hLow","hBackPrev","hF","hD","hBack","hQPrev","hQBackPrev"].includes(h))add(factSets[t],abstractAll(prop,t));
  }
  const provenance=[];
  function stage(t,id,positive,target,bits=[],set=factSets[t]){
    positive.forEach((p,j)=>ck("scope."+id+"."+j,atoms(p).every(x=>set.has(norm(x))),{fact:p}));
    prove(id,positive,target,bits);add(set,target);provenance.push({id,endpoint:names[t],assumptions:positive,derived:target});return target;
  }
  function inheritedScalar(id,t,row,out,set=factSets[t]){
    const subst={x:row.toUpperCase(),y:out.toUpperCase(),n:"n"+row,b:"b"+row,bn:"z"+row},positive=narrow.props.map(x=>X.subst(x[1],subst)),target=X.subst(narrow.result,subst);
    positive.forEach((p,j)=>ck("narrow_scope."+id+"."+j,set.has(norm(p)),{fact:p}));
    add(set,target);provenance.push({id,endpoint:names[t],source_private:"narrow_ten_output",full_actual_contract:positive,derived:target});
  }
  prove("private.narrow_ten_output",narrow.props.map(x=>x[1]),narrow.result,["n","b"]);
  prove("room.strict_extended",["i<N"],"i<N+1 ∧ i<N+2");
  stage(0,"growing.F_normalized",["A+10*(nf+pf)=F+Pf+lf+bf","Pf=10","lf=1","pf=1"],"A+10*nf=F+1+bf");
  stage(0,"growing.A_normalized",["E+10*(na+pa)=A+Pa+la+ba","Pa=3","la=0","pa=0"],"E+10*na=A+3+ba");
  stage(0,"growing.E_normalized",["D+10*(ne+pe)=E+Pe+le+be","Pe=10","le=1","pe=1"],"D+10*ne=E+1+be");
  stage(0,"growing.F_scalar_bound",["F≤11"],"F≤17");
  stage(0,"growing.F_low_arguments",["10*nf≤F+lf","F+lf≤10*nf+9","lf=1"],"10*nf≤F+1 ∧ F+1≤10*nf+9");
  inheritedScalar("A_upper",0,"f","a");
  stage(0,"growing.A_next_zero",["A≤9","10*na≤A+la","la=0"],"na=0");
  stage(0,"growing.E_bounds",["E+10*na=A+3+ba","na=0","A≤9","ba≤1"],"3≤E ∧ E≤13");
  stage(0,"growing.E_scalar_bound",["E≤13"],"E≤17");
  stage(0,"growing.E_low_arguments",["10*ne≤E+le","E+le≤10*ne+9","le=1"],"10*ne≤E+1 ∧ E+1≤10*ne+9");
  inheritedScalar("D_upper",0,"e","d");
  const conditional=new Set(factSets[0]);add(conditional,"2≤D ∧ D≤4");
  stage(0,"growing.complete_E_cases",["3≤E","E≤13","2≤D","D≤4","ne≤1","be≤1","ze≤1","10*ne≤E+1","E+1≤10*ne+9","10*be≤E+ze","E+ze≤10*be+9","D+10*ne=E+1+be"],"E=3 ∨ E=10 ∨ E=11 ∨ E=12",["ne","be"],conditional);
  const order=[3,10,11,12],rowByE=new Map(rowValues.map(r=>[r[2],r]));
  for(const ev of order){
    const set=new Set(conditional),row=rowByE.get(ev);add(set,"E="+ev);
    const[fv,av,,dv,nfv,nev,bev]=row;
    stage(0,"growing.E"+ev+".D_ports",["E="+ev,"D+10*ne=E+1+be","10*ne≤E+1","E+1≤10*ne+9","10*be≤E+ze","E+ze≤10*be+9","ze≤1","be≤1"],"D="+dv+" ∧ ne="+nev+" ∧ be="+bev,["be"],set);
    stage(0,"growing.E"+ev+".A_ports",["E="+ev,"E+10*na=A+3+ba","na=0","A≤9","za≤1","10*ba≤A+za","ba≤1"],"A="+av+" ∧ ba=0",["ba"],set);
    stage(0,"growing.E"+ev+".F_ports",["A="+av,"A+10*nf=F+1+bf","F≤11","nf≤1","bf≤1","zf≤1","10*nf≤F+1","F+1≤10*nf+9","10*bf≤F+zf","F+zf≤10*bf+9"],"F="+fv+" ∧ nf="+nfv+" ∧ bf=0",["nf","bf"],set);
    const actualRow="F="+fv+" ∧ A="+av+" ∧ E="+ev+" ∧ D="+dv+" ∧ nf="+nfv+" ∧ ne="+nev+" ∧ be="+bev;
    const expectedRow=abstractAll(rowTypes[rowValues.indexOf(row)],0);same("row.public_correlation."+ev,actualRow,expectedRow);
    ck("row.complete."+ev,atoms(actualRow+" ∧ bf=0 ∧ ba=0").every(x=>set.has(norm(x))),{full_row:actualRow,common_current_reflected:"bf=0 ∧ ba=0"});
  }
  stage(1,"reflected.D_nine",["D≤9","bd=1","zd≤1","10*bd≤D+zd","10*nd≤D+ld","ld=0"],"D=9 ∧ nd=0 ∧ zd=1");
  stage(1,"reflected.U_value",["U+10*(nd+bd)=2*D+ld+zd","D=9","nd=0","bd=1","ld=0","zd=1"],"U=9");
  stage(1,"reflected.U_ports",["U=9","10*nu≤U+lu","U+lu≤10*nu+9","lu=1","bu=1","10*bu≤U+zu","zu≤1"],"nu=1 ∧ zu=1");
  stage(1,"reflected.R_value",["R+10*(nu+bu)=2*U+lu+zu","nu=1","bu=1","U=9","lu=1","zu=1"],"R=0");
  stage(1,"reflected.R_next_low",["R=0","lr=1","10*nr≤R+lr"],"nr=0");
  stage(1,"reflected.Q_values",["Q+10*(nr+br)=2*R+lr+zr","nr=0","br=0","R=0","lr=1","zr≤1"],"Q=1 ∨ Q=2");
  stage(1,"reflected.Q_ports",["Q=1 ∨ Q=2","10*nq≤Q+lq","lq=1","10*bq≤Q+zq","zq≤1"],"nq=0 ∧ bq=0");
  stage(1,"reflected.S_forbidden_values",["S+10*(nq+pq)=Q+Pq+lq+bq","Q=1 ∨ Q=2","nq=0","pq=1","Pq=15","lq=1","bq=0"],"S=7 ∨ S=8");
  stage(2,"unguarded.D_back_upper",["D+zd≤10*bd+9","bd=0"],"D≤9");
  stage(2,"unguarded.D_next_low",["D≤9","10*nd≤D+ld","ld=0"],"nd=0");
  stage(2,"unguarded.U_back_upper",["U+zu≤10*bu+9","bu=0"],"U≤9");
  stage(2,"unguarded.D_upper_four",["U+10*(nd+bd)=2*D+ld+zd","nd=0","bd=0","ld=0","U≤9"],"D≤4");
  stage(2,"unguarded.R_lower_nine",["10*br≤R+zr","br=1","zr≤1"],"9≤R");
  stage(2,"unguarded.U_lower_four",["R+10*(nu+bu)=2*U+lu+zu","bu=0","lu=1","zu≤1","9≤R"],"4≤U");
  stage(2,"unguarded.D_lower_two",["U+10*(nd+bd)=2*D+ld+zd","nd=0","bd=0","ld=0","zd≤1","4≤U"],"2≤D");
  for(const atom of["backCarry f N(i+1)","backCarry a(N+1)(i+1)","backCarry e(N+2)(i+1)"])ck("first.following_back_unassigned."+atom,!norm(signatures[0].result).includes(norm(atom)));
  findings.push(
    {id:"scope",statement:"Selected Foundation-only full21/27/15 source is independently reviewed; prior843 primitives and author227 evidence are not rerun."},
    {id:"repair",statement:"Exactly two potentially trailing decide scripts are replaced by simpa-only applications of explicit closed remainder equalities. The whole inverse is exact to6118; every public type and the whole audit remain unchanged."},
    {id:"imports",statement:"The only import is exact P196.Foundations.LychrelDigitSums. Four private primitives are literal reviewed copies; no unresolved alias or private imported-name dependency occurs."},
    {id:"full21",statement:"The first21 arguments retain SAME F/A/E/D, widthsN/N+1/N+2,0<i<N, three growth bits and three current-column maps. Previous coefficients10/3/10, incoming lows101 and previous reflected101 are explicit."},
    {id:"scalar",statement:"The new narrow_ten_output implication is universally checked over Nat with its exact nine hypotheses, including all actual current/next reflected bounds. It gives the two output upper bounds without choosing reflected-after bits."},
    {id:"upper_bounds",statement:"F≤11 gives A≤9, next A-low0, E3..13 and D≤9. The independently checked substitutions and full14-argument scalar calls preserve actual indices i/i+1."},
    {id:"conditional",statement:"The four profiles are conditional on D2..4, not unconditional. Complete E3/10/11/12 branches prove F6/7/8/9 with exact A/E/D and carry correlations."},
    {id:"first_free_bits",statement:"Following reflected F/A/E bits remain actual variables and are not assigned by the conclusion. The incoming and current reflected bits must not be conflated."},
    {id:"full27",statement:"The second endpoint has27 explicit arguments and requires both SAME S residues to avoid2 and3. Its D≤9 and incoming/reflected frames force D9,U9,R0,Q1or2,S7or8."},
    {id:"guard_use",statement:"The final two explicit closed modulo equalities contradict exactly hResidue.1 and hResidue.2. Neither exclusion is dropped or inferred from an unrelated inlet carry."},
    {id:"full15",statement:"The third15-argument endpoint uses only D/U nongrowth, two maps, lows01 and reflected001. It proves D2..4 with no residue or Q premise."},
    {id:"boundary",statement:"All supplied maps are at the SAME interior i. The full15 endpoint needs only i<N; growth endpoints retain0<i. No i+1<N or stronger public room premise is added."},
    {id:"API",statement:"All primitive and private scalar applications plus all three imported examples are checked at complete arity. Actual CC projections and normalized map identities are tied to exact source statements."},
    {id:"audit",statement:"Each imported example reproduces the entire caller domain and return, explicitly applies every argument, and prints the qualified theorem axioms."},
    {id:"metadata_history",statement:"Frozen R0 metadata and author reproduction stay literal. The exact correction artifact selects3413 and binds the unchanged audit; historical source6118 is not overwritten."},
    {id:"mathematics",statement:"Independent universal Nat affine implications and complete explicitly bounded bit partitions are used. No Root producer, source author checker, old suite, finite-word graph or model search is replayed."},
    {id:"state",statement:"All four correlated growing branches and the separate guarded/unguarded conclusions remain distinct. No actual original24 assumptions or196 reachability conclusion is introduced."},
    {id:"native",statement:"PASS_SOURCE_ONLY_UNCOMPILED. The preventive proof edit has no claimed native failure. Public omega proof scripts remain unexecuted; this review supplies no runtime guarantee or kernel acceptance."}
  );
  return{schema:"p196-independent-one-five-two-ten-future-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,finding_count:findings.length,counts:{public_endpoints:3,arities,explicit_arguments:63,new_scalar_contracts:1,complete_calls:apps.length,column_projections:projections.length,universal_implications:mathChecks.length,counterexample_clauses:mathChecks.reduce((n,c)=>n+c.runs.length,0)},selected:{source:U.pin(s),audit:U.pin(a)},checks,applications:apps,point_contracts:pointContracts,projections,normalized_types:normalized,mathematical_certificates:mathChecks,derivation_provenance:provenance,findings,reuse:I.reuse,limits:I.limits,execution:I.execution};
}
