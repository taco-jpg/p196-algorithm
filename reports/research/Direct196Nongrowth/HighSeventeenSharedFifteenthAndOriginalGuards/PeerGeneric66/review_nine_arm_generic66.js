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

function reviewNineArmGeneric66(I){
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

  const apps=[],mathChecks=[];
  for(const[k,v]of Object.entries(I.files)){for(const field of ["bytes","sha256","git_blob"])eq("identity."+k+"."+field,U.pin(v.raw)[field],v.pin[field]);F[k]=v.raw;}
  eq("execution.native",I.execution.native,0);eq("execution.host",I.execution.host,0);
  const o=F.olderSource,u=F.futureSource;
  const oldName="matched_seven_four_five_following",growName="three_growing_five_nine_large_next",ngName="nongrowing_one_zero_zero_backs_upper";
  eq("public.older",publics(o),[oldName]);eq("public.future",publics(u),[growName,ngName]);
  eq("imports.older",imports(o),["P196.Direct196Nongrowth.OlderHighAdjacentBounds","P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay"]);
  eq("imports.future",imports(u),["P196.Foundations.LychrelDigitSums"]);
  for(const[label,s]of[["older",o],["future",u]]){
    eq(label+".private_closure",privates(s),["back_bit","growing_balance","nongrowing_balance","column_constraints"]);
    for(const n of privates(s))eq(label+".literal_helper."+n,H.block(s,n),H.block(F.reviewed_helper_donor,n));
    has(label+".scopes",s,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
    for(const bad of[/\bsorry\b/,/\badmit\b/,/\bnative_decide\b/,/^axiom\s/m])ck(label+".no_"+bad.toString(),!bad.test(s));
  }
  const expectedOlder=[
    ["m","Nat → Nat"],["k","Nat → Nat"],["j","Nat → Nat"],["c","Nat → Nat"],["b","Nat → Nat"],["f","Nat → Nat"],["N","Nat"],["i","Nat"],
    ["hm","Admissible N m"],["hk","Admissible (N+1) k"],["hj","Admissible (N+1) j"],["hc","Admissible (N+1) c"],["hb","Admissible (N+1) b"],
    ["hRoom","i+1<N"],["hMG","carry m N=1"],["hKNG","carry k (N+1)=0"],["hJNG","carry j (N+1)=0"],["hCNG","carry c (N+1)=0"],["hBNG","carry b (N+1)=0"],
    ["hMK","∀ r, r<N → nextColumns m N r=k r"],["hKJ","nextColumns k (N+1) (i+1)=j (i+1)"],["hJC","nextColumns j (N+1) (i+1)=c (i+1)"],["hCB","nextColumns c (N+1) (i+1)=b (i+1)"],["hBF","nextColumns b (N+1) (i+1)=f (i+1)"],
    ["hPhase","m i=7+9*backCarry m N i ∧ carry m (i+1)=backCarry m N i"],
    ["hLow","carry k (i+1)=0 ∧ carry j (i+1)=1 ∧ carry c (i+1)=0 ∧ carry b (i+1)=0"],
    ["hBack","backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=1 ∧ backCarry c (N+1) (i+1)=1"],
    ["hCurrent","f i=4+backCarry b (N+1) (i+1)"]
  ];
  const olderResult=String.raw`
    i+2<N ∧ m i=7 ∧ m (i+1)=9 ∧ carry m (i+1)=0 ∧ carry m (i+2)=0 ∧
    backCarry m N i=0 ∧ backCarry m N (i+1)=1 ∧ backCarry m N (i+2)=1 ∧
    k (i+1)=17 ∧ j (i+1)=14 ∧ backCarry k (N+1) (i+2)=0 ∧
    (f i=5 → c (i+1)=9 ∧ b (i+1)=9 ∧ f (i+1)=9 ∧
      backCarry j (N+1) (i+2)=0 ∧ backCarry c (N+1) (i+2)=1 ∧ backCarry b (N+1) (i+2)=1) ∧
    (f i=4 → ((c (i+1)=9 ∧ b (i+1)=9 ∧ f (i+1)=18 ∧
      backCarry j (N+1) (i+2)=0 ∧ backCarry c (N+1) (i+2)=1 ∧ backCarry b (N+1) (i+2)=0) ∨
      (c (i+1)=10 ∧ b (i+1)=backCarry c (N+1) (i+2) ∧
       f (i+1)=2*backCarry c (N+1) (i+2)+backCarry b (N+1) (i+2) ∧ f (i+1)≤3 ∧
       backCarry j (N+1) (i+2)=1)))`;
  const expectedGrow=[
    ["f","Nat → Nat"],["a","Nat → Nat"],["e","Nat → Nat"],["d","Nat → Nat"],["L","Nat"],["i","Nat"],
    ["hf","Admissible L f"],["ha","Admissible (L+1) a"],["he","Admissible (L+2) e"],["hRoom","i+1<L"],
    ["hFG","carry f L=1"],["hAG","carry a (L+1)=1"],["hEG","carry e (L+2)=1"],
    ["hFA","nextColumns f L (i+1)=a (i+1)"],["hAE","nextColumns a (L+1) (i+1)=e (i+1)"],["hED","nextColumns e (L+2) (i+1)=d (i+1)"],
    ["hCurrent","f i=5 ∧ backCarry f L i=0 ∧ carry f (i+1)=0"],
    ["hAEPrevious","a i=8 ∧ e i=17 ∧ backCarry a (L+1) i=0 ∧ backCarry e (L+2) i=1"],
    ["hNextLow","carry a (i+1)=0 ∧ carry e (i+1)=1"],["hFNext","f (i+1)=9"]
  ];
  const growResult="a (i+1)=14+backCarry f L (i+1) ∧ e (i+1)=13+backCarry f L (i+1) ∧ d (i+1)=12+backCarry f L (i+1) ∧ 12≤d (i+1) ∧ d (i+1)≤13 ∧ backCarry a (L+1) (i+1)=1 ∧ backCarry e (L+2) (i+1)=1 ∧ carry f (i+2)=0 ∧ carry a (i+2)=1 ∧ carry e (i+2)=1";
  const expectedNG=[
    ["d","Nat → Nat"],["u","Nat → Nat"],["r","Nat → Nat"],["L","Nat"],["i","Nat"],
    ["hd","Admissible L d"],["hu","Admissible L u"],["hr","Admissible L r"],["hi","i<L"],
    ["hDNG","carry d L=0"],["hUNG","carry u L=0"],
    ["hDU","nextColumns d L i=u i"],["hUR","nextColumns u L i=r i"],
    ["hDLow","carry d i=1"],["hULow","carry u i=0"],["hDBack","backCarry d L i=1"],["hUBack","backCarry u L i=0"],["hRBack","backCarry r L i=0"]
  ];
  const ngResult="d i≤11 ∧ u i≤4 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0";
  const os=typecheck("older28",o,oldName,expectedOlder,olderResult).sig,
    gs=typecheck("growing20",u,growName,expectedGrow,growResult).sig,
    ns=typecheck("nongrowing18",u,ngName,expectedNG,ngResult).sig;
  for(const[audit,module,entries]of[
    [F.olderAudit,"P196.Direct196Nongrowth.HighSeventeenFourFiveOlderFollowing",[[oldName,os]]],
    [F.futureAudit,"P196.Direct196Nongrowth.HighSeventeenFiveNineNext",[[growName,gs],[ngName,ns]]]
  ]){
    eq("audit.import."+module,imports(audit),[module]);const ex=auditExamples(audit);eq("audit.count."+module,ex.length,entries.length);
    entries.forEach(([name,sig],j)=>{
      const es=H.signature(ex[j],"",true);
      same("audit.complete_universal."+name,es.result,"∀ "+sig.binders.trim()+", "+sig.result);
      same("audit.complete_function_application."+name,ex[j].slice(es.header.length),":= by exact "+module+"."+name);
      has("audit.axioms."+name,audit,"#print axioms "+module+"."+name);
    });
    has("audit.scope."+module,audit,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
  }
  const constr=psig(o,"column_constraints"),grow=psig(o,"growing_balance"),ng=psig(o,"nongrowing_balance"),
    ob=body(o,oldName),gb=body(u,growName),nb=body(u,ngName);
  function inorm(s){let t=norm(s);for(let j=0;j<3;j++)t=t.replace(/\(\(i\+(\d+)\)\+(\d+)\)/g,(_,a,b)=>"(i+"+(+a + +b)+")");return t;}
  function assertChange(id,src,label,expected){
    const p=src.indexOf("have "+label+" :=");if(p<0)throw Error("Missing have "+label);
    const rest=src.slice(p),m=/\bchange\s+([\s\S]*?)\s+at\s+(\w+)/.exec(rest);
    ck(id+".found",!!m);eq(id+".label",m[2],label);eq(id+".type",inorm(m[1]),inorm(expected));
  }
  function at(n){return n===0?"i":"(i+"+n+")";}
  function constraints(q,L,n){return X.subst(constr.result,{q,L,i:at(n)});}
  function nextEq(q,L,n,out){return X.subst(ng.result,{q,L,i:at(n)}).replace("nextColumns "+q+" "+L+" "+at(n),out+" "+at(n));}
  function growEq(q,L,n,out){return X.subst(grow.result,{q,L,i:at(n)}).replace("nextColumns "+q+" "+L+" "+at(n),out+" "+at(n)).replaceAll("("+at(n)+" - 1)",at(n-1));}
  function ccall(label,src,q,L,n,adm,room="(by omega)",change=true){
    const sub=src.slice(src.indexOf("have "+label+" :="));
    apps.push(application("column."+label+"."+q+"."+n,sub,"column_constraints",constr,[q,L,at(n),adm,room]));
    if(change)assertChange("column.normalized."+label+"."+q+"."+n,src,label,constraints(q,L,n));
  }
  for(const [label,q,L,n,adm]of[["hK","k","(N+1)",1,"hk"],["hJ","j","(N+1)",1,"hj"],["hC","c","(N+1)",1,"hc"],["hB","b","(N+1)",1,"hb"],["hM1","m","N",1,"hm"],["hM2","m","N",2,"hm"],["hK2","k","(N+1)",2,"hk"]])ccall(label,ob,q,L,n,adm);
  for(const [label,q,adm,map]of[["hKEq","k","hk","hKJ"],["hJEq","j","hj","hJC"],["hCEq","c","hc","hCB"],["hBEq","b","hb","hBF"]]){
    apps.push(application("ng."+label,ob.slice(ob.indexOf("have "+label+" :=")),"nongrowing_balance",ng,[q,"(N+1)","(i+1)",adm,"(by omega)","h"+q.toUpperCase()+"NG"]));
    const out={k:"j",j:"c",c:"b",b:"f"}[q];assertChange("ng.normalized."+label,ob,label,nextEq(q,"(N+1)",1,out));has("ng.map."+label,ob,"rw ["+map+"] at "+label);
  }
  for(const[label,n,room]of[["hMEq",1,"hRoom"],["hMEq2",2,"hFurther"]]){
    apps.push(application("grow."+label,ob.slice(ob.indexOf("have "+label+" :=")),"growing_balance",grow,["m","N",at(n),"hm","(by omega)",room,"hMG"]));
    const exp="k "+at(n)+"+10*(carry m "+at(n+1)+"+backCarry m N "+at(n-1)+")=m "+at(n)+"+m "+at(n-1)+"+carry m "+at(n)+"+backCarry m N "+at(n);
    assertChange("grow.normalized."+label,ob,label,exp);
  }
  const bound=H.signature(F.bounds,"growing_next_bound_of_matched_previous");
  apps.push(application("older.bound10",ob,"OlderHighAdjacentBounds.growing_next_bound_of_matched_previous",bound,["m","k","N","i","7","hm","hMG","(hMK (i+1) hRoom)","hRoom","(by omega)"]));
  has("bound.result_normalized",ob,"change k (i+1)+backCarry m N i≤17 at hBound");
  const ray=H.signature(F.one_ray,"growing_matched_nine_ray_impossible");
  apps.push(application("older.ray14",ob,"GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible",ray,["m","k","N","(i+2)","hm","hk","hMG","hMK","hFurther","hMNine","hKNine","hMLowAfter","hMBackAfter","hOne"]));
  const rayBs=H.binders(ray.header,"growing_matched_nine_ray_impossible");eq("ray.arity",rayBs.length,14);
  same("ray.domain.map",rayBs.find(b=>b.name==="hMap").type,"∀ r, r < N → nextColumns m N r = k r");
  same("ray.domain.low",rayBs.find(b=>b.name==="hLow").type,"carry m i=0");
  same("ray.domain.backM",rayBs.find(b=>b.name==="hBackM").type,"backCarry m N i=1");
  same("ray.domain.backK",rayBs.find(b=>b.name==="hBackK").type,"backCarry k (N+1) i=1");
  has("boundary.same_back_end",ob,"have hEnd : backCarry m N N=0 := by\n        simp only [backCarry,Nat.sub_self,carry]");
  has("boundary.endpoint_rewrite",ob,"rw [hAt] at hMBackAfter");
  for(const[label,q,L,adm]of[["hF","f","L","hf"],["hAC","a","(L+1)","ha"],["hEC","e","(L+2)","he"]])ccall(label,gb,q,L,1,adm);
  for(const[label,q,L,adm,clock,map,out,room]of[["hFEq","f","L","hf","hFG","hFA","a","hRoom"],["hAEq","a","(L+1)","ha","hAG","hAE","e","(by omega)"],["hEEq","e","(L+2)","he","hEG","hED","d","(by omega)"]]){
    apps.push(application("grow20."+label,gb.slice(gb.indexOf("have "+label+" :=")),"growing_balance",grow,[q,L,"(i+1)",adm,"(by omega)",room,clock]));
    const exp=out+" (i+1)+10*(carry "+q+" (i+2)+backCarry "+q+" "+L+" i)="+q+" (i+1)+"+q+" i+carry "+q+" (i+1)+backCarry "+q+" "+L+" (i+1)";
    assertChange("grow20.normalized."+label,gb,label,exp);has("grow20.map."+label,gb,"rw [hPrevious,"+map+"] at "+label);
  }
  for(const[label,q,adm]of[["hD","d","hd"],["hU","u","hu"],["hR","r","hr"]])ccall(label,nb,q,"L",0,adm,"hi",false);
  for(const[label,q,adm,clock,map]of[["hDEq","d","hd","hDNG","hDU"],["hUEq","u","hu","hUNG","hUR"]]){
    apps.push(application("ng18."+label,nb.slice(nb.indexOf("have "+label+" :=")),"nongrowing_balance",ng,[q,"L","i",adm,"hi",clock]));has("ng18.map."+label,nb,"rw ["+map+"] at "+label);
  }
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
  for(const q of["m","k","j","c","b","f","a","e","d","u","r"]){
    for(let n=0;n<=3;n++){const ix=at(n),tag=q.toUpperCase()+n;
      atoms.push({term:q+" "+ix,name:tag},{term:"carry "+q+" "+ix,name:"L"+tag});
      for(const w of["N","(N+1)","L","(L+1)","(L+2)"])atoms.push({term:"backCarry "+q+" "+w+" "+ix,name:"B"+tag});
    }
  }
  function abs(raw){let s=inorm(raw);for(const a of atoms.slice().sort((x,y)=>norm(y.term).length-norm(x.term).length))s=s.split(norm(a.term)).join(a.name);return s;}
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
  function typed(s,name){const re=new RegExp("\\bhave "+name+"\\s*:\\s*([\\s\\S]*?)\\s*:=\\s*by\\b"),m=re.exec(s);if(!m)throw Error("Missing typed arithmetic "+name);return m[1].trim();}
  function step(s,name,positive,target,bits=[]){same("proof.typed."+name,typed(s,name),target);return prove(name,positive,target,bits);}
  const P=(q,L,n)=>seq(constraints(q,L,n),9),at1=q=>q+" (i+1)",at2=q=>q+" (i+2)";
  const KP=P("k","(N+1)",1),JP=P("j","(N+1)",1),CP=P("c","(N+1)",1),BP=P("b","(N+1)",1),
    MP=P("m","N",1),M2P=P("m","N",2),K2P=P("k","(N+1)",2);
  const KE=nextEq("k","(N+1)",1,"j"),JE=nextEq("j","(N+1)",1,"c"),
    CE=nextEq("c","(N+1)",1,"b"),BE=nextEq("b","(N+1)",1,"f"),
    KL="carry k (i+1)=0",JL="carry j (i+1)=1",CL="carry c (i+1)=0",BL="carry b (i+1)=0",
    KB="backCarry k (N+1) (i+1)=1",JB="backCarry j (N+1) (i+1)=1",CB="backCarry c (N+1) (i+1)=1",
    bd="k (i+1)+backCarry m N i≤17";
  const cLower=prove("C_reflected_lower",[...CP,CB],"9≤c (i+1)");
  const jlAfter=step(ob,"hJLowAfter",[...JP,JE,JL,JB,cLower],"carry j (i+2)=1");
  const jLower=step(ob,"hJLower",[JE,JL,JB,jlAfter,cLower,JP[4]],"14≤j (i+1)");
  const kLower=step(ob,"hKLower",[KE,KL,KB,jLower,KP[4]],"10≤k (i+1)");
  const klAfter=step(ob,"hKLowAfter",[...KP,KL,kLower],"carry k (i+2)=1");
  const kNext=step(ob,"hKNext",[KE,KL,KB,klAfter,jLower,KP[4],bd],"k (i+1)=17");
  const jNext=step(ob,"hJNext",[KE,KL,KB,klAfter,kNext],"j (i+1)=14+backCarry k (N+1) (i+2)");
  const mb0=step(ob,"hMBack",[bd,kNext],"backCarry m N i=0");
  const m0=step(ob,"hMCurrent",[expectedOlder[24][1],mb0],"m i=7");
  const ml1=step(ob,"hMLowNext",[expectedOlder[24][1],mb0],"carry m (i+1)=0");
  const ME="k (i+1)+10*(carry m (i+2)+backCarry m N i)=m (i+1)+m i+carry m (i+1)+backCarry m N (i+1)";
  const mCtx=[...MP,ME,kNext,mb0,m0,ml1];
  const ml2=step(ob,"hMLowAfter",mCtx,"carry m (i+2)=0");
  const m1=step(ob,"hMNext",[...mCtx,ml2],"m (i+1)=9");
  const mb1=step(ob,"hMBackNext",[...mCtx,ml2,m1],"backCarry m N (i+1)=1");
  const mb2=step(ob,"hMBackAfter",[...MP,m1,mb1],"backCarry m N (i+2)=1");
  prove("room_inclusive",["i+1<N"],"i+2≤N");
  prove("room_boundary_carry_contradiction",["i+1<N","i+2=N","BM2=1","BM2=0"],"0=1");
  prove("room_strict_after_boundary",["i+2≤N","i+2<N ∨ N<i+2"],"i+2<N");
  const ME2="k (i+2)+10*(carry m (i+3)+backCarry m N (i+1))=m (i+2)+m (i+1)+carry m (i+2)+backCarry m N (i+2)";
  const kSmall=step(ob,"hKSmall",[...M2P,ME2,m1,ml2,mb1,mb2],"k (i+2)≤9");
  const kNine=step(ob,"hKNine",[...K2P,kSmall,"backCarry k (N+1) (i+2)=1"],"k (i+2)=9");
  const mNine=step(ob,"hMNine",[...M2P,ME2,m1,ml2,mb1,mb2,kNine],"m (i+2)=9",["carry m (i+3)"]);
  const kb2="backCarry k (N+1) (i+2)=0";
  has("ray.close_contradiction",ob,"exact False.elim\n        (GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible");
  const j14=step(ob,"hJFourteen",[jNext,kb2],"j (i+1)=14");
  const cExact=step(ob,"hCExact",[JE,JL,JB,jlAfter,j14],"c (i+1)=9+backCarry j (N+1) (i+2)");
  const cChoice=step(ob,"hCChoice",[cExact,JP[4]],"c (i+1)=9 ∨ c (i+1)=10");
  const commonTail=[...CP,...BP,CE,BE,CL,BL,CB,cExact,JP[4]],current=expectedOlder[27][1];
  const fiveResult="c (i+1)=9 ∧ b (i+1)=9 ∧ f (i+1)=9 ∧ backCarry j (N+1) (i+2)=0 ∧ backCarry c (N+1) (i+2)=1 ∧ backCarry b (N+1) (i+2)=1";
  const fourNine="c (i+1)=9 ∧ b (i+1)=9 ∧ f (i+1)=18 ∧ backCarry j (N+1) (i+2)=0 ∧ backCarry c (N+1) (i+2)=1 ∧ backCarry b (N+1) (i+2)=0";
  const fourTen="c (i+1)=10 ∧ b (i+1)=backCarry c (N+1) (i+2) ∧ f (i+1)=2*backCarry c (N+1) (i+2)+backCarry b (N+1) (i+2) ∧ f (i+1)≤3 ∧ backCarry j (N+1) (i+2)=1";
  prove("five_nine_branch",[...commonTail,current,"f i=5","c (i+1)=9"],fiveResult);
  prove("five_ten_branch_impossible",[...commonTail,current,"f i=5","c (i+1)=10"],"0=1");
  prove("four_nine_branch",[...commonTail,current,"f i=4","c (i+1)=9"],fourNine);
  prove("four_ten_branch",[...commonTail,current,"f i=4","c (i+1)=10"],fourTen);
  const fields=seq(os.result,13);same("result.five_all_fields",implications(fields[11],1).result,fiveResult);
  const fourBranches=X.split(implications(fields[12],1).result,"∨");
  same("result.four_nine_fields",fourBranches[0],fourNine);same("result.four_ten_fields",fourBranches[1],fourTen);
  eq("proof.four_branch_constructors",(ob.match(/apply Or\.(?:inl|inr)/g)||[]).length,2);
  has("proof.complete_initial_tuple",ob,"refine ⟨hFurther,hMCurrent,hMNext,hMLowNext,hMLowAfter,hMBack,\n    hMBackNext,hMBackAfter,hKNext,hJFourteen,hKBackAfter,?_,?_⟩");
  const FP=P("f","L",1),AP=P("a","(L+1)",1),EP=P("e","(L+2)",1),
    FE="a (i+1)+10*(carry f (i+2)+backCarry f L i)=f (i+1)+f i+carry f (i+1)+backCarry f L (i+1)",
    AE="e (i+1)+10*(carry a (i+2)+backCarry a (L+1) i)=a (i+1)+a i+carry a (i+1)+backCarry a (L+1) (i+1)",
    EE="d (i+1)+10*(carry e (i+2)+backCarry e (L+2) i)=e (i+1)+e i+carry e (i+1)+backCarry e (L+2) (i+1)",
    inlets=expectedGrow.slice(16).map(x=>x[1]);
  const lf2=step(gb,"hLowNextF",[...FP,...inlets],"carry f (i+2)=0");
  const aExact=step(gb,"hAExact",[FE,...inlets,lf2],"a (i+1)=14+backCarry f L (i+1)");
  const aRange=step(gb,"hARange",[aExact,FP[3]],"14≤a (i+1) ∧ a (i+1)≤15");
  const la2=step(gb,"hLowNextA",[...AP,aRange],"carry a (i+2)=1");
  const ba1=step(gb,"hBackNextA",[...AP,aRange],"backCarry a (L+1) (i+1)=1");
  const eExact=step(gb,"hEExact",[AE,...inlets,aExact,la2,ba1],"e (i+1)=13+backCarry f L (i+1)");
  const eRange=step(gb,"hERange",[eExact,FP[3]],"13≤e (i+1) ∧ e (i+1)≤14");
  const le2=step(gb,"hLowNextE",[...EP,eRange],"carry e (i+2)=1");
  const be1=step(gb,"hBackNextE",[...EP,eRange],"backCarry e (L+2) (i+1)=1");
  const dExact=step(gb,"hDExact",[EE,...inlets,eExact,le2,be1],"d (i+1)=12+backCarry f L (i+1)");
  prove("growing_complete_result",[aExact,eExact,dExact,FP[3],ba1,be1,lf2,la2,le2],gs.result);
  has("growing.complete_tuple",gb,"refine ⟨hAExact,hEExact,hDExact,?_,?_,hBackNextA,hBackNextE,\n    hLowNextF,hLowNextA,hLowNextE⟩ <;> omega");
  const DP=P("d","L",0),UP=P("u","L",0),RP=P("r","L",0),
    DE=nextEq("d","L",0,"u"),UE=nextEq("u","L",0,"r"),ngInlets=expectedNG.slice(13).map(x=>x[1]);
  const dl1=step(nb,"hDNextLow",[...DP,...ngInlets],"carry d (i+1)=1");
  const uSmall=step(nb,"hUSmall",[...UP,...ngInlets],"u i≤9");
  const rSmall=step(nb,"hRSmall",[...RP,...ngInlets],"r i≤9");
  const ul1=step(nb,"hUNextLow",[...UP,...ngInlets,uSmall],"carry u (i+1)=0");
  const uUpper=step(nb,"hUUpper",[UE,...ngInlets,ul1,rSmall],"u i≤4");
  const dUpper=step(nb,"hDUpper",[DE,...ngInlets,dl1,uUpper],"d i≤11");
  prove("nongrowing_complete_result",[dUpper,uUpper,dl1,ul1],ns.result);
  has("nongrowing.complete_tuple",nb,"exact ⟨hDUpper,hUUpper,hDNextLow,hUNextLow⟩");
  prove("future_room",["i+1<L"],"0<i+1 ∧ i+1<L+1 ∧ i+1<L+2");
  prove("older_room",["i+1<N"],"0<i+1 ∧ i+1<N+1 ∧ i+2≤N");
  findings.push(
    {id:"scope",text:"Three new public endpoints reviewed, arities28/20/18. No actual196 occurrence is asserted by these generic modules."},
    {id:"helpers",text:"Four private Foundation helper bodies match the previously reviewed older30 donor literally in both new modules; no old helper proof rerun."},
    {id:"imports",text:"Older28 imports the exact bound10 and one-phase finite matched-nine ray. Future20/18 imports only P196.Foundations.LychrelDigitSums."},
    {id:"old_width",text:"Older28 uses SAME width N for M and N+1 for K/J/C/B. All maps and carry hypotheses remain explicit."},
    {id:"boundary",text:"The stronger i+2<N room is derived: equality would identify an actual reflected carry1 with backCarry M N N=0."},
    {id:"ray",text:"The K-after reflected1 branch produces the exact M=K=9, lowM0/backM1/backK1 inlet to the reused full14 ray, at SAME i+2 and N."},
    {id:"older_values",text:"The common result M_i7/M_next9/K_next17/J_next14 and every listed carry are proved from exact column balances."},
    {id:"five_branch",text:"Current F_i5 forces C_next=B_next=F_next9 with all three reflected-after bits0/1/1."},
    {id:"four_branch",text:"Current F_i4 retains both the C/B-nine/F18 branch and the C10/B-bit/F≤3 branch. Neither is silently excluded."},
    {id:"no_f_admissibility",text:"Older28 does not assume F admissible; F_next is the exact B nextColumns output."},
    {id:"large_future",text:"Growing20 derives D_next=12+actual backF_next, hence12..13, with all A/E correlations from three SAME growing maps."},
    {id:"small_future",text:"NG18 derives D≤11,U≤4 from incoming lows1/0 and reflected D/U/R1/0/0. It does not add an R nongrowth premise."},
    {id:"indices",text:"All specialized i+1/i+2 constraints and balances are explicit before omega; the ray branch additionally normalizes i+3."},
    {id:"audit",text:"All three literal imported audits expose complete universal function types; their exact theorem terms inhabit those whole types without missing arguments."},
    {id:"mathematics",text:"Independent exact integer linear implications use nonnegative combinations, sound integer gcd rounding and complete counterexample clauses; no author/census program ran."},
    {id:"status",text:"PASS_SOURCE_ONLY_UNCOMPILED. This is source/API/mathematics review, not Lean compilation, kernel replay, native evidence or admission."}
  );
  return{schema:"p196-independent-nine-arm-generic66-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,finding_count:findings.length,
    counts:{public_endpoints:3,explicit_arguments:66,complete_calls:apps.length,universal_implications:mathChecks.length,counterexample_clauses:mathChecks.reduce((n,x)=>n+x.runs.length,0)},
    selected:Object.fromEntries(["olderSource","olderAudit","futureSource","futureAudit"].map(k=>[k,U.pin(F[k])])),reused_scopes:I.reused_scopes,checks,applications:apps,mathematical_certificates:mathChecks,findings,reviewer_history:I.reviewer_history,execution:I.execution};
}
