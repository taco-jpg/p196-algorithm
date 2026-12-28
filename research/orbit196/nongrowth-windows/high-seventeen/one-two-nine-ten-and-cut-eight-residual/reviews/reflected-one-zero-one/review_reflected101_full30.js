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

function reviewReflected101Full30(I){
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

  const apps=[],mathChecks=[],scalarContracts=[],branchChecks=[];
  for(const[k,v]of Object.entries(I.files)){const pin=U.pin(v.raw);for(const p of["bytes","sha256","git_blob"])eq("identity."+k+"."+p,pin[p],v.pin[p]);F[k]=v.raw;}
  const src=F.source,audit=F.audit,name="after_twelve_thirteen_guarded_profiles",module="P196.Direct196Nongrowth.HighSeventeenReflectedOneZeroOneFuture";
  eq("source.import",imports(src),["P196.Foundations.LychrelDigitSums"]);eq("source.publics",publics(src),[name]);
  const helpers=["back_bit","growing_balance","nongrowing_balance","column_constraints","narrow_zero_back_upper","narrow_sv_cases"];
  const newNames=["narrow_previous_three","narrow_previous_twelve","narrow_twelve_map","narrow_distinct_modes","narrow_four_q_profiles","narrow_sv_4","narrow_sv_9"];
  for(const mode of[3,12])for(const q of[1,6,10,15])for(const row of["d","u","r"])newNames.push("narrow_"+row+"_"+mode+"_"+q);
  eq("source.private_closure",privates(src),[...helpers,...newNames]);eq("source.new_scalar_count",newNames.length,31);
  for(const n of helpers)eq("helper.literal."+n,H.block(src,n),H.block(F.primitiveDonor,n));
  for(const s of[src,audit])has("scope."+U.pin(s).git_blob,s,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
  for(const bad of[/\bsorry\b/,/\badmit\b/,/\bnative_decide\b/,/^axiom\s/m])ck("source.no_"+bad.toString(),!bad.test(src));
  const expected=[
    ["d","Nat → Nat"],["u","Nat → Nat"],["r","Nat → Nat"],["q","Nat → Nat"],["s","Nat → Nat"],["v","Nat → Nat"],["N","Nat"],["i","Nat"],
    ["hd","Admissible N d"],["hu","Admissible N u"],["hr","Admissible N r"],["hq","Admissible N q"],["hs","Admissible (N+1) s"],["hv","Admissible (N+1) v"],
    ["hi","0<i"],["hRoom","i+1<N"],["hDNG","carry d N=0"],["hUNG","carry u N=0"],["hRNG","carry r N=0"],["hQG","carry q N=1"],["hSNG","carry s (N+1)=0"],
    ["hDU","∀ j, j<N → nextColumns d N j=u j"],["hUR","∀ j, j<N → nextColumns u N j=r j"],["hRQ","∀ j, j<N → nextColumns r N j=q j"],["hQS","∀ j, j<N → nextColumns q N j=s j"],["hSV","∀ j, j<N+1 → nextColumns s (N+1) j=v j"],
    ["hLow","carry d i=1 ∧ carry u i=0 ∧ carry r i=1 ∧ carry s i=1 ∧ carry v i=1"],
    ["hBack","backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0"],
    ["hMode","(q (i-1)=3 ∧ carry q i=0 ∧ backCarry d N i=0 ∧ backCarry u N i=1 ∧ backCarry r N i=1) ∨ (q (i-1)=12 ∧ carry q i=1 ∧ backCarry d N i=1 ∧ backCarry u N i=0 ∧ backCarry r N i=0)"],
    ["hResidue","s i%5≠2 ∧ s i%5≠3"]
  ];
  const rows=[
    {mode:3,q:1,d:7,u:15,r:10,s:4,b:[0,0,0],l:[0,1,1],qb:0,ql:0,sl:0},
    {mode:3,q:6,d:7,u:16,r:12,s:9,b:[1,0,1],l:[0,1,1],qb:0,ql:0,sl:1},
    {mode:3,q:10,d:8,u:17,r:14,s:4,b:[0,0,1],l:[0,1,1],qb:1,ql:1,sl:0},
    {mode:3,q:15,d:8,u:18,r:17,s:9,b:[1,1,0],l:[0,1,1],qb:1,ql:1,sl:1},
    {mode:12,q:1,d:9,u:0,r:0,s:4,b:[1,0,0],l:[1,0,0],qb:0,ql:0,sl:0},
    {mode:12,q:6,d:10,u:1,r:2,s:9,b:[0,0,1],l:[1,0,0],qb:0,ql:0,sl:1},
    {mode:12,q:10,d:10,u:2,r:4,s:4,b:[1,0,1],l:[1,0,0],qb:1,ql:1,sl:0},
    {mode:12,q:15,d:11,u:3,r:7,s:9,b:[0,1,0],l:[1,0,0],qb:1,ql:1,sl:1}
  ];
  function rowText(row){
    return["d i="+row.d,"u i="+row.u,"r i="+row.r,"q i="+row.q,"s i="+row.s,
      ...["d","u","r"].map((q,j)=>"backCarry "+q+" N (i+1)="+row.b[j]),"backCarry q N i="+row.qb,
      ...["d","u","r"].map((q,j)=>"carry "+q+" (i+1)="+row.l[j]),"carry q (i+1)="+row.ql,"carry s (i+1)="+row.sl].join(" ∧ ");
  }
  const commonResult="v i=9 ∧ (s i=4 ∨ s i=9) ∧ backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=0 ∧ carry v (i+1)=1";
  const result=commonResult+" ∧ (q (i-1)=3 → 7≤d i ∧ d i≤8 ∧ ("+rows.slice(0,4).map(r=>"("+rowText(r)+")").join(" ∨ ")+")) ∧ (q (i-1)=12 → 9≤d i ∧ d i≤11 ∧ ("+rows.slice(4).map(r=>"("+rowText(r)+")").join(" ∨ ")+"))";
  const pub=typecheck("public30",src,name,expected,result).sig,main=body(src,name);
  const ex=auditExamples(audit);eq("audit.count",ex.length,1);
  const es=H.signature(ex[0],"",true);same("audit.full_binders",es.binders,pub.binders);same("audit.full_return",es.result,pub.result);
  same("audit.full30_application",ex[0].slice(es.header.length),":= by exact "+module+"."+name+" "+expected.map(x=>x[0]).join(" "));
  has("audit.axioms",audit,"#print axioms "+module+"."+name);
  eq("audit.import",imports(audit),[module]);
  const constr=psig(src,"column_constraints"),ng=psig(src,"nongrowing_balance"),grow=psig(src,"growing_balance"),all=new Map(newNames.map(n=>[n,psig(src,n)]));
  const constraintFields=seq(constr.result,9),fieldPath=j=>j===8?Array(8).fill(2):[...Array(j).fill(2),1];
  constraintFields.forEach((f,j)=>same("constraint.projection_"+j,X.project(constr.result,fieldPath(j)),f));
  for(const[label,q,L,adm,room]of[["hDI","d","N","hd","hiN"],["hUI","u","N","hu","hiN"],["hRI","r","N","hr","hiN"],["hQI","q","N","hq","hiN"],["hSI","s","(N+1)","hs","hiS"],["hVI","v","(N+1)","hv","hiS"]]){
    apps.push(application("main.constraints."+label,main.slice(main.indexOf("have "+label+" :=")),"column_constraints",constr,[q,L,"i",adm,room]));
  }
  apps.push(application("main.constraints.previousQ",main.slice(main.indexOf("have hQPreviousBounds :=")),"column_constraints",constr,["q","N","(i-1)","hq","hiPrev"]));
  has("main.previous_index",main,"have hPred : i-1+1=i := by omega");
  has("main.previous_rewrite",main,"rw [hPred] at hQPreviousBounds");
  for(const[label,q,L,adm,room,clock,map]of[["hDMap","d","N","hd","hiN","hDNG","hDU"],["hUMap","u","N","hu","hiN","hUNG","hUR"],["hRMap","r","N","hr","hiN","hRNG","hRQ"],["hSMap","s","(N+1)","hs","hiS","hSNG","hSV"]]){
    apps.push(application("main.balance."+label,main.slice(main.indexOf("have "+label+" :=")),"nongrowing_balance",ng,[q,L,"i",adm,room,clock]));
    has("main.map."+label,main,"rw ["+map+" i "+room+"] at "+label);
  }
  apps.push(application("main.balance.hQMap",main.slice(main.indexOf("have hQMap :=")),"growing_balance",grow,["q","N","i","hq","hi","hiN","hQG"]));
  has("main.map.hQMap",main,"rw [hQS i hiN] at hQMap");
  const zero=psig(src,"narrow_zero_back_upper"),sv=psig(src,"narrow_sv_cases");
  for(const[q,label,bits]of[["s","hSBackUpper","hSI"],["v","hVBackUpper","hVI"]])apps.push(application("main.upper."+q,main.slice(main.indexOf("have "+label+" :=")),"narrow_zero_back_upper",zero,["("+q+" i)","(backCarry "+q+" (N+1) i)","(backCarry "+q+" (N+1) (i+1))",q==="s"?"hBS":"hBV",bits+".2.2.2.2.2.2.2.2"]));
  apps.push(application("main.sv_cases",main,"narrow_sv_cases",sv,["(s i)","(v i)","(carry s (i+1))","(backCarry s (N+1) (i+1))","(backCarry v (N+1) (i+1))","hSI.2.2.1","hSBackUpper","hVBackUpper","hSLo","hSHi","hSMapSmall"]));
  const secondMode=main.indexOf("  · rcases hTwelve with"),firstMode=main.indexOf("  · rcases hThree with");
  ck("main.two_modes_order",firstMode>=0&&secondMode>firstMode);
  const modeBlocks=[main.slice(firstMode,secondMode),main.slice(secondMode)];
  for(const[mi,modeBlock]of modeBlocks.entries()){
    const mode=mi?12:3;
    apps.push(application("main.previous_back."+mode,modeBlock,"narrow_previous_"+(mi?"twelve":"three"),all.get(mi?"narrow_previous_twelve":"narrow_previous_three"),["(backCarry q N (i-1))","(backCarry q N i)",mi?"hQPreviousBounds.2.2.2.1":"hQI.2.2.2.1",mi?"(by simpa only [hQPrev] using hQPreviousBounds.2.2.2.2.2.2.2.2)":"(by simpa only [hQPrev] using hQPreviousBounds.2.2.2.2.2.2.2.1)"]));
    if(mi)apps.push(application("main.previous_twelve_map",modeBlock,"narrow_twelve_map",all.get("narrow_twelve_map"),["(s i)","(q i)","(carry q (i+1))","(backCarry q N i)","hQMapMode"]));
    apps.push(application("main.four_q."+mode,modeBlock,"narrow_four_q_profiles",all.get("narrow_four_q_profiles"),["(s i)","(q i)","(carry q (i+1))","(backCarry q N i)","(backCarry q N (i+1))","hQI.2.2.1","hQI.2.2.2.1","hQI.2.2.2.2.1","hQLo","hQI.2.2.2.2.2.2.2.1","hQI.2.2.2.2.2.2.2.2","hSLocal","hResidue","hQMapSmall"]));
    has("main.four_q_exhaustive."+mode,modeBlock,"rcases hQCases with hOne | hSix | hTen | hFifteen");
    const positions=[...modeBlock.matchAll(/^    · rcases h(?:One|Six|Ten|Fifteen) with/gm)].map(m=>m.index);eq("main.branch_count."+mode,positions.length,4);
    for(let bj=0;bj<4;bj++){
      const branch=modeBlock.slice(positions[bj],bj<3?positions[bj+1]:modeBlock.length),row=rows[mi*4+bj],qv=row.q;
      const svName="narrow_sv_"+row.s;
      apps.push(application("main.sv."+mode+"."+qv,branch,svName,all.get(svName),["(v i)","(carry s (i+1))","(carry v (i+1))","(backCarry s (N+1) (i+1))","(backCarry v (N+1) (i+1))","(by simpa only [hSVal] using hSBackUpper)","hVBackUpper","(by simpa only [hSVal] using hSLo)","(by simpa only [hSVal] using hSHi)","hVLo","hVHi","(by simpa only [hSVal] using hSMapSmall)"]));
      for(const q of["r","u","d"]){
        const qU=q.toUpperCase(),call="narrow_"+q+"_"+mode+"_"+qv,
          out=q==="r"?"hQVal":q==="u"?"hR.1":"hU.1",
          args=["("+q+" i)","(carry "+q+" (i+1))","(backCarry "+q+" N (i+1))","h"+qU+"I.2.2.1","h"+qU+"I.2.2.2.2.1",
          "(by simpa only [hL"+qU+"] using h"+qU+"I.2.2.2.2.2.1)",
          "(by simpa only [hL"+qU+"] using h"+qU+"I.2.2.2.2.2.2.1)",
          "(by simpa only [hB"+qU+"] using h"+qU+"I.2.2.2.2.2.2.2.1)",
          "(by simpa only [hB"+qU+"] using h"+qU+"I.2.2.2.2.2.2.2.2)",
          "(by simpa only ["+out+",hL"+qU+",hB"+qU+"] using h"+qU+"Map)"];
        apps.push(application("main.inverse."+call,branch,call,all.get(call),args));
      }
      apps.push(application("main.exclusive_mode."+mode+"."+qv,branch,"narrow_distinct_modes",all.get("narrow_distinct_modes"),["(q (i-1))",mi?"hOther":"hQPrev",mi?"hQPrev":"hOther"]));
      const rowCtor="⟨hD.1,hU.1,hR.1,hQVal,hSVal,hD.2.2,hU.2.2,hR.2.2,hQBack,hD.2.1,hU.2.1,hR.2.1,hQLow,hSV.2.2.2.1⟩";
      let nested=bj===0?"Or.inl ("+rowCtor+")":bj===1?"Or.inr (Or.inl ("+rowCtor+"))":bj===2?"Or.inr (Or.inr (Or.inl ("+rowCtor+")))":"Or.inr (Or.inr (Or.inr ("+rowCtor+")))";
      ck("main.exact_row_constructor."+mode+"."+qv,norm(branch).includes(norm(nested)),{branch:bj,mode,q:qv});
      has("main.common_tuple."+mode+"."+qv,branch,"exact ⟨hSV.1,Or."+ (row.s===4?"inl":"inr")+" hSVal,hSV.2.1,hSV.2.2.1,hSV.2.2.2.2,");
      const lo=mode===3?7:9,hi=mode===3?8:11;
      has("main.range_lower."+mode+"."+qv,branch,"show "+lo+"≤"+row.d+" from by decide");
      has("main.range_upper."+mode+"."+qv,branch,"show "+row.d+"≤"+hi+" from by decide");
      ck("main.closed_range_truth."+mode+"."+qv,lo<=row.d&&row.d<=hi);
      branchChecks.push({mode,q:qv,row,branch:bj,full_row_type:rowText(row),source_branch_pin:U.pin(branch)});
    }
  }
  eq("main.omega_only_initial_indices",(main.match(/\bomega\b/g)||[]).length,4);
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


  function scalarType(n){const s=all.get(n),bs=H.binders(s.header,n);return{signature:s,vars:bs.filter(b=>norm(b.type)==="Nat"),props:bs.filter(b=>norm(b.type)!=="Nat")};}
  for(const n of newNames){
    const t=scalarType(n);
    ck("scalar."+n+".nonempty_proposition_binders",t.props.length>0,{count:t.props.length});
    ck("scalar."+n+".all_proposition_names_underscored",t.props.every(b=>b.name.startsWith("_")),{names:t.props.map(b=>b.name)});
    ck("scalar."+n+".ordinary_omega",H.block(src,n).includes("omega")&&!H.block(src,n).includes("native_decide"));
    scalarContracts.push({name:n,natural_variables:t.vars.map(b=>b.name),premises:t.props,result:t.signature.result,source_pin:U.pin(H.block(src,n))});
  }
  const scalarExpected={
    narrow_previous_three:{vars:["b","bn"],props:["bn≤1","10*b≤3+bn"],result:"b=0"},
    narrow_previous_twelve:{vars:["b","bn"],props:["b≤1","12+bn≤10*b+9"],result:"b=1"},
    narrow_twelve_map:{vars:["s","q","n","b"],props:["s+10*(n+1)=q+12+1+b"],result:"s+10*n=q+3+b"},
    narrow_distinct_modes:{vars:["x"],props:["x=3","x=12"],result:"False"},
    narrow_four_q_profiles:{vars:["s","q","n","b","bn"],props:["n≤1","b≤1","bn≤1","10*n≤q+1","10*b≤q+bn","q+bn≤10*b+9","s≤4 ∨ s=9","s%5≠2 ∧ s%5≠3","s+10*n=q+3+b"],
      result:"(q=1 ∧ b=0 ∧ n=0 ∧ s=4) ∨ (q=6 ∧ b=0 ∧ n=0 ∧ s=9) ∨ (q=10 ∧ b=1 ∧ n=1 ∧ s=4) ∨ (q=15 ∧ b=1 ∧ n=1 ∧ s=9)"}
  };
  for(const sv of[4,9])scalarExpected["narrow_sv_"+sv]={vars:["v","sn","vn","sbn","vbn"],props:[
    sv+"+sbn≤9","v+vbn≤9","10*sn≤"+(sv+1),(sv+1)+"≤10*sn+9","10*vn≤v+1","v+1≤10*vn+9","v+10*sn=2*"+sv+"+1+sbn"
  ],result:"v=9 ∧ sbn=0 ∧ vbn=0 ∧ sn="+(sv===4?0:1)+" ∧ vn=1"};
  for(const row of rows)for(const[q,j]of[["d",0],["u",1],["r",2]]){
    const l=[1,0,1][j],b=(row.mode===3?[0,1,1]:[1,0,0])[j],y=row[j===0?"u":j===1?"r":"q"];
    scalarExpected["narrow_"+q+"_"+row.mode+"_"+row.q]={vars:["x","n","bn"],props:[
      "n≤1","bn≤1","10*n≤x+"+l,"x+"+l+"≤10*n+9","10*"+b+"≤x+bn","x+bn≤10*"+b+"+9",
      y+"+10*(n+"+b+")=2*x+"+l+"+bn"
    ],result:"x="+row[q]+" ∧ n="+row.l[j]+" ∧ bn="+row.b[j]};
  }
  eq("scalar.manual_contract_count",Object.keys(scalarExpected).length,31);
  for(const[n,e]of Object.entries(scalarExpected)){
    const t=scalarType(n);eq("scalar."+n+".actual_variables",t.vars.map(b=>b.name),e.vars);
    eq("scalar."+n+".actual_prop_count",t.props.length,e.props.length);
    t.props.forEach((p,j)=>same("scalar."+n+".prop."+j,p.type,e.props[j]));
    same("scalar."+n+".full_result",t.signature.result,e.result);
    if(n!=="narrow_four_q_profiles"){
      const bits=n.startsWith("narrow_d_")||n.startsWith("narrow_u_")||n.startsWith("narrow_r_")?["n","bn"]:[];
      prove(n,t.props.map(p=>p.type),t.signature.result==="False"?"0=1":t.signature.result,bits);
    }
  }
  // Complete integer case partition for the only modular scalar contract.
  // The remaining variables stay unbounded naturals; this is not a sampled word search.
  const qcontract=scalarType("narrow_four_q_profiles");
  prove("q.s_domain",["s≤4 ∨ s=9"],"s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=9");
  const modularCases=[0,1,2,3,4,9].map(s=>({s,remainder:s%5,allowed:s%5!==2&&s%5!==3}));
  eq("q.exact_mod5_survivors",modularCases.filter(c=>c.allowed).map(c=>c.s),[0,1,4,9]);
  ck("q.forbidden_mod5_exhaustive",modularCases.filter(c=>!c.allowed).every(c=>c.remainder===2||c.remainder===3),{modularCases});
  prove("q.n_partition",["n≤1"],"n=0 ∨ n=1");
  const qlinear=qcontract.props.filter(p=>!p.type.includes("%")).map(p=>p.type);
  const qCases=[];
  for(const s of[0,1,4,9])for(const n of[0,1]){
    const q=s===4?(n===0?1:10):s===9?(n===0?6:15):null;
    const target=q===null?"0=1":"q="+q+" ∧ b="+n+" ∧ n="+n+" ∧ s="+s;
    prove("q.case."+s+"."+n,[...qlinear,"s="+s,"n="+n],target,["b","bn"]);
    qCases.push({s,n,target,contradictory:q===null});
  }
  eq("q.exhaustive_valid_cases",qCases.filter(c=>!c.contradictory).length,4);

  function affineEquivalent(id,a,b){
    const vars=[...new Set((a+" "+b).match(/[A-Za-z_][A-Za-z0-9_]*/g)||[])].sort();
    const p=formula(a,vars),q=formula(b,vars);eq(id+".operator",p.op,q.op);
    eq(id+".integer_polynomial",subPoly(p.right,p.left).map(String),subPoly(q.right,q.left).map(String));
  }
  function pointAbstract(s){
    return norm(s).replaceAll("backCarryqL(i+1)","bn").replaceAll("backCarryqLi","b")
      .replaceAll("carryq(i+1)","n").replaceAll("carryqi","l").replaceAll("qi","x");
  }
  const pointFields=constraintFields.map(pointAbstract),pointExpected=[
    "x≤18","l≤1","n≤1","b≤1","bn≤1","10*n≤x+l","x+l≤10*n+9","10*b≤x+bn","x+bn≤10*b+9"
  ];
  pointFields.forEach((f,j)=>same("semantic.constraints."+j,f,pointExpected[j]));
  const ngAbstract=pointAbstract(ng.result).replaceAll("nextColumnsqLi","y");
  same("semantic.ng_balance",ngAbstract,"y+10*(n+b)=2*x+l+bn");
  const growingAbstract=norm(grow.result).replaceAll("nextColumnsqLi","y")
    .replaceAll("backCarryqL(i-1)","bp").replaceAll("backCarryqLi","b")
    .replaceAll("carryq(i+1)","n").replaceAll("q(i-1)","xp").replaceAll("carryqi","l").replaceAll("qi","x");
  same("semantic.growing_balance",growingAbstract,"y+10*(n+bp)=x+xp+l+b");
  for(const row of rows)for(const[q,j]of[["d",0],["u",1],["r",2]]){
    const n="narrow_"+q+"_"+row.mode+"_"+row.q,t=scalarType(n),l=[1,0,1][j],b=(row.mode===3?[0,1,1]:[1,0,0])[j],y=row[j===0?"u":j===1?"r":"q"];
    for(const[k,pi]of[[0,2],[1,4],[2,5],[3,6],[4,7],[5,8]]){
      const spec=X.subst(pointFields[pi],{l:String(l),b:String(b)});
      affineEquivalent("semantic."+n+".constraint."+k,t.props[k].type,spec);
    }
    const spec=X.subst(ngAbstract,{y:String(y),l:String(l),b:String(b)});
    affineEquivalent("semantic."+n+".same_ng_map",t.props[6].type,spec);
    const rfields=seq(t.signature.result,3);
    same("semantic."+n+".value_projection",X.project(t.signature.result,[1]),rfields[0]);
    same("semantic."+n+".low_projection",X.project(t.signature.result,[2,1]),rfields[1]);
    same("semantic."+n+".back_projection",X.project(t.signature.result,[2,2]),rfields[2]);
  }
  const svSmall="v+10*sn=2*s+1+sbn";
  affineEquivalent("semantic.S_map_zero_back",X.subst(ngAbstract,{y:"v",x:"s",n:"sn",b:"0",l:"1",bn:"sbn"}),svSmall);
  affineEquivalent("semantic.Q_mode3_map",X.subst(growingAbstract,{y:"s",x:"q",xp:"3",l:"0",bp:"0"}),"s+10*n=q+3+b");
  affineEquivalent("semantic.Q_mode12_map",X.subst(growingAbstract,{y:"s",x:"q",xp:"12",l:"1",bp:"1"}),"s+10*(n+1)=q+12+1+b");
  prove("semantic.Q_mode3_low_weakening",["10*n≤q"],"10*n≤q+1");
  for(const sv of[4,9]){
    const t=scalarType("narrow_sv_"+sv),fields=seq(t.signature.result,5);
    for(let j=0;j<5;j++)same("semantic.SV"+sv+".projection."+j,X.project(t.signature.result,j===4?[2,2,2,2]:[...Array(j).fill(2),1]),fields[j]);
    affineEquivalent("semantic.SV"+sv+".map",t.props[6].type,X.subst(svSmall,{s:String(sv)}));
    ck("semantic.SV"+sv+".returned_back_zero",norm(fields[1])==="sbn=0"&&norm(fields[2])==="vbn=0");
  }
  const template=H.signature(F.oldTemplate,"third_future_after_nine_profiles"),oldBs=H.binders(template.header,"third_future_after_nine_profiles");
  eq("template.existing_full30_arity",oldBs.length,30);
  const unchangedPositions=expected.map((_,j)=>j).filter(j=>j!==26);
  for(const j of unchangedPositions){
    same("template.unchanged_argument."+j,expected[j][1],oldBs[j].type);
    eq("template.unchanged_name."+j,expected[j][0],oldBs[j].name);
  }
  ck("scope.all_eight_rows_distinct",new Set(rows.map(r=>JSON.stringify(r))).size===8);
  ck("scope.next_Q_back_unassigned",!norm(pub.result).includes("backCarryqN(i+1)"));
  ck("scope.actual_guards_not_invented",expected.some(b=>b[0]==="hResidue")&&!pub.type.includes("Canonical")&&!pub.type.includes("Palindrome"));
  ck("scope.No_native_or_admission_claim",I.status==="PASS_SOURCE_ONLY_UNCOMPILED"||I.status==="SOURCE_ONLY_UNCOMPILED");
  findings.push(
    {id:"F01",text:"The exact Foundation-only source and fully applied full30 audit are hash-bound; no alias module or omitted audit argument is used."},
    {id:"F02",text:"Six primitive helpers are byte-identical to the supplied selected donor. This receipt does not perform or replace the donor's native custody review."},
    {id:"F03",text:"All 31 new scalar declarations have explicit nonempty proposition contracts. Every proposition binder is underscore-prefixed; this check is non-vacuous."},
    {id:"F04",text:"Thirty linear scalar contracts are proved independently for all natural-number arguments by exact integer affine elimination, with complete bounded-carry partitions where needed."},
    {id:"F05",text:"The modular Q contract uses an exhaustive integer S-domain reduction, exact remainder evaluation, and complete low-carry cases. No sampled finite word or author census is used."},
    {id:"F06",text:"The current low carry frame is D/U/R/S/V = 1/0/1/1/1. The two predecessor modes retain their different current reflected D/U/R frames."},
    {id:"F07",text:"The previous Q coefficient gives the previous reflected carry 0 for coefficient 3 and 1 for coefficient 12. The predecessor index rewrite is justified by 0 < i."},
    {id:"F08",text:"Both growing Q balances normalize to S + 10*nextLowQ = Q + 3 + currentBackQ. The coefficient-3 branch explicitly weakens its stronger low inequality."},
    {id:"F09",text:"The explicit residue guard removes S residues 2 and 3. The theorem does not assert an actual orbit supplies this guard."},
    {id:"F10",text:"The four Q/S alternatives are exactly (1,4), (6,9), (10,4), (15,9), retaining current Q back and next Q low."},
    {id:"F11",text:"Each S alternative forces V = 9 and both next reflected S/V carries 0. The next low S bit is 0 for S=4 and 1 for S=9."},
    {id:"F12",text:"All 24 inverse NG scalar applications use the actual low/reflected column inequalities and exact SAME D→U→R→Q maps."},
    {id:"F13",text:"All eight returned rows, including all 14 row fields, are assembled from the corresponding proven projections and occupy the correct disjunction branch."},
    {id:"F14",text:"The two conditional mode conclusions remain exhaustive through the input disjunction and are discharged only by the incompatible 3 versus 12 equalities in the opposite branch."},
    {id:"F15",text:"Q's next reflected carry remains free. No unsupported value is added to the public conclusion."},
    {id:"F16",text:"Both width domains N and N+1, all five maps, the single growing Q clock, and the explicit interior room are retained exactly."},
    {id:"F17",text:"Main-proof omega invocations are restricted to the four initial index facts. New arithmetic implications are isolated in the reviewed scalar contracts."},
    {id:"F18",text:"The selected old full30 template's unchanged caller positions are checked separately; prior template mathematics is not rerun or promoted."},
    {id:"F19",text:"No native compiler, kernel replay, provider acquisition, author builder, author checker, or DATA producer was executed."},
    {id:"F20",text:"This is a reproducible source/API/mathematics review only. Native elaboration, compiled object acceptance, and actual-orbit use remain separate."}
  );
  return{schema:"p196.independent.reflected101.full30.v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:U.pin(src),audit:U.pin(audit),
    scope:I.scope,check_count:checks.length,finding_count:findings.length,checks,findings,
    public_endpoint:{module,name,arity:30,binders:expected,result:pub.result},
    scalar_contracts:scalarContracts,universal_math:mathChecks,modular_partition:modularCases,q_cases:qCases,applications:apps,branches:branchChecks,
    dependencies:Object.fromEntries(["foundation","primitiveDonor","oldTemplate"].map(k=>[k,I.files[k].pin])),
    execution_restrictions:I.execution,reviewer_history:I.reviewer_history};
}
