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

function reviewOneFiveTwoNextPorts(I){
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
  for(const[k,v]of Object.entries(I.files)){const pin=U.pin(v.raw);for(const p of["bytes","sha256","git_blob"])eq("identity."+k+"."+p,pin[p],v.pin[p]);F[k]=v.raw;}
  const s=F.source,a=F.audit,module="P196.Direct196Nongrowth.OneFiveTwoNextPorts";
  const names=["ten_zero_nine_ten_ports","low_one_three_high_small_profiles"],arity=[25,23];
  eq("source.import",imports(s),["P196.Foundations.LychrelDigitSums"]);
  eq("audit.import",imports(a),[module]);eq("source.publics",publics(s),names);
  eq("source.privates",privates(s),["back_bit","nongrowing_balance","column_constraints"]);
  for(const q of[s,a])has("lexical_scope."+U.pin(q).git_blob,q,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
  for(const q of["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])has("source.option."+q,s,"set_option "+q);
  for(const bad of[/\bsorry\b/,/\badmit\b/,/\bnative_decide\b/,/^axiom\s/m,/\bby_contra\b/])ck("source.forbidden."+bad,!bad.test(s));
  for(const n of privates(s))eq("helper.literal."+n,H.block(s,n),H.block(F.primitiveDonor,n));
  const peer=JSON.parse(F.primitivePeer);eq("reuse.peer_source",peer.selected.source.git_blob,U.pin(F.primitiveDonor).git_blob);eq("reuse.peer_checks",peer.expected.checks,843);eq("reuse.peer_findings",peer.expected.findings,16);
  const cc=psig(s,"column_constraints"),ng=psig(s,"nongrowing_balance");
  same("helper.column_contract",cc.result,"q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧ backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧ 10*carry q (i+1)≤q i+carry q i ∧ q i+carry q i≤10*carry q (i+1)+9 ∧ 10*backCarry q L i≤q i+backCarry q L (i+1) ∧ q i+backCarry q L (i+1)≤10*backCarry q L i+9");
  same("helper.nongrowth_contract",ng.result,"nextColumns q L i+10*(carry q(i+1)+backCarry q L i)=2*q i+carry q i+backCarry q L(i+1)");
  same("foundation.column_equation",H.signature(F.foundation,"column_equation").result,"output q i+10*carry q(i+1)=q i+carry q i");
  same("foundation.back_equation",H.signature(F.foundation,"back_column_equation").result,"backOutput q L i+10*backCarry q L i=q i+backCarry q L(i+1)");
  same("foundation.no_overflow",H.signature(F.foundation,"next_column_no_overflow").result,"nextColumns q L i+10*(carry q(i+1)+carry q(L-i))=2*q i+carry q i+carry q(L-1-i)");
  has("helper.reflected_index",H.block(s,"nongrowing_balance"),"have hind : L - 1 - i = L - (i + 1) := by omega");
  const base=[
    ["k","Nat → Nat"],["j","Nat → Nat"],["c","Nat → Nat"],["b","Nat → Nat"],["f","Nat → Nat"],["L","Nat"],["i","Nat"],
    ["hk","Admissible L k"],["hj","Admissible L j"],["hc","Admissible L c"],["hb","Admissible L b"],["hi","i<L"],
    ["hKNG","carry k L=0"],["hJNG","carry j L=0"],["hCNG","carry c L=0"],["hBNG","carry b L=0"],
    ["hKJ","nextColumns k L i=j i"],["hJC","nextColumns j L i=c i"],["hCB","nextColumns c L i=b i"],["hBF","nextColumns b L i=f i"]
  ];
  const more=[
    [["hKTen","k i=10"],["hJZero","j i=0"],["hLow","carry k i=0 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=1"],["hBack","backCarry k L i=1 ∧ backCarry j L i=0 ∧ backCarry c L i=0 ∧ backCarry b L i=0"],["hF","f i=9 ∨ f i=10"]],
    [["hKBound","k i≤9"],["hLow","carry k i=1 ∧ carry j i=0 ∧ carry c i=0 ∧ carry b i=0"],["hBack","backCarry k L i=0 ∧ backCarry j L i=1 ∧ backCarry c L i=1 ∧ backCarry b L i=1"]]
  ];
  const returns=[
    "c i=1 ∧ b i=4 ∧ carry k(i+1)=1 ∧ carry j(i+1)=0 ∧ carry c(i+1)=0 ∧ carry b(i+1)=0 ∧ backCarry k L(i+1)=0 ∧ backCarry j L(i+1)=1 ∧ backCarry c L(i+1)=1 ∧ backCarry b L(i+1)+9=f i",
    "f i≤11 ∧ ((k i=4 ∧ j i=9 ∧ c i=9 ∧ b i=9 ∧ f i=9) ∨ (k i=6 ∧ j i=14 ∧ c i=9 ∧ b i=9 ∧ f i=9) ∨ (k i=8 ∧ (j i=17 ∨ j i=18) ∧ 14≤c i ∧ c i≤17 ∧ 9≤b i ∧ b i≤15) ∨ (k i=9 ∧ j i=9 ∧ c i=9 ∧ b i=9 ∧ f i=9))"
  ];
  const examples=auditExamples(a),meta=JSON.parse(F.metadata);eq("audit.count",examples.length,2);eq("metadata.module",meta.module,module);
  eq("metadata.names",meta.endpoints.map(x=>x.name),names);eq("metadata.arities",meta.endpoints.map(x=>x.arity),arity);
  const pointContracts=[];
  names.forEach((n,t)=>{
    const expect=[...base,...more[t]],sig=typecheck("endpoint."+n,s,n,expect,returns[t]).sig,b=body(s,n),ex=H.signature(examples[t],"",true);
    eq("metadata.header."+n,meta.endpoints[t].header,sig.header);same("metadata.result."+n,meta.endpoints[t].return_type,sig.result);eq("metadata.arguments."+n,meta.endpoints[t].arguments,expect.map(x=>x[0]));
    same("audit.binders."+n,ex.binders,sig.binders);same("audit.result."+n,ex.result,sig.result);
    apps.push(application("audit.apply."+n,examples[t],module+"."+n,sig,expect.map(x=>x[0])));
    eq("audit.axiom."+n,(a.match(new RegExp("#print axioms "+module.replace(/\./g,"\\.")+"\\."+n,"g"))||[]).length,1);
    eq("source.axiom."+n,(s.match(new RegExp("#print axioms "+n+"\\b","g"))||[]).length,1);
    for(const[row,adm,clock,map,out]of[["k","hk","hKNG","hKJ","j"],["j","hj","hJNG","hJC","c"],["c","hc","hCNG","hCB","b"],["b","hb","hBNG","hBF","f"]]){
      const cl=b.split("\n").find(x=>x.includes(":= column_constraints "+row+" ")),nl=b.split("\n").find(x=>x.includes(":= nongrowing_balance "+row+" "));
      apps.push(application(n+".column."+row,cl,"column_constraints",cc,[row,"L","i",adm,"hi"]));
      apps.push(application(n+".nongrowth."+row,nl,"nongrowing_balance",ng,[row,"L","i",adm,"hi",clock]));
      has(n+".rewrite."+row,b,"rw ["+map+"] at h"+row.toUpperCase()+"Map");
      pointContracts.push({endpoint:n,row,coefficient:row+" i",next_low:"carry "+row+"(i+1)",current_back:"backCarry "+row+" L i",next_back:"backCarry "+row+" L(i+1)",output:out+" i",column_contract:X.subst(cc.result,{q:row}),map_contract:X.subst(ng.result,{q:row}).replace("nextColumns "+row+" L i",out+" i")});
    }
  });

  same("source.first_split",body(s,names[0]).slice(body(s,names[0]).indexOf("rcases hF")),"rcases hF with hNine | hTen <;> omega");
  has("source.second_cases",body(s,names[1]),"have hKCases : k i=4 ∨ k i=6 ∨ k i=8 ∨ k i=9 := by omega");
  same("source.second_split",body(s,names[1]).slice(body(s,names[1]).indexOf("rcases hKCases")),"rcases hKCases with hFour | hSix | hEight | hNine <;> omega");
  function abstractPoint(raw,row,out){
    const m={};m[norm("backCarry "+row+" L(i+1)")]="z"+row;m[norm("backCarry "+row+" L i")]="r"+row;
    m[norm("carry "+row+"(i+1)")]="n"+row;m[norm("carry "+row+" i")]="l"+row;m[norm(row+" i")]=row.toUpperCase();
    if(out)m[norm(out+" i")]=out.toUpperCase();
    let t=norm(raw);for(const[k,v]of Object.entries(m).sort((a,b)=>b[0].length-a[0].length))t=t.split(k).join(v);return t;
  }
  for(const p of pointContracts){
    const r=p.row,Q=r.toUpperCase(),o=p.output[0].toUpperCase();
    same("abstraction."+p.endpoint+"."+r+".column",abstractPoint(p.column_contract,r),
      Q+"≤18 ∧ l"+r+"≤1 ∧ n"+r+"≤1 ∧ r"+r+"≤1 ∧ z"+r+"≤1 ∧ 10*n"+r+"≤"+Q+"+l"+r+" ∧ "+Q+"+l"+r+"≤10*n"+r+"+9 ∧ 10*r"+r+"≤"+Q+"+z"+r+" ∧ "+Q+"+z"+r+"≤10*r"+r+"+9");
    same("abstraction."+p.endpoint+"."+r+".map",abstractPoint(p.map_contract,r,p.output[0]),
      o+"+10*(n"+r+"+r"+r+")=2*"+Q+"+l"+r+"+z"+r);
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


  prove("first.k_next_low",["10*nk≤10","10≤10*nk+9","nk≤1"],"nk=1");
  prove("first.k_next_back",["J=0","nk=1","J+10*(nk+1)=2*10+zk"],"zk=0");
  prove("first.j_next_low",["10*nj≤0"],"nj=0");
  prove("first.c_bound",["C+10*nj=2*0+zj","nj=0","zj≤1"],"C=zj ∧ C≤1");
  prove("first.c_next_low",["C≤1","10*nc≤C+1"],"nc=0");
  prove("first.b_bound",["B+10*nc=2*C+1+zc","nc=0","C≤1","zc≤1"],"B≤4");
  prove("first.b_next_low",["B≤4","10*nb≤B+1"],"nb=0");
  prove("first.b_lower",["F+10*nb=2*B+1+zb","nb=0","zb≤1","F=9 ∨ F=10"],"4≤B");
  prove("first.b_exact",["B≤4","4≤B"],"B=4");
  prove("first.c_and_back",["B=4","B=2*C+1+zc","C≤1","zc≤1"],"C=1 ∧ zc=1");
  prove("first.j_back",["C=zj","C=1"],"zj=1");
  prove("first.f_correlated",["F+10*nb=2*B+1+zb","nb=0","B=4"],"zb+9=F");
  prove("second.coefficient_lower_from_actual_back",["10≤P+z","z≤1"],"9≤P");
  prove("second.c_upper",["J≤18","nj≤1","10*nj≤J","J≤10*nj+9","zj≤1","C+10*(nj+1)=2*J+zj"],"C≤17",["nj"]);
  prove("second.b_upper",["C≤17","nc≤1","10*nc≤C","C≤10*nc+9","zc≤1","B+10*(nc+1)=2*C+zc"],"B≤15",["nc"]);
  prove("second.f_upper",["B≤15","nb≤1","10*nb≤B","B≤10*nb+9","zb≤1","F+10*(nb+1)=2*B+zb"],"F≤11",["nb"]);
  prove("second.c_inverse",["C≤18","nc≤1","zc≤1","10*nc≤C","C≤10*nc+9","B+10*(nc+1)=2*C+zc","9≤B"],"C=9 ∨ (14≤C ∧ C≤18)",["nc"]);
  prove("second.j_inverse",["J≤18","nj≤1","zj≤1","10*nj≤J","J≤10*nj+9","C+10*(nj+1)=2*J+zj","C=9 ∨ (14≤C ∧ C≤18)"],"J=9 ∨ J=14 ∨ J=17 ∨ J=18",["nj"]);
  prove("second.k_complete",["K≤9","nk≤1","zk≤1","10*nk≤K+1","K+1≤10*nk+9","K+zk≤9","J+10*nk=2*K+1+zk","J=9 ∨ J=14 ∨ J=17 ∨ J=18"],"K=4 ∨ K=6 ∨ K=8 ∨ K=9",["nk"]);
  for(const[k,j]of[[4,9],[6,14],[9,9]]){
    prove("second.row"+k+".j",["K="+k,"nk≤1","zk≤1","10*nk≤K+1","K+1≤10*nk+9","K+zk≤9","J+10*nk=2*K+1+zk","J=9 ∨ J=14 ∨ J=17 ∨ J=18"],"J="+j,["nk"]);
    prove("second.row"+k+".c",["J="+j,"nj≤1","zj≤1","10*nj≤J","J≤10*nj+9","C+10*(nj+1)=2*J+zj","9≤C"],"C=9",["nj"]);
  }
  prove("second.c_nine_to_b_nine",["C=9","10*nc≤C","C≤10*nc+9","zc≤1","B+10*(nc+1)=2*C+zc","9≤B"],"B=9");
  prove("second.b_nine_to_f_nine",["B=9","10*nb≤B","B≤10*nb+9","zb≤1","10≤B+zb","F+10*(nb+1)=2*B+zb"],"F=9");
  prove("second.row8.j",["K=8","10*nk≤K+1","zk≤1","J+10*nk=2*K+1+zk"],"J=17 ∨ J=18");
  prove("second.row8.c_lower",["J=17 ∨ J=18","nj≤1","C+10*(nj+1)=2*J+zj"],"14≤C");
  prove("second.row8.interval",["14≤C","C≤17","9≤B","B≤15"],"14≤C ∧ C≤17 ∧ 9≤B ∧ B≤15");
  findings.push(
    {id:"scope",statement:"Only the new full25/full23 module is independently reviewed; author validation, prior843 and Foundation proofs are not replayed."},
    {id:"exact_import",statement:"Only the exact accepted Foundation module P196.Foundations.LychrelDigitSums is imported. All three private primitives are literal existing copies."},
    {id:"callers",statement:"The two exact public domains have25 and23 arguments. Four SAME admissible input rows, four zero-overflow bits and four current-column maps are explicit. No F-admissibility is assumed."},
    {id:"room",statement:"Both endpoints require only i<L. All next-low and next-reflected atoms are literally i+1; no additional i+1<L or boundary premise is silently introduced."},
    {id:"actual_bits",statement:"All reflected-after quantities are actual backCarry values of the supplied rows. None is replaced by an external scalar bit or a198 shortcut."},
    {id:"first_complete",statement:"K10/J0, incoming lows0011/backs1000 and F9or10 give C1/B4, next lows1000, next reflected K/J/C011 and backBnext+9=F."},
    {id:"first_mode",statement:"Both F9 and F10 branches remain. The final B reflected bit is correlated with the chosen F value."},
    {id:"second_complete",statement:"The low1000/back0111 frame and K≤9 imply all four source cases K4/6/8/9. The reverse implications are universally checked from actual linear column constraints."},
    {id:"second_exact_rows",statement:"K4,6,9 respectively give J9,14,9 and C=B=F9. The K8 case retains J17or18,C14..17,B9..15."},
    {id:"second_bound",statement:"F≤11 follows from J≤18→C≤17→B≤15 and the actual nongrowing equations. The K8 alternative is not collapsed to a unique row."},
    {id:"free_ports",statement:"The second endpoint leaves every reflected-after carry unassigned unless constrained by the original equations. No unreturned carry equality is promoted."},
    {id:"mathematics",statement:"The independent proof uses universal Nat affine implications, complete explicit bit partitions and the source four-case split. No finite word or model census is executed."},
    {id:"application",statement:"All16 primitive calls and both fully applied imported examples have their complete exact arguments checked."},
    {id:"audit",statement:"Both complete caller domains, results and qualified axiom-print names match the selected source and frozen metadata."},
    {id:"old_evidence",statement:"Existing843/16 primitive review remains separately bound. Reusing its exact helper bodies does not promote any pending actual consumer or native result."},
    {id:"limitations",statement:"PASS_SOURCE_ONLY_UNCOMPILED. No Lean/kernel execution, actual24 attachment, native admission or196 reachability is claimed."}
  );
  return{schema:"p196-independent-one-five-two-next-ports-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,finding_count:findings.length,counts:{public_endpoints:2,explicit_arguments:48,complete_calls:apps.length,universal_implications:mathChecks.length,counterexample_clauses:mathChecks.reduce((n,x)=>n+x.runs.length,0)},selected:{source:U.pin(s),audit:U.pin(a)},checks,applications:apps,point_contracts:pointContracts,mathematical_certificates:mathChecks,findings,reuse:I.reuse,limits:I.limits,execution:I.execution};
}
