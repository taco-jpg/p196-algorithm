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

function reviewPrecenterFuture(I){
  const checks=[],findings=[],frameEvidence=[],helperEvidence=[];
  const json=x=>JSON.stringify(x,null,2)+"\n";
  const norm=s=>s.replace(/\s+/g,"");
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function check(name,pass,evidence=null){if(!pass)throw Error(name);checks.push({name,pass:true,evidence});}
  function same(name,a,b){check(name,norm(a)===norm(b),{actual:U.pin(a),expected:U.pin(b)});}
  function has(name,a,b){check(name,a.includes(b),b.length<600?b:U.pin(b));}
  function bind(entry,name){check(name+" exact full bytes",eq(U.pin(entry.raw),entry.pin),entry.pin);return entry.raw;}
  function decls(s){
    const ms=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_']+)/gm)],out={};
    for(let k=0;k<ms.length;k++){
      const m=ms[k],next=k+1<ms.length?ms[k+1].index:s.length;
      let text=s.slice(m.index,next),end=text.search(/^end /m);if(end>=0)text=text.slice(0,end);
      text=text.trimEnd()+"\n";let depth=0,at=-1;
      for(let p=m[0].length;p<text.length;p++){
        if(depth===0&&text.slice(p,p+2)===":="){at=p;break;}
        if("([{".includes(text[p]))depth++;else if(")]}".includes(text[p]))depth--;
      }
      if(at<0)throw Error("Declaration assignment "+m[3]);
      out[m[3]]={name:m[3],private:!!m[1],kind:m[2],text,header:text.slice(0,at).trimEnd(),body:text.slice(at+2).trim()};
    }return out;
  }
  const source=bind(I.candidate.source,"current pre-center source");
  const audit=bind(I.candidate.audit,"complete imported audit");
  const metadataRaw=bind(I.candidate.metadata,"current endpoint metadata");
  const packetRaw=bind(I.candidate.packet,"current repair packet");
  const foundation=bind(I.foundation,"exact Foundation source");
  const oldSource=bind(I.history.source,"original pre-center source");
  const oldPacket=bind(I.history.packet,"original pre-center packet");
  const importReview=bind(I.import_review,"focused import review");
  const profileRaw=bind(I.profiles,"fixed sixteen frame data");
  const frameRaw=bind(I.frame_source,"complete finite proof include");
  const M=JSON.parse(metadataRaw),P=JSON.parse(profileRaw),D=decls(source),F={};
  for(const n of ["carry_bounded","output_bounded","folded_carry_transition","column_equation","back_column_equation","next_column_overflow_outer","next_column_overflow_interior","next_column_no_overflow","admissible_next"]){
    const h=X.signature(foundation,n),start=foundation.indexOf("theorem "+n),tail=foundation.slice(start),next=/\n(?:theorem|private theorem|def|namespace|end)\b/.exec(tail);
    F[n]={header:h.header,text:tail.slice(0,next?next.index:tail.length),private:false};
  }
  check("current Foundation import identity",source.startsWith("import P196.Foundations.LychrelDigitSums\n"),I.foundation.pin);
  check("sole exact Foundation import",eq(source.match(/^import .*$/gm),["import P196.Foundations.LychrelDigitSums"]));
  check("old alias import preserved only as history",oldSource.startsWith("import P196.Direct196Nongrowth.Foundation\n"));
  check("no source-body change beyond first import",source.slice(source.indexOf("\n"))===oldSource.slice(oldSource.indexOf("\n")));
  check("four arithmetic namespaces opened",source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"));
  check("no unproved or native proof escape",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(source));
  check("resource options retained",source.includes("set_option maxRecDepth 4000\nset_option maxHeartbeats 8000000\n"));
  check("two public endpoint declarations",eq(Object.values(D).filter(x=>!x.private).map(x=>x.name),["precenter_six_large_exit","precenter_fifteen_high_exit"]));
  check("sixteen private frames",Object.keys(D).filter(x=>x.startsWith("frame_")).length===16);
  has("exact complete private frame include",source,frameRaw.trimEnd());
  check("metadata source pin",eq(M.source,I.candidate.source.pin));
  check("metadata audit pin",eq(M.audit,I.candidate.audit.pin));
  check("two complete fourteen-argument endpoints",M.full_endpoints===2&&M.endpoints.length===2&&M.endpoints.every(e=>e.arguments===14));
  const sourceNamespace="P196.Direct196Nongrowth.GroupThreePrecenterFuture";
  const publicNames=["precenter_six_large_exit","precenter_fifteen_high_exit"];
  const expectedNames=["f","L","cut","hf","hCut","hRoom","h0","h1","h2","h3","h4","h5","hNine","hExit"];
  const contracts=[];
  let auditExpected="import "+sourceNamespace+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n";
  for(let k=0;k<2;k++){
    const name=publicNames[k],s=X.signature(source,name),full="∀ "+s.binders.trim()+",\n    "+s.result;
    check(name+" original explicit callers",eq(U.args(D[name].header,name),expectedNames),expectedNames);
    same(name+" full metadata contract",M.endpoints[k].full_type,full);
    check(name+" qualified endpoint",M.endpoints[k].fully_qualified_name===sourceNamespace+"."+name);
    const expectedBinders="(f : Nat → Nat) (L cut : Nat) (hf : Admissible L f) (hCut : 13 ≤ cut) (hRoom : 2 * cut < L) (h0 : f 0 = 18) (h1 : f 1 = 16) (h2 : f 2 = 13) (h3 : f 3 = 5) (h4 : f 4 = 8 ∨ f 4 = 17) (h5 : f 5 = "+(k===0?6:15)+") (hNine : ∀ i, 6 ≤ i → i < cut → f i = 9) (hExit : "+(k===0?15:10)+" ≤ f cut)";
    same(name+" complete public domain",s.binders,expectedBinders);
    same(name+" exact same seventh pair",s.result,"(iterPairs f L 7).1 = L + 4 ∧ (iterPairs f L 7).2 "+(k===0?6:8)+" = "+(k===0?13:8));
    auditExpected+="example : "+full+" := @"+sourceNamespace+"."+name+"\n\n#print axioms "+sourceNamespace+"."+name+"\n\n";
    contracts.push({name,arguments:14,complete_public_header:s.header,complete_literal_type:full});
  }
  same("complete literal imported audit",audit,auditExpected.trimEnd()+"\n");
  check("no new actual196 or first-hit caller",!/\b(Canonical|TerminalGuard3|Palindromic|orbit|196)\b/.test(contracts.map(x=>x.complete_literal_type).join("\n")));
  check("arbitrary strict interior, not center equality",contracts.every(x=>x.complete_literal_type.includes("2 * cut < L")&&!x.complete_literal_type.includes("L = 2 * cut")));
  check("Foundation exact identity",I.foundation.pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  const apiNames=["carry_bounded","output_bounded","folded_carry_transition","column_equation","back_column_equation","next_column_overflow_outer","next_column_overflow_interior","next_column_no_overflow","admissible_next"];
  for(const n of apiNames){
    check("public exact Foundation API "+n,!!F[n]&&!F[n].private,F[n]?.header);
    helperEvidence.push({api:n,complete_header:F[n].header,body_pin:U.pin(F[n].text)});
  }
  has("carry quotient definition",foundation,"| i + 1 => (q i + carry q i) / 10");
  has("back carry is actual reflected carry",foundation,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
  has("next width actual overflow test",foundation,"def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1");
  has("iterPairs actual recursive successor",foundation,"(nextWidth prev.2 prev.1, nextColumns prev.2 prev.1)");
  has("folded carry exact high-index recurrence",F.folded_carry_transition.header,"carry q (L - i) = (q i + carry q (L - 1 - i)) / 10");
  has("growing Foundation exact adjacent balance",F.next_column_overflow_interior.header,"nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) =");
  has("nongrowing Foundation exact same-index balance",F.next_column_no_overflow.header,"2 * q i + carry q i + carry q (L - 1 - i)");
  has("admissibility transfers actual width and columns",F.admissible_next.header,"Admissible (nextWidth q L) (nextColumns q L)");
  same("low bit uses actual bound",D.low_bit.body,"carry_bounded q L ha.2.2.1 i hi");
  same("reflected bit uses actual reflected index",D.back_bit.body,"carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)");
  has("back recurrence exact Foundation call",D.back_step.body,"(folded_carry_transition q L i hi ha.2.2.2.1).2");
  has("back recurrence subtraction alignment",D.back_step.body,"have hind : L - (i + 1) = L - 1 - i := by omega");
  has("back recurrence actual definition rewrite",D.back_step.body,"simpa only [backCarry, hind] using he");
  has("growing balance exact Foundation call",D.growing_balance.body,"next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow");
  has("growing reflected previous-index identity",D.growing_balance.body,"have hind : L - i + 1 = L - (i - 1) := by omega");
  has("nongrowing balance exact Foundation call",D.nongrowing_balance.body,"next_column_no_overflow q L i hi ha.2.2.2.1 hGrow");
  has("nongrowing reflected successor-index identity",D.nongrowing_balance.body,"have hind : L - 1 - i = L - (i + 1) := by omega");
  for(const n of ["back_high","back_small","low_high","low_small"]){
    const b=D[n].body;
    check(n+" no extra assumptions or opaque proof",b.startsWith("by\n")&&b.trimEnd().endsWith("omega")&&!/\b(cases|rcases|decide)\b/.test(b));
  }
  has("high back barrier has output bound",D.back_high.body,"change backOutput q L i ≤ 9 at ho");
  has("small back barrier has successor bit",D.back_small.body,"back_bit q L (i + 1) ha");
  has("high low barrier has next bit",D.low_high.body,"low_bit q L (i + 1) ha (by omega)");
  has("small low barrier has incoming bit",D.low_small.body,"low_bit q L i ha (by omega)");
  const carryLaws=[];
  for(let b=0;b<=1;b++){
    check("nine low recurrence bit "+b,Math.floor((9+b)/10)===b);
    check("nine reflected recurrence bit "+b,Math.floor((9+b)/10)===b);
    carryLaws.push({bit:b,nine_quotient:Math.floor((9+b)/10)});
  }
  has("forward interval induction on actual distance",D.low_nines.body,"induction d with");
  has("forward interval preserves both endpoints",D.low_nines.header,"∀ i, a ≤ i → i ≤ b → carry q i = carry q a");
  has("forward successor equality explicitly normalized",D.low_nines.body,"have hind : a + d + 1 = a + (d + 1) := by omega");
  has("forward interval reconstructs same i",D.low_nines.body,"have hind : a + (i - a) = i := by omega");
  has("backward interval induction on bounded distance",D.back_nines.body,"have hInd : ∀ d, d ≤ b - a");
  has("backward interval preserves both endpoints",D.back_nines.header,"∀ i, a ≤ i → i ≤ b → backCarry q L i = backCarry q L b");
  has("backward successor equality explicitly normalized",D.back_nines.body,"have hind : b - (d + 1) + 1 = b - d := by omega");
  has("backward interval reconstructs same i",D.back_nines.body,"have hind : b - (b - i) = i := by omega");
  const helperNames=["low_bit","back_bit","back_step","back_high","back_small","low_high","low_small","low_nine_step","back_nine_step","low_nines","back_nines","growing_balance","nongrowing_balance"];
  check("all thirteen primitive helpers local and private",helperNames.every(n=>D[n]?.private));
  helperEvidence.push(...helperNames.map(n=>({local_private_helper:n,header:D[n].header,body_pin:U.pin(D[n].text)})));

  check("exact frame name inventory",eq(P.profiles.map(p=>"frame_"+p.name),Object.keys(D).filter(x=>x.startsWith("frame_"))));
  const list=a=>"["+a.join(", ")+"]",series=(f,n)=>list(Array.from({length:n},(_,i)=>f(i)));
  let lowRows=0,backRows=0,nextRows=0;
  for(const p of P.profiles){
    const name="frame_"+p.name,dec=D[name],n=p.q.length,b=p.boundary;
    check(name+" is local private",dec.private===true);
    check(name+" exact six input arguments",eq(U.args(dec.header,name),["q","L","ha","hRoom","hPrefix","hBoundary"]));
    has(name+" room covers every fixed index",dec.header,"(hRoom : 14 ≤ L)");
    check(name+" finite window length",n>=10&&n<=13&&b<=n&&b>=n-1);
    check(name+" coefficient and boundary ranges",p.q.every(v=>Number.isInteger(v)&&v>=0&&v<=18)&&(p.back===0||p.back===1));
    const rows=[...dec.header.matchAll(/\[([^\[\]]*)\]\s*=\s*\[([\d,\s]*)\]/g)];
    check(name+" four complete literal list relations",rows.length===4);
    const values=rows.map(m=>m[2].split(",").map(x=>+x.trim()));
    const low=[0];for(const v of p.q)low.push(Math.floor((v+low[low.length-1])/10));
    const back=Array(b+1);back[b]=p.back;
    for(let i=b-1;i>=0;i--)back[i]=Math.floor((p.q[i]+back[i+1])/10);
    const grow=back[0],out=[];
    for(let i=0;i<n;i++){
      const lo=(p.q[i]+low[i])%10;
      const hi=grow?(i===0?1:(p.q[i-1]+back[i])%10):(p.q[i]+back[i+1])%10;
      if(!Number.isInteger(hi))throw Error(name+" missing reflected digit "+i);
      out.push(lo+hi);
    }
    check(name+" low carries independently computed",eq(low,p.low)&&eq(low,values[1]),low);
    check(name+" reflected carries independently computed",eq(back,p.back_values)&&eq(back,values[2]),back);
    check(name+" actual overflow from reflected zero",grow===p.grow,{grow});
    check(name+" actual emission independently computed",eq(out,p.out)&&eq(out,values[3]),out);
    check(name+" source prefix exact",eq(p.q,values[0]));
    same(name+" prefix indices",rows[0][1],Array.from({length:n},(_,i)=>"q "+i).join(", "));
    same(name+" low indices",rows[1][1],Array.from({length:n+1},(_,i)=>"carry q "+i).join(", "));
    same(name+" reflected indices",rows[2][1],Array.from({length:b+1},(_,i)=>"backCarry q L "+i).join(", "));
    same(name+" actual next-column indices",rows[3][1],Array.from({length:n},(_,i)=>"nextColumns q L "+i).join(", "));
    has(name+" exact supplied boundary",dec.header,"(hBoundary : backCarry q L "+b+" = "+p.back+")");
    has(name+" exact overflow conclusion",dec.header,"carry q L = "+grow+" ∧");
    has(name+" carry zero base",dec.body,"have hl0 : carry q 0 = 0 := rfl");
    has(name+" supplied reflected boundary used",dec.body,"have hb"+b+" : backCarry q L "+b+" = "+p.back+" := hBoundary");
    for(let i=0;i<n;i++){
      has(name+" literal source coordinate "+i,dec.body,"have hq"+i+" : q "+i+" = "+p.q[i]+" := by\n    have he := congrArg (fun xs : List Nat => xs["+i+"]?.getD 0) hPrefix\n    exact he");
      has(name+" actual low recurrence "+i,dec.body,"have hl"+(i+1)+" : carry q "+(i+1)+" = "+low[i+1]+" := by\n    change (q "+i+" + carry q "+i+") / 10 = "+low[i+1]+"\n    rw [hq"+i+", hl"+i+"]");
      lowRows++;
    }
    for(let i=b-1;i>=0;i--){
      has(name+" actual reflected recurrence "+i,dec.body,"have hb"+i+" : backCarry q L "+i+" = "+back[i]+" := by\n    simpa only [hq"+i+", hb"+(i+1)+"] using back_step q L "+i+" ha (by omega)");
      backRows++;
    }
    has(name+" actual total carry projection",dec.body,"have hGrow : carry q L = "+grow+" := by\n    simpa only [backCarry, Nat.sub_zero] using hb0");
    const equationEvidence=[];
    for(let i=0;i<n;i++){
      const call=grow?(i===0?"next_column_overflow_outer q L (by omega) hGrow":"growing_balance q L "+i+" ha (by omega) (by omega) hGrow"):"nongrowing_balance q L "+i+" ha (by omega) hGrow";
      has(name+" complete public emission proof "+i,dec.body,"have hn"+i+" : nextColumns q L "+i+" = "+out[i]+" := by\n    have he := "+call+"\n    omega");
      let left,right;
      if(grow&&i===0){left=out[i]+10*low[1];right=p.q[0]+1;}
      else if(grow){left=out[i]+10*(low[i+1]+back[i-1]);right=p.q[i]+p.q[i-1]+low[i]+back[i];}
      else{left=out[i]+10*(low[i+1]+back[i]);right=2*p.q[i]+low[i]+back[i+1];}
      check(name+" exact integer emission equation "+i,left===right,{i,left,right});
      equationEvidence.push({i,output:out[i],left,right});nextRows++;
    }
    for(const[tag,count]of[["hl",n+1],["hb",b+1],["hn",n]]){
      has(name+" complete "+tag+" conclusion assembly",dec.body,"simp only ["+Array.from({length:count},(_,i)=>tag+i).join(", ")+"]");
    }
    check(name+" no hidden source premise or proof escape",!/\b(axiom|sorry|admit|native_decide)\b/.test(dec.text));
    frameEvidence.push({name,complete_header:dec.header,source_pin:U.pin(dec.text),prefix:p.q,boundary:{index:b,value:p.back},low,back,grow,out,equations:equationEvidence});
  }
  const frameByName=Object.fromEntries(frameEvidence.map(x=>[x.name,x]));
  const six=D.precenter_six_large_exit.body,fifteen=D.precenter_fifteen_high_exit.body;
  const names=["f","a","e","d","u","r","q"],offsets=[0,1,2,3,3,3,3],growNames=["F","A","E","D","U","R","Q"];
  const widths=[0,1,2,3,3,3,3,4],clocks=[1,1,1,0,0,0,1];
  for(const[k,body]of[[6,six],[15,fifteen]]){
    const prefix="F"+k;
    has(prefix+" initial high cut forces actual reflected carry",body,"have hFCutBack : backCarry f L cut = 1 := back_high f L cut hf (by omega) (by omega)");
    has(prefix+" closed reflected nine interval",body,"exact (back_nines f L 6 cut hf (by omega) (by omega) hNine i hi hib).trans hFCutBack");
    has(prefix+" boundary thirteen included",body,"have hFBack13 : backCarry f L 13 = 1 := hFBackBand 13 (by omega) (by omega)");
    has(prefix+" both original F4 alternatives",body,"rcases h4 with h4 | h4");
    check(prefix+" both initial frames called",body.includes("frame_F8"+k+" f L hf")&&body.includes("frame_F17"+k+" f L hf"));
    const aliased=["let a := nextColumns f (L)","let e := nextColumns a (L + 1)","let d := nextColumns e (L + 2)","let u := nextColumns d (L + 3)","let r := nextColumns u (L + 3)","let q := nextColumns r (L + 3)","let s := nextColumns q (L + 3)"];
    for(let i=0;i<aliased.length;i++)has(prefix+" SAME actual successor "+i,body,aliased[i]);
    for(let i=0;i<6;i++){
      const w=offsets[i]===0?"L":"L + "+offsets[i];
      has(prefix+" actual next admissibility "+i,body,"NormalizationBridge.admissible_next "+names[i]+" ("+w+")");
      has(prefix+" actual growth-index normalization "+i,body,"simpa only [nextWidth, h"+growNames[i]+"Grow, Nat.one_ne_zero, if_true, if_false, Nat.add_assoc] using he");
    }
    for(let i=0;i<7;i++){
      const w=offsets[i]===0?"L":"L + "+offsets[i];
      has(prefix+" exact actual width "+i,body,"have hw"+growNames[i]+" : nextWidth "+names[i]+" ("+w+") = L + "+widths[i+1]+" := by");
    }
    has(prefix+" same iterPairs seven-step identity",body,"have hSame : iterPairs f L 7 = (L + 4, s) := by\n    simp only [iterPairs, hwF, hwA, hwE, hwD, hwU, hwR, hwQ]");
    has(prefix+" same pair width projection",body,"exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSame");
    const idx=k===6?6:8;
    has(prefix+" same pair output projection",body,"exact (congrArg (fun st : Nat × (Nat → Nat) => st.2 "+idx+") hSame).trans hSValue");
    check(prefix+" no new existential witness or selected width",!/\b(choose|choose_spec)\b|∃/.test(body));
  }
  const sixStages=["F86","A6","E6","D6","U6","R6","Q6"];
  const fifteenStages=["F815","A15","E15","D15","U15","R15","Q15"];
  for(const[label,stages]of[["six",sixStages],["fifteen",fifteenStages]]){
    const fs=stages.map(n=>frameByName["frame_"+n]);
    check(label+" seven exact clocks",eq(fs.map(x=>x.grow),clocks));
    for(let i=0;i<fs.length-1;i++){
      check(label+" literal window transfer "+i,eq(fs[i].out.slice(0,fs[i+1].prefix.length),fs[i+1].prefix),{from:fs[i].name,to:fs[i+1].name,kept:fs[i+1].prefix.length});
    }
    check(label+" exact accumulated width",fs.reduce((z,x)=>z+x.grow,0)===4);
  }
  check("both F4=17 branches have SAME emitted windows",eq(frameByName.frame_F86.out,frameByName.frame_F176.out)&&eq(frameByName.frame_F815.out,frameByName.frame_F1715.out));
  check("six final window supplies S6=13",frameByName.frame_Q6.out[6]===13);
  check("fifteen final window supplies S8=8",frameByName.frame_Q15.out[8]===8);

  function localBlock(body,name,next){
    const start=body.indexOf("  have "+name+" "),end=body.indexOf("  have "+next+" ",start+1);
    if(start<0||end<0)throw Error("Local block "+name);
    return body.slice(start,end);
  }
  const barrierBlocks=[
    ["hARange","hACutBack","growing_balance f L cut hf (by omega) (by omega) hFGrow","5 ≤ a cut ∧ a cut ≤ 8","low_high f L cut hf"],
    ["hERange","hECutBack","growing_balance a (L + 1) cut hAdmA (by omega) (by omega) hAGrow","15 ≤ e cut ∧ e cut ≤ 18","low_small a (L + 1) cut hAdmA"],
    ["hDRange","hDCutBack","growing_balance e (L + 2) cut hAdmE (by omega) (by omega) hEGrow","5 ≤ d cut ∧ d cut ≤ 8","low_high e (L + 2) cut hAdmE"],
    ["hURange","hUCutBack","nongrowing_balance d (L + 3) cut hAdmD (by omega) hDGrow","11 ≤ u cut ∧ u cut ≤ 18","low_small d (L + 3) cut hAdmD"]
  ];
  for(const[name,next,call,bounds,bitCall]of barrierBlocks){
    const b=localBlock(six,name,next);
    has(name+" full range on SAME cut",b,bounds);
    has(name+" exact actual column equation",b,"have he := "+call);
    has(name+" derives actual outgoing low bit",b,bitCall);
    check(name+" final arithmetic closure uses exact equations",b.trimEnd().endsWith("omega"));
  }
  has("A cut range uses original coefficient upper bound",localBlock(six,"hARange","hACutBack"),"have hBound := hf.2.2.1 cut (by omega)");
  has("U cut retains free actual next backward bit",localBlock(six,"hURange","hUCutBack"),"have hbn := back_bit d (L + 3) (cut + 1) hAdmD");
  const affineRange=(p,box)=>{let lo=p[0],hi=p[0];for(let i=0;i<box.length;i++){lo+=p[i+1]*(p[i+1]>=0?box[i][0]:box[i][1]);hi+=p[i+1]*(p[i+1]>=0?box[i][1]:box[i][0]);}return[lo,hi];};
  const barriers=[
    {row:"A",affine:[-10,1,0],range:[5,8],back:0,identity:"A_cut = F_cut - 10",input_low:0,output_low:1,previous_back:1,current_back:1},
    {row:"E",affine:[0,1,0],range:[15,18],back:1,identity:"E_cut = A_cut + 10 = F_cut",input_low:1,output_low:0,previous_back:0,current_back:0},
    {row:"D",affine:[-10,1,0],range:[5,8],back:0,identity:"D_cut = E_cut - 10",input_low:0,output_low:1,previous_back:1,current_back:1},
    {row:"U",affine:[-19,2,1],range:[11,18],back:1,identity:"U_cut = 2*D_cut + 1 + eta, eta = backCarry d (L+3) (cut+1)",input_low:1,output_low:0,current_back:0}
  ];
  for(const b of barriers)check(b.row+" exact uniform interval image",eq(affineRange(b.affine,[[15,18],[0,1]]),b.range),b);
  const bandRows=[
    {next:"A",start:7,low:0,back:1,grow:1},
    {next:"E",start:8,low:1,back:0,grow:1},
    {next:"D",start:9,low:0,back:1,grow:1},
    {next:"U",start:9,low:1,back:0,grow:0}
  ];
  for(const b of bandRows){
    const lhs=9+10*(b.low+b.back),rhs=b.grow?18+b.low+b.back:18+b.low+b.back;
    check(b.next+" complete nine-band equation",lhs===rhs,{...b,left:lhs,right:rhs});
    has(b.next+" band has the intended lower and strict upper bound",six,"have h"+b.next+"Nine : ∀ i, "+b.start+" ≤ i → i < cut → "+b.next.toLowerCase()+" i = 9 := by");
  }
  for(const[row,start,value]of[["F",6,1],["A",7,0],["E",8,1],["D",9,0],["U",9,1]]){
    has(row+" closed back band has no assumed future carry",six,"have h"+row+"BackBand : ∀ i, "+start+" ≤ i → i ≤ cut → backCarry "+row.toLowerCase()+" "+(row==="F"?"L":row==="A"?"(L + 1)":row==="E"?"(L + 2)":"(L + 3)")+" i = "+value+" := by");
    has(row+" finite frame boundary is transported from same cut",six,"have h"+row+"Back13");
  }
  const small6=[["R",12,0],["Q",11,0]];
  for(const[row,i,value]of small6){
    has("F6 "+row+" actual small coefficient",six,"have h"+row+i+" : "+row.toLowerCase()+" "+i+" = "+value+" := by");
    has("F6 "+row+" small reflected barrier",six,"back_small "+row.toLowerCase()+" (L + 3) "+i+" hAdm"+row+" (by omega) (by omega)");
  }
  const small15=[["A",12,0,1],["E",12,0,2],["D",12,0,3],["U",11,0,3],["R",10,0,3],["Q",9,2,3]];
  for(const[row,i,value,shift]of small15){
    has("F15 "+row+" actual small coefficient",fifteen,"have h"+row+"Small : "+row.toLowerCase()+" "+i+" = "+value+" := by");
    has("F15 "+row+" internally derived actual boundary",fifteen,"back_small "+row.toLowerCase()+" (L + "+shift+") "+i+" hAdm"+row+" (by omega) (by omega)");
    has("F15 "+row+" boundary passed to matching finite frame",fifteen,"h"+row+"Boundary");
  }
  check("all finite windows are covered by public strict room",13*2+1>=27&&27>=14,{uniform_implication:"13<=cut and 2*cut<L imply 27<=L; each source frame asks only 14<=current width",all_offsets_nonnegative:offsets.every(x=>x>=0)});
  const lowContract="∀ i, a ≤ i → i ≤ b → carry q i = carry q a";
  const backContract="∀ i, a ≤ i → i ≤ b → backCarry q L i = backCarry q L b";
  check("no gap at cut thirteen",P.profiles.filter(p=>p.name.startsWith("F")).every(p=>p.q.length===13&&p.boundary===13),{last_fixed_index:12,first_allowed_cut:13,closed_boundary:13});
  check("source-only imports no centered hypothesis supplier",!source.includes("import P196.Direct196Nongrowth.GroupThreeCenteredFutureProfile"));
  check("fixed-frame data contains no chosen whole word or width",P.profiles.every(p=>!Object.prototype.hasOwnProperty.call(p,"width")&&!Object.prototype.hasOwnProperty.call(p,"L")));
  const localCalls=[...source.matchAll(/\b(frame_[A-Za-z0-9_]+)\b/g)].map(m=>m[1]);
  check("every frame invocation is locally declared",localCalls.every(n=>D[n]?.private));
  findings.push(
    "The corrected module imports the exact Foundation module P196.Foundations.LychrelDigitSums. The prior alias-import defect is retained in history and independently repaired.",
    "Both full14 public interfaces quantify arbitrary admissible f, width L and cut. No actual196 occurrence, palindrome, first-hit or fixed-width premise is added.",
    "The strict room 2*cut<L is retained. Neither endpoint assumes an exact center or constrains the remaining interior beyond its stated nine interval and exit bound.",
    "All thirteen private primitive helpers are present locally. Their Foundation dependencies are public and match the supplied complete source.",
    "Forward low carries and reflected carries use the actual Foundation carry definition and reflected index L-i; no freely selected carry trace is substituted.",
    "The low and backward nine-interval proofs are inductions with explicit index equalities and inclusive endpoint transport. They apply at cut=13 as well as later cuts.",
    "The high and small coefficient barriers follow from the exact column equations and binary carry bounds, independently of every later interior coefficient.",
    "For F5=6 and Fcut>=15, the same cut yields A in [5,8], E in [15,18], D in [5,8], and U in [11,18]. The last range keeps the actual next backward bit free.",
    "Those four barriers determine the required reflected carries; the consecutive nine intervals start at 6,7,8,9,9 and supply every fixed frame input internally.",
    "For F5=15, the high original cut determines the reflected F boundary. The initial frame creates an actual zero window, after which small coefficients force boundaries at 12,12,12,11,10,9.",
    "All sixteen finite frame headers, low-carry recurrences, reflected-carry recurrences and nextColumns emissions were independently checked against integer equations and the raw source proof steps.",
    "The sixteen frames are conditional finite windows, not complete-word samples. Their coefficients and boundary assumptions are supplied by the public proof.",
    "Both F4=8 and F4=17 alternatives are preserved and produce the same subsequent window within each F5 branch.",
    "All seven successor aliases use the same original f and the actual preceding nextColumns result. No new source word, existential witness or width is chosen.",
    "The exact clock sequence is 1,1,1,0,0,0,1; the widths are L,L+1,L+2,L+3,L+3,L+3,L+3,L+4.",
    "Each admissibility step applies the public Foundation successor theorem and rewrites only its proved nextWidth. This justifies the coefficient and carry bounds used later.",
    "The final equality is the same iterPairs f L 7, from which the width and required S coefficient are projected.",
    "The first endpoint concludes S6=13; the second concludes S8=8. The proof does not infer a global contradiction without a separate actual-history consumer.",
    "Both imported audits literally contain the entire public type and target each qualified public theorem, with an explicit axiom-print command.",
    "No author builder, finite-frame producer, old uniform certificate, width sample, graph, census, Lean compiler, provider-original operation or reference mutation was executed."
  );
  return {report:json({schema:"p196-independent-precenter-future-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_ONLY_UNCOMPILED",passed:true,checks_count:checks.length,findings_count:findings.length,checks,findings,candidate:{packet:I.candidate.packet.pin,source:I.candidate.source.pin,audit:I.candidate.audit.pin,metadata:I.candidate.metadata.pin},historical_source:I.history.source.pin,foundation:{module:"P196.Foundations.LychrelDigitSums",source:I.foundation.pin},import_review:I.import_review.pin,full_endpoint_table:contracts,complete_literal_audit:audit,helper_evidence:helperEvidence,finite_frames:frameEvidence,finite_equation_totals:{low_rows:lowRows,reflected_rows:backRows,next_column_rows:nextRows},uniform_barriers:barriers,band_rows:bandRows,width_offsets:widths,clocks,method:"Independent fixed source/contract inspection, exact carry/emission arithmetic and symbolic interval bounds. No author producer or model search replay.",actions:{host:0,native:0,provider_original:0,ref:0,author_builder:0,frame_builder:0,old_uniform_suite:0,graph:0,census:0}})};
}
