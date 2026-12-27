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


/*
 Independent source/API review. No author builder, Root interval producer,
 Lean compiler, graph traversal, model search or previous review is executed.
*/
function reviewUniformCenteredLeaf(I) {
  const checks=[], findings=[], json=x=>JSON.stringify(x,null,2)+"\n";
  const norm=s=>s.replace(/\s+/g,"");
  function check(name,pass,evidence=null) { if(!pass) throw Error(name); checks.push({name,pass:true,evidence}); }
  function eq(name,a,b) { check(name,a===b,{actual:typeof a==="string"&&a.length>250?U.pin(a):a,expected:typeof b==="string"&&b.length>250?U.pin(b):b}); }
  function same(name,a,b) { eq(name,norm(a),norm(b)); }
  function has(name,s,t) { check(name,s.includes(t),t.length>400?U.pin(t):t); }
  function exactPin(name,raw,p) { const a=U.pin(raw); check(name,["bytes","sha256","git_blob"].every(k=>a[k]===p[k]),a); }
  const packet=JSON.parse(I.packet), F=I.files;
  exactPin("Frozen whole packet",I.packet,I.packet_pin);
  for(const f of packet.files) exactPin("Whole packet member "+f.path,F[f.path],f);
  eq("Packet member inventory",Object.keys(F).length,17);
  const source=F["GroupThreeCenteredFutureProfile.lean.txt"],audit=F["ImportedAudit.lean.txt"];
  const meta=JSON.parse(F["ENDPOINTS.json"]),construction=JSON.parse(F["CONSTRUCTION.json"]);
  const foundation=I.foundation;
  exactPin("Exact accepted Foundation body",foundation,{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"});
  exactPin("Prior independent interval report",I.interval_report,I.interval_report_pin);
  exactPin("Prior interval reproduction",I.interval_reproduction,I.interval_reproduction_pin);
  const prior=JSON.parse(I.interval_report),priorRepro=JSON.parse(I.interval_reproduction);
  eq("Prior independent interval checks retained",prior.checks_passed,439);
  eq("Prior independent interval findings retained",prior.findings_count,18);
  eq("Prior input authority exact",priorRepro.Root_input.git_blob,"f282e42cb09e41f4cb24dcae2d6309fe426217d7");
  eq("Prior Root producer was not executed",priorRepro.operations.Root_producer,0);
  const data=JSON.parse(F["parents/SYMBOLIC_PROFILES.json"]);
  eq("Uniform parameter lower bound",data.domain_min,13);
  const builtInputs=JSON.parse(F["BUILD_INPUTS.json"]);
  eq("Author input uses exact Foundation",builtInputs.foundation_raw,foundation);
  eq("Author input uses exact symbolic profile text",builtInputs.profile_input_raw,F["parents/SYMBOLIC_PROFILES.json"]);
  const authorReport=JSON.parse(F["AUTHOR_SOURCE_REVIEW.json"]);
  // Its recorded pass count is provenance only; the author code is never executed here.
  const decls=[...source.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)\b/gm)].map(m=>({name:m[3],kind:m[2],private:!!m[1],at:m.index}));
  const D={};decls.forEach((d,i)=>{D[d.name]=source.slice(d.at,i+1<decls.length?decls[i+1].at:source.indexOf("\nend ",d.at)).trimEnd();});
  function d(n) { if(!(n in D))throw Error("Missing declaration "+n);return D[n]; }
  function splitProof(n) {const t=d(n),i=t.indexOf(":= by");if(i<0)throw Error("Proof delimiter "+n);return{header:t.slice(0,i).trimEnd(),body:t.slice(i+5).trim(),raw:t};}
  function signature(n) {
    const h=splitProof(n).header;let pos=h.indexOf(n)+n.length,groups=[],names=[];
    while(pos<h.length){while(/\s/.test(h[pos]||""))pos++;if(h[pos]!=="(")break;
      const begin=pos;let depth=0;do{let c=h[pos++];if(c==="(")depth++;if(c===")")depth--;}while(depth&&pos<h.length);
      if(depth)throw Error("Unclosed binder "+n);const raw=h.slice(begin,pos),inside=raw.slice(1,-1),colon=inside.indexOf(":");
      if(colon<0)throw Error("Untyped binder "+n);const ns=inside.slice(0,colon).trim().split(/\s+/);
      names.push(...ns);groups.push(raw);
    }
    while(/\s/.test(h[pos]||""))pos++;if(h[pos]!==":")throw Error("Result colon "+n);
    return{header:h,binder_text:groups.join("\n    "),names,result:h.slice(pos+1).trim()};
  }
  const endpoint="centered_four_family_seven_steps",full="P196.Direct196Nongrowth.GroupThreeCenteredFutureProfile."+endpoint;
  const sig=signature(endpoint),publicDecls=decls.filter(x=>!x.private);
  eq("Single public endpoint",JSON.stringify(publicDecls.map(x=>x.name)),JSON.stringify([endpoint]));
  eq("Full public argument count",sig.names.length,12);
  eq("Exact twelve argument names",JSON.stringify(sig.names),JSON.stringify(["f","cut","hf","hCut","h0","h1","h2","h3","h4","h5","hNine","hCenter"]));
  same("Metadata complete universal type","∀ "+sig.binder_text+",\n    "+sig.result,meta.endpoints[0].complete_type);
  eq("Metadata full endpoint",meta.endpoints[0].fully_qualified_name,full);
  const expectedAudit="import P196.Direct196Nongrowth.GroupThreeCenteredFutureProfile\n\nopen DecimalDigits FoldedDecimal OverflowCarryNormalization\nopen P196.Direct196Nongrowth.GroupThreeCenteredFutureProfile\n\nexample : "+meta.endpoints[0].complete_type+" := @"+full+"\n\n#print axioms "+full+"\n";
  eq("Entire literal imported audit",audit,expectedAudit);
  eq("Sole accepted import",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1])),JSON.stringify(["P196.Direct196Nongrowth.Foundation"]));
  has("Required lexical public namespaces",source,"open DecimalDigits FoldedDecimal OverflowCarryNormalization");
  check("No sorry/admit/axiom/unsafe/native_decide source proof",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(source));
  check("No new opaque or external proof declaration",!/\b(?:opaque|extern|implemented_by)\b/.test(source));
  check("No data certificate imported as assumption",!/\b(?:SYMBOLIC|DATA|json|JSON)\b/.test(sig.header));
  check("Every private declaration is local",decls.filter(x=>x.private).every(x=>x.name in D));
  const APIs={
    carry:"def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10",
    output:"def output (q : Nat → Nat) (i : Nat) : Nat :=\n  (q i + carry q i) % 10",
    extended:"def extended (q : Nat → Nat) (L i : Nat) : Nat :=\n  if i < L then output q i else carry q L",
    nextColumns:"def nextColumns (q : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  if carry q L = 0 then columnSum (output q) L i\n  else columnSum (extended q L) (L + 1) i",
    nextWidth:"def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1",
    iterPairs:"def iterPairs (q : Nat → Nat) (L : Nat) : Nat → Nat × (Nat → Nat)\n  | 0 => (L,q)\n  | k+1 =>\n    let prev := iterPairs q L k\n    (nextWidth prev.2 prev.1, nextColumns prev.2 prev.1)",
    forward_trace_unique:"theorem forward_trace_unique (q a : Nat → Nat) (k : Nat)\n    (hzero : a 0 = 0)\n    (hstep : ∀ i, i < k → a (i + 1) = (q i + a i) / 10) :\n    ∀ i, i ≤ k → a i = carry q i",
    carry_congr_upto:"theorem carry_congr_upto (q r : Nat → Nat) (L : Nat)\n    (h : ∀ i, i < L → q i = r i) :\n    ∀ i, i ≤ L → carry q i = carry r i",
    output_congr_upto:"theorem output_congr_upto (q r : Nat → Nat) (L : Nat)\n    (h : ∀ i, i < L → q i = r i) :\n    ∀ i, i < L → output q i = output r i",
    extended_congr_upto:"theorem extended_congr_upto (q r : Nat → Nat) (L : Nat)\n    (h : ∀ i, i < L → q i = r i) :\n    ∀ i, extended q L i = extended r L i"
  };
  for(const [n,t]of Object.entries(APIs)){has("Exact public Foundation API "+n,foundation,t);check("Foundation API is public "+n,!foundation.includes("private "+t.split("\n")[0]));}
  // All affine integers are kept as BigInts. No width is sampled or iterated.
  const A=(a,b)=>[BigInt(a),BigInt(b)],zero=A(0,0),one=A(0,1);
  const add=(a,b)=>A(a[0]+b[0],a[1]+b[1]),sub=(a,b)=>A(a[0]-b[0],a[1]-b[1]);
  const eqA=(a,b)=>a[0]===b[0]&&a[1]===b[1],print=a=>a.map(String);
  const le=(a,b)=>{const z=sub(b,a);return z[0]>=0n&&13n*z[0]+z[1]>=0n;};
  const lt=(a,b)=>le(add(a,one),b);
  function aff(s) {
    s=s.replace(/[()\s]/g,"");let m;
    if(/^\d+$/.test(s))return A(0,s);
    if((m=/^(?:(\d+)\*)?cut(?:([+-])(\d+))?$/.exec(s))){
      const a=BigInt(m[1]||1),b=m[3]?BigInt(m[3])*(m[2]==="-"?-1n:1n):0n;
      if(a*13n+b<0n)throw Error("Natural subtraction may truncate: "+s);
      return A(a,b);
    }throw Error("Unsupported affine expression "+s);
  }
  function sortBounds(xs) {
    const ys=[...new Map(xs.map(x=>[x.join(","),x])).values()].sort((a,b)=>{
      const d=13n*(a[0]-b[0])+a[1]-b[1];return d<0n?-1:d>0n?1:a[0]<b[0]?-1:a[0]>b[0]?1:0;});
    for(let i=1;i<ys.length;i++)if(!le(ys[i-1],ys[i]))throw Error("Affine order changes above cut13");
    return ys;
  }
  function merge(ps) {const out=[];for(const p of ps){if(eqA(p.lo,p.hi||A(999,999)))continue;const q=out.at(-1);if(q&&q.value===p.value&&q.hi&&eqA(q.hi,p.lo))q.hi=p.hi;else out.push({...p});}return out;}
  function pieces(n,args={}) {
    let raw=d(n).split(":=")[1].trim();
    const alias=/^startWord cut (\d+) (\d+) i$/.exec(raw);
    if(alias)return pieces("startWord",{a:Number(alias[1]),b:Number(alias[2])});
    const ms=[...raw.matchAll(/if i < ([^\n]+?) then ([A-Za-z0-9]+) else/g)];
    const tail=raw.replace(/if i < ([^\n]+?) then ([A-Za-z0-9]+) else/g,"").trim();
    if(!ms.length||tail!=="0")throw Error("Piecewise syntax "+n);
    let lo=zero;const out=[];
    for(const m of ms){const hi=aff(m[1]),value=/^\d+$/.test(m[2])?Number(m[2]):args[m[2]]??m[2];if(!le(lo,hi))throw Error("Unordered piece "+n);out.push({lo,hi,value});lo=hi;}
    out.push({lo,hi:null,value:0});return merge(out);
  }
  function select(ps,lo,hi) { const found=ps.filter(p=>le(p.lo,lo)&&(!p.hi||le(hi,p.hi)));if(found.length!==1)throw Error("Nonconstant proof region "+JSON.stringify({lo:print(lo),hi:print(hi),matches:found.length}));return found[0].value; }
  function point(ps,p){return select(ps,p,add(p,one));}
  function aligned(lists,width) {
    const bs=sortBounds([zero,width,...lists.flatMap(ps=>ps.flatMap(p=>[p.lo,p.hi].filter(Boolean).filter(x=>le(zero,x)&&le(x,width))))]);
    const out=[];for(let i=1;i<bs.length;i++){const lo=bs[i-1],hi=bs[i];if(eqA(lo,hi))continue;
      out.push({lo,hi,values:lists.map(ps=>select(ps,lo,hi))});
    }return out;
  }
  function profilePieces(p) {
    let pos=zero;const out=[];
    function put(len,value){if(!le(zero,len))throw Error("Negative profile length");const hi=add(pos,len);out.push({lo:pos,hi,value});pos=hi;}
    for(const v of p.prefix)put(one,v);put(A(1,p.left.count_offset),p.left.value);
    for(const v of p.middle)put(one,v);put(A(1,p.right.count_offset),p.right.value);
    for(const v of p.suffix)put(one,v);
    if(!eqA(pos,A(2,p.length_delta)))throw Error("Profile total width");out.push({lo:pos,hi:null,value:0});return merge(out);
  }
  function reflected(ps,width){const k=width;return ps.filter(p=>p.hi).map(p=>({lo:sub(k,p.hi),hi:sub(k,p.lo),value:p.value})).reverse();}
  function shifted(ps,delta){return ps.map(p=>({lo:sub(p.lo,delta),hi:p.hi?sub(p.hi,delta):null,value:p.value}));}
  const rows=new Map();
  for(const c of data.cases)for(const p of c.profiles){const n=p.row==="F"?"F_"+c.f4+"_"+c.f5:p.row+"_"+c.f5;
    if(rows.has(n)){eq("Shared profile identity "+n,JSON.stringify(rows.get(n).p),JSON.stringify(p));continue;}
    rows.set(n,{p,c,width:A(2,p.width_delta),word:pieces("word_"+n),trace:pieces("trace_"+n)});
  }
  eq("Eighteen unique source profiles",rows.size,18);
  const profileTable=[];
  for(const [n,r]of rows){
    const qw=aligned([r.word,profilePieces(r.p.q)],r.width),cw=aligned([r.trace,profilePieces(r.p.carry)],add(r.width,one));
    check("Whole coefficient definition equals independently reviewed profile "+n,qw.every(a=>a.values[0]===a.values[1]),{cells:qw.length,definition:U.pin(d("word_"+n))});
    check("Whole carry trace definition equals independently reviewed profile "+n,cw.every(a=>a.values[0]===a.values[1]),{cells:cw.length,definition:U.pin(d("trace_"+n))});
    eq("Actual carry initial value "+n,point(r.trace,zero),0);
    eq("Trace final overflow "+n,point(r.trace,r.width),r.p.grow);
    const ch=splitProof("carry_"+n),lh=splitProof("last_"+n),wh=splitProof("width_"+n);
    same("Carry proof public theorem application "+n,ch.body.slice(ch.body.indexOf("intro i hi")),
      "intro i hi\nexact (forward_trace_unique (word_"+n+" cut) (trace_"+n+" cut) ("+(r.width[1]===0n?"2 * cut":"2 * cut + "+r.width[1])+") hZero hStep i hi).symm");
    has("Recurrence passed with same bound "+n,ch.body,"fun i hi => recurrence_"+n+" cut i hCut hi");
    has("Zero carry established without oracle "+n,ch.body,"simp (disch := omega) only [trace_"+n+", if_pos, if_neg]");
    has("Final carry uses same inclusive endpoint "+n,lh.body,"rw [carry_"+n+" cut hCut _ (Nat.le_refl _)]");
    has("Width uses actual overflow "+n,wh.body,"[nextWidth, last_"+n+" cut hCut, Nat.one_ne_zero, if_true, if_false]");
    const w=aff(wh.header.slice(wh.header.lastIndexOf("=")+1).trim());
    eq("Actual nextWidth coefficient "+n,w[0].toString(),"2");
    eq("Actual nextWidth delta "+n,w[1].toString(),(r.width[1]+BigInt(r.p.grow)).toString());
    profileTable.push({name:n,width:print(r.width),overflow:r.p.grow,word_definition:d("word_"+n),trace_definition:d("trace_"+n),carry_proof:ch.raw});
  }
  function regions(n,width,expectedDefs) {
    const t=splitProof(n),bounds=[zero,...[...t.body.matchAll(/by_cases h\d+ : i < ([^\n]+)/g)].map(m=>aff(m[1])),width];
    for(let j=1;j<bounds.length;j++)if(!le(bounds[j-1],bounds[j]))throw Error("Proof partition order "+n);
    const lines=t.body.split("\n").filter(x=>/simp \(disch := omega\) only/.test(x));
    eq("Complete branch tactic count "+n,lines.length,bounds.length-1);
    for(const [lineIndex,line] of lines.entries()){check("Closed scalar branch tactic "+n+" "+lineIndex,line.trim().endsWith("<;> decide"),line.trim());const inside=/only \[([^\]]+)\]/.exec(line)[1].split(",").map(x=>x.trim());eq("Exact scalar unfold set "+n+" "+lineIndex,JSON.stringify(inside),JSON.stringify(expectedDefs));}
    return bounds.slice(0,-1).map((lo,i)=>({index:i,lo,hi:bounds[i+1]}));
  }
  const recurrenceTable=[],transitionTable=[];let recurrenceCount=0,transitionCount=0;
  for(const [n,r]of rows) {
    const defs=["word_"+n,"trace_"+n,...(n.startsWith("F_")?["startWord"]:[]),"if_pos","if_neg"];
    const regs=regions("recurrence_"+n,r.width,defs);
    const header=splitProof("recurrence_"+n).header;
    has("Actual source recurrence identity "+n,header,"trace_"+n+" cut (i + 1) = (word_"+n+" cut i + trace_"+n+" cut i) / 10");
    const evidence=[];
    for(const z of regs){const w=select(r.word,z.lo,z.hi),c=select(r.trace,z.lo,z.hi),c1=select(shifted(r.trace,one),z.lo,z.hi);
      check("Uniform recurrence "+n+" region "+z.index,c1===Math.floor((w+c)/10),{cut_min:13,lo:print(z.lo),hi:print(z.hi),word:w,carry:c,next_carry:c1});
      evidence.push({lo:print(z.lo),hi:print(z.hi),word:w,carry:c,next_carry:c1});recurrenceCount++;
    }recurrenceTable.push({name:n,source:U.pin(d("recurrence_"+n)),regions:evidence});
    if(r.p.row==="S")continue;
    const t=r.c.profiles[r.p.time_from_F+1],target=t.row+"_"+r.c.f5,tr=rows.get(target),nw=add(r.width,A(0,r.p.grow));
    const nt=splitProof("next_"+n),targetW=aff(/hi : i < ([^)]+)\)/.exec(nt.header)[1]);
    check("Next theorem uses exact target width "+n,eqA(targetW,nw)&&eqA(nw,tr.width),{source:print(r.width),target:print(nw),grow:r.p.grow});
    has("Next theorem correct target "+n,nt.header,"i = word_"+target+" cut i");
    has("Next proof uses actual carry congruence "+n,nt.body,"simp only [output, carry_"+n+" cut hCut j (by omega)]");
    const rb="2 * cut + "+(nw[1]-1n);
    if(r.p.grow){
      has("Growing appended carry digit "+n,nt.body,"else 1");
      has("Growing full extended rewrite "+n,nt.body,"rw [hExtended i, hExtended ("+rb+" - i)]");
      has("Growing actual branch selected "+n,nt.body,"[nextColumns, hLast, Nat.one_ne_zero, if_false, columnSum, reflected, hind]");
    }else{
      has("Nongrowing reflected bound "+n,nt.body,"have hr : "+rb+" - i < 2 * cut + "+r.width[1]+" := by omega");
      has("Nongrowing output rewrite "+n,nt.body,"rw [hOutput i (by omega), hOutput ("+rb+" - i) hr]");
      has("Nongrowing actual branch selected "+n,nt.body,"[nextColumns, hLast, if_true, columnSum, reflected, hind]");
    }
    const outs=merge(aligned([r.word,r.trace],r.width).map(z=>({lo:z.lo,hi:z.hi,value:(z.values[0]+z.values[1])%10})));
    if(r.p.grow)outs.push({lo:r.width,hi:nw,value:1});
    const back=reflected(outs,nw),defs2=["word_"+n,"trace_"+n,"word_"+target,...(n.startsWith("F_")?["startWord"]:[]),"if_pos","if_neg"];
    const nregs=regions("next_"+n,nw,defs2),ne=[];
    for(const z of nregs){const low=select(outs,z.lo,z.hi),high=select(back,z.lo,z.hi),v=select(tr.word,z.lo,z.hi);
      check("Uniform actual nextColumns "+n+" region "+z.index,low+high===v,{cut_min:13,lo:print(z.lo),hi:print(z.hi),output:low,reflected_output:high,target:v});
      ne.push({lo:print(z.lo),hi:print(z.hi),output:low,reflected_output:high,target:v});transitionCount++;
    }transitionTable.push({from:n,to:target,source:U.pin(nt.raw),grow:r.p.grow,regions:ne});
  }
  eq("All recurrence proof regions covered",recurrenceCount,401);eq("All nextColumns proof regions covered",transitionCount,372);
  eq("All exact profile edges covered",transitionTable.length,16);
  // Initial symmetry is checked symbolically with independent free labels a,b.
  const start=pieces("startWord"),startWidth=A(2,1),startBack=reflected(start.filter(p=>p.hi),startWidth);
  const symRegs=regions("startWord_symmetric",startWidth,["startWord","if_pos","if_neg"]);
  for(const z of symRegs)eq("Initial arbitrary a/b reflection "+z.index,select(start,z.lo,z.hi),select(startBack,z.lo,z.hi));
  has("Admissible same original function symmetry",d("initial_agrees"),"have hSymm := hf.2.2.2.1 i hi");
  has("Initial reflected index normalized",d("initial_agrees"),"have hReflect : 2 * cut + 1 - 1 - i = 2 * cut - i := by omega");
  has("Initial strict interval source",d("initial_agrees"),"using hNine i h.1 h.2");
  has("Initial center equality retained",d("initial_agrees"),"using hCenter");
  has("Initial high-half is original symmetry",d("initial_agrees"),"f i = f (2 * cut - i) := hSymm");
  has("Initial high-half applies same low half",d("initial_agrees"),"hLow _ (by omega)");
  same("Matches has only actual width and finite values",d("Matches"),"private def Matches (s : Nat × (Nat → Nat)) (L : Nat) (q : Nat → Nat) : Prop := s.1 = L ∧ ∀ i, i < L → s.2 i = q i");
  has("Congruence uses inclusive terminal carry",d("next_agrees"),"carry_congr_upto s.2 q L hWord L (Nat.le_refl L)");
  has("Nongrowing congruence actual reflected column",d("next_agrees"),"output_congr_upto s.2 q L hWord (L - 1 - i) hrL");
  has("Growing congruence unrestricted extended column",d("next_agrees"),"extended_congr_upto s.2 q L hWord (L + 1 - 1 - i)");
  has("Same iterPairs time successor",d("advance_match"),"Matches (iterPairs f L0 (t + 1)) L' r");
  has("Advance exact width equality orientation",d("advance_match"),"refine ⟨hw.trans hWidth, ?_⟩");
  has("Advance exact pointwise equality orientation",d("advance_match"),"(hq i (by simpa only [hWidth] using hi)).trans (hNext i hi)");
  has("Same matched clock transport",d("matched_clock"),"(carry_congr_upto s.2 q L hMatch.2 L (Nat.le_refl L)).trans hLast");
  has("Same interior carry transport",d("matched_carry"),"carry_congr_upto s.2 q L hMatch.2 i hi");
  const chainEvidence=[],ws=[1,2,3,4,4,4,4,5],clocks=[1,1,1,0,0,0,1,0],rowNames=["F","A","E","D","U","R","Q","S"];
  for(const a of[8,17])for(const b of[6,15]){
    const name="chain_"+a+"_"+b,t=d(name),row=n=>n==="F"?"F_"+a+"_"+b:n+"_"+b;
    has("Initial SAME original chain "+a+"/"+b,t,"Matches (iterPairs f (2 * cut + 1) 0) (2 * cut + 1) (word_"+row("F")+" cut) := ⟨rfl, hInitial⟩");
    for(let k=0;k<7;k++){
      const q=row(rowNames[k]),r=row(rowNames[k+1]);
      same("SAME transition application "+name+"/"+k,
        /advance_match[\s\S]+?(?=\n  have|\n  refine)/.exec(t.slice(t.indexOf("advance_match",k===0?0:t.indexOf("have h"+rowNames[k+1]))))?.[0]||"",
        "advance_match f (2 * cut + 1) "+k+" (2 * cut + "+ws[k]+") (2 * cut + "+ws[k+1]+")\n (word_"+q+" cut) (word_"+r+" cut) h"+rowNames[k]+"\n (width_"+q+" cut hCut) (fun i hi => next_"+q+" cut i hCut hi)");
    }
    for(let k=0;k<8;k++)has("Actual matched clock "+name+"/"+k,t,
      "matched_clock (iterPairs f (2 * cut + 1) "+k+") (2 * cut + "+ws[k]+") "+clocks[k]+" (word_"+row(rowNames[k])+" cut) h"+rowNames[k]+" (last_"+row(rowNames[k])+" cut hCut)");
    const sr=rows.get("S_"+b),center=A(1,2),cv=point(sr.word,center),cc=point(sr.trace,center),ix=b===6?6:8,lv=point(sr.word,A(0,ix));
    eq("Correlated S center "+name,cv,b===6?12:8);eq("Correlated S center carry "+name,cc,b===6?1:0);eq("Correlated local S port "+name,lv,b===6?13:8);
    has("Actual same interior coefficient "+name,t,"(hS.2 (cut + 2) (by omega)).trans hSCenter");
    has("Actual same interior carry "+name,t,"(matched_carry (iterPairs f (2 * cut + 1) 7) (2 * cut + 5) (cut + 2) (word_S_"+b+" cut) hS (by omega)).trans hSCarry");
    has("Actual same local S coefficient "+name,t,"(hS.2 "+ix+" (by omega)).trans hSLocal");
    chainEvidence.push({f4:a,f5:b,width_deltas:ws,clocks,center_index:["1","2"],center_value:cv,center_carry:cc,local_index:ix,local_value:lv,proof:splitProof(name).raw});
    const pub=splitProof(endpoint).body;
    has("Whole public case supplies every premise "+name,pub,
      "initial_agrees f cut "+a+" "+b+" hf hCut h0 h1 h2 h3 h4 h5 hNine hCenter");
    has("Whole public case uses exact chain "+name,pub,name+" f cut hCut hInitial");
  }
  eq("Four public case branches",splitProof(endpoint).body.match(/have hInitial/g).length,4);
  eq("Both F5=6 conclusions retained",splitProof(endpoint).body.match(/Or\.inl ⟨h5/g).length,2);
  eq("Both F5=15 conclusions retained",splitProof(endpoint).body.match(/Or\.inr ⟨h5/g).length,2);
  has("Complete initial F4 alternatives",sig.header,"h4 : f 4 = 8 ∨ f 4 = 17");
  has("Complete initial F5 alternatives",sig.header,"h5 : f 5 = 6 ∨ f 5 = 15");
  check("No actual196 or terminal premise",!/\b(?:Canonical|actual196|TerminalGuard|DoubleLowGuard|Palindrome|orbit)\b/.test(sig.header));
  const oldAudit=F["history/ImportedAudit_v0.lean.txt"],oldBuilder=F["history/build_source_v0.js"];
  const history=JSON.parse(F["history/CONSTRUCTION_HISTORY.json"]);let recovered=F["build_source.js"];
  for(const change of [...history.changes].reverse()){eq("Author inverse correction occurrence",recovered.split(change.after).length-1,1);recovered=recovered.replace(change.after,change.before);}
  eq("Exact earlier builder inverse retained",recovered,oldBuilder);
  eq("No source edits in author history",history.source_edits,0);
  eq("No author native attempt in history",history.native_attempt,false);
  check("Old audit declaration-form defect is retained",oldAudit.includes("example : (f : Nat → Nat)"));
  check("Current imported audit uses full universal term type",audit.includes("example : ∀ (f : Nat → Nat)"));
  const localNames=new Set(decls.map(x=>x.name));
  const localUses=[...source.matchAll(/\b(?:word|trace|recurrence|carry|last|width|next|chain)_[A-Z0-9_a-z]+\b/g)].map(m=>m[0]);
  check("Every generated helper reference resolves locally or to the exact public carry congruence API",localUses.every(x=>localNames.has(x)||x==="carry_congr_upto"));
  eq("Exact recurrence declarations",decls.filter(x=>x.name.startsWith("recurrence_")).length,18);
  eq("Exact transition declarations",decls.filter(x=>x.name.startsWith("next_")&&x.name!=="next_agrees").length,16);
  const notes=[
    ["Scope","One Foundation-only theorem with twelve original explicit arguments; its imported audit repeats the complete quantified type."],
    ["Uniformity","All 401 recurrence and 372 nextColumns source branches were checked as affine integer intervals for every cut>=13; no sampled width or finite graph was used."],
    ["Carry identity","Eighteen explicit traces start at zero, satisfy the actual divide-by-ten recurrence and use public forward_trace_unique at the same inclusive endpoint."],
    ["Transitions","Sixteen exact edges use Foundation output modulo ten, appended growing carry digits and the actual reflected target index."],
    ["Same original function","initial_agrees uses admissible symmetry and the complete nine interval, with no restriction on irrelevant values beyond width."],
    ["Finite-word transport","Public carry/output/extended congruence supplies actual nextWidth and nextColumns for arbitrary tails."],
    ["Same seven iterates","Four chains contain seven actual advance_match applications each; no iterate or function is reselected."],
    ["Widths","The eight actual widths are 2c+[1,2,3,4,4,4,4,5]."],
    ["Clocks","The eight actual terminal carries are [1,1,1,0,0,0,1,0]."],
    ["First F5 arm","F5=6 retains S(c+2)=12, actual low carry1 and S6=13."],
    ["Second F5 arm","F5=15 retains S(c+2)=8, actual low carry0 and S8=8; it remains a conditional generic case."],
    ["F4 merge","Both F4=8 and F4=17 are preserved; their later profiles coincide only after the first step for the same F5."],
    ["Interface limit","No actual196 occurrence, first-hit, palindrome or terminal-guard premise or conclusion is added."],
    ["Actual application limit","The current actual-center supplier exposes F5=6 under its existing guards. This review does not widen it to F5=15."],
    ["Audit history","The previous audit serializer used declaration syntax after an example colon. The corrected universal type is exact; the earlier audit and builder inverse remain preserved."],
    ["Private visibility","Every generated profile/helper is local; only the exact public Foundation congruence and carry APIs are imported."],
    ["Proof method","Ordinary simp, omega, decide and theorem applications only; no sorry, admit, new axiom or native_decide."],
    ["Reused DATA","The genuine prior439/18 independent interval report is bound without rerunning its checker, Root producer, author builder or old census."],
    ["Execution boundary","This is a source/API/math review and JavaScript data verification. No Lean/native compilation or native acceptance is claimed."],
    ["Reproducibility","Complete raw inputs and this independent checker are published before execution; two entire deterministic reports are compared."]
  ];
  for(const [topic,detail]of notes)findings.push({topic,detail});
  const report={
    schema:"p196-independent-uniform-centered-lean-source-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    candidate:{packet:U.pin(I.packet),source:U.pin(source),audit:U.pin(audit),metadata:U.pin(F["ENDPOINTS.json"])},
    foundation:U.pin(foundation),reused_independent_interval:{report:U.pin(I.interval_report),reproduction:U.pin(I.interval_reproduction),checks:439,findings:18,checker_reexecuted:false},
    checks_passed:checks.length,findings_count:findings.length,checks,findings,
    complete_public_header:sig.header,complete_public_type:meta.endpoints[0].complete_type,complete_literal_audit:audit,
    exact_Foundation_APIs:APIs,profile_definitions_and_carry_linkage:profileTable,
    complete_recurrence_regions:recurrenceTable,complete_nextColumns_regions:transitionTable,
    complete_same_iterate_chains:chainEvidence,author_history:history,reviewer_history:I.reviewer_history||[],
    proof_domain:{cut_min:13,unbounded:true,integer_affine:true,natural_subtraction_nontruncated:true,source_regions:773,profiles:18,edges:16,cut_sampling:0},
    operations:{author_builder:0,Root_interval_producer:0,prior_checker:0,Lean_native:0,host:0,provider_original:0,activation:0,refs:0,model_search:0,graph_search:0},
    qualification:"Independent source, mathematical interval and API review only. Sole native owner179 must compile, replay the same object and run the complete imported audit before any native admission."
  };
  return {report:json(report)};
}
