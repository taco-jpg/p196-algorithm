const H=(()=>{
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function textPin(s){const a=utf8(s);return {bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};}
;return {textPin,b64decode,sha256,gitBlob};})();
const U=(()=>{function p196TwelveTools(H) {
  const json = x => JSON.stringify(x, null, 2) + "\n";
  const esc = x => x.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const count = (s,x) => s.split(x).length-1;
  function one(s,oldText,newText,label) {
    if (count(s,oldText)!==1) throw Error(label+": expected one occurrence");
    return s.replace(oldText,newText);
  }
  function balanced(s) {
    const stack=[], close={")":"(","]":"[","}":"{"};
    for (let i=0;i<s.length;i++) {
      const c=s[i];
      if ("([{".includes(c)) stack.push(c);
      else if (")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("unbalanced delimiters at "+i);
      }
    }
    if(stack.length) throw Error("unclosed delimiters");
    return true;
  }
  function signature(s, name, kind="theorem") {
    const re = kind==="example" ? /^example\b/gm : new RegExp("^(?:private )?"+kind+" "+esc(name)+"\\b","gm");
    const m=re.exec(s); if(!m) throw Error("declaration absent "+name);
    const start=m.index, after=start+m[0].length;
    const stack=[], close={")":"(","]":"[","}":"{"};
    let colon=-1, end=-1;
    for(let i=after;i<s.length;i++) {
      const c=s[i];
      if(!stack.length && colon<0 && c===":" && s[i+1]!=="=") colon=i;
      if(!stack.length && s.slice(i,i+2)===":=") { end=i; break; }
      if("([{".includes(c)) stack.push(c);
      else if(")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("header mismatch "+name+" at "+i);
      }
    }
    if(colon<0||end<0) throw Error("header boundary "+name);
    const binderText=s.slice(after,colon), names=[], groups=[];
    for(let i=0;i<binderText.length;) {
      if(/\s/.test(binderText[i])) {i++;continue;}
      if(!"([{".includes(binderText[i])) throw Error("unexpected binder token "+name);
      const b=i, st=[binderText[i++]];
      while(st.length && i<binderText.length) {
        const c=binderText[i++];
        if("([{".includes(c)) st.push(c);
        else if(")]}".includes(c) && st.pop()!==close[c]) throw Error("binder mismatch");
      }
      const g=binderText.slice(b,i), j=g.indexOf(":");
      if(j<0) throw Error("untyped binder "+g);
      const ns=g.slice(1,j).trim().split(/\s+/);
      names.push(...ns);groups.push(g);
    }
    return {start,after,colon,end,header:s.slice(start,end),binderText,groups,names,
      source_type:s.slice(after,end).trim(),returnType:s.slice(colon+1,end).trim()};
  }
  function decl(s,name) {
    const re=new RegExp("^(?:private )?(?:theorem|def) "+esc(name)+"\\b","gm");
    const m=re.exec(s);if(!m) throw Error("missing helper "+name);
    const n=/^(?:(?:private )?(?:theorem|def)\b|#print\b|end\b)/gm;
    n.lastIndex=m.index+m[0].length;
    const next=n.exec(s),end=next?next.index:s.length;
    return s.slice(m.index,end).trimEnd()+"\n";
  }
  function replaceNames(s,map) {
    return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>Object.prototype.hasOwnProperty.call(map,x)?map[x]:x);
  }
  function exactPin(text,pin,label) {
    const a=H.textPin(text);
    for(const k of ["bytes","sha256","git_blob"]) if(pin[k]!==undefined&&a[k]!==pin[k]) throw Error(label+" "+k);
    return a;
  }
  return {json,esc,count,one,balanced,signature,decl,replaceNames,exactPin};
}
;return p196TwelveTools;})()(H);






function reviewUniformEven(I) {
  const checks=[];
  const check=(id,ok,evidence)=>{const row={id,pass:!!ok,evidence};checks.push(row);if(!ok){const error=new Error("Independent review failure: "+id);error.partial={checks,failed:row};throw error;}};
  const norm=s=>s.replace(/\s+/g," ").trim();
  const S=I.bodies.source,AUD=I.bodies.audit,F=I.bodies.foundation;
  const ns="P196.Direct196Nongrowth.UniformEvenResidual";
  for(const k of ["source","audit","foundation"]){
    const got=H.textPin(I.bodies[k]),p=I.pins[k];
    check("identity."+k,JSON.stringify(got)===JSON.stringify(p),got);
  }
  check("selected.source",I.pins.source.git_blob==="98ddadaabd7b864d2daebe93a5dfa5a6dda29963",I.pins.source.git_blob);
  check("selected.audit",I.pins.audit.git_blob==="37291a5769758bfb31bd3cdd881dff9e93bb1790",I.pins.audit.git_blob);
  check("accepted.foundation",I.pins.foundation.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2",I.pins.foundation.git_blob);
  check("source.only_import",JSON.stringify([...S.matchAll(/^import\s+(.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]),"Exact single Foundation import.");
  check("audit.only_import",JSON.stringify([...AUD.matchAll(/^import\s+(.+)$/gm)].map(x=>x[1]))===JSON.stringify([ns]),"Exact target-module import.");
  check("namespace.source",S.includes("namespace "+ns+"\n")&&S.trimEnd().endsWith("end "+ns),ns);
  check("namespace.audit",AUD.includes("open "+ns+"\n"),"Fully qualified target namespace.");
  for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("option."+opt,S.includes("set_option "+opt),opt);
  const clean=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("source.no_placeholder",!/\b(?:sorry|admit|axiom|unsafe|partial|native_decide)\b/.test(clean),"No proof placeholder or native tactic.");
  check("source.no_evaluation",!/#eval|#reduce/.test(clean),"No evaluator command.");
  check("source.public_names",JSON.stringify([...S.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]))===JSON.stringify(I.expected.map(x=>x.name)),I.expected.map(x=>x.name));
  check("source.private_names",JSON.stringify([...S.matchAll(/^private theorem\s+(\w+)/gm)].map(x=>x[1]))===JSON.stringify(["admissible_crop","carry_crop_of_zero"]),"Two private proofs.");
  check("source.definitions",JSON.stringify([...S.matchAll(/^(?:def|abbrev)\s+(\w+)/gm)].map(x=>x[1]))===JSON.stringify(["Crop","CorrectedResidual","EvenResidual"]),"No extra theorem behind the residual definitions.");
  const examples=[...AUD.matchAll(/^example\b/gm)];
  check("audit.example_count",examples.length===2,examples.length);
  let auditOperands=0;
  for(let z=0;z<I.expected.length;z++){
    const e=I.expected[z],sg=U.signature(S,e.name),tail=AUD.slice(examples[z].index).replace(/^example\b/,"theorem __audit_"+z);
    const ag=U.signature(tail,"__audit_"+z);
    check("public."+e.name+".arity",sg.names.length===e.arity,sg.names);
    check("public."+e.name+".names",JSON.stringify(sg.names)===JSON.stringify(e.args),sg.names);
    check("public."+e.name+".full_type",norm(sg.source_type)===norm(e.type),sg.source_type);
    check("audit."+e.name+".full_type",norm(ag.source_type)===norm(e.type),ag.source_type);
    const body=tail.slice(ag.end).match(/^:=\s*by\s*([\s\S]*?)(?=\n#print axioms)/);
    const wanted="exact "+ns+"."+e.name+" "+e.args.join(" ");
    check("audit."+e.name+".full_application",!!body&&norm(body[1])===wanted,body?norm(body[1]):null);
    auditOperands+=e.args.length;
    check("source."+e.name+".axioms",S.includes("#print axioms "+e.name+"\n"),e.name);
    check("audit."+e.name+".axioms",AUD.includes("#print axioms "+ns+"."+e.name),ns+"."+e.name);
  }
  check("source.query_count",[...S.matchAll(/^#print axioms /gm)].length===2,"Two source queries; no native output claimed.");
  check("audit.query_count",[...AUD.matchAll(/^#print axioms /gm)].length===2,"Two imported queries; no audit execution claimed.");
  const privateExpected=[
    ["admissible_crop",["p","N","r","hp","hRoom","hPositive"],"(p : Nat → Nat) (N r : Nat) (hp : Admissible N p) (hRoom : 2 * r < N) (hPositive : 0 < p r) : Admissible (N - 2 * r) (Crop p r)"],
    ["carry_crop_of_zero",["p","r","hZero"],"(p : Nat → Nat) (r : Nat) (hZero : carry p r = 0) : ∀ i, carry (Crop p r) i = carry p (r + i)"]
  ];
  for(const [n,args,t] of privateExpected){const g=U.signature(S,n);check("private."+n+".args",JSON.stringify(g.names)===JSON.stringify(args),g.names);check("private."+n+".type",norm(g.source_type)===norm(t),g.source_type);}
  const providers=[
    ["outer_large_overflow",4,"(q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hlarge : 10 ≤ q 0) : carry q L = 1"],
    ["next_column_overflow_outer",4,"(q : Nat → Nat) (L : Nat) (hL : 0 < L) (hc : carry q L = 1) : nextColumns q L 0 + 10 * carry q 1 = q 0 + 1"]
  ];
  for(const [n,count,t] of providers){const g=U.signature(F,n);check("provider."+n+".arity",g.names.length===count,g.names);check("provider."+n+".type",norm(g.source_type)===norm(t),g.source_type);}
  for(const [id,txt] of I.foundationContracts)check("foundation.contract."+id,norm(F).includes(norm(txt)),txt);
  for(const [id,txt] of I.snippets)check("source.region."+id,norm(S).includes(norm(txt)),txt);
  let sourceOperands=0;
  for(const b of I.bindings){const d=U.decl(S,b.in);check("application."+b.id,norm(d).includes(norm(b.call)),{call:b.call,args:b.args,result:b.result});sourceOperands+=b.args.length;}
  check("application.source_totals",I.bindings.length===14&&sourceOperands===37,{selectedNamedApplications:I.bindings.length,operands:sourceOperands});
  check("application.audit_totals",auditOperands===22,{applications:2,operands:auditOperands});

  // Exact affine identities over arbitrary nonnegative integer slack variables.
  // These are proof certificates for the index arithmetic, not finite samples.
  const c=n=>n===0?{}:{"$":BigInt(n)};
  const v=n=>({[n]:1n});
  const add=(...xs)=>{const z={};for(const x of xs)for(const [k,a] of Object.entries(x))z[k]=(z[k]||0n)+a;for(const k of Object.keys(z))if(z[k]===0n)delete z[k];return z;};
  const mul=(n,x)=>{const z={};for(const [k,a] of Object.entries(x))if(BigInt(n)*a!==0n)z[k]=BigInt(n)*a;return z;};
  const sub=(x,y)=>add(x,mul(-1,y));
  const show=x=>Object.fromEntries(Object.keys(x).sort().map(k=>[k,x[k].toString()]));
  let arithmeticChecks=0;
  const eq=(id,x,y)=>{arithmeticChecks++;check("algebra."+id,Object.keys(sub(x,y)).length===0,{left:show(x),right:show(y)});};
  const nn=(id,x)=>{arithmeticChecks++;check("algebra."+id,Object.values(x).every(a=>a>=0n),{nonnegativeForm:show(x),domain:"All variables are arbitrary Nat."});};
  const pos=(id,x)=>{arithmeticChecks++;check("algebra."+id,(x["$"]||0n)>=1n&&Object.entries(x).every(([k,a])=>k==="$"||a>=0n),{positiveForm:show(x),domain:"All variables are arbitrary Nat."});};
  const nsu=(id,x,y)=>{const d=sub(x,y);nn(id+".untruncated",d);return d;};
  {
    const r=v("r"),i=v("i"),j=v("j"),m=add(i,j,c(1)),n=add(m,mul(2,r)),ri=add(r,i);
    eq("crop.width",nsu("crop.width",n,mul(2,r)),m);
    pos("crop.positive_width",m);
    pos("crop.original_room",sub(n,ri));
    const mi=nsu("crop.minus_one",m,c(1)),qm=nsu("crop.mirror",mi,i);
    const ni=nsu("crop.original_minus_one",n,c(1)),pm=nsu("crop.original_mirror",ni,ri);
    eq("crop.reflection_identity",pm,add(r,qm));
    eq("crop.mirror_slack",qm,j);
    eq("crop.outer_index",add(r,c(0)),r);
    const z=v("z"),mc=add(mul(2,z),c(1)),nc=add(mul(2,r),mc),center=add(r,z);
    const originalCenter=nsu("crop.parity_mirror",nsu("crop.parity_minus_one",nc,c(1)),center);
    eq("crop.parity_identity",originalCenter,center);
    eq("crop.parity_cropped_center",nsu("crop.parity_cropped",nsu("crop.parity_cropped_minus_one",mc,c(1)),z),z);
  }
  {
    const r=add(v("a"),c(1)),m=add(v("b"),c(1)),n=add(m,mul(2,r));
    pos("width.positive",m);pos("width.strictly_smaller",sub(n,m));
    eq("width.definition",nsu("width.definition",n,mul(2,r)),m);
  }
  {
    const r=add(v("a"),c(1)),i=add(v("b"),c(1)),m=add(i,v("c"),c(1)),n=add(mul(2,r),m),ri=add(r,i);
    pos("interior.i_positive",i);
    pos("interior.i_below_m",sub(m,i));
    const qm=nsu("interior.crop_mirror",m,i),pm=nsu("interior.original_mirror",n,ri);
    pos("interior.crop_mirror_below_m",sub(m,qm));
    pos("interior.original_index_below_n",sub(n,ri));
    pos("interior.original_mirror_below_n",sub(n,pm));
    pos("interior.original_map_room",sub(add(n,c(1)),ri));
    eq("interior.shifted_mirror",add(r,qm),pm);
    eq("interior.folded_crop_index",nsu("interior.folded_crop",nsu("interior.folded_crop_minus_one",add(m,c(1)),c(1)),i),qm);
    eq("interior.folded_original_index",nsu("interior.folded_original",nsu("interior.folded_original_minus_one",add(n,c(1)),c(1)),ri),pm);
  }
  {
    const r=add(v("a"),c(2)),n=mul(2,r),ur=v("ur");
    eq("midpoint.u_index",nsu("midpoint.u_index",n,r),r);
    eq("midpoint.p_index",nsu("midpoint.p_index",nsu("midpoint.minus_one",n,c(1)),r),nsu("midpoint.previous_index",r,c(1)));
    pos("midpoint.match_contradiction",sub(add(ur,c(10)),c(9)));
  }
  {
    const r=add(v("a"),c(2)),n=add(r,c(1));
    eq("first.u_index",nsu("first.u_index",n,r),c(1));
    eq("first.p_index",nsu("first.p_index",nsu("first.minus_one",n,c(1)),r),c(0));
    pos("first.outer_match_contradiction",sub(add(c(7),c(10)),c(10)));
  }
  {
    const t=add(v("a"),c(2)),r=add(t,v("b"),c(1)),n=add(r,t);
    eq("earlier.u_index",nsu("earlier.u_index",n,r),t);
    pos("earlier.index_above_one",sub(t,c(1)));
    pos("earlier.index_below_r",sub(r,t));
    pos("earlier.small_large_contradiction",sub(c(9),c(8)));
  }
  {
    const x=v("x"),q0=add(x,c(10)),upperSlack=sub(c(8),x),y=v("y");
    nn("quotient.lower",sub(q0,c(10)));
    eq("quotient.upper18",sub(c(18),q0),upperSlack);
    eq("quotient.upper19",sub(c(19),q0),add(upperSlack,c(1)));
    eq("quotient.remainder_below10",sub(c(9),x),add(upperSlack,c(1)));
    eq("quotient.euclidean_decomposition",q0,add(mul(10,c(1)),x));
    eq("boundary.cancel_ten",sub(add(y,c(10)),add(q0,c(1))),sub(y,add(x,c(1))));
    pos("boundary.not_old_value",sub(add(x,c(1)),x));
  }
  {
    const r=add(v("a"),c(1)),m=c(1),n=add(mul(2,r),m),i=v("i");
    pos("width_one.positive",m);
    pos("width_one.smaller",sub(n,m));
    eq("width_one.original_center",nsu("width_one.center",nsu("width_one.minus_one",n,c(1)),r),r);
    eq("width_one.no_positive_interior",add(sub(i,c(1)),sub(c(0),i)),c(-1));
    check("width_one.interval_explanation",true,"If0<i<1, Nat integrality givesi-1>=0 and0-i>=0; their sum=-1 is impossible. No finite examples are used.");
  }
  const coverage=[
    "For the strict midpoint proof, t=N-r>0 and t<=r. Splitting t=r, then t=1, leaves1<t<r. Nat subtraction is untruncated because r<N.",
    "For every crop indexi<M, writeM=i+j+1 withj>=0 andN=2r+M. The crop identity is therefore valid for every index, not a sampled width.",
    "For a cropped central index, i=M-1-i givesM=2i+1. Thusr+i is the original central index; parity is inherited.",
    "For every interior index, writer=a+1,i=b+1,M=i+c+1. All four extended indices are in range, including the reflected original index.",
    "carry_crop_of_zero uses structural induction. The base is exactlyhZero.symm; Nat.add_succ unfolds the original successor index definitionally.",
    "The quotient certificate uses0<=x<=8, so q0=10+x has quotient1 and remainderx. The upper slack8-x is an original hypothesis consequence.",
    "AtM=1 the interior premise is impossible; no parity, growth or outer-output step requires a wider crop."
  ];
  check("scope.no_hidden_map_extension",norm(U.signature(S,"cropped_growing_return").source_type).includes("∀ i, i < N + 1 → nextColumns p N i = u i"),"The original bounded map remains a caller premise.");
  check("scope.corrected_residual_fields",norm(S).includes(norm(I.snippets.find(x=>x[0]==="residual_definition")[1])),"Seven exact top-level fields, including explicit unequal boundary.");
  check("scope.no_native_owner_mutation",Object.values(I.execution).filter(x=>x!==1).every(x=>x===null),"All owner-controlled bindings remain null.");
  check("scope.comparison",I.execution.comparisonIndex===1,"One selected independent source comparison.");
  check("scope.findings",I.findings.length===18,"Eighteen bounded manual findings.");
  return {schema:"uniform-even-residual-independent-source-report-v1",status:"PASS_SOURCE_REVIEW_ONLY",targets:I.pins,publicArities:[12,10],checkCount:checks.length,findingsCount:I.findings.length,selectedSourceApplications:{count:I.bindings.length,operands:sourceOperands},auditApplications:{count:2,operands:auditOperands},arithmeticChecks,arithmeticMethod:"Exact BigInt affine identities on arbitrary Nat slack parameters; no finite valuation enumeration or external solver.",coverage,checks,findings:I.findings,limitations:["No Lean compilation, replay or imported audit execution.","No claim that axiom-query output was produced.","No original8 or old-classifier review.","The reported383 author count belongs to the larger author package and is not reused as a core-only count."],authorship:I.scope.adjacentAuthorship,sourceAuditCorrections:0,nativeExecuted:false,authorSuiteReplayed:false,comparisonIndex:1};
}

