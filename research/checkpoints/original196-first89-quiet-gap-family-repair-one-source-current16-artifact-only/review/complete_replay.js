function replayQuietGapRepairOne(fullTexts, inputMap) {
  const H = (function taskHashes(){
 const utf8=s=>{const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return a;};
 const hex=a=>a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
 function padded(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const high=Math.floor(n/0x20000000),low=(n*8)>>>0;for(let j=3;j>=0;j--)b.push((high>>>(8*j))&255);for(let j=3;j>=0;j--)b.push((low>>>(8*j))&255);return b;}
 const rol=(x,n)=>(x<<n)|(x>>>(32-n)),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 function sha1(a){const b=padded(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);for(let off=0;off<b.length;off+=64){for(let i=0;i<16;i++)w[i]=(b[off+4*i]<<24)|(b[off+4*i+1]<<16)|(b[off+4*i+2]<<8)|b[off+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){const f=i<20?((B&C)|(~B&D)):i<40?(B^C^D):i<60?((B&C)|(B&D)|(C&D)):(B^C^D),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}for(const [i,v]of[A,B,C,D,E].entries())h[i]=(h[i]+v)|0;}return hex(h);}
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 function sha256(a){const b=padded(a),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64);for(let off=0;off<b.length;off+=64){for(let i=0;i<16;i++)w[i]=(b[off+4*i]<<24)|(b[off+4*i+1]<<16)|(b[off+4*i+2]<<8)|b[off+4*i+3];for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))|0;}let[A,B,C,D,E,F,G,J]=h;for(let i=0;i<64;i++){const t1=(J+(ror(E,6)^ror(E,11)^ror(E,25))+((E&F)^(~E&G))+K[i]+w[i])|0,t2=((ror(A,2)^ror(A,13)^ror(A,22))+((A&B)^(A&C)^(B&C)))|0;J=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}for(const[i,v]of[A,B,C,D,E,F,G,J].entries())h[i]=(h[i]+v)|0;}return hex(h);}
 return{ident:s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8("blob "+b.length+"\0").concat(b))};},sha1:s=>sha1(utf8(s)),sha256:s=>sha256(utf8(s))};
})();
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  for (const row of inputMap.rows) {
    if (typeof fullTexts[row.role] !== "string" || !eq(H.ident(fullTexts[row.role]), row.identity))
      throw Error("Exact full-text identity: " + row.role);
  }
  const bank = {texts:Object.fromEntries(inputMap.checks.map(role => [role,{identity:H.ident(fullTexts[role]),text:fullTexts[role]}]))};
  const assignment = Function(fullTexts.assignment_parser + ";return assignment;")();
  const generator = Function(fullTexts.generator + ";return buildQuietGapRepairOne;")();
  const checker = Function(fullTexts.static_checker + ";return checkQuietRepairOneControl;")();
  const fixture = Function(fullTexts.typed_checker + ";return quietRepairOneFixtures;")();
  const generated = generator(fullTexts.base_controller,JSON.parse(fullTexts.generator_input),assignment,H.ident);
  if (generated.controller !== fullTexts.controller || JSON.stringify(generated.delta,null,2)+"\n" !== fullTexts.delta)
    throw Error("Exact deterministic controller/delta generation");
  const checked = checker(bank,H.ident,assignment), typed = fixture(bank,H.ident);
  if (!eq(checked,JSON.parse(fullTexts.static_checks)) || !eq(typed,JSON.parse(fullTexts.typed_checks)))
    throw Error("Stored checker reports differ");
  const artifactDeltas = JSON.parse(fullTexts.artifact_deltas), artifacts = [];
  for (const [role,delta] of Object.entries(artifactDeltas)) {
    let current = fullTexts["base_"+role];
    if (!eq(H.ident(current),delta.from)) throw Error("Artifact base identity "+role);
    for (const op of delta.operations) {
      if (current.slice(op.offset_utf16,op.offset_utf16+op.before.length)!==op.before)
        throw Error("Artifact forward span "+role+" "+op.label);
      current=current.slice(0,op.offset_utf16)+op.after+current.slice(op.offset_utf16+op.before.length);
    }
    if (current!==fullTexts[role] || !eq(H.ident(current),delta.to)) throw Error("Whole artifact forward "+role);
    for (const op of [...delta.operations].reverse()) {
      if (current.slice(op.offset_utf16,op.offset_utf16+op.after.length)!==op.after)
        throw Error("Artifact reverse span "+role+" "+op.label);
      current=current.slice(0,op.offset_utf16)+op.before+current.slice(op.offset_utf16+op.after.length);
    }
    if (current!==fullTexts["base_"+role]) throw Error("Whole artifact inverse "+role);
    artifacts.push({role,spans:delta.operations.length,forward:true,inverse:true});
  }
  return {schema:"B581_QUIET_GAP_REPAIR_ONE_CURRENT16_COMPLETE_REPLAY_V1",status:"PASS",
    exact_full_texts:inputMap.rows.length,static_checks:checked.check_count,typed_positives:typed.positive_count,
    typed_rejections:typed.negative_count,controller_spans:generated.delta.operations.length,
    literal_functions:checked.literal_functions,adapted_functions:checked.adapted_functions,artifacts,
    Python_executed:false,native_processes:0,source_claims:0,ref_changes:0,original_endpoint_calls:0};
}
