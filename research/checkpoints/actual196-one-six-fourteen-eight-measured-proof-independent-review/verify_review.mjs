function U(s){const a=[];for(const ch of s){let c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return a;}
function pad(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(const x of [hi,lo])b.push(x>>>24,(x>>>16)&255,(x>>>8)&255,x&255);return b;}
const hex=x=>(x>>>0).toString(16).padStart(8,"0"),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0,rr=(x,n)=>((x>>>n)|(x<<(32-n)))>>>0;
function S1(a){const b=pad(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Uint32Array(80);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let[a,c,d,e,f]=h;for(let j=0;j<80;j++){const g=j<20?((c&d)|(~c&e)):j<40?(c^d^e):j<60?((c&d)|(c&e)|(d&e)):(c^d^e),k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+g+f+k+w[j])>>>0;f=e;e=d;d=rot(c,30);c=a;a=t;}for(const[j,x]of[a,c,d,e,f].entries())h[j]=(h[j]+x)>>>0;}return h.map(hex).join("");}

const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
function S256(a){const b=pad(a),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Uint32Array(64);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[j-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let[a,c,d,e,f,g,i,j]=h;for(let n=0;n<64;n++){const t1=(j+(rr(f,6)^rr(f,11)^rr(f,25))+((f&g)^(~f&i))+K[n]+w[n])>>>0,t2=((rr(a,2)^rr(a,13)^rr(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=i;i=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}for(const[n,x]of[a,c,d,e,f,g,i,j].entries())h[n]=(h[n]+x)>>>0;}return h.map(hex).join("");}
const HC=new Map();function H(s){if(HC.has(s))return HC.get(s);const b=U(s),r={bytes:b.length,sha256:S256(b),git_blob:S1(U("blob "+b.length+"\0").concat(b))};HC.set(s,r);return r;}



function reviewTask32Repair(oldSource,newSource,audit,historical,api,accepted16,frames,H) {
  const checks=[],eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
  const pins=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]);
  const split=s=>{const m=[...s.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,m[i+1]?.index??s.indexOf("\nend ",x.index))]));};
  const old=split(oldSource),now=split(newSource);
  ck("original.source.pin",pins(oldSource,historical.source));
  ck("current.source.pin",pins(newSource,api.source));
  ck("original.audit.pin",pins(audit,historical.audit)&&pins(audit,api.audit));
  ck("historical.standard.status",historical.schema==="p196-independent-source-api-review-v1"&&historical.status==="SOURCE_API_PASS_NATIVE_PENDING");
  ck("historical.original.snapshot",historical.reviewed_commit==="a8b4023437003c7663f88c71febb2cac6802cf90");
  ck("exact.declaration.inventory",Object.keys(old).length===14&&eq(Object.keys(old),Object.keys(now)));
  ck("exact.six.frames",frames.length===6);
  let forward=oldSource,backward=newSource;
  for(const f of frames){ck("unique.forward."+f.label,forward.split(f.before).length===2);forward=forward.replace(f.before,f.after);}
  for(const f of [...frames].reverse()){ck("unique.inverse."+f.label,backward.split(f.after).length===2);backward=backward.replace(f.after,f.before);}
  ck("whole.source.forward",forward===newSource);ck("whole.source.inverse",backward===oldSource);
  const changed=["one_six_second_scalar","one_six_fourteen_eight_fourth_scalar","one_six_fourteen_eight_width_six","actual196_one_six_fourteen_eight_incoming"];
  ck("only.four.changed.declarations",eq(Object.keys(old).filter(k=>old[k]!==now[k]),changed));
  for(const name of Object.keys(old))if(!changed.includes(name))ck("literal.private."+name,old[name]===now[name]);
  const fn="one_six_second_scalar";
  ck("unused.binder.only",now[fn]===old[fn].replace("(ha : a ≤ 1)","(_ha : a ≤ 1)"));
  ck("helper.accepted.Task16.literal",now[fn]===split(accepted16)[fn]);
  const fourth="one_six_fourteen_eight_fourth_scalar";
  const header=s=>s.slice(0,s.indexOf(":= by"));
  ck("fourth.all.premises.retained",header(now[fourth])===header(old[fourth]).replace("(hx :","(_hx :").replace("(ht :","(_ht :"));
  ck("fourth.no.substitution",!now[fourth].includes("subst "));
  ck("fourth.exact.nondependent.tuple",now[fourth].includes("exact ⟨hx9,hc0,by omega⟩"));
  ck("fourth.same.modulo.identity",now[fourth].includes("have hrem : (18+c)%10 = 8+c := by omega"));
  ck("fourth.same.reflected.quotient",now[fourth].includes("(hback : c = (x+t)/10)"));
  ck("width.same.type",header(now.one_six_fourteen_eight_width_six)===header(old.one_six_fourteen_eight_width_six));
  ck("width.standard.case.split",now.one_six_fourteen_eight_width_six.includes("by_cases h5 : W = 5"));
  ck("width.same.reflection",now.one_six_fourteen_eight_width_six.includes("have hsym := ha.2.2.2.1 1 (by omega)")&&now.one_six_fourteen_eight_width_six.includes("rw [hind,h1,h3] at hsym"));
  ck("width.no.unavailable.tactic",!newSource.includes("by_contra"));
  ck("high.carry.definitional.show",newSource.includes("simp only [show carry q (W-1) = 1 from hg,hb1,hc0,ht0]"));
  const pub=[...newSource.matchAll(/^theorem (\w+)([\s\S]*?):= by/gm)],examples=[...audit.matchAll(/^example([\s\S]*?):= by/gm)];
  ck("one.public.one.audit",pub.length===1&&examples.length===1);
  const endpoint=historical.module+"."+pub[0][1],raw=pub[0][2],expanded=examples[0][1];
  ck("exact.endpoint",eq([endpoint],historical.endpoints));
  ck("numeric.imported.count",api.explicit_imported_types===1);
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","raw_public_type_pins"])ck("complete.map.literal."+key,eq(api[key],historical[key]));
  ck("raw.public.exact",raw===historical.raw_public_types[endpoint]);
  ck("raw.audit.exact",expanded===historical.raw_expanded_types[endpoint]&&expanded===raw);
  ck("raw1154.full1148",H(raw).bytes===1154&&H(raw.trim()).bytes===1148);
  const arghead=raw.slice(0,raw.indexOf(" :\n")),args=[...arghead.matchAll(/\(([^():]+)\s*:/g)].flatMap(x=>x[1].trim().split(/\s+/));
  ck("complete.nine.callers",args.length===9&&eq(args,historical.argument_order[endpoint]));
  ck("audit.exact.ordered.call",audit.replace(/\s+/g," ").includes("exact "+endpoint+" "+args.join(" ")));
  ck("literal.public.header",header(now[pub[0][1]])===header(old[pub[0][1]]));
  ck("exact.imports",eq([...newSource.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[...oldSource.matchAll(/^import (.+)$/gm)].map(x=>x[1])));
  ck("exact.strict.source.options",eq([...newSource.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),[...oldSource.matchAll(/^set_option (.+)$/gm)].map(x=>x[1])));
  ck("no.unverified.tokens",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|opaque)\s/m.test(newSource+"\n"+audit));
  ck("source.print.exact",eq([...newSource.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[endpoint]));
  ck("audit.print.exact",eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[endpoint]));
  ck("same.clock.and.width",raw.includes("Canonical (orbit 196 (k-1)) p (W-1)")&&raw.includes("(k-1) < k"));
  ck("complete.join.preserved",raw.includes("nextColumns (columnSum p (W-1)) (W-1) i = columnSum d W i"));
  ck("both.second.carries.retained",raw.includes("∃ a : Nat,")&&raw.includes("a ≤ 1")&&raw.includes("[10,5+9*a,18,9]"));
  ck("complete.low.vector",raw.includes("[0,1,a,1,1]"));ck("complete.high.vector",raw.includes("[1,a,1,0,0]"));
  return {status:"SOURCE_API_PASS_NATIVE_PENDING",checks_passed:checks.length,checks_failed:0,checks};
}
function verifyRepairReport(r,s,a,old,H){
const checks=[],eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
ck("schema",r.schema==="p196-independent-source-api-review-v1");ck("status",r.status==="SOURCE_API_PASS_NATIVE_PENDING");
ck("snapshot",r.reviewed_commit==="eb30f5992743926c18bac411658fece69b598a22");
ck("module",r.module===old.module);ck("endpoints",eq(r.endpoints,old.endpoints));
ck("numeric.imported.count",Number.isInteger(r.explicit_imported_types)&&r.explicit_imported_types===1);
ck("full.counts",r.full_type_count===1&&r.full_endpoint_count===1);
ck("genuine.boundary",r.native_acceptance===false&&r.checks_failed===0&&r.checks_passed>0&&r.blockers.length===0);
ck("explicit.map.representation",r.source_review_representation==="standard-endpoint-maps-trimmed");
for(const[role,body]of [["source",s],["audit",a]]){
const v=r[role],pin=H(body);ck(role+".pin",["bytes","sha256","git_blob"].every(k=>v[k]===pin[k]));
ck(role+".commit.aliases",v.commit===r[role+"_origin_commit"]&&r[role+"_origin_commit"]===(role==="source"?r.reviewed_commit:"a8b4023437003c7663f88c71febb2cac6802cf90"));
ck(role+".path.aliases",v.path===r[role+"_origin_path"]);
}
for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","raw_public_type_pins","raw_expanded_type_pins"])ck("unchanged.complete."+key,eq(r[key],old[key]));
for(const endpoint of r.endpoints){ck("raw.public.full."+endpoint,r.raw_public_types[endpoint].trim()===r.full_public_types[endpoint]);ck("raw.audit.full."+endpoint,r.raw_expanded_types[endpoint].trim()===r.full_expanded_types[endpoint]);ck("complete.type.equality."+endpoint,r.raw_public_types[endpoint]===r.raw_expanded_types[endpoint]);}
ck("source.prints",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),r.endpoints));
ck("audit.prints",eq([...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),r.endpoints));
return{checks,checks_passed:checks.length,checks_failed:0};
}
const REFERENCES=[
  {
    "role": "old_source",
    "commit": "a8b4023437003c7663f88c71febb2cac6802cf90",
    "path": "research/checkpoints/actual196-one-six-fourteen-eight-incoming/sources/OneSixFourteenEightIncoming.lean.txt",
    "bytes": 11824,
    "sha256": "2fae2788966dd2617bbf25264910b8db34cf8a13eede56b454663091228f59f4",
    "git_blob": "0ded8c1734865bb37c2f605b6be1944bf3539703"
  },
  {
    "role": "current_source",
    "commit": "eb30f5992743926c18bac411658fece69b598a22",
    "path": "research/checkpoints/actual196-one-six-fourteen-eight-measured-proof-repair-52229843513/sources/OneSixFourteenEightIncoming.lean.txt",
    "bytes": 11802,
    "sha256": "a305d94ba689fe534120a93bfaa3c8d93e7ad3c98f17b64eef6ebfa9052fef98",
    "git_blob": "04b80df594d21453e6047582893df8c90b36e292"
  },
  {
    "role": "original_audit",
    "commit": "a8b4023437003c7663f88c71febb2cac6802cf90",
    "path": "research/checkpoints/actual196-one-six-fourteen-eight-incoming/sources/ImportedAudit.lean.txt",
    "bytes": 1600,
    "sha256": "c98018c856b32dc1c9971845845299fe4a3379dbb85d8c47e332f8e59e519343",
    "git_blob": "d44353174588936cc99d38506d493617ea5d4842"
  },
  {
    "role": "historical_review",
    "commit": "a7939ed848782afa8fcd3ba1f43bb41bd275772b",
    "path": "research/checkpoints/actual196-one-six-fourteen-eight-incoming-independent-review/COMBINED_REVIEW.json",
    "bytes": 15700,
    "sha256": "012c39b6cd124234b0d1a3a9e8c0a446c6b1ec4fc82fddf646113bfbe1baadfc",
    "git_blob": "32267d5ddc22c517712bfb37ca1ac6022e188e9f"
  },
  {
    "role": "api",
    "commit": "eb30f5992743926c18bac411658fece69b598a22",
    "path": "research/checkpoints/actual196-one-six-fourteen-eight-measured-proof-repair-52229843513/API_BINDINGS.json",
    "bytes": 12678,
    "sha256": "6a84c02f50b5aaa9f97da81b3aef1618563e5235e4d38c08fb0ee7ce8a1c598e",
    "git_blob": "888214196fa908f5b61777175bb46da3dbc8fc73"
  },
  {
    "role": "accepted16",
    "commit": "31142d47cb053264f0baf435107dcfe16ec932f3",
    "path": "research/checkpoints/actual196-one-six-high-third-binary-proof-repair/sources/OneSixHighThirdIncomingBound.lean.txt",
    "bytes": 9292,
    "sha256": "da8fe0ef9a934ec6567ed4deebd746c4828b7c9595543fe7a657bf0c731f353c",
    "git_blob": "8fe0dbff216d9a2a97768cdc50a6e756c04ae15e"
  },
  {
    "role": "author_binding",
    "commit": "9adfdeb47126dc3a638a8864bed195bf9eecf67b",
    "path": "research/checkpoints/actual196-one-six-fourteen-eight-measured-proof-repair-52229843513/CURRENT_BINDING.json",
    "bytes": 4323,
    "sha256": "2ee2c467ea47103e01f87c3258010ffdfc532b5ae6b0aaf255dc0eb4d21347ab",
    "git_blob": "b9873cdf8a3d91e515718cf4feb0851b5f556421"
  },
  {
    "role": "author_receipt",
    "commit": "9adfdeb47126dc3a638a8864bed195bf9eecf67b",
    "path": "research/checkpoints/actual196-one-six-fourteen-eight-measured-proof-repair-52229843513/PUBLICATION_READBACK.json",
    "bytes": 13747,
    "sha256": "3b553290c627d2885284dcfaad5d5c8a82ff0f396f10d32c3570fa41b3e7dbbb",
    "git_blob": "367774a6895e1e155df7802a6bb8209d188baf0a"
  },
  {
    "role": "author_repair_delta",
    "commit": "eb30f5992743926c18bac411658fece69b598a22",
    "path": "research/checkpoints/actual196-one-six-fourteen-eight-measured-proof-repair-52229843513/REPAIR_DELTA.json",
    "bytes": 10056,
    "sha256": "061e2f7c9b486177cc89b4f189fa3c7ea53f1bf3ac86505e78b2dcd44d4ee7a6",
    "git_blob": "8a839ae83d3a9663afb57df82ea8d33bf96fe4ab"
  }
];
const FRAMES=[
  {
    "label": "private-unused-ha",
    "before": "private theorem one_six_second_scalar\n    (x a b : Nat) (hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)\n    (hback : a = (x+b)/10)\n    (hemit : 6 = (x+1)%10+(10+a)%10) :\n    x = 5+9*a := by\n  omega\n\n",
    "after": "private theorem one_six_second_scalar\n    (x a b : Nat) (hx : x ≤ 18) (_ha : a ≤ 1) (hb : b ≤ 1)\n    (hback : a = (x+b)/10)\n    (hemit : 6 = (x+1)%10+(10+a)%10) :\n    x = 5+9*a := by\n  omega\n\n"
  },
  {
    "label": "fourth-scalar-retains-equalities",
    "before": "private theorem one_six_fourteen_eight_fourth_scalar\n    (x c t : Nat) (hx : x ≤ 18) (hc : c ≤ 1) (ht : t ≤ 1)\n    (hback : c = (x+t)/10)\n    (hemit : 8 = (x+1)%10+(18+c)%10) :\n    x = 9 ∧ c = 0 ∧ t = 0 := by\n  have hrem : (18+c)%10 = 8+c := by omega\n  rw [hrem] at hemit\n  have hc0 : c = 0 := by omega\n  subst c\n  have hx9 : x = 9 := by omega\n  subst x\n  exact ⟨rfl,rfl,by omega⟩\n\n",
    "after": "private theorem one_six_fourteen_eight_fourth_scalar\n    (x c t : Nat) (_hx : x ≤ 18) (hc : c ≤ 1) (_ht : t ≤ 1)\n    (hback : c = (x+t)/10)\n    (hemit : 8 = (x+1)%10+(18+c)%10) :\n    x = 9 ∧ c = 0 ∧ t = 0 := by\n  have hrem : (18+c)%10 = 8+c := by omega\n  rw [hrem] at hemit\n  have hc0 : c = 0 := by omega\n  have hx9 : x = 9 := by omega\n  exact ⟨hx9,hc0,by omega⟩\n\n"
  },
  {
    "label": "width-five-standard-cases",
    "before": "private theorem one_six_fourteen_eight_width_six\n    (p : Nat → Nat) (W : Nat) (ha : Admissible W p)\n    (hW : 5 ≤ W) (h1 : p 1 = 6) (h3 : p 3 = 8) :\n    6 ≤ W := by\n  by_contra hsmall\n  have h5 : W = 5 := by omega\n  have hsym := ha.2.2.2.1 1 (by omega)\n  have hind : W-1-1 = 3 := by omega\n  rw [hind,h1,h3] at hsym\n  omega\n\n/-- Complete immediate predecessor of the retained fourth-eight boundary. -/\n",
    "after": "private theorem one_six_fourteen_eight_width_six\n    (p : Nat → Nat) (W : Nat) (ha : Admissible W p)\n    (hW : 5 ≤ W) (h1 : p 1 = 6) (h3 : p 3 = 8) :\n    6 ≤ W := by\n  by_cases h5 : W = 5\n  · have hsym := ha.2.2.2.1 1 (by omega)\n    have hind : W-1-1 = 3 := by omega\n    rw [hind,h1,h3] at hsym\n    omega\n  · omega\n\n/-- Complete immediate predecessor of the retained fourth-eight boundary. -/\n"
  },
  {
    "label": "wrapped-low-carry-closed-after-rw",
    "before": "        rw [hx9,hl2,ha0]\n        decide\n",
    "after": "        rw [hx9,hl2,ha0]\n"
  },
  {
    "label": "regular-low-carry-closed-after-rw",
    "before": "    rw [hp3,hl3]\n    decide\n",
    "after": "    rw [hp3,hl3]\n"
  },
  {
    "label": "explicit-current-q-high-carry",
    "before": "    simp only [hg,hb1,hc0,ht0]\n",
    "after": "    simp only [show carry q (W-1) = 1 from hg,hb1,hc0,ht0]\n"
  }
];
export function verifyTask32RepairPacket(bodies, report) {
  const references=REFERENCES.map(ref=>{
    if(typeof bodies[ref.role]!=="string")throw Error("Missing ordinary input "+ref.role);
    const pin=H(bodies[ref.role]);
    if(["bytes","sha256","git_blob"].some(k=>pin[k]!==ref[k]))throw Error("Input mismatch "+ref.role);
    return {role:ref.role,...pin,pass:true};
  });
  const historical=JSON.parse(bodies.historical_review);
  const source=reviewTask32Repair(bodies.old_source,bodies.current_source,bodies.original_audit,
    historical,JSON.parse(bodies.api),bodies.accepted16,FRAMES,H);
  const contract=verifyRepairReport(report,bodies.current_source,bodies.original_audit,historical,H);
  if(source.checks_passed!==70||contract.checks_passed!==28||source.checks_failed||contract.checks_failed)throw Error("Unexpected review totals");
  return {source,contract,references};
}
