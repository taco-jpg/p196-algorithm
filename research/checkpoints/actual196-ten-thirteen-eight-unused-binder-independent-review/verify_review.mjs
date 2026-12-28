function U(s){const a=[];for(const ch of s){let c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return a;}
function pad(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(const x of [hi,lo])b.push(x>>>24,(x>>>16)&255,(x>>>8)&255,x&255);return b;}
const hex=x=>(x>>>0).toString(16).padStart(8,"0"),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0,rr=(x,n)=>((x>>>n)|(x<<(32-n)))>>>0;
function S1(a){const b=pad(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Uint32Array(80);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let[a,c,d,e,f]=h;for(let j=0;j<80;j++){const g=j<20?((c&d)|(~c&e)):j<40?(c^d^e):j<60?((c&d)|(c&e)|(d&e)):(c^d^e),k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+g+f+k+w[j])>>>0;f=e;e=d;d=rot(c,30);c=a;a=t;}for(const[j,x]of[a,c,d,e,f].entries())h[j]=(h[j]+x)>>>0;}return h.map(hex).join("");}

const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
function S256(a){const b=pad(a),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Uint32Array(64);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[j-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let[a,c,d,e,f,g,i,j]=h;for(let n=0;n<64;n++){const t1=(j+(rr(f,6)^rr(f,11)^rr(f,25))+((f&g)^(~f&i))+K[n]+w[n])>>>0,t2=((rr(a,2)^rr(a,13)^rr(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=i;i=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}for(const[n,x]of[a,c,d,e,f,g,i,j].entries())h[n]=(h[n]+x)>>>0;}return h.map(hex).join("");}
const HC=new Map();function H(s){if(HC.has(s))return HC.get(s);const b=U(s),r={bytes:b.length,sha256:S256(b),git_blob:S1(U("blob "+b.length+"\0").concat(b))};HC.set(s,r);return r;}



function reviewTask30Repair(oldSource,newSource,audit,oldReview,api,old16,new16,H){
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]);
const blocks=s=>{const m=[...s.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,m[i+1]?.index??s.indexOf("\nend ",x.index))]));},before=blocks(oldSource),after=blocks(newSource),fn="one_six_second_scalar";
ck("old.whole.source.authority",pin(oldSource,oldReview.source));
ck("original.whole.audit.authority",pin(audit,oldReview.audit));
ck("historical.standard.status",oldReview.schema==="p196-independent-source-api-review-v1"&&oldReview.status==="SOURCE_API_PASS_NATIVE_PENDING"&&oldReview.reviewed_commit==="f29f68e27175b4a3fd823970faae2830ba448ec4");
ck("declarations.exact31",Object.keys(before).length===31&&eq(Object.keys(before),Object.keys(after)));
ck("single.private.frame",after[fn]===before[fn].replace("(ha : a ≤ 1)","(_ha : a ≤ 1)"));
ck("whole.forward.exact",oldSource.replace(before[fn],after[fn])===newSource);
ck("whole.inverse.exact",newSource.replace(after[fn],before[fn])===oldSource);
ck("one.utf8.byte",H(newSource).bytes===H(oldSource).bytes+1);
for(const name of Object.keys(before)){
if(name!==fn)ck("unchanged.declaration."+name,before[name]===after[name]);
ck("unchanged.proof.body."+name,before[name].slice(before[name].indexOf(":="))===after[name].slice(after[name].indexOf(":=")));
}
ck("old.helper.same.observed.Task16",before[fn]===blocks(old16)[fn]);
ck("new.helper.same.accepted.Task16",after[fn]===blocks(new16)[fn]);
ck("no.unverified.tokens",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|opaque)\s/m.test(newSource+"\n"+audit));
const pubs=[...newSource.matchAll(/^theorem (\w+)([\s\S]*?):= by/gm)],examples=[...audit.matchAll(/^example([\s\S]*?):= by/gm)];
ck("exact.four.public.imported",pubs.length===4&&examples.length===4&&api.explicit_imported_types===4);
ck("exact.imports",eq([...newSource.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[...oldSource.matchAll(/^import (.+)$/gm)].map(x=>x[1])));
const endpoints=pubs.map(x=>oldReview.module+"."+x[1]);
ck("endpoints.literal",eq(endpoints,oldReview.endpoints)&&eq(endpoints,api.endpoints));
for(let i=0;i<pubs.length;i++){
const p=pubs[i],name=endpoints[i],raw=p[2],expanded=examples[i][1],head=raw.slice(0,raw.indexOf(" :\n")),args=[...head.matchAll(/\(([^():]+)\s*:/g)].flatMap(x=>x[1].trim().split(/\s+/));
ck("public.raw.literal."+i,raw===oldReview.raw_public_types[name]&&raw===api.raw_public_types[name]);
ck("audit.raw.literal."+i,expanded===oldReview.raw_expanded_types[name]&&expanded===api.raw_expanded_types[name]&&raw===expanded);
ck("public.full.literal."+i,raw.trim()===oldReview.full_public_types[name]&&raw.trim()===api.full_public_types[name]);
ck("audit.full.literal."+i,expanded.trim()===oldReview.full_expanded_types[name]&&expanded.trim()===api.full_expanded_types[name]);
ck("explicit.callers."+i,eq(args,oldReview.argument_order[name])&&eq(args,api.argument_order[name])&&args.length===api.explicit_argument_counts[name]&&audit.includes("exact "+name+" "+args.join(" ")));
}
ck("source.axiom.commands.literal",eq([...newSource.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),endpoints));
ck("audit.axiom.commands.literal",eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),endpoints));
return{status:"SOURCE_API_PASS_NATIVE_PENDING",checks_passed:checks.length,checks_failed:0,checks,full_public_types:Object.fromEntries(pubs.map((p,i)=>[endpoints[i],p[2].trim()])),raw_public_types:Object.fromEntries(pubs.map((p,i)=>[endpoints[i],p[2]])),full_expanded_types:Object.fromEntries(examples.map((p,i)=>[endpoints[i],p[1].trim()])),raw_expanded_types:Object.fromEntries(examples.map((p,i)=>[endpoints[i],p[1]])),endpoints};
}
function verifyRepairReport(r,s,a,old,H){
const checks=[],eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
ck("schema",r.schema==="p196-independent-source-api-review-v1");ck("status",r.status==="SOURCE_API_PASS_NATIVE_PENDING");
ck("snapshot",r.reviewed_commit==="8c71b5b9163fae7428ad1f5730aec0255dab859c");
ck("module",r.module===old.module);ck("endpoints",eq(r.endpoints,old.endpoints));
ck("numeric.imported.count",Number.isInteger(r.explicit_imported_types)&&r.explicit_imported_types===4);
ck("full.counts",r.full_type_count===4&&r.full_endpoint_count===4);
ck("genuine.boundary",r.native_acceptance===false&&r.checks_failed===0&&r.checks_passed>0&&r.blockers.length===0);
ck("explicit.map.representation",r.source_review_representation==="standard-endpoint-maps-trimmed");
for(const[role,body]of [["source",s],["audit",a]]){
const v=r[role],pin=H(body);ck(role+".pin",["bytes","sha256","git_blob"].every(k=>v[k]===pin[k]));
ck(role+".commit.aliases",v.commit===r[role+"_origin_commit"]&&r[role+"_origin_commit"]===(role==="source"?r.reviewed_commit:"f29f68e27175b4a3fd823970faae2830ba448ec4"));
ck(role+".path.aliases",v.path===r[role+"_origin_path"]);
}
for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","raw_public_type_pins","raw_expanded_type_pins"])ck("unchanged.complete."+key,eq(r[key],old[key]));
for(const endpoint of r.endpoints){ck("raw.public.full."+endpoint,r.raw_public_types[endpoint].trim()===r.full_public_types[endpoint]);ck("raw.audit.full."+endpoint,r.raw_expanded_types[endpoint].trim()===r.full_expanded_types[endpoint]);ck("complete.type.equality."+endpoint,r.raw_public_types[endpoint]===r.raw_expanded_types[endpoint]);}
ck("source.prints",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),r.endpoints));
ck("audit.prints",eq([...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),r.endpoints));
return{checks,checks_passed:checks.length,checks_failed:0};
}
const REFERENCES = [
  {
    "role": "old-source",
    "commit": "f29f68e27175b4a3fd823970faae2830ba448ec4",
    "path": "research/checkpoints/actual196-ten-thirteen-eight-return-obstruction/sources/TenThirteenEightReturnObstruction.lean.txt",
    "bytes": 24986,
    "sha256": "c09babdcabb1776b100f78a062427628b5897be08575cbef4ddeb7c33d99d145",
    "git_blob": "d5abe424c150c7308e6fa93909ee158ddc0e4c1f"
  },
  {
    "role": "repairSource",
    "commit": "8c71b5b9163fae7428ad1f5730aec0255dab859c",
    "path": "research/checkpoints/actual196-ten-thirteen-eight-unused-binder-repair/sources/TenThirteenEightReturnObstruction.lean.txt",
    "bytes": 24987,
    "sha256": "85337e5f04613c3942404704d812481a2f06bcbb98f0c7b934cbd9ce00c9a756",
    "git_blob": "99a4028594fe561ca267fd2181ab9eb228a1334a"
  },
  {
    "role": "originalAudit",
    "commit": "f29f68e27175b4a3fd823970faae2830ba448ec4",
    "path": "research/checkpoints/actual196-ten-thirteen-eight-return-obstruction/sources/ImportedAudit.lean.txt",
    "bytes": 3433,
    "sha256": "780e2baf107920c6558e5656732552630e77f2a02b149e5b133f66ca127f485b",
    "git_blob": "edd9eb22704517bf4a62e1634d7bae54f13c558d"
  },
  {
    "role": "historicalGenuine",
    "commit": "382b752c3a9cd24df22469c85fdcd1d2b23ca41e",
    "path": "research/checkpoints/serotine134-ten-thirteen-eight-return-obstruction-independent-review/COMBINED_REVIEW.json",
    "bytes": 49770,
    "sha256": "82c4608fbf9a21174007e460e366c331cc88f0ea53744d45e449f69d85bf3283",
    "git_blob": "d3c94af42ee34c9ab548af752065e0cc37a8a394"
  },
  {
    "role": "authorApi",
    "commit": "8c71b5b9163fae7428ad1f5730aec0255dab859c",
    "path": "research/checkpoints/actual196-ten-thirteen-eight-unused-binder-repair/API_BINDINGS.json",
    "bytes": 14872,
    "sha256": "0acd2353d723949bb9434cc7b23156255d32677107057b10a7f749ffeb72b91a",
    "git_blob": "e06c6704ab7da1e21f0f054addde284a7c787186"
  },
  {
    "role": "authorReceipt",
    "commit": "c134b1d0bfad5829cf29ad04e9dfb372a11d39bd",
    "path": "research/checkpoints/actual196-ten-thirteen-eight-unused-binder-repair/PUBLICATION_READBACK.json",
    "bytes": 13865,
    "sha256": "b68b241a49aeda0a3d2e8115792a55c70021c286a8f0a1dc099a2477c856ae16",
    "git_blob": "4fcb758ac912650d1f5cb40866a9637483f81c8a"
  },
  {
    "role": "old-task16-helper-source",
    "commit": "1e8a8f2deaea2ce5109c5e8a2a894ff677789bcb",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/sources/OneSixHighThirdIncomingBound.lean.txt",
    "qualification": "Complete old helper source held from baseline1e8a; exact portable reference below.",
    "bytes": 8922,
    "sha256": "f5177705c4091b6354c5d31355870364621c0a673cb4da4f935974b24013e42e",
    "git_blob": "720c153ab31597de61dcff9d4520c359810de728"
  },
  {
    "role": "accepted-task16-helper-source",
    "commit": "31142d47cb053264f0baf435107dcfe16ec932f3",
    "path": "research/checkpoints/actual196-one-six-high-third-binary-proof-repair/sources/OneSixHighThirdIncomingBound.lean.txt",
    "bytes": 9292,
    "sha256": "da8fe0ef9a934ec6567ed4deebd746c4828b7c9595543fe7a657bf0c731f353c",
    "git_blob": "8fe0dbff216d9a2a97768cdc50a6e756c04ae15e"
  }
];
export function verifyTask30RepairPacket(bodies, report) {
  const referenceChecks = REFERENCES.map(ref => {
    const body = bodies[ref.role];
    if (typeof body !== "string") throw Error("Missing complete ordinary input " + ref.role);
    const actual = H(body);
    if (["bytes","sha256","git_blob"].some(k => actual[k] !== ref[k])) throw Error("Input pin mismatch " + ref.role);
    return { role: ref.role, ...actual, pass: true };
  });
  const historical = JSON.parse(bodies.historicalGenuine);
  const source = reviewTask30Repair(bodies["old-source"], bodies.repairSource,
    bodies.originalAudit, historical, JSON.parse(bodies.authorApi),
    bodies["old-task16-helper-source"], bodies["accepted-task16-helper-source"], H);
  const contract = verifyRepairReport(report, bodies.repairSource, bodies.originalAudit, historical, H);
  if (source.checks_passed !== 97 || source.checks_failed !== 0 ||
      contract.checks_passed !== 37 || contract.checks_failed !== 0) throw Error("Unexpected check totals");
  return { source, contract, references: referenceChecks };
}
