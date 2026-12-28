function U(s){const a=[];for(const ch of s){let c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return a;}
function pad(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(const x of [hi,lo])b.push(x>>>24,(x>>>16)&255,(x>>>8)&255,x&255);return b;}
const hex=x=>(x>>>0).toString(16).padStart(8,"0"),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0,rr=(x,n)=>((x>>>n)|(x<<(32-n)))>>>0;
function S1(a){const b=pad(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Uint32Array(80);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let[a,c,d,e,f]=h;for(let j=0;j<80;j++){const g=j<20?((c&d)|(~c&e)):j<40?(c^d^e):j<60?((c&d)|(c&e)|(d&e)):(c^d^e),k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+g+f+k+w[j])>>>0;f=e;e=d;d=rot(c,30);c=a;a=t;}for(const[j,x]of[a,c,d,e,f].entries())h[j]=(h[j]+x)>>>0;}return h.map(hex).join("");}

const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
function S256(a){const b=pad(a),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Uint32Array(64);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[j-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let[a,c,d,e,f,g,i,j]=h;for(let n=0;n<64;n++){const t1=(j+(rr(f,6)^rr(f,11)^rr(f,25))+((f&g)^(~f&i))+K[n]+w[n])>>>0,t2=((rr(a,2)^rr(a,13)^rr(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=i;i=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}for(const[n,x]of[a,c,d,e,f,g,i,j].entries())h[n]=(h[n]+x)>>>0;}return h.map(hex).join("");}
const HC=new Map();function H(s){if(HC.has(s))return HC.get(s);const b=U(s),r={bytes:b.length,sha256:S256(b),git_blob:S1(U("blob "+b.length+"\0").concat(b))};HC.set(s,r);return r;}



function checkTask33PreflightRepair(oldSource,currentSource,audit,historical,api,frames,H) {
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]);
 const split=s=>{const m=[...s.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,m[i+1]?.index??s.indexOf("\nend ",x.index))]));};
 ck("old.source.authority",pin(oldSource,historical.source));ck("current.source.pin",pin(currentSource,api.source));ck("original.audit.authority",pin(audit,historical.audit)&&pin(audit,api.audit));
 ck("five.reversible.frames",frames.length===5);let forward=oldSource,inverse=currentSource;
 for(const[i,f]of frames.entries()){ck("forward.unique."+i,forward.split(f.before).length===2);forward=forward.replace(f.before,f.after);}
 for(const[i,f]of [...frames].reverse().entries()){ck("inverse.unique."+i,inverse.split(f.after).length===2);inverse=inverse.replace(f.after,f.before);}
 ck("forward.whole",forward===currentSource);ck("inverse.whole",inverse===oldSource);
 const old=split(oldSource),now=split(currentSource),changed=["growing_ten_five_eighteen_impossible","five_seven_second_scalar","actual196_two_thirteen_third_le_eleven","incoming_five_seven_nine_four_profile","incoming_ten_fourteen_eighteen_nine_profile"];
 ck("complete.inventory26",Object.keys(old).length===26&&eq(Object.keys(old),Object.keys(now)));
 ck("only.five.changed.declarations",eq(Object.keys(old).filter(k=>old[k]!==now[k]),changed));
 for(const n of Object.keys(old))if(!changed.includes(n))ck("complete.literal."+n,old[n]===now[n]);
 const header=s=>s.slice(0,s.indexOf(":= by"));
 for(const n of changed)ck("changed.header.preserved."+n,header(now[n])===(n==="five_seven_second_scalar"?header(old[n]).replace("(ha :","(_ha :"):header(old[n])));
 ck("all.public.endpoints4",[...currentSource.matchAll(/^theorem (\w+)([\s\S]*?):= by/gm)].length===4);
 const pub=[...currentSource.matchAll(/^theorem (\w+)([\s\S]*?):= by/gm)],aud=[...audit.matchAll(/^example([\s\S]*?):= by/gm)];
 ck("all.imported.examples4",aud.length===4&&api.explicit_imported_types===4);
 for(const [i,p]of pub.entries()){
  const endpoint=api.module+"."+p[1],raw=p[2],expanded=aud[i][1],arghead=raw.slice(0,raw.indexOf(" :")),args=[...arghead.matchAll(/\(([^():]+)\s*:/g)].flatMap(x=>x[1].trim().split(/\s+/));
  ck("exact.endpoint."+i,endpoint===historical.endpoints[i]&&endpoint===api.endpoints[i]);
  ck("complete.raw.public."+i,raw===historical.raw_public_types[endpoint]&&raw===api.raw_public_types[endpoint]);
  ck("complete.raw.audit."+i,expanded===historical.raw_expanded_types[endpoint]&&expanded===api.raw_expanded_types[endpoint]&&expanded===raw);
  ck("complete.full.public."+i,raw.trim()===api.full_public_types[endpoint]&&raw.trim()===historical.full_public_types[endpoint]);
  ck("complete.full.audit."+i,expanded.trim()===api.full_expanded_types[endpoint]&&expanded.trim()===historical.full_expanded_types[endpoint]);
  ck("raw.public.pin."+i,pin(raw,api.raw_public_type_pins[endpoint]));
  ck("raw.audit.pin."+i,pin(expanded,api.raw_expanded_type_pins[endpoint]));
  const expected=historical.argument_order[endpoint];
  ck("complete.callers."+i,api.explicit_argument_counts[endpoint]===expected.length&&eq(api.argument_order[endpoint],expected));
  ck("exact.imported.call."+i,audit.replace(/\s+/g," ").includes("exact "+endpoint+" "+expected.join(" ")));
 }
 ck("exact.imports",eq([...currentSource.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[...oldSource.matchAll(/^import (.+)$/gm)].map(x=>x[1])));
 ck("exact.options",eq([...currentSource.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),[...oldSource.matchAll(/^set_option (.+)$/gm)].map(x=>x[1])));
 ck("source.prints",eq([...currentSource.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),api.endpoints));
 ck("audit.prints",eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),api.endpoints));
 ck("no.unavailable.by_contra",!currentSource.includes("by_contra"));
 ck("no.excess.standalone.decide",!/^\s*decide\s*$/m.test(currentSource));
 ck("no.unverified.tokens",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|opaque)\s/m.test(currentSource+"\n"+audit));
 ck("three.explicit.zero.cases",(currentSource.match(/by_cases hn : carry/g)||[]).length===3);
 ck("two.false.eliminations",(currentSource.match(/exact False\.elim \(growing_/g)||[]).length===2);
 ck("original.scalar.proof.body",now.five_seven_second_scalar.slice(now.five_seven_second_scalar.indexOf(":= by"))===old.five_seven_second_scalar.slice(old.five_seven_second_scalar.indexOf(":= by")));
 return {schema:"p196-task33-preflight-repair-author-checks-v1",status:"AUTHOR_PASS_CURRENT_GENUINE_AND_NATIVE_PENDING",checks_passed:checks.length,checks_failed:0,checks,native_acceptance:false};
}

const REFERENCES=[
  {
    "role": "original_source",
    "commit": "e655c30867c3139a776cac8c593e91aa14cd0bb2",
    "path": "research/checkpoints/actual196-one-six-fourteen-eight-return-obstruction/sources/OneSixFourteenEightReturnObstruction.lean.txt",
    "bytes": 20730,
    "sha256": "8b383411fb41ff5aec62f848264985e9c575d2db3b9259b0ada7eaf82ae01958",
    "git_blob": "88696af57b9c5c39c245c71874f23b0f0c501070"
  },
  {
    "role": "current_source",
    "commit": "b9a9537ecfa5052f1d74a450d69d2725ab5a6cc7",
    "path": "research/checkpoints/actual196-one-six-fourteen-eight-return-preflight-repair/sources/OneSixFourteenEightReturnObstruction.lean.txt",
    "bytes": 20886,
    "sha256": "530b3c5316630083242653dbf165d7b7e9c061028ee25a8d6fc07ef47c28ef9e",
    "git_blob": "af904351a6eeae31e44c9fcdcd65d0a080410d77"
  },
  {
    "role": "original_audit",
    "commit": "e655c30867c3139a776cac8c593e91aa14cd0bb2",
    "path": "research/checkpoints/actual196-one-six-fourteen-eight-return-obstruction/sources/ImportedAudit.lean.txt",
    "bytes": 2139,
    "sha256": "fa2e395f1883d16cc7434aa51294f87213a8d0b826163d60a0294a2d2bb35716",
    "git_blob": "652cd483542160ab36e5ea68ad8db0bbfa4f5c1a"
  },
  {
    "role": "historical_genuine",
    "commit": "44b45c993c4546ea9997f45fa98d7a798d41089f",
    "path": "research/checkpoints/serotine134-one-six-fourteen-eight-return-obstruction-independent-review/COMBINED_REVIEW.json",
    "bytes": 38048,
    "sha256": "7e91ad36bcdf68b493d3423a55109e6c8dcc294ec8182e176282d489d3fa769e",
    "git_blob": "bd7455965e015b0a59489c253950a749d31dccf9"
  },
  {
    "role": "current_api",
    "commit": "b9a9537ecfa5052f1d74a450d69d2725ab5a6cc7",
    "path": "research/checkpoints/actual196-one-six-fourteen-eight-return-preflight-repair/API_BINDINGS.json",
    "bytes": 12486,
    "sha256": "e6ffee8bc6dfdc139c6cd778a397dd0ed2267a7431021e7855e1731aa69ffa98",
    "git_blob": "c5d9c8f67a930a000fc18d122227d896210ca336"
  },
  {
    "role": "repair_delta",
    "commit": "b9a9537ecfa5052f1d74a450d69d2725ab5a6cc7",
    "path": "research/checkpoints/actual196-one-six-fourteen-eight-return-preflight-repair/REPAIR_DELTA.json",
    "bytes": 3470,
    "sha256": "9624451a3b2eddaa66315e6030aa4e7b6149b6599150f95b4306074a4cb8f732",
    "git_blob": "a28f1fbc29068f2bc19295f356e516a71052f4e6"
  },
  {
    "role": "current_task32_genuine",
    "commit": "7857e6e9b465a4ce0d12a9cc070343dc2784c7b6",
    "path": "research/checkpoints/actual196-one-six-fourteen-eight-measured-proof-independent-review/COMBINED_REVIEW.json",
    "bytes": 18557,
    "sha256": "8658838542888a5e28e4ba2c416816b8e19ce262ab69f8d979fc450ab92a656d",
    "git_blob": "852917c3bd579672baf3777472353248873d463a"
  },
  {
    "role": "accepted_task16_genuine",
    "commit": "2c3e9b5241fd875de0f0cbeb634ddc25ef1b3866",
    "path": "research/checkpoints/actual196-one-six-high-third-binary-proof-independent-review/COMBINED_REVIEW.json",
    "bytes": 25239,
    "sha256": "6dac065e428b04a0c107114490ba68adf0c83645d0044396caeda1c00a85c5da",
    "git_blob": "16a3f507e235e15f58604bdbd4f646a7e8a86011"
  },
  {
    "role": "saved_task32_diagnostics",
    "commit": "5c7810f318212de6b41be858fc4132f6d1aca79e",
    "path": "research/checkpoints/serotine95-task16-binary-retry-native-result-52229843513/TASK32_DIAGNOSTICS.log",
    "bytes": 5427,
    "sha256": "b2e75cce7bd9ec1f5977d7c88e86ef7d9d917530afdfaeaa009331109594490a",
    "git_blob": "1b5e5c6358f777a4a706c37870731d82ad552043"
  }
];
export function reproduceTask33PreflightRepair(bodies) {
  const references=REFERENCES.map(ref=>{
    if(typeof bodies[ref.role]!=="string")throw Error("Missing complete input "+ref.role);
    const pin=H(bodies[ref.role]);
    if(["bytes","sha256","git_blob"].some(k=>pin[k]!==ref[k]))throw Error("Whole input pin "+ref.role);
    return {role:ref.role,...pin,pass:true};
  });
  const checks=checkTask33PreflightRepair(bodies.original_source,bodies.current_source,bodies.original_audit,
    JSON.parse(bodies.historical_genuine),JSON.parse(bodies.current_api),JSON.parse(bodies.repair_delta).frames,H);
  if(checks.checks_passed!==92||checks.checks_failed!==0)throw Error("Unexpected source check totals");
  return {source:checks,references,checks_passed:checks.checks_passed+references.length,checks_failed:0,native_acceptance:false};
}
