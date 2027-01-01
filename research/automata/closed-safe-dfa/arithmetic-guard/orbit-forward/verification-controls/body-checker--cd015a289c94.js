function reviewOrbitForwardBody(input){
/* Pure result observer. No network, compiler, controller, subprocess, ref or ledger action. readMember reads already recovered original bytes only. */
function utf8(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return new Uint8Array(a);}
function padHash(b){const n=Math.ceil((b.length+9)/64)*64,a=new Uint8Array(n);a.set(b);a[b.length]=128;const dv=new DataView(a.buffer);dv.setUint32(n-8,Math.floor(b.length/536870912));dv.setUint32(n-4,(b.length*8)>>>0);return a;}
function hexHash(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(80),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+4*i);for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rot(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rot(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return hexHash(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=r(x,7)^r(x,18)^(x>>>3),s1=r(y,17)^r(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const S1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+w[i])>>>0,S0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}H=[a,b,c,d,e,f,g,h].map((x,i)=>(x+H[i])>>>0);}return hexHash(H);}
function textPin(s){const b=utf8(s),h=utf8("blob "+b.length+"\0"),g=new Uint8Array(h.length+b.length);g.set(h);g.set(b,h.length);return{git_blob:sha1(g),bytes:b.length,sha256:sha256(b)};}

function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!==typeof b)return false;if(typeof a!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>equal(x,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return equal(ak,bk)&&ak.every(k=>equal(a[k],b[k]));}

function canonical(v){if(v===null||typeof v!=="object")return JSON.stringify(v);if(Array.isArray(v))return"["+v.map(canonical).join(",")+"]";return"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";}

function bytesPin(a){if(!(a instanceof Uint8Array))throw Error("Expected original Uint8Array");const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return{git_blob:sha1(b),bytes:a.length,sha256:sha256(a)};}
function decodeUtf8Strict(a){const out=[];for(let i=0;i<a.length;){const x=a[i++];let n,c,min;if(x<128){out.push(String.fromCharCode(x));continue;}if(x>=194&&x<=223){n=1;c=x&31;min=128;}else if(x>=224&&x<=239){n=2;c=x&15;min=2048;}else if(x>=240&&x<=244){n=3;c=x&7;min=65536;}else throw Error("UTF8 lead");if(i+n>a.length)throw Error("UTF8 truncated");for(let j=0;j<n;j++){const y=a[i++];if((y&192)!==128)throw Error("UTF8 continuation");c=(c<<6)|(y&63);}if(c<min||c>1114111||(c>=55296&&c<=57343))throw Error("UTF8 scalar");out.push(String.fromCodePoint(c));}return out.join("");}

  const checks=[],findings=[],raw=r=>input.texts[input.roles[r].git_blob],doc=r=>JSON.parse(raw(r));
  const eq=(a,b)=>canonical(a)===canonical(b),same=(a,b)=>!!a&&!!b&&eq({git_blob:a.git_blob,bytes:a.bytes,sha256:a.sha256},{git_blob:b.git_blob,bytes:b.bytes,sha256:b.sha256});
  const check=(id,v)=>{const z={id,pass:!!v};checks.push(z);if(!v)findings.push(z);};
  const imports=s=>[...s.matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const audits=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  function declaration(s,name){const m=new RegExp("^(?:private )?(?:noncomputable )?(?:def|theorem|abbrev) "+name+"\\b","m").exec(s);if(!m)throw Error("Missing "+name);const start=m.index,n=/\n(?:\/--|\/-!|(?:private )?(?:noncomputable )?(?:def|theorem|abbrev) |#print axioms|end )/.exec(s.slice(start+1)),end=n?start+1+n.index:s.length;const text=s.slice(start,end).trimEnd(),split=text.indexOf(" :=");return{name,start,end:start+text.length,full_declaration:text,full_header:text.slice(0,split),body:text.slice(split)};}
  const s=raw("source"),dr=raw("driver"),p=doc("packet"),names=["orbit_cluster_successor","orbit_cluster_forward_iterates"],namespace=p.subject.namespace;
  for(const [r,pin]of Object.entries(input.roles))check("input."+r,same(textPin(raw(r)),pin));
  check("packet.source",same(p.subject.source,input.roles.source));
  check("packet.driver",same(p.subject.driver,input.roles.driver));
  check("packet.type.count",p.public_types===2);
  check("source.imports",eq(imports(s),p.direct_imports.map(x=>x.module)));
  check("driver.import",eq(imports(dr),[p.subject.module]));
  check("source.declarations",eq([...s.matchAll(/^theorem\s+(\S+)/gm)].map(m=>m[1]),names));
  check("source.audits",eq(audits(s).map(n=>namespace+"."+n),p.ordered_audits));
  check("driver.audits",eq(audits(dr),p.ordered_audits));
  check("driver.example.count",[...dr.matchAll(/^example\b/gm)].length===2);
  check("explicit.binders",s.includes("set_option autoImplicit false")&&dr.includes("set_option autoImplicit false"));
  const ds=names.map(n=>declaration(s,n)),examples=[...dr.matchAll(/^example\b/gm)].map(m=>m.index);
  for(const[i,d]of ds.entries()){
    const next=examples[i+1]??dr.indexOf("\n#print axioms",examples[i]),example=dr.slice(examples[i],next).trim();
    const expected=d.full_header.replace("theorem "+d.name,"example")+" :=\n  "+d.name+" q L threshold ha d u hCluster";
    check("example."+i+".complete.type.and.arguments",example===expected);
    check("declaration."+i+".full.extent",s.slice(d.start,d.end)===d.full_declaration);
    check("declaration."+i+".no.extra.actual.or.rank.premise",!d.full_header.includes("GreatestActual")&&!d.full_header.includes("hLow")&&!d.full_header.includes("rank"));
    check("declaration."+i+".same.original.orbit",d.full_header.includes("(fun j => iterate profileSuccessor j d) u")&&d.full_header.split("(fun j => iterate profileSuccessor j d)").length===3);
  }
  const contracts=[
    ["cluster_source","CandidateAt"],["cluster_source","OrbitCluster"],
    ["reserve_source","original_realizes_step_with_reserve"],
    ["supplier.P196.CarrySwitchOriginalCommonWindow","Realizes"],
    ["supplier.P196.CarrySwitchOriginalCommonWindow","realizes_downward"],
    ["supplier.P196.OriginalArithmeticGuard.FinitePredecessorCoverage","iterate"],
    ["supplier.P196.CarrySwitchCofinalProfile","Downward"]
  ].map(([role,name])=>({role,source:input.roles[role],...declaration(raw(role),name)}));
  for(const [i,c]of contracts.entries())check("contract."+i+".complete.literal",raw(c.role).slice(c.start,c.end)===c.full_declaration);
  const by=new Map(contracts.map(c=>[c.name,c]));
  check("CandidateAt.Realizes.definitionally.identical",by.get("CandidateAt").body===by.get("Realizes").body);
  check("OrbitCluster.exact.cofinal.shared.row",by.get("OrbitCluster").body===" :=\n  ∀ K : Nat, ∃ j n : Nat, K ≤ j ∧ K ≤ n ∧\n    CandidateAt q L threshold (xs j) K n ∧\n    CandidateAt q L threshold u K n");
  check("reserve.public.header",by.get("original_realizes_step_with_reserve").full_header==="theorem original_realizes_step_with_reserve\n    (q : Nat → Nat) (L threshold : Nat)\n    (ha : FoldedDecimal.Admissible L q)\n    (c : Candidate) (K n : Nat) (hK : 0<K)\n    (hReal : Realizes q L threshold c (K+2) n) :\n    Realizes q L threshold (profileSuccessor c) K (n+1)");
  check("Downward.argument.order",by.get("Downward").body===" :=\n  ∀ A B n, A ≤ B → R B n → R A n");
  check("realizes_downward.public.header",by.get("realizes_downward").full_header==="theorem realizes_downward (q : Nat → Nat) (L threshold : Nat)\n    (c : Candidate) : Downward (Realizes q L threshold c)");
  check("iterate.successor.definition",by.get("iterate").full_declaration==="def iterate {α : Type u} (F : α → α) : Nat → α → α\n  | 0, x => x\n  | k + 1, x => F (iterate F k x)");
  const step=ds[0].body;
  check("step.reserve.exact",step.includes("let R : Nat := max K 1+2")&&step.includes("have hOne : 1 ≤ max K 1 := Nat.le_max_right K 1"));
  check("step.target.reserve.bound",step.includes("have hK : K ≤ max K 1 := Nat.le_max_left K 1")&&step.includes("have hKR : K ≤ R := by\n    dsimp only [R]\n    omega"));
  check("step.positive.reserve",step.includes("have hPositive : 0 < max K 1 := by omega"));
  check("step.shared.witness",step.includes("obtain ⟨j,n,hJ,hN,hAtD,hAtU⟩ := hCluster R"));
  check("step.two.definitional.realizations",step.includes("have hD : Realizes q L threshold (iterate profileSuccessor j d)\n      (max K 1+2) n := hAtD")&&step.includes("have hU : Realizes q L threshold u (max K 1+2) n := hAtU"));
  check("step.D.original.row",step.includes("have hDNext := original_realizes_step_with_reserve q L threshold ha\n    (iterate profileSuccessor j d) (max K 1) n hPositive hD"));
  check("step.U.same.original.row",step.includes("have hUNext := original_realizes_step_with_reserve q L threshold ha\n    u (max K 1) n hPositive hU"));
  check("step.j.and.n.advance",step.includes("refine ⟨j+1,n+1,by omega,by omega,?_,?_⟩"));
  check("step.D.downward",step.includes("exact realizes_downward q L threshold\n      (profileSuccessor (iterate profileSuccessor j d))\n      K (max K 1) (n+1) hK hDNext"));
  check("step.U.downward",step.includes("exact realizes_downward q L threshold (profileSuccessor u)\n      K (max K 1) (n+1) hK hUNext"));
  const expectedIterate=" := by\n  intro h\n  induction h with\n  | zero =>\n      exact hCluster\n  | succ h ih =>\n      change OrbitCluster q L threshold\n        (fun j => iterate profileSuccessor j d)\n        (profileSuccessor (iterate profileSuccessor h u))\n      exact orbit_cluster_successor q L threshold ha d\n        (iterate profileSuccessor h u) ih";
  check("finite.iterate.exact.induction",ds[1].body===expectedIterate);
  const clusterPeer=doc("cluster_body_peer");
  check("cluster.existing.body.peer",clusterPeer.status==="BODY_AND_FOUR_FULL_DRIVER_TYPES_REVIEWED_CURRENT_API_PENDING");
  const prior=doc("current_actual59").providers.find(m=>m.module==="P196.CarrySwitchOriginalNondepletingTail");
  check("reserve.provider.exact.source",same(prior.source,input.roles.reserve_source));
  check("reserve.provider.original.qualification",prior.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"&&!!prior.object);
  check("packet.reserve.provider.scope",same(p.direct_imports[1].source,prior.source)&&same(p.direct_imports[1].current_owner,input.roles.current_actual59));
  check("packet.cluster.exact.source",same(p.direct_imports[0].source,input.roles.cluster_source));
  check("packet.no.ContactForward.import",!imports(s).some(n=>n.endsWith("ContactForward"))&&p.coordination.pending_contact_forward_theorem_not_imported===true);
  check("packet.no.native.claim",Object.values(p.execution).every(v=>v===0)&&p.status==="SOURCE_ONLY_NOT_COMPILED");
  return{schema:"P196_ORIGINAL_ORBIT_FORWARD_BODY_CHECKS_V1",status:findings.length?"FINDINGS_RETAINED":"BODY_AND_TWO_FULL_DRIVER_TYPES_REVIEWED_CURRENT_API_PENDING",subject:p.subject,comparison_count:checks.length,findings,checks,declarations:ds,full_contracts:contracts,execution:{Lean:0,native:0,provider:0,driver:0,original_endpoint:0,ref_mutation:0}};
}
