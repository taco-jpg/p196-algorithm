
function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}


function verifyFoldedNumericConsumer(input){
 const checks=[],check=(name,passed,detail)=>{checks.push({name,passed:!!passed,...(detail===undefined?{}:{detail})});if(!passed)throw Error(name);};
 const api=JSON.parse(input.api),journal=JSON.parse(input.creation),source=input.source,audit=input.audit;
 check("Source identity",gitBlob(source)==="283af19b1ba86c026d60653ea7338b9a14a1f2cc");
 check("API identity",gitBlob(input.api)==="3d20dd53862adf97b3a50a28449b82eac4257ec9");
 check("Audit identity",gitBlob(audit)==="ac0ff9e4288840e0c1c0385db6d5170aed0076c5");
 check("Accepted Foundation identity",gitBlob(input.foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2");
 check("Complete creation journal",gitBlob(input.creation)==="43933a2f6ec2054a0f19fc439243eaad2d9e9c44");
 const originals={source,api:input.api,audit};
 for(const row of journal.records){
  check("Complete forward creation "+row.name,row.before===""&&row.after===originals[row.name]&&row.before_git_blob===gitBlob("")&&row.after_git_blob===gitBlob(row.after));
  check("Complete inverse creation "+row.name,originals[row.name]===row.after&&row.before===""&&utf8(row.after).length===row.after_utf8_bytes);
 }
 check("Exactly two public endpoints",api.endpoints.length===2&&(source.match(/^theorem /gm)||[]).length===2);
 check("Only the agreed generic module is imported",(source.match(/^import .+$/gm)||[]).join("\n")==="import "+input.generic_module);
 check("Exact frozen generic dependency identity",gitBlob(input.generic_source)==="f04e9e2f4765d95b7999527cb6730768a964c6d7");
 check("Generic full8 interface agrees modulo whitespace only",input.generic_type.replace(/\s+/g," ").trim()===input.expected_generic_type.replace(/\s+/g," ").trim());
 check("The generic source imports only accepted Foundation",(input.generic_source.match(/^import .+$/gm)||[]).join("\n")==="import P196.Foundations.LychrelDigitSums");
 check("Generic full8 theorem header matches agreed physical interface",input.generic_source.includes(input.generic_type+" := by"));
 const expectedNames=[["n","d","L","hn","hd","hL","h0","h1","h2","h3"],["k","d","L","hk","hd","hL","h0","h1","h2","h3"]];
 for(let i=0;i<2;i++){
  const e=api.endpoints[i],names=[...e.full_type.matchAll(/\(([A-Za-z_]\w*(?:\s+[A-Za-z_]\w*)*)\s*:/g)].flatMap(m=>m[1].split(/\s+/));
  check("Full10 argument names "+i,e.explicit_arguments===10&&JSON.stringify(names)===JSON.stringify(expectedNames[i])&&JSON.stringify(e.argument_names)===JSON.stringify(expectedNames[i]),names);
  check("Complete source type "+i,source.split(e.full_type+" := by").length-1===1);
  check("Complete imported example type "+i,audit.split(e.full_type.replace(/^theorem\s+\w+/,"example")+" := by").length-1===1);
  check("Unspecialized pp.all check "+i,audit.includes("#check @"+e.name));
  check("Full endpoint axioms audit "+i,audit.includes("#print axioms "+e.name)&&source.includes("#print axioms "+e.name.split(".").at(-1)));
 }
 const calls={
  "DecimalDigits.canonical_exists":1,
  "NormalizationBridge.canonical_admissible":1,
  "FoldedDecimal.representation_next":1,
  "DecimalQuantitativeMass.decimalLength_of_canonical":2,
  "ReverseAddInverse.same_width_step_eq_iff_pair_sums":1,
  "DecimalDigits.orbit_positive":1
 };
 for(const [full,count]of Object.entries(calls)){
  check("Accepted public call "+full,source.split(full).length-1===count);
  const row=input.accepted_apis[full.split(".").at(-1)];
  check("Exact accepted API header "+full,!!row&&input.foundation.includes(row.full_header+" := by")&&row.namespace+"."+full.split(".").at(-1)===full);
 }
 check("Same positive numeric input supplies canonical predecessor",source.includes("DecimalDigits.canonical_exists n hn")&&source.includes("let v : Nat → Nat := columnSum a V")&&source.includes("NormalizationBridge.canonical_admissible n a V ha"));
 check("Full genuine finite step transport retained",source.includes("FoldedDecimal.representation_next\n    n a v V ha (fun _ _ => rfl)"));
 check("Target width equality is derived from the SAME canonical value",source.includes("(step n) e (nextWidth v V) he).symm.trans")&&source.includes("(DecimalQuantitativeMass.decimalLength_of_canonical (step n) d L hd)")&&source.includes("rw [hW] at he hrep"));
 check("Canonical pair comparison uses identical step n arguments",source.includes("(step n) (step n) d e L hd he).mp rfl"));
 check("The complete finite SAME target join is explicit",source.includes("have hjoin : ∀ i, i < L → columnSum d L i = nextColumns v V i")&&source.includes("exact (hsame i hi).trans (hrep i hi)"));
 check("Generic scalar obstruction is reused exactly once",source.split("all_clock_ten_fourteen_nine_eighteen_impossible").length-1===1);
 check("All four column substitutions have correct orientation",[0,1,2,3].every(i=>source.includes("((hjoin "+i+" (by omega)).symm.trans h"+i+")")));
 check("All four calls stay inside supplied target width",api.endpoints.every(e=>e.full_type.includes("(hL : 4 ≤ L)"))&&source.includes("v V hv (by omega)"));
 check("Zero orbit time is excluded by the retained caller premise",source.includes("(hk : 1 ≤ k)")&&source.includes("cases k with\n  | zero => omega\n  | succ k =>"));
 check("Actual predecessor positivity is reused",source.includes("DecimalDigits.orbit_positive 196 (by decide) k"));
 check("The actual orbit is rewritten only by its defining recurrence",source.includes("have hd' : Canonical (step (orbit 196 k)) d L")&&source.includes("simpa only [Lychrel196.orbit] using hd"));
 check("Actual endpoint forwards all10 numeric arguments unchanged",source.includes("(orbit 196 k) d L hn hd' hL h0 h1 h2 h3"));
 check("No additional ancestor or width premise",api.endpoints.every(e=>e.argument_names.length===10)&&!api.endpoints.some(e=>/\b(?:ancestor|exists|fit|clock|representation)\b/.test(e.full_type)));
 check("No admitted proof or imported-private elaborator",!/^\s*(?:axiom|opaque)\s/m.test(source)&&!/\b(?:sorry|admit|native_decide|unsafe|by_contra)\b/.test(source)&&!/^elab\b/m.test(source));
 check("No scalar decision or graph enumeration is duplicated",(source.match(/\bdecide\b/g)||[]).length===1&&source.includes("orbit_positive 196 (by decide) k"));
 check("Source status is explicitly native pending",source.includes("SOURCE_ONLY_NATIVE_PENDING")&&api.status==="SOURCE_ONLY_NATIVE_PENDING");
 return {schema:"p196-folded-numeric-consumer-static-verification-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,checks,full_explicit_arguments:[10,10],generic_explicit_arguments:8,exact_creation_pairs:3,source_git_blob:gitBlob(source),api_git_blob:gitBlob(input.api),audit_git_blob:gitBlob(audit),generic_source_git_blob:gitBlob(input.generic_source),foundation_git_blob:gitBlob(input.foundation),limits:{native:0,proof_execution:0,controller:0,provider:0,ref:0,scalar_search:0,graph_census:0}};
}
