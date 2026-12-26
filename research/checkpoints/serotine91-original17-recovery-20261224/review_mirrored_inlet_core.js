
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function reviewInletFull(input,V){
const checks=[],p=s=>{const b=V.utf8(s);return{bytes:b.length,sha256:V.sha256(b),git_blob:V.gitBlob(b)};};
const ck=(name,ok,detail=null)=>{if(!ok)throw Error(name);checks.push({name,pass:true,detail});};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=(name,s,n,sha,git)=>{let q=p(s);ck(name+" bytes",q.bytes===n);ck(name+" SHA256",q.sha256===sha);if(git)ck(name+" Git",q.git_blob===git);return q;};
const pp=pin("packet",input.source,97431,"83296c6690514d7c204d18af43f1bb8bec0f9d6ddd2f0873d6d60648f67b03eb","3aa7840789aef83472e3552bb3d609948b7a2778");
const packet=JSON.parse(input.source),f=packet.files;
ck("fifteen complete payload files",Object.keys(f).length===15);
for(const[n,r]of Object.entries(f))for(const[k,v]of Object.entries(p(r.content)))ck(n+" "+k,r[k]===v);
const s=f["ElevenFiveFourMirroredInletCore.lean.txt"].content,au=f["ImportedAudit.lean.txt"].content,m=JSON.parse(f["ENDPOINTS.json"].content),c=JSON.parse(f["CONSTRUCTION.json"].content),prv=JSON.parse(f["PROVENANCE.json"].content);
const sp=pin("source",s,10771,"e75ea3bd0b50f4c2b7288a70851c04de2269adb3da4dbb82b805cc64ccdf900b");
const ap=pin("audit",au,3062,"d5af7127971f69d87244b6b61e7132461b33e1b812e33a7168c9456b36b6cdd3");
const mp=pin("metadata",f["ENDPOINTS.json"].content,4209,"9fb8305b376f6ec35c997f0645f314d6c1697ca0069e5b16ed4028ccf86b7794");
const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore",names=["actual_reflected_one_small_inlet","physical_five_four_mirrored_inlet"],matches=(s,r)=>[...s.matchAll(r)].map(x=>x[1]);
ck("sole Foundation import",eq(matches(s,/^import (.+)$/gm),["P196.Foundations.LychrelDigitSums"]));
ck("six declarations",eq(matches(s,/^(?:private )?theorem (\w+)/gm),["back_equation","growth_identity","incoming_e_cases","incoming_a_profile",...names]));
ck("two public endpoints",eq(matches(s,/^theorem (\w+)/gm),names));
ck("exact namespace",s.includes("namespace "+module+"\n")&&s.endsWith("end "+module+"\n"));
ck("metadata endpoints",m.module===module&&eq(m.endpoints,names.map(n=>module+"."+n)));
for(const[k,v]of Object.entries(sp))ck("metadata source "+k,m.source[k]===v);
for(const[k,v]of Object.entries(ap))ck("metadata audit "+k,m.audit[k]===v);
const model=f["context/CorrectedSourceModel.lean.txt"].content,old=f["context/SmallInlet.corrected-private.lean.txt"].content;
const modelPin=pin("model",model,19748,"4295bf4fc29f6aecdeb80516dfabdc2d22ec0c80dac4c520723d8dc43fc55756");
pin("private helper",old,3648,"a4de44aafc36f080fba71d178484b2f87dc2b634bc50588a16bc2a875ec6cb65");
ck("model contains exact private helper",model.split(old).length===2);
const exposed=old.replace("private theorem "+names[0],"theorem "+names[0]);
ck("visibility inverse",exposed.replace("theorem "+names[0],"private theorem "+names[0])===old);
ck("full exposed helper exact",s.slice(s.indexOf("theorem "+names[0]),s.indexOf("theorem "+names[1]))===exposed);
ck("helper proof exact",exposed.split(" := by")[1]===old.split(" := by")[1]);
ck("construction helper strings",c.copied_helper_before===old&&c.copied_helper_after===exposed);
ck("helper provenance",eq(prv.copied_private_helper,p(old))&&eq(prv.exposed_helper,p(exposed)));

const back=f["context/BackEquation.lean.txt"].content,growth=f["context/GrowthIdentity.lean.txt"].content;
ck("back exact model slice",back===model.slice(model.indexOf("private theorem back_equation"),model.indexOf("private theorem "+names[0])));
const q4Pin=pin("Q4 R1",input.q4,23527,"31d8ea7c860e2261379e278481f045069f03a056ccc0aaa65d7a9784b8ac99db","568bdcda9a94bdca35e944cd8f1c0c49d6f6442a");
ck("growth exact source slice",growth===input.q4.slice(input.q4.indexOf("private theorem growth_identity"),input.q4.indexOf("private theorem ordinary_exit_profile")));
ck("growth and back provenance",eq(prv.back_helper,p(back))&&eq(prv.growth_helper,p(growth))&&eq(prv.growth_source,q4Pin));
const priorPin=pin("prior bounded report",input.prior,15477,"088323cc6fc30610a2280a52ab38ab1457418d0e0c5d320d02b10b61f3072b1e","8c4ed33e2ca2524179ceb5939b977d9135328bb9"),prior=JSON.parse(input.prior);
ck("prior97+14",prior.check_count===97&&prior.mathematical_finding_count===14);
ck("prior corrected model",eq(prior.context_pins.CurrentHelperOwner,modelPin));
pin("symbolic packet",f["context/SYMBOLIC_ARGUMENT_PACKET.json"].content,14875,"6bb427f9f9c95b47ca293b5ec010c302291aee141420c2f9659b4c81330b8c2b","f942513db5e3edbdf6c50459b4329699763a5f42");
const opens="open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\n",opts="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
const scalars=f["SCALAR_LEMMAS.lean.txt"].content.trimEnd()+"\n\n",physical=f["PUBLIC_THEOREM.lean.txt"].content.trimEnd()+"\n";
const pre="import P196.Foundations.LychrelDigitSums\n\n/-! Reuse the exact corrected small-inlet proof with public visibility.\nThe incoming endpoint keeps SAME A/E/U rows and both preceding A aliases.\nActual orbit occurrence and finite-exit selection belong to retained-parent consumers. -/\nnamespace "+module+"\n"+opens+opts+"\n";
const prints=names.map(n=>"#print axioms "+module+"."+n+"\n").join("");
ck("independent whole source reconstruction",pre+back+growth+"\n"+scalars+exposed+physical+"\n"+prints+"\nend "+module+"\n"===s);
const heads=names.map(n=>{let i=s.indexOf("theorem "+n);return s.slice(i,s.indexOf(" := by",i));});
ck("both headers exactly constructed",eq(heads,c.public_headers));
const args=["u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack hUpper","a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEPrevious hEPreviousBack hELow hAPrevious hALow hUL hUB hTL hTB hRL hRB"];
const ex=heads.map((h,i)=>h.replace("theorem "+names[i],"example")+" := by\n  exact "+module+"."+names[i]+" "+args[i]+"\n");
ck("independently rendered examples",eq(ex,m.type_examples)&&eq(ex,c.audit_examples));
const ah="import "+module+"\n"+opens+opts+"\n";ck("audit header",m.audit_header===ah);
ck("native audit render",ah+ex.join("\n")+"\n"+prints===au);
ck("canonical audit render",ah+ex.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+prints===au);
ck("example final LFs",ex.every(x=>x.endsWith("\n")&&!x.endsWith("\n\n")));
const norm=x=>x.replace(/\s+/g,"");
function splitAnd(x){let out=[],d=0,start=0;for(let i=0;i<x.length;i++){let c=x[i];if("([{⟨".includes(c))d++;else if(")]}⟩".includes(c))d--;else if(c==="∧"&&d===0){out.push(norm(x.slice(start,i)));start=i+1;}}out.push(norm(x.slice(start)));return out;}
const e0=["u i=9","T i=9","R i=9","Q i=9","carry u (L-(i+1))=1","carry T (L-(i+1))=0","carry R (L-(i+1))=1","carry u (i+1)=0","carry T (i+1)=1","carry R (i+1)=0"];
const e1=["u k=9","T k=9","R k=9","Q k=9","carry u (L-(k+1))=1","carry T (L-(k+1))=0","carry R (L-(k+1))=1","carry u (k+1)=0","carry T (k+1)=1","carry R (k+1)=0","e k=8","carry e k=1","carry e (E-k)=0","carry e (k+1)=0","a k=3+9*carry a (A-k)","carry a (k+1)=carry a (A-k)","carry a (A-k)≤1","carry a k=carry a (A-m)","(a m=5 ∨ a m=14)","carry a (A-m)≤1"];
for(const[i,want]of[[0,e0],[1,e1]]){let got=splitAnd(heads[i].split("let Q := nextColumns R L\n")[1]);ck("field count "+i,got.length===want.length);got.forEach((x,j)=>ck("field "+i+"."+j,x===norm(want[j])));}
const tuple="hUNine,hTNine,hRNine,hQNine,hUBNext,hTBNext,hRBNext,hULNext,hTLNext,hRLNext,hEEight,hELowAt,hEBackZero,hELowZero,hARefinement.1,hARefinement.2.1,hARefinement.2.2,hALowAt,hAPreviousCases,hADelta";
ck("twenty-field exact proof tuple",norm(physical.split("exact ⟨").at(-1).split("⟩")[0])===tuple);

const prem=heads[1].split(" :\n    let k :=")[0];
for(const x of ["(a e u : Nat → Nat)","(ha : Admissible A a)","(he : Admissible E e)","(hu : Admissible L u)","(hRoom : m+1<A)","(hae : ∀ p, p<E → nextColumns a A p=e p)","(heu : ∀ p, p<L → nextColumns e E p=u p)","(hAPrevious : a m=5+9*carry a (A-m))","(hALow : carry a (m+1)=carry a (A-m))"])ck("actual premise "+x,prem.includes(x));
for(const n of ["hUL","hUB","hTL","hTB","hRL","hRB"])ck("actual carry "+n,prem.includes("("+n+" : carry "));
ck("no free carry inputs",!/\((eta|theta|phi|delta|alpha|epsilon)\s*:/.test(prem));
ck("no supplied Q9 premise",!prem.includes("Q"));
for(const[x,n]of[
["have hk0 : 0<k := Nat.zero_lt_succ m","positive k"],["have hkA : k<A := hRoom","A room"],
["have hkE : k<E := by dsimp [k]; omega","E room"],["have hkL : k<L := by dsimp [k]; omega","U room"],
["have hPrevious : k-1=m := Nat.add_sub_cancel m 1","predecessor index"],
["have hUIdentity : u k=output e k+carry e (E-k)","U identity"],["have hUpper : u k≤10","U upper"],
["have hInlet := actual_reflected_one_small_inlet u L k hu hkL","inlet call"],
["have hELowerUpper : e k≤15","E17 exclusion"],
["have hABalance : a k+carry a (A-k)=3+10*carry a (k+1)","A balance"],
["have hALowRecurrence : carry a (k+1)=(a k+carry a (A-m))/10","low recurrence"],
["by_cases hWrap : e=9","E wrap"],["by_cases hWrap : a=9","A wrap"]])ck(n,s.includes(x));
const fp=pin("Foundation",input.foundation,218799,"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","8a865176625283648a8a20dd2411ed77670eb0a2");
ck("Foundation matches prior review",eq(fp,prior.context_pins.Foundation));
const apis={};
for(const n of ["folded_carry_transition","next_column_overflow_interior","column_equation","carry_bounded","output_bounded","folded_emission_no_overflow","admissible_next"]){let hits=[...input.foundation.matchAll(new RegExp("^theorem "+n+"\\b","gm"))];ck("Foundation API "+n,hits.length===1);let i=hits[0].index;apis[n]=input.foundation.slice(i,input.foundation.indexOf(":=",i)).trimEnd();}
ck("symmetry API",apis.folded_carry_transition.includes("(hs : ∀ j, j < L → q j = q (L - 1 - j))"));
ck("positive interior API",apis.next_column_overflow_interior.includes("(hi0 : 0 < i) (hi : i < L)"));
ck("inclusive carry bound",apis.carry_bounded.includes("∀ i, i ≤ L → carry q i ≤ 1"));
ck("unconditional output bound",apis.output_bounded.includes("output q i ≤ 9"));
ck("eight actual carry bound applications",(s.match(/\(Nat.sub_le/g)||[]).length===8);
ck("no global or existential assertion",!s.slice(s.indexOf("private theorem back_equation")).includes("orbit")&&!s.includes("NineRunState")&&!s.includes("∃"));
const code=s.replace(/\/-.*?-\//gs,"").replace(/--[^\n]*/g,"");
for(const t of ["sorry","admit","axiom","unsafe","native_decide","run_tac","elab","elab_rules","macro","macro_rules","Mathlib"])ck("guard "+t,!new RegExp("\\b"+t+"\\b").test(code));
ck("fixed source options",eq(matches(s,/^(set_option .+)$/gm),opts.trimEnd().split("\n")));
ck("source-only provenance",prv.native_runs===0&&prv.accepted_import_rebuilds===0&&prv.assignment_searches===0&&prv.ref_mutations===0&&packet.new_native_runs===0&&packet.new_assignment_searches===0);
const findings=[
"The exposed endpoint removes only the leading private keyword from the corrected small-inlet theorem. Its full type, proof and ten correlated outputs are exact.",
"Back and growth helpers match their held source slices. The sole Foundation import supplies each external API with the required symmetry, terminal and index hypotheses.",
"The small-inlet proof uses actual three nongrowth rows and actual reflected carries. U-back1 and U≤10 leave U9 or10; at10, T≤1 and R≤4 contradict R-back1.",
"At U9 the same emissions force eta1,T9,theta0,R9,phi1,Q9 and next lows(0,1,0). No Q9 premise or replacement carry witness is supplied.",
"The incoming theorem keeps SAME A/E/U, two growing maps, three outgoing nongrowths and six actual inlet cuts. Its explicit k=m+1<A premise supplies the required A room.",
"Consecutive widths yield positive k<A<E<L. Every coefficient bound and growth identity uses its own correct width; reflected carry bounds retain inclusive endpoint cases.",
"E growth with E_m10 and Eback_m1 cancels to U_k=output(E,k)+Eback_k≤10, deriving the input to the reused inlet theorem.",
"U_k9 and actual E recurrences give 9=(E_k+1)%10+(E_k+epsilon)/10. E≤8 gives8, E9 is impossible, and E≥10 gives17. The wrap case is retained.",
"A growth retains delta=Aback_m and A_m=5+9delta. It gives E_k+delta=output(A,k)+5+Aback_k≤15, excluding17 while preserving both previous A5/14 aliases.",
"E_k8 forces current E-back0 and next E-low0; current E-low remains1. All four E fields are returned explicitly.",
"The same A growth and column equation give A_k+Aback_k=3+10*Alow_next, using the same coefficient and actual quotient carries.",
"For A≤8 both carries0 give A3; A9 is impossible; for10≤A≤18 both carries1 give A12. The correlated A=3+9*Aback and Alow_next=Aback formulas follow.",
"The complete20-field result and returned proof tuple agree. Previous A5/14, actual carry correlations and all outgoing fields remain; no global realization is asserted.",
"Both full public headers and explicit application arguments independently regenerate the expanded full2 audit. Native and canonical renderers yield exactly3062 bytes.",
"The full source is independently reconstructed from the exact contexts, scalar declarations and public theorem. All15 frozen files pass complete byte, SHA256 and Git checks.",
"This physical core adds no actual-orbit occurrence, selected exit or periodic closure. An actual retained-parent consumer must separately derive room and keep its chosen t.",
"The prior bounded97+14 report remains separate. No assignment search, inverse query, accepted-proof rebuild or native action was performed.",
"The workspace disconnected during an attempted Python review-program write. That program was not executed and no completed local report is claimed. This report was completed in functions JavaScript from exact immutable source bytes."
];
return{schema:"serotine91-five-four-mirrored-inlet-core-independent-full2-review-v2",status:"PASS_COMPLETE_SOURCE_API_FULL2_SAME_PHYSICAL_ROWS_NO_NATIVE",reviewer:"support_witness_lean",source_author:"direct196_frontier",packet:pp,source:sp,audit:ap,metadata:mp,module,endpoints:m.endpoints,full_type_audits:2,full_headers:heads,full_examples:ex,public_field_counts:[10,20],provenance_model:modelPin,private_visibility_before:p(old),private_visibility_after:p(exposed),foundation:fp,foundation_api_headers:apis,prior_bounded_review:{...priorPin,checks:97,findings:14},check_count:checks.length,checks,finding_count:findings.length,findings,executions:{static_javascript_review:true,source_builder:false,lean:false,native_checker:false,generated_controller:false,assignment_searches:0,inverse_orbit_queries:0,old_compilations:0,old_replays:0,old_native:0,ref_mutations:0},workspace_interruption:{python_review_write_failed:true,python_review_executed:false,local_complete_review_claimed:false,host_reprobes:0,immutable_source_recovery_exact:true},canonical_acceptance_claimed:false,native_success_claimed:false};
}
function runInletReview(input){return reviewInletFull(input,{utf8,sha256,gitBlob});}
