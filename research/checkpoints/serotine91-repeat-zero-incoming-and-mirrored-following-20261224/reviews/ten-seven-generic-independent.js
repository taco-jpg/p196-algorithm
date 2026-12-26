
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}


function reviewOffsetSevenGeneric(input,programText){
 const B=x=>typeof x==="string"?x:x.content,J=x=>JSON.stringify(x,null,2)+"\n";
 const P=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const checks=[],C=(v,n)=>{if(!v)throw Error(n);checks.push(n);};
 const E=(a,b,n)=>C(JSON.stringify(a)===JSON.stringify(b),n);
 function pinned(raw,p,n){const got=P(raw);for(const k of ["bytes","sha256","git_blob"])C(got[k]===p[k],n+" "+k);return got;}
 const packetPin=pinned(input.packetRaw,{bytes:75646,sha256:"6d821b340a83921e9e899a68bcdef4701373f708d3246272c2cf0c9e34fd16ad",git_blob:"71a454b006f084fc4cac4bca157abcc1d9a8f9fc"},"Exact generic packet");
 const foundationPin=pinned(input.foundationRaw,{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"},"Exact accepted Foundation API source");
 const oldReviewPin=pinned(input.incomingReviewRaw,{bytes:27739,sha256:"4efb9b57f1a5cf84d1f6668d735992fb91729860a6050f26323cd66070046f75",git_blob:"845dd9e8616efeecf3ba0b68aec35cc82e45fa26"},"Existing incoming source review");
 const packet=JSON.parse(input.packetRaw),oldReview=JSON.parse(input.incomingReviewRaw);
 for(const [name,record]of Object.entries(packet.files))pinned(B(record),record,"Packet member "+name);
 const source=B(packet.files["ElevenFiveFourTenSevenIncoming.lean.txt"]),audit=B(packet.files["ImportedAudit.lean.txt"]);
 const meta=JSON.parse(B(packet.files["ENDPOINTS.json"])),authorInput=JSON.parse(B(packet.files["AUTHOR_INPUTS.json"]));
 const context=B(packet.files["context/RepeatZeroIncoming.lean.txt"]);
 pinned(source,packet.source,"Source outer pin");pinned(audit,packet.audit,"Audit outer pin");
 pinned(context,oldReview.source,"Three helper provenance source");
 C(oldReview.status==="PASS_SOURCE_API_MATH_ONLY_NATIVE_PENDING"&&oldReview.check_count===112&&oldReview.mathematical_finding_count===20,"Existing independent incoming source scope");
 C(context===authorInput.incoming_source,"Author context is exact reviewed source");
 E(packet.endpoints,["P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming.physical_ten_seven_incoming"],"Exact public endpoint");
 E(meta.endpoints,packet.endpoints,"Metadata endpoint");
 C(packet.module==="P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming"&&meta.module===packet.module,"Exact module namespace");
 C(meta.audit_header===packet.audit_header,"Exact top-level audit header");
 E(meta.type_examples,packet.type_examples,"Exact top-level full example");
 C(meta.audit_layout==="batched"&&meta.type_examples.length===1,"Exactly one complete batched example");
 E(meta.audit_print_names,packet.endpoints,"Exact audit print names");
 C(audit===meta.audit_header+meta.type_examples.join("\n")+"\n"+packet.endpoints.map(n=>"#print axioms "+n+"\n").join(""),"Canonical batched audit reconstruction");
 C(audit===meta.audit_header+meta.type_examples[0]+"\n#print axioms "+packet.endpoints[0]+"\n","Independent full1 audit renderer");
 function declaration(raw,name){
  const re=new RegExp("^(?:private )?(?:theorem|def|abbrev) "+name+"\\b","gm"),m=[...raw.matchAll(re)];
  C(m.length===1,"Unique declaration "+name);
  const start=m[0].index,tail=raw.slice(start);
  const next=tail.slice(m[0][0].length).search(/^(?:private )?(?:theorem|def|abbrev) |^end |^#print /m);
  return (next<0?tail:tail.slice(0,m[0][0].length+next)).trimEnd();
 }
 const helperPins={};
 for(const name of ["back_equation","growth_identity","incoming_a_affine"]){
  const current=declaration(source,name),prior=declaration(context,name);
  C(current===prior,"Exact copied helper "+name);helperPins[name]=P(current);
 }
 const pub=declaration(source,"physical_ten_seven_incoming");
 const split=pub.indexOf(" := by\n");C(split>0,"Public declaration proof delimiter");
 const header=pub.slice(0,split),proof=pub.slice(split+" := by\n".length);
 C(header===authorInput.declaration,"Full source declaration construction");
 const ex=meta.type_examples[0],exSplit=ex.indexOf(" := by\n");
 C(exSplit>0&&ex.slice(0,exSplit)==="example"+header.slice("theorem physical_ten_seven_incoming".length),"Full literal source and audit type equality");
 C(ex.slice(exSplit).includes("exact "+packet.endpoints[0]+" a e A E m ha he hAE hag heg hae hRoom hEPrevious hEPreviousBack hELow hAPrevious hALow hUNine"),"Full imported theorem application preserves all binders");
 E([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"],"Foundation-only literal import");
 E([...input.foundationRaw.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["Std"],"Foundation exact Std closure");
 C(source.includes("namespace "+packet.module+"\n")&&source.includes("end "+packet.module+"\n"),"Exact namespace enclosure");
 C(source.trimEnd().endsWith("#print axioms "+packet.endpoints[0]),"Exact source axiom request");
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){
  C(source.includes("set_option "+option+"\n"),"Source option "+option);
  C(audit.includes("set_option "+option+"\n"),"Audit option "+option);
 }
 for(const name of ["carry_bounded","output_bounded","column_equation","folded_carry_transition","next_column_overflow_interior"])
 C(new RegExp("^theorem "+name+"\\b","m").test(input.foundationRaw),"Foundation public API "+name);
 C(input.foundationRaw.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i))"),"Admissible bound and symmetry field projections");
 C(input.foundationRaw.includes("| i + 1 => (q i + carry q i) / 10"),"Actual low carry successor definition");
 C(input.foundationRaw.includes("def output (q : Nat → Nat) (i : Nat) : Nat :=\n  (q i + carry q i) % 10"),"Actual output remainder definition");
 C(input.foundationRaw.includes("nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) =\n      q i + q (i - 1) + carry q i + carry q (L - i)"),"Actual overflow interior identity");


 const proofLines=[
 "have hk0 : 0<k := Nat.zero_lt_succ m",
 "have hkA : k<A := hRoom",
 "have hkE : k<E := by dsimp [k]; omega",
 "have hPrevious : k-1=m := Nat.add_sub_cancel m 1",
 "have hAAt : nextColumns a A k=e k := hae k hkE",
 "have hEAt : nextColumns e E k=9 := hUNine",
 "rw [hPrevious,hAAt,hAPrevious] at hAGrowth",
 "e k+carry a (A-m)=output a k+7+carry a (A-k)",
 "have hELower : 6≤e k := by omega",
 "have hEUpper : e k≤17 := by omega",
 "rw [hPrevious,hEAt,hEPrevious,hEPreviousBack] at hEGrowth",
 "have hUIdentity : output e k+carry e (E-k)=9 := by omega",
 "have hELowAt : carry e k=1 := hELow",
 "change (e k+carry e k)%10+carry e (E-k)=9 at hUIdentity",
 "have hEBack := back_equation e E k he hkE",
 "(E-(k+1)) (Nat.sub_le E (k+1))",
 "carry e (k+1)=(e k+1)/10",
 "have hALowAt : carry a k=carry a (A-m) := hALow",
 "e k+10*carry a (k+1)=a k+7+carry a (A-k)",
 "have hABack := back_equation a A k ha hkA",
 "(A-(k+1)) (Nat.sub_le A (k+1))",
 "carry a (k+1)=(a k+carry a (A-m))/10",
 "have hBalance : a k+carry a (A-k)=1+10*carry a (k+1) := by omega",
 "have hBalance : a k+carry a (A-k)=10+10*carry a (k+1) := by omega",
 "exact Or.inl ⟨hE,hBack,hNext,hA.1,hA.2.1,hA.2.2⟩",
 "obtain ⟨hANine,hABackOne,hAInnerOne,hANextZero,hADeltaZero⟩ := hA",
 "hANextZero,hADeltaZero,by omega,by omega⟩"
 ];
 for(const line of proofLines)C(proof.includes(line),"Actual proof transport "+line);
 const eCase=declaration(source,"incoming_e_eight_or_seventeen");
 for(const fragment of ["(hHi : e≤17) (hEps : eps≤1)","(hBack : back=(e+eps)/10) (hLow : lowNext=(e+1)/10)",
 "(hBalance : (e+1)%10+back=9)","by_cases hSmall : e≤8","by_cases hNine : e=9",
 "have hBackBound : back≤1 := by omega","have hBackOne : back=1 := by omega",
 "have hLowOne : lowNext=1 := by omega","have hMod := Nat.mod_add_div (e+1) 10"])
 C(eCase.includes(fragment),"Complete E case partition "+fragment);
 const wrap=declaration(source,"incoming_a_ten_wrap");
 for(const fragment of ["(ha : a≤18) (hDelta : delta≤1) (hAlpha : alpha≤1)",
 "(hBalance : a+back=10+10*lowNext)","a=9 ∧ back=1 ∧ alpha=1 ∧ lowNext=0 ∧ delta=0",
 "by_cases hSmall : a≤8","by_cases hNine : a=9",
 "have hBackAlpha : back=alpha := by omega","have hLowDelta : lowNext=delta := by omega",
 "have hBackOne : back=1 := by omega","have hLowOne : lowNext=1 := by omega"])
 C(wrap.includes(fragment),"Complete exceptional A wrap "+fragment);
 for(const fragment of [
 "hRoom : m+1<A","hAPrevious : a m=7+9*carry a (A-m)",
 "hALow : carry a (m+1)=carry a (A-m)","hUNine : nextColumns e E (m+1)=9",
 "6≤e k ∧ e k≤17","e k=8 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0",
 "a k=1+9*carry a (A-k)","carry a (k+1)=carry a (A-k) ∧ carry a (A-k)≤1",
 "e k=17 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1",
 "a k=9 ∧ carry a (A-k)=1 ∧ carry a (A-(k+1))=1",
 "carry a (k+1)=0 ∧ carry a (A-m)=0 ∧ carry a k=0 ∧ a m=7"])
 C(header.includes(fragment),"Full public correlated field "+fragment);
 function stripLean(raw){
  let out="",depth=0,line=false,str=false;
  for(let i=0;i<raw.length;i++){
   const c=raw[i],n=raw[i+1];
   if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}
   if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i++;}else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}
   if(str){if(c==="\\"){out+="  ";i++;}else if(c==='"'){str=false;out+=" ";}else out+=c==="\n"?"\n":" ";continue;}
   if(c==="-"&&n==="-"){line=true;out+="  ";i++;}else if(c==="/"&&n==="-"){depth=1;out+="  ";i++;}
   else if(c==='"'){str=true;out+=" ";}else out+=c;
  }C(depth===0&&!str,"Closed Lean comments and strings");return out;
 }
 const clean=stripLean(source),auditClean=stripLean(audit);
 for(const [label,raw]of [["source",clean],["audit",auditClean]]){
  C(!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(raw),"No unchecked escape "+label);
  C(!/\bby_contra\b/.test(raw),"No unavailable by_contra tactic "+label);
  const stack=[],op={"(":")","[":"]","{":"}"};
  for(const c of raw){if(op[c])stack.push(op[c]);else if([")","]","}"].includes(c))C(stack.pop()===c,"Balanced delimiter "+label);}
  C(stack.length===0,"All delimiters close "+label);
 }
 E([...clean.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),["physical_ten_seven_incoming"],"One public theorem only");
 E([...clean.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["back_equation","growth_identity","incoming_a_affine","incoming_e_eight_or_seventeen","incoming_a_ten_wrap"],"Exact private helper inventory");
 C(packet.executions.native===0&&packet.executions.old_native===0&&packet.executions.original_provider===0,"Author explicit no native or provider execution");
 C(packet.scope.global_P196_claim===false&&packet.scope.original196_occurrence===false&&packet.scope.recurrence_claim===false,"Finite conditional scope only");
 E(packet.scope.retained_e_branches,[8,17],"Both E branches retained");
 const findings=[
 ["Same physical rows","The theorem uses the original admissible a/e functions, E=A+1, both actual growth carries and the exact a-to-e relation."],
 ["Room and index","k is definitionally m+1. The existing m+1<A premise proves k<A and k<E; no replacement witness is selected."],
 ["Admissible projections","The Foundation definition supports ha.2.2.1 for the actual 18 bound and ha.2.2.2.1 for reflection symmetry."],
 ["Reflected recurrence","The copied back_equation is the Foundation folded carry transition with L-1-i normalized to L-(i+1)."],
 ["Growth API","The copied growth_identity cancels the low-column equation from next_column_overflow_interior at an actual interior index."],
 ["Previous A carry","delta=carry a(A-m) is an actual carry bounded by one, with carry a k equal to delta by the public premise."],
 ["Offset-seven equation","Substituting a m=7+9*delta into actual A growth gives e k+delta=output a k+7+carry a(A-k)."],
 ["E bounds","An output in 0..9 and both actual carry bits give the complete bound 6<=e k<=17."],
 ["E growth cancellation","The actual E previous value10 and previous reflected carry1 reduce nextColumns e E k=9 to output e k+carry e(E-k)=9."],
 ["Remainder equation","The actual low carry at k is1, giving (e k+1)%10+carry e(E-k)=9."],
 ["Actual E transitions","The two scalar carry variables are instantiated by the reflected E carry and next low E carry; the inner reflected value is an actual bounded carry."],
 ["Small E branch","For e<=8, both relevant divisions are zero and the remainder equation forces e=8."],
 ["E9 exclusion","At e=9, the remainder is zero and the reflected carry is at most1, so the required sum9 is impossible."],
 ["Large E branch","For10<=e<=17, both relevant carries equal1; Nat.mod_add_div then forces e=17."],
 ["A balance","Combining the actual A column equation with the offset-seven growth equation yields e k+10*A_next=a k+7+A_back."],
 ["E8 affine branch","At E8 this is a+A_back=1+10*A_next. The copied affine helper gives a=1+9*A_back."],
 ["Affine carry correlation","The E8 branch preserves equality of A next-low and actual reflected carry, with that carry bounded by one."],
 ["E17 wrap balance","At E17 the A balance is a+A_back=10+10*A_next, retaining the exceptional decimal wrap."],
 ["Small A impossibility","a<=8 gives both division carries0 and contradicts a=10."],
 ["A9 exceptional row","a=9 makes reflected carry alpha and next-low carry delta; the balance forces alpha1, delta0, A_back1 and A_next0."],
 ["Large A impossibility","10<=a<=18 gives both carries1, requiring a=19 and contradicting the actual admissible bound."],
 ["Previous A value","The exceptional delta0 gives current low carry0 and the original previous A value7, both returned explicitly."],
 ["No free carry replacement","Every helper argument is a concrete carry of the original rows at the stated width/index; the E inner carry is not artificially selected."],
 ["Exact complete audit","The literal full1 example includes every original premise, both E alternatives and all correlated A/E fields, followed by the one exact axiom-print request."]
 ].map(([title,detail])=>({title,detail}));
 const report={schema:"p196-independent-offset-seven-generic-source-review-v1",
 status:"PASS_INDEPENDENT_SOURCE_API_MATH_FULL1_NATIVE_PENDING",reviewer:"/root/verification_route",source_author:"/root",
 packet:packetPin,module:packet.module,endpoints:packet.endpoints,source:P(source),audit:P(audit),
 foundation:foundationPin,helper_provenance:{source:oldReview.source,independent_review:oldReviewPin,helpers:helperPins},
 check_count:checks.length,checks,mathematical_finding_count:findings.length,mathematical_findings:findings,
 reviewed_public_type:header,full_imported_audit:audit,full_imported_example:meta.type_examples[0],
 correction_requested:false,dependencies_status:"Foundation already accepted; this new theorem remains source-only.",
 execution:{javascript_text_hash_checks:true,host_calls:0,python_runs:0,native_runs:0,old_native_runs:0,provider_acquisitions:0,ref_changes:0,model_enumerations:0},
 limitations:["Static source/API and mathematical review does not assert Lean elaboration, resource performance or native acceptance.","No occurrence, global recurrence or complete-word realization is claimed.","The existing scalar evidence file is preserved; this review did not run another assignment enumeration."],
 validation_program:P(programText)};
 return {report,raw:J(report),pin:P(J(report)),source,source_header:header,audit};
}
