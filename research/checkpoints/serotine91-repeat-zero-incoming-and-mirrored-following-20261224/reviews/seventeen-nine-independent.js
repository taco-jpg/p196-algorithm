
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}


function reviewSeventeenNineIncoming(input,programText){
 const B=x=>typeof x==="string"?x:x.content,J=x=>JSON.stringify(x,null,2)+"\n";
 const P=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const checks=[],C=(v,n)=>{if(!v)throw Error(n);checks.push(n);};
 const E=(a,b,n)=>C(JSON.stringify(a)===JSON.stringify(b),n);
 function pinned(raw,p,n){const got=P(raw);for(const k of ["bytes","sha256","git_blob"])C(got[k]===p[k],n+" "+k);return got;}
 function declaration(raw,name){
  const re=new RegExp("^(?:private )?(?:theorem|def|abbrev) "+name+"\\b","gm"),m=[...raw.matchAll(re)];
  C(m.length===1,"Unique declaration "+name);
  const start=m[0].index,tail=raw.slice(start);
  const next=tail.slice(m[0][0].length).search(/^(?:private )?(?:theorem|def|abbrev) |^end |^#print /m);
  return (next<0?tail:tail.slice(0,m[0][0].length+next)).trimEnd();
 }
 function stripLean(raw,label){
  let out="",depth=0,line=false,str=false;
  for(let i=0;i<raw.length;i++){
   const c=raw[i],n=raw[i+1];
   if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}
   if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i++;}else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}
   if(str){if(c==="\\"){out+="  ";i++;}else if(c==='"'){str=false;out+=" ";}else out+=c==="\n"?"\n":" ";continue;}
   if(c==="-"&&n==="-"){line=true;out+="  ";i++;}else if(c==="/"&&n==="-"){depth=1;out+="  ";i++;}
   else if(c==='"'){str=true;out+=" ";}else out+=c;
  }C(depth===0&&!str,"Closed comments and strings "+label);return out;
 }
 const packetPin=pinned(input.packetRaw,{bytes:58320,sha256:"cb0cfbc87b55efaaff9561f3e7b2f3668737c9d899de8dc68e1c1854e5ebbb4f",git_blob:"f41b957a980bb73f0c5fe7d83cc6920f712d55f0"},"Exact current source packet");
 const foundationPin=pinned(input.foundationRaw,{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"},"Exact accepted Foundation API source");
 const incomingPacketPin=pinned(input.incomingPacketRaw,{bytes:350409,sha256:"7697678d7eb499c342bd945b3479cdd471734befb73d51b0fe93b49aa09836fa",git_blob:"a3d785682db57fa2aa6fd33311d7f2e4b5e90de2"},"Exact existing incoming dependency packet");
 const incomingReviewPin=pinned(input.incomingReviewRaw,{bytes:27739,sha256:"4efb9b57f1a5cf84d1f6668d735992fb91729860a6050f26323cd66070046f75",git_blob:"845dd9e8616efeecf3ba0b68aec35cc82e45fa26"},"Independent incoming source review");
 const packet=JSON.parse(input.packetRaw),incomingPacket=JSON.parse(input.incomingPacketRaw),incomingReview=JSON.parse(input.incomingReviewRaw);
 const module="P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineIncoming";
 const endpoint=module+".physical_seventeen_nine_incoming";
 const dependency="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming";
 for(const [name,record]of Object.entries(packet.files))pinned(B(record),record,"Current packet member "+name);
 E(Object.keys(packet.files),["ElevenFiveFourSeventeenNineIncoming.lean.txt","ImportedAudit.lean.txt","ENDPOINTS.json","AUTHOR_CHECKS.json","AUTHOR_CHECKS.js","AUTHOR_INPUTS.json","SCALAR_EVIDENCE.json","DERIVATION.md"],"Complete eight-file current packet");
 const source=B(packet.files["ElevenFiveFourSeventeenNineIncoming.lean.txt"]),audit=B(packet.files["ImportedAudit.lean.txt"]);
 const meta=JSON.parse(B(packet.files["ENDPOINTS.json"])),author=JSON.parse(B(packet.files["AUTHOR_CHECKS.json"])),ai=JSON.parse(B(packet.files["AUTHOR_INPUTS.json"]));
 const incoming=B(incomingPacket.files["ElevenFiveFourFiveRepeatZeroIncoming.lean.txt"]);
 const sourcePin=pinned(source,{bytes:7919,sha256:"30c362d891da670438fc708c7fea8e72ae7665ecd14d97c9b13e4647e4e106dd",git_blob:"3fd754d98c6262389a422f1c782230fd3023bade"},"Exact new source");
 const auditPin=pinned(audit,{bytes:2023,sha256:"8521a6c0ba0ecea232fd2b6f1b9da56ff25b54161440bdaf821fd8edb2b71610",git_blob:"9e4df316981af883933e2b26ddf07948957b1170"},"Exact complete audit");
 const incomingPin=pinned(incoming,{bytes:16252,sha256:"40a78086405f3f0d80e7c087516952581d2e48245968023e38bbe524c7efab86",git_blob:"3e01f1fd7cb5d71150385b7d5a8d64ba5dfe2c87"},"Exact imported source");
 E(packet.source,sourcePin,"Outer source pin");E(packet.audit,auditPin,"Outer audit pin");
 E(incomingPacket.source,incomingPin,"Imported packet source pin");E(incomingReview.source,incomingPin,"Imported review source pin");
 C(incomingReview.status==="PASS_SOURCE_API_MATH_ONLY_NATIVE_PENDING"&&incomingReview.check_count===112&&incomingReview.mathematical_finding_count===20,"Reuse source review without inferring native acceptance");
 C(ai.incoming_source===incoming,"Author context equals immutable imported source");
 C(packet.module===module&&meta.module===module,"Exact module namespace");
 E(packet.endpoints,[endpoint],"Single public endpoint");E(meta.endpoints,[endpoint],"Metadata endpoint");
 C(packet.dependency.module===dependency&&packet.dependency.packet===incomingPacketPin.git_blob,"Exact declared source dependency");
 E([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[dependency],"One literal source import");
 C(incoming.startsWith("import P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero\n"),"Incoming dependency imports the established RepeatZero module");
 C(packet.audit_header===meta.audit_header,"Same outer audit header");E(packet.type_examples,meta.type_examples,"Same outer full example");
 C(meta.audit_layout==="batched"&&meta.type_examples.length===1,"Exactly one batched full example");E(meta.audit_print_names,[endpoint],"One exact audit print");
 C(audit===meta.audit_header+meta.type_examples.join("\n")+"\n"+meta.audit_print_names.map(n=>"#print axioms "+n+"\n").join(""),"Batched audit renderer exact");
 C(audit===meta.audit_header+meta.type_examples[0]+"\n#print axioms "+endpoint+"\n","Independent full1 audit renderer exact");
 C(meta.audit_header.startsWith("import "+module+"\n"),"Audit imports the new module");
 const publicDecl=declaration(source,"physical_seventeen_nine_incoming"),marker=" := by\n",cut=publicDecl.indexOf(marker);
 C(cut>0,"Explicit complete public type boundary");
 const header=publicDecl.slice(0,cut),proof=publicDecl.slice(cut);
 C(ai.declaration===header,"Author declaration equals complete current header");
 C(ai.proof.trimEnd()===proof,"Author proof equals exact current public proof");
 C(meta.type_examples[0].slice(0,meta.type_examples[0].indexOf(marker))==="example"+header.slice("theorem physical_seventeen_nine_incoming".length),"Every source hypothesis and conclusion copied into audit literally");
 const expectedCall="  exact "+endpoint+" a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom\n    hEPrevious hEPreviousBack hELow hAPrevious hAPreviousBack hABack hALow\n    hUL hUB hTL hTB hRL hRB\n";
 C(meta.type_examples[0].slice(meta.type_examples[0].indexOf(marker)+marker.length)===expectedCall,"Exact complete public application in full1 audit");
 const helperPins={};
 for(const name of ["back_equation","growth_identity"]){
  const a=declaration(source,name),b=declaration(incoming,name);
  C(a===b,"Verbatim inherited helper "+name);helperPins[name]=P(a);
 }
 const small=declaration(source,"incoming_e_small"),narrow=declaration(source,"following_nine_or_fourteen");
 C(ai.new_helpers===small+"\n\n"+narrow+"\n\n","Complete new helper block equals recorded source");
 const importedDecl=declaration(incoming,"actual_reflected_one_zero_following_rows"),importedHeader=importedDecl.slice(0,importedDecl.indexOf(marker));
 const followingRows=declaration(incoming,"FollowingRows");
 const expectedRows="def FollowingRows (x t r q eta theta phi : Nat) : Prop :=\n  (x=9 ∧ t=9 ∧ r=9 ∧ q=0 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨\n  (x=14 ∧ t=9 ∧ r=9 ∧ q=0 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨\n  (x=17 ∧ t=14 ∧ r=9 ∧ q=0 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨\n  (x=17 ∧ t=15 ∧ r=10+theta ∧ q=1+2*theta+phi ∧ eta=1) ∨\n  (x=18 ∧ t=16+eta ∧ r=12+2*eta+theta ∧ q=5+4*eta+2*theta+phi)";
 C(followingRows===expectedRows,"Exact five-row imported predicate including both exceptional U17 rows");
 C(importedHeader.includes("carry u (L-(i+1))≤1 ∧ carry T (L-(i+1))≤1 ∧ carry R (L-(i+1))≤1 ∧\n    FollowingRows"),"Three carry-bound projections precede complete FollowingRows");
 C(proof.includes("u L k hu hkL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB"),"Actual imported theorem receives all six SAME column cuts");
 C((proof.match(/hFollowing\.2\.2\.2/g)||[]).length===2,"Exact FollowingRows projection at both consumers");
 C(narrow.includes("unfold ElevenFiveFourFiveRepeatZeroIncoming.FollowingRows at hRows"),"Narrow helper unfolds the exact imported predicate");
 C(narrow.includes("rcases hRows with h | h | h | h | h <;>\n    rcases hCases with hX | hX <;> omega"),"Narrow helper retains all five original rows and both current cases");

 const expectedImportedHeader="theorem actual_reflected_one_zero_following_rows\n    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)\n    (hU0 : carry u L=0)\n    (hT0 : carry (nextColumns u L) L=0)\n    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)\n    (hULow : carry u i=0) (hUBack : carry u (L-i)=1)\n    (hTLow : carry (nextColumns u L) i=0)\n    (hTBack : carry (nextColumns u L) (L-i)=1)\n    (hRLow : carry (nextColumns (nextColumns u L) L) i=1)\n    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i)=1) :\n    let T := nextColumns u L\n    let R := nextColumns T L\n    let Q := nextColumns R L\n    carry u (L-(i+1))≤1 ∧ carry T (L-(i+1))≤1 ∧ carry R (L-(i+1))≤1 ∧\n    FollowingRows (u i) (T i) (R i) (Q i)\n      (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))";
 C(importedHeader===expectedImportedHeader,"Complete imported theorem signature matches current call and projection");
 for(const fragment of [
 "(a e u : Nat → Nat) (A E L m : Nat)",
 "(ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)",
 "(hAE : E=A+1) (hEL : L=E+1)",
 "(hag : carry a A=1) (heg : carry e E=1)",
 "(hae : ∀ p, p<E → nextColumns a A p=e p)",
 "(heu : ∀ p, p<L → nextColumns e E p=u p)",
 "(hU0 : carry u L=0)",
 "(hT0 : carry (nextColumns u L) L=0)",
 "(hR0 : carry (nextColumns (nextColumns u L) L) L=0)",
 "(hRoom : m+1<A)",
 "(hEPrevious : e m=17) (hEPreviousBack : carry e (E-m)=1)",
 "(hELow : carry e (m+1)=1)",
 "(hAPrevious : a m=9) (hAPreviousBack : carry a (A-m)=1)",
 "(hABack : carry a (A-(m+1))=1) (hALow : carry a (m+1)=0)",
 "(hUL : carry u (m+1)=0) (hUB : carry u (L-(m+1))=1)",
 "(hTL : carry (nextColumns u L) (m+1)=0)",
 "(hTB : carry (nextColumns u L) (L-(m+1))=1)",
 "(hRL : carry (nextColumns (nextColumns u L) L) (m+1)=1)",
 "(hRB : carry (nextColumns (nextColumns u L) L) (L-(m+1))=1)",
 "let k := m+1\n    let T := nextColumns u L\n    let R := nextColumns T L\n    let Q := nextColumns R L",
 "T k=9 ∧ R k=9 ∧ Q k=0",
 "carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1",
 "carry T (k+1)=0 ∧ carry R (k+1)=1",
 "carry e (E-k)=0 ∧ carry e (k+1)=0",
 "carry a (A-k)=1 ∧ carry a (k+1)=1",
 "((u k=9 ∧ e k=1 ∧ a k=11 ∧ carry u (k+1)=0) ∨\n     (u k=14 ∧ e k=6 ∧ a k=16 ∧ carry u (k+1)=1))"
 ])C(header.includes(fragment),"Full public actual-row/type field "+fragment);
 C(!/\b(FollowingRows|hUCases|hECases|hURestricted)\b/.test(header),"Classification is derived internally rather than imposed as a public premise");
 C(!/\b(∃|Exists|choose|choose_spec)\b/.test(header+proof),"No replacement witness or existential row");
 for(const fragment of [
 "have hk0 : 0<k := Nat.zero_lt_succ m",
 "have hkA : k<A := hRoom",
 "have hkE : k<E := by dsimp [k]; omega",
 "have hkL : k<L := by dsimp [k]; omega",
 "have hPrevious : k-1=m := Nat.add_sub_cancel m 1",
 "have hAAt : nextColumns a A k=e k := hae k hkE",
 "have hEAt : nextColumns e E k=u k := heu k hkL",
 "have hABackAt : carry a (A-k)=1 := hABack",
 "have hALowAt : carry a k=0 := hALow",
 "have hELowAt : carry e k=1 := hELow",
 "have hAGrowth := growth_identity a A k ha hag hk0 hkA",
 "rw [hPrevious,hAAt,hAPrevious,hAPreviousBack,hABackAt] at hAGrowth",
 "have hAIdentity : e k=output a k := by omega",
 "have hAOutput : output a k≤9 := output_bounded a k",
 "change e k=(a k+carry a k)%10 at hAIdentity",
 "simpa only [hALowAt,Nat.add_zero] using hAIdentity",
 "have hEGrowth := growth_identity e E k he heg hk0 hkE",
 "rw [hPrevious,hEAt,hEPrevious,hEPreviousBack] at hEGrowth",
 "have hUIdentity : u k=output e k+7+carry e (E-k) := by omega",
 "change u k=(e k+carry e k)%10+7+carry e (E-k) at hUIdentity",
 "rw [hELowAt] at hUIdentity",
 "have hEBack := back_equation e E k he hkE",
 "carry_bounded e E he.2.2.1 (E-(k+1)) (Nat.sub_le E (k+1))",
 "change (e k+carry e k)/10=(e k+1)/10",
 "have hECases := incoming_e_small (e k) (carry e (E-(k+1))) (u k)",
 "(carry e (E-k)) (carry e (k+1))\n    hEUpper hEInner hEBack hELowNext hUIdentity hUCases",
 "(carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1)))",
 "obtain ⟨hT,hR,hQ,hUInner,hTInner,hRInner⟩ := hNarrow",
 "have hTLowAt : carry T k=0 := hTL",
 "have hRLowAt : carry R k=1 := hRL",
 "change (T k+carry T k)/10=0\n    rw [hT,hTLowAt]",
 "change (R k+carry R k)/10=1\n    rw [hR,hRLowAt]",
 "have hABackEquation := back_equation a A k ha hkA",
 "rw [hABackAt] at hABackEquation",
 "carry_bounded a A ha.2.2.1 (A-(k+1)) (Nat.sub_le A (k+1))",
 "have hAUpper : a k≤18 := ha.2.2.1 k hkA",
 "have hALower : 9≤a k := by omega",
 "have hANotNine : a k≠9 := by",
 "rw [hNine] at hAMod\n    rcases hECases with h | h <;> omega",
 "have hADiv : a k/10=1 := by omega",
 "have hMod := Nat.mod_add_div (a k) 10\n  rw [hADiv] at hMod",
 "have hAValue : a k=e k+10 := by omega",
 "change (a k+carry a k)/10=1\n    simpa only [hALowAt,Nat.add_zero] using hADiv",
 "refine ⟨hT,hR,hQ,hUInner,hTInner,hRInner,hTNext,hRNext,?_⟩",
 "rcases hECases with ⟨hU,hE,hBack,hNext⟩ | ⟨hU,hE,hBack,hNext⟩",
 "change (u k+carry u k)/10=0\n      rw [hU,hULowAt]",
 "change (u k+carry u k)/10=1\n      rw [hU,hULowAt]",
 "Or.inl ⟨hU,hE,by omega,hUNext⟩",
 "Or.inr ⟨hU,hE,by omega,hUNext⟩"
 ])C(proof.includes(fragment),"Exact public proof transport "+fragment);
 for(const fragment of [
 "(hHi : e≤9) (hEps : eps≤1)",
 "(hBack : back=(e+eps)/10) (hLow : lowNext=(e+1)/10)",
 "(hU : u=(e+1)%10+7+back)",
 "(hCases : u=9 ∨ u=14 ∨ u=17 ∨ u=18)",
 "(u=9 ∧ e=1 ∧ back=0 ∧ lowNext=0) ∨\n    (u=14 ∧ e=6 ∧ back=0 ∧ lowNext=0)",
 "by_cases hNine : e=9",
 "have hBackBound : back≤1 := by omega",
 "rw [hNine] at hU",
 "rcases hCases with h | h | h | h <;> omega",
 "have hBackZero : back=0 := by omega",
 "have hLowZero : lowNext=0 := by omega",
 "have hMod : (e+1)%10=e+1 := Nat.mod_eq_of_lt (by omega)",
 "rw [hMod,hBackZero] at hU",
 "exact Or.inl ⟨h,by omega,hBackZero,hLowZero⟩",
 "exact Or.inr ⟨h,by omega,hBackZero,hLowZero⟩"
 ])C(small.includes(fragment),"Complete small-E scalar lemma "+fragment);
 for(const fragment of [
 "def Admissible","theorem carry_bounded","theorem output_bounded",
 "theorem folded_carry_transition","theorem next_column_overflow_interior","theorem column_equation"
 ])C(input.foundationRaw.includes(fragment),"Present accepted Foundation API "+fragment);
 const clean=stripLean(source,"source"),auditClean=stripLean(audit,"audit");
 const privateNames=["back_equation","growth_identity","incoming_e_small","following_nine_or_fourteen"];
 E([...clean.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),privateNames,"Four private helper declarations only");
 E([...clean.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),["physical_seventeen_nine_incoming"],"One public declaration only");
 for(const [label,raw]of [["source",clean],["audit",auditClean]]){
  C(!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(raw),"No unchecked proof escape "+label);
  C(!/\b(by_contra|aesop|linarith|nlinarith)\b/.test(raw),"No known unavailable tactic "+label);
  C(!/set_option\s+(?:maxHeartbeats|maxRecDepth)\s+0\b/.test(raw),"No unbounded proof option "+label);
  for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])C(raw.includes(option),"Preserved option "+label+" "+option);
  const stack=[],op={"(":")","[":"]","{":"}","⟨":"⟩"},closing=new Set(Object.values(op));
  let balanced=true;
  for(const c of raw){if(op[c])stack.push(op[c]);else if(closing.has(c)&&stack.pop()!==c){balanced=false;break;}}
  C(balanced&&stack.length===0,"Balanced Lean delimiters "+label);
  E([...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[endpoint],"Only intended axiom audit "+label);
 }
 C(source.endsWith("\n")&&!source.endsWith("\n\n")&&audit.endsWith("\n")&&!audit.endsWith("\n\n"),"Canonical terminal newline source and audit");
 C(source.includes("namespace "+module+"\n")&&source.includes("\nend "+module+"\n"),"Exact matching source namespace");
 C(source.includes("open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\n"),"Required Foundation namespace scope");
 C(packet.native_executions===0&&packet.global_P196_claim===false,"Explicit source-only author scope");
 C(author.status==="PASS_STATIC_ONLY_NOT_LEAN"&&author.check_count===39&&author.checks.length===39&&author.checks.every(x=>x.passed===true),"Preserve author39 as separately attributed static history");
 C(JSON.parse(B(packet.files["SCALAR_EVIDENCE.json"])).status==="SCALAR_CORROBORATION_ONLY_NOT_LEAN_OR_OCCURRENCE","Existing scalar evidence preserves limited scope; no new enumeration");

 const findings=[
 ["Exact conditional scope","The new generic theorem conditions on the actual E17/A9 wrap, the actual current A reflected carry one, and actual U/T/R low001 and reflected111 at k=m+1. It does not assert that these premises occur in an original trajectory."],
 ["Same rows and widths","The original admissible a/e/u functions remain unchanged, with E=A+1 and L=E+1, actual A-to-E and E-to-U next-column equalities, and both growth carries one."],
 ["Room","The explicit premise m+1<A gives k<A. The width equalities give k<E and k<L, while k=m+1 gives k>0. This generic theorem does not claim to derive its public room premise from an earlier whole-parent theorem."],
 ["Predecessor index","Nat.add_sub_cancel m 1 proves k-1=m at the same chosen k. Every previous-column equation uses the original m."],
 ["Copied reflected helper","back_equation is byte-identical to the independently reviewed incoming source and uses the accepted Foundation folded carry transition, with L-1-i normalized to L-(i+1)."],
 ["Copied growth helper","growth_identity is byte-identical to the reviewed incoming source. It combines the actual overflow-interior equation with the actual low-column equation without adding a new row relation."],
 ["Complete following API","The imported actual_reflected_one_zero_following_rows receives the exact current u,L,k, admissibility, interiority, three terminal bits and all six actual cuts. The third right projection after three bounds is exactly FollowingRows."],
 ["Both U17 cases retained","The derived U cover includes 9,14,17,18 and obtains U17 from both distinct original FollowingRows branches. No exceptional original branch is silently omitted."],
 ["Actual A cancellation","At k, previous A9, reflected A at m equal to1 and reflected A at k equal to1 reduce the A growth equation to E_k=output(A,k)."],
 ["E upper bound and A remainder","Output boundedness gives E_k<=9. The actual current A low carry0 gives E_k=A_k mod10, with no independent free carry parameter."],
 ["Actual E cancellation","Previous E17, its reflected carry at m equal to1, and current E low1 reduce actual E growth to U_k=(E_k+1) mod10+7+Eback_k."],
 ["Actual E carry arguments","The scalar helper uses the actual E reflected carry at E-k, actual next low carry at k+1, and actual inner reflected carry at E-(k+1); admissibility bounds the inner value by one."],
 ["E9 boundary","If E_k=9, the remainder is zero and the reflected E carry is at most1, so U_k is7 or8 and contradicts all four derived U alternatives."],
 ["Small-E division values","The remaining range E_k<=8 makes both relevant E divisions zero. The remainder is E_k+1, so U_k=E_k+8."],
 ["Two surviving branches","The four U alternatives then leave exactly U9/E1 or U14/E6. Both retain Eback_k0 and E next-low0; U17 and U18 would exceed E<=8."],
 ["No carry selection","The helper's bounded epsilon is the original actual inner reflected E carry. Neither surviving branch selects or replaces it."],
 ["Narrow following profile","Unfolding all five original FollowingRows alternatives and restricting U to9 or14 yields T_k9, R_k9, Q_k0 and the three actual inner U/T/R carries111."],
 ["Next T and R cuts","The actual current T low0 and R low1 give next T low0 from9/10 and next R low1 from10/10. The proof uses the actual successor recurrence."],
 ["Actual A lower bound","The retained reflected A carry1 equals (A_k+actual A_inner)/10. With the actual inner carry<=1, this forces A_k>=9."],
 ["A9 excluded","At A_k9 the exact remainder equation would give E_k9, contradicting both E1 and E6. This uses the retained actual reflected-A information rather than discarding it."],
 ["A value determined","The admissible A bound18, lower bound9 and exclusion of9 give A_k/10=1. Nat.mod_add_div and E_k=A_k mod10 imply A_k=E_k+10, hence11 or16."],
 ["Next A carry","Because the actual A low at k is0, its next low is A_k/10=1 in both alternatives. Current reflected A at A-k remains1 in the output."],
 ["Distinct next U carries","Actual U low at k is0. U9 therefore gives next U low0, while U14 gives next U low1. Both alternatives survive literally in the conclusion."],
 ["Complete output assembly","The final conjunction returns common T/R/Q values, all three inner U/T/R carries, next T/R cuts, both E cuts, both A cuts, and the complete U/E/A/next-U alternatives at the same k."],
 ["Literal full1 audit","The audit's explicit example is byte-for-byte the complete public type, supplies every hypothesis in the declared order and requests the exact public theorem's axioms. Both independent audit renderers match the full audit bytes."],
 ["Proof and status limits","The source uses only the existing imported APIs and Std-compatible tactics, with the unchanged four-million heartbeat option. Static review finds no blocker, but does not claim Lean elaboration, performance, native acceptance, occurrence or a global recurrence."]
 ].map(([title,detail])=>({title,detail}));
 const report={
 schema:"p196-independent-seventeen-nine-incoming-source-review-v1",
 status:"PASS_INDEPENDENT_SOURCE_API_MATH_FULL1_NATIVE_PENDING",
 reviewer:"/root/verification_route",source_author:"/root",
 packet:packetPin,module,endpoints:[endpoint],source:sourcePin,audit:auditPin,
 dependency:{module:dependency,packet:incomingPacketPin,source:incomingPin,independent_review:incomingReviewPin,
  previous_source_verdict:"PASS112_PLUS20_NATIVE_PENDING",native_acceptance_inferred:false,
  reviewed_public_api:importedHeader,following_rows:followingRows},
 foundation:foundationPin,helper_provenance:helperPins,
 author_check_count_preserved:author.check_count,
 check_count:checks.length,checks,
 mathematical_finding_count:findings.length,mathematical_findings:findings,
 reviewed_public_type:header,full_imported_audit:audit,full_imported_example:meta.type_examples[0],
 correction_requested:false,
 execution:{javascript_text_hash_checks:true,host_calls:0,python_runs:0,native_runs:0,old_native_runs:0,provider_acquisitions:0,ref_changes:0,model_enumerations:0},
 limitations:[
  "The new source remains source-only; no native run or acceptance is claimed.",
  "The imported incoming theorem is bound to its exact independent source review; its acceptance is not inferred from a source packet.",
  "No new assignment enumeration was run. The author's existing scalar evidence remains separately attributed.",
  "The explicit generic room premise must be supplied or derived by any later actual whole-parent attachment."
 ],
 immutable_reproduction_inputs:{packet:packetPin,foundation:foundationPin,incoming_packet:incomingPacketPin,incoming_review:incomingReviewPin},
 validation_program:P(programText)
 };
 return {report,raw:J(report),pin:P(J(report)),source,source_header:header,audit};
}
