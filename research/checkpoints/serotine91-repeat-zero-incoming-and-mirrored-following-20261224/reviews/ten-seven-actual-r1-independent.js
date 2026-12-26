
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}


function reviewOffsetSevenActual(input,programText){
 const B=x=>typeof x==="string"?x:x.content,J=x=>JSON.stringify(x,null,2)+"\n";
 const P=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const checks=[],C=(v,n)=>{if(!v)throw Error(n);checks.push(n);},E=(a,b,n)=>C(JSON.stringify(a)===JSON.stringify(b),n);
 function pinned(raw,p,n){const got=P(raw);for(const k of ["bytes","sha256","git_blob"])C(got[k]===p[k],n+" "+k);return got;}
 const packetPin=pinned(input.packetRaw,{bytes:372163,sha256:"c2a02f169ff2c0eb8cf075252693884d13515ea571f02aa21c3ba7b95d0875be",git_blob:"41029ac9fad5a91dfc0f22b937578e682b6017d3"},"Corrected actual packet");
 const rejectedPin=pinned(input.rejectedRaw,{bytes:180298,sha256:"8e5150af27054093c9cd08aeaa5122ffcb8bc9bf93bf5dd6388127cd7a4b49a9",git_blob:"4210f847ad2766c1fddb832bfd5b08a0a6f67016"},"Original scope-defect packet");
 const parentPin=pinned(input.parentRaw,{bytes:163653,sha256:"c25429d469dfb52dec01fdd8d6e2493fb9be05f2770ff69f6ce2d4b2d321e2d4",git_blob:"12fbb2ddc8216a17988a9d2fb9a0be813fc6facf"},"Complete retained parent");
 const genericPin=pinned(input.genericRaw,{bytes:75646,sha256:"6d821b340a83921e9e899a68bcdef4701373f708d3246272c2cf0c9e34fd16ad",git_blob:"71a454b006f084fc4cac4bca157abcc1d9a8f9fc"},"Generic offset-seven source");
 const genericReviewPin=pinned(input.genericReviewRaw,{bytes:26362,sha256:"217fbf1dfcd7d9d624071badae734eef49b7d09c65aec636ae68300beb5aee81",git_blob:"c8c721fac8f952a803a142a944f5ecf5897d9212"},"Independent generic source review");
 const acceptedSourcePin=pinned(input.acceptedSourceRaw,{bytes:10983,sha256:"a70374f4cdeb3b224a1569ebf39c87d82b6271201f4790b6537e1235cddb38db",git_blob:"a807c9a9a3a98a78ab2a65cb772f3b5a66dcf40c"},"Already accepted RepeatZero public source");
 const packet=JSON.parse(input.packetRaw),rejected=JSON.parse(input.rejectedRaw),parent=JSON.parse(input.parentRaw),
 generic=JSON.parse(input.genericRaw),genericReview=JSON.parse(input.genericReviewRaw);
 for(const [name,record]of Object.entries(packet.files))pinned(B(record),record,"Current packet member "+name);
 const short="ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven";
 const source=B(packet.files[short+".lean.txt"]),oldSource=B(rejected.files[short+".lean.txt"]),audit=B(packet.files["ImportedAudit.lean.txt"]);
 const parentSource=B(parent.files["ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered.lean.txt"]),parentAudit=B(parent.files["ImportedAudit.lean.txt"]);
 const genericSource=B(generic.files["ElevenFiveFourTenSevenIncoming.lean.txt"]);
 const meta=JSON.parse(B(packet.files["ENDPOINTS.json"])),parentMeta=JSON.parse(B(parent.files["ENDPOINTS.json"]));
 const authorInput=JSON.parse(B(packet.files["AUTHOR_INPUTS.json"]));
 pinned(source,packet.source,"Current source");pinned(audit,packet.audit,"Current full audit");
 C(genericReview.status==="PASS_INDEPENDENT_SOURCE_API_MATH_FULL1_NATIVE_PENDING" && genericReview.check_count===374 && genericReview.mathematical_finding_count===24,"Current generic review scope");
 E(genericReview.source,generic.source,"Generic review source binding");E(genericReview.audit,generic.audit,"Generic review audit binding");
 const extra=[...parentSource.matchAll(/^open P196\..+$/gm)].map(x=>x[0]).join("\n")+"\n";
 const anchor="open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\n";
 C(extra.split("\n").filter(Boolean).length===4,"Exactly four existing parent namespace opens");
 C(source===oldSource.replace(anchor,anchor+extra),"Exact sole four-open source repair");
 C(source.replace(anchor+extra,anchor)===oldSource,"Exact inverse source repair");
 C(B(packet.files["history/REJECTED_R0_PACKET.json"])===input.rejectedRaw,"Whole original scope-defect packet preserved");
 E(packet.repair.exact_added_source_text,extra,"Repair metadata exact inserted scope");
 C(packet.repair.kind==="STATIC_SOURCE_NAMESPACE_SCOPE_DEFECT_NO_NATIVE_FAILURE","No invented native failure");
 for(const name of ["ImportedAudit.lean.txt","ENDPOINTS.json","ADDED_RESULT.lean.txt","FULL_ADDED_RESULT.lean.txt","PROOF.lean.txt"])
 C(B(packet.files[name])===B(rejected.files[name]),"Public proof/type artifact unchanged "+name);
 C(authorInput.parent_source===parentSource&&authorInput.parent_audit===parentAudit,"Actual exact parent source/audit context");
 C(authorInput.physical_source===genericSource&&authorInput.physical_audit===B(generic.files["ImportedAudit.lean.txt"]),"Actual exact generic source/audit context");
 C(authorInput.accepted_small_source===input.acceptedSourceRaw,"Actual exact accepted public narrow API context");
 const incoming=B(generic.files["context/RepeatZeroIncoming.lean.txt"]);
 C(authorInput.incoming_source===incoming,"Exact incoming FollowingRows context");
 E(packet.dependencies,{complete_parent:parentPin.git_blob,generic_offset_seven:genericPin.git_blob,accepted_repeat_zero:"59517667f8a62c16aa9486ac7023b0c05c0d1ca0"},"Exact three dependency authorities");
 function declaration(raw,name){
  const m=[...raw.matchAll(new RegExp("^(?:private )?(?:theorem|def|abbrev) "+name+"\\b","gm"))];
  C(m.length===1,"Unique declaration "+name);
  const tail=raw.slice(m[0].index),start=m[0][0].length;
  const next=tail.slice(start).search(/^(?:private )?(?:theorem|def|abbrev) |^end |^#print /m);
  return (next<0?tail:tail.slice(0,start+next)).trimEnd();
 }
 function headerOf(decl){const k=decl.indexOf(" := by\n");C(k>0,"Complete theorem proof delimiter");return decl.slice(0,k);}
 function domainResult(header){
  let d=0;for(let i=0;i<header.length;i++){
   const c=header[i];if("([{".includes(c))d++;else if(")]}".includes(c))d--;else if(c===":"&&d===0)
    return {domain:header.slice(header.indexOf("\n")+1,i).trim(),result:header.slice(i+1).trim()};
  }throw Error("No outer declaration colon");
 }
 function unparen(value){
  let s=value.trim();
  while(s[0]==="("){
   let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")"){d--;if(d===0){end=i;break;}}}
   if(end!==s.length-1)break;s=s.slice(1,-1).trim();
  }return s;
 }
 function conjunction(value){
  const s=unparen(value);let d=0;
  for(let i=0;i<s.length;i++){const c=s[i];if("([{".includes(c))d++;else if(")]}".includes(c))d--;else if(c==="∧"&&d===0)return [unparen(s.slice(0,i)),unparen(s.slice(i+1))];}
  throw Error("No outer conjunction");
 }
 function project(value,path){let x=value;for(const p of path.split("."))x=conjunction(x)[Number(p)-1];return x;}
 const publicName="same_rows_five_four_five_repeat_zero_ten_seven";
 const parentName="same_rows_five_four_five_repeat_zero_filtered";
 const pub=declaration(source,publicName),oldPub=declaration(oldSource,publicName),parentDecl=declaration(parentSource,parentName);
 C(pub===oldPub,"Entire public theorem declaration and proof unchanged by scope repair");
 const header=headerOf(pub),ph=headerOf(parentDecl),aType=domainResult(header),pType=domainResult(ph);
 C(aType.domain===pType.domain,"All original public hypotheses retained literally");
 const parts=conjunction(aType.result),added=B(packet.files["ADDED_RESULT.lean.txt"]);
 C(parts[0]===unparen(pType.result),"Entire original result is the exact first conjunct");
 C(parts[1]===unparen(added),"Exact complete added source result");
 C(B(packet.files["FULL_ADDED_RESULT.lean.txt"])===added,"Added result has no hidden profile predicates");
 const center=project(pType.result,"1.1.2"),repeated=project(pType.result,"1.1.1.1.2"),incomingResult=project(pType.result,"1.2");
 C(center.includes("Q j=4 → Q m=5 → Q k=5 → k+1<A/2"),"Actual center projection 1.1.2");
 C(repeated.includes("u p=9 ∧ T p=9 ∧ R p=9 ∧ Q p=0")&&repeated.includes("carry u (p+1)=0 ∧ carry T (p+1)=0 ∧ carry R (p+1)=1"),"Actual repeated profile projection 1.1.1.1.2");
 C(incomingResult.includes("FollowingRows (u r) (T r) (R r) (Q r)")&&incomingResult.includes("u r=9 ∧ e r=10"),"Actual incoming projection 1.2");


 const proof=B(packet.files["PROOF.lean.txt"]);
 C(pub.endsWith(" := by\n"+proof.trimEnd()),"Exact saved proof is the source proof");
 C(proof.includes("refine ⟨hParent,?_⟩"),"Constructor preserves the complete parent");
 const caller="a e u A E L i ha he hu hAE hEL hag heg hae heu\n      hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile";
 C(proof.includes(parentName+"\n      "+caller),"Literal complete parent theorem application");
 for(const line of [
 "let j := (i+1)+1","let m := j+1","let k := m+1","let p := k+1","let r := p+1","let b := r+1",
 "change Q j=4 → Q m=5 → Q k=5 → u r=9 → _",
 "have hCenter := hParent.1.1.2 hQFour hQFive hQRepeat",
 "have hRepeated := hParent.1.1.1.1.2 hQFour hQFive hQRepeat",
 "have hIncoming := hParent.1.2 hQFour hQFive hQRepeat",
 "obtain ⟨hRows,_hELower,_hEUpper,hALowB,_hABound,hProfiles⟩ := hIncoming",
 "hRows.2.2.2 hURNine",
 "have hULowB : carry u b=0 := by","rw [hURNine,hULowR]",
 "have hTLowB : carry T b=0 := by","rw [hTR,hTLowR]",
 "have hRLowB : carry R b=1 := by","rw [hRR,hRLowR]",
 "have hPPositive : 1≤p := by dsimp [p,k,m,j]; omega",
 "have hRoom : r+1<A := by dsimp [r]; omega",
 "have hEAt : nextColumns e E b=u b := heu b hbL",
 "have hGrowth := growth_identity e E b he heg hb0 hbE",
 "rw [hPrevious,hEAt,hER,hEBackR] at hGrowth",
 "have hUpper : u b≤10 := by omega",
 "u L b hu hbL hU0 hT0 hR0",
 "hULowB hUBackB hTLowB hTBackB hRLowB hRBackB hUpper",
 "a e A E r ha he hAE hag heg hae hRoom",
 "hER hEBackR hELowB hAR hALowB hNextNine",
 "exact ⟨hNarrow,hPhysical⟩"
 ])C(proof.includes(line),"Actual complete transport "+line);
 const repeatedObtain=proof.match(/obtain ⟨([\s\S]*?)⟩ := hRepeated/);
 C(Boolean(repeatedObtain),"Explicit retained repeated-row unpacking");
 E(repeatedObtain[1].replace(/\s/g,"").split(","),
 ["_hUP","_hTP","_hRP","_hQP","_hUBackR","_hTBackR","_hRBackR","hULowR","hTLowR","hRLowR","_hEP","_hELowP","_hEBackP","_hELowR","_hAP","_hALowR","_hABit","_hALowP","_hAK","_hAKBit"],"Exact twenty correlated parent fields");
 const newHelper=declaration(source,"following_u_nine"),rows=declaration(incoming,"FollowingRows");
 C(rows.includes("(x=9 ∧ t=9 ∧ r=9 ∧ q=0 ∧ eta=1 ∧ theta=1 ∧ phi=1)")&&rows.split(" ∨\n").length===5,"Exact five-family incoming API");
 C(newHelper.includes("(hRows : ElevenFiveFourFiveRepeatZeroIncoming.FollowingRows x t r q eta theta phi)")&&newHelper.includes("(hX : x=9)")&&newHelper.includes("t=9 ∧ r=9 ∧ q=0 ∧ eta=1 ∧ theta=1 ∧ phi=1"),"Selected existing row retains all correlated fields");
 C(newHelper.includes("rcases hRows with h | h | h | h | h <;> omega"),"All five actual incoming alternatives handled");
 C(declaration(source,"growth_identity")===declaration(genericSource,"growth_identity"),"Exact reviewed growth helper");
 const narrow=headerOf(declaration(input.acceptedSourceRaw,"actual_reflected_one_zero_following"));
 const narrowResult=domainResult(narrow).result.replace(/^\s*let [TRQ] :=[^\n]*\n/gm,"").replace(/\bi\b/g,"b").trim();
 const compact=s=>s.replace(/\s+/g,"");
 const narrowAdded=added.slice(added.indexOf("u b=9"),added.indexOf("\n    ) ∧\n    (\n6≤e b"));
 C(compact(narrowAdded)===compact(narrowResult),"Exact accepted narrow-point return at SAME b");
 const genericHeader=headerOf(declaration(genericSource,"physical_ten_seven_incoming"));
 const genericResult=domainResult(genericHeader).result.replace(/^\s*let k :=[^\n]*\n/,"").replace(/\bk\b/g,"b").replace(/\bm\b/g,"r").trim();
 const physicalAdded=added.slice(added.indexOf("6≤e b")).trim();
 C(physicalAdded.endsWith(")"),"Physical added component enclosure");
 C(compact(physicalAdded.slice(0,-1))===compact(genericResult),"Exact generic E8/E17 return with only m-to-r and k-to-b transport");
 C(meta.module===packet.module&&meta.module==="P196.Direct196Nongrowth."+short,"Exact actual module");
 E(meta.endpoints,packet.endpoints,"Actual metadata endpoint");
 C(packet.endpoints.length===1&&packet.endpoints[0]===packet.module+"."+publicName,"Exactly one public actual endpoint");
 C(meta.audit_header===packet.audit_header,"Exact actual audit header");
 E(meta.type_examples,packet.type_examples,"Exact actual expanded example");
 C(meta.audit_layout==="batched"&&meta.type_examples.length===1,"Actual full1 batched scope");
 E(meta.audit_print_names,packet.endpoints,"Actual full1 axiom target");
 C(audit===meta.audit_header+meta.type_examples[0]+"\n#print axioms "+packet.endpoints[0]+"\n","Complete actual full1 audit reconstruction");
 C(audit===meta.audit_header+meta.type_examples.join("\n")+"\n"+packet.endpoints.map(n=>"#print axioms "+n+"\n").join(""),"Second complete actual audit renderer");
 const expanded=domainResult(headerOf(meta.type_examples[0])),priorExpanded=domainResult(headerOf(parentMeta.type_examples[0]));
 C(expanded.domain===priorExpanded.domain,"All literal expanded original hypotheses retained");
 const expandedParts=conjunction(expanded.result);
 C(expandedParts[0]===unparen(priorExpanded.result),"Entire expanded parent is the exact first audit conjunct");
 C(expandedParts[1]===unparen(B(packet.files["FULL_ADDED_RESULT.lean.txt"])),"Literal complete new audit conjunct");
 C(!/\b(?:FiveFollowingProfile|FiveNineReturnProfile|FiveFourNextProfile|FollowingRows|NineRows|NineRunState|FourTailPoint)\b/.test(audit),"No hidden named profile in full literal audit");
 E([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),
 ["P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered","P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming"],"Only exact intended parent and physical imports");
 for(const line of extra.trimEnd().split("\n"))C(source.split(line).length-1===1,"Current profile namespace scope "+line);
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){
  C(source.includes("set_option "+option+"\n"),"Source fixed option "+option);
  C(audit.includes("set_option "+option+"\n"),"Audit fixed option "+option);
 }
 for(const [label,text]of [["source",source],["audit",audit]]){
  const clean=text.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  C(!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|by_contra)\b/.test(clean),"No unchecked or unavailable proof escape "+label);
  const stack=[],opens={"(":")","[":"]","{":"}"};let valid=true;
  for(const c of clean){if(opens[c])stack.push(opens[c]);else if([")","]","}"].includes(c)&&stack.pop()!==c)valid=false;}
  C(valid&&stack.length===0,"Balanced delimiters "+label);
 }
 E([...source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[publicName],"One actual public theorem only");
 E([...source.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["growth_identity","following_u_nine"],"Exact private helper inventory");
 C(packet.native_executions===0&&packet.global_P196_claim===false,"No current native or global theorem claim");


 const findings=[
 ["Scope defect resolved","The original4210 source omitted four parent namespace opens while retaining unqualified profile names. R1 adds exactly those four lines; the original packet remains immutable history."],
 ["Public proof unchanged","R1's whole public declaration and proof are byte-identical to4210; its audit and all added-result files are also exact."],
 ["Literal parent hypotheses","The actual theorem has every public hypothesis of the complete12fbb filtered parent, with no additional room or carry premise."],
 ["Whole parent retained","The first source conjunct is the complete parent conclusion, and the first expanded audit conjunct is the complete original literal parent type."],
 ["Same indices","The construction keeps j=i+2, m=j+1, k=m+1, p=k+1, r=p+1 and b=r+1. No existential replacement row or index is chosen."],
 ["Selected conditional branch","Only the new consequent additionally assumes Q_j4,Q_m5,Q_k5 and U_r9. Every other parent branch survives in the first conjunct."],
 ["Center projection","The exact parent conjunction projection1.1.2 returns k+1<A/2, definitionally p<A/2."],
 ["Repeated projection","The exact projection1.1.1.1.2 returns all twenty original repeated-zero fields; its low U/T/R carries at p+1 are001."],
 ["Incoming projection","Projection1.2 returns the actual incoming family at r, including the next-low A equality and all actual reflected carry bounds."],
 ["E10/A7 selection","U_r9 selects the parent's E_r10,E-back_r1,E-next-low1,A_r7+9*A-back_r branch. The U14/U17/U18 branches contradict the selected U value."],
 ["FollowingRows projection","The fourth conjunct of the inner carry-bound group is precisely FollowingRows. The helper handles all five existing alternatives."],
 ["Full U9 row","The selected existing row gives T_r9,R_r9,Q_r0 and the three actual inner reflected U/T/R carries111."],
 ["Next low U carry","The actual recurrence at b=r+1 yields (9+0)/10=0 from U_r9 and the parent's current low0."],
 ["Next low T carry","The same actual recurrence with T_r9 and current low0 gives T-low_b0."],
 ["Next low R carry","The actual recurrence with R_r9 and current low1 gives R-low_b1."],
 ["Derived room","p>=1 and p<floor(A/2) imply A>=2p+2 and p+2<A. Thus b=r+1<A is derived internally, not assumed."],
 ["All actual widths","A<E<L then gives b<E and b<L. The E growth call and the E-to-U agreement each receive the required actual interior proof."],
 ["Incoming upper bound","At b, E growth cancels previous E_r10 against reflected E-back_r1, giving U_b=output(E,b)+E-back_b<=10."],
 ["Exact accepted narrow API","The call uses the accepted RepeatZero theorem at SAME b with low cuts001, reflected cuts111, unchanged nongrowth clocks and the internally derived U upper bound."],
 ["Full narrow return","All ten narrow-result fields are returned: U/T/R_b9,Q_b0, next inner backs111 and next low cuts001."],
 ["Exact generic premise","U_b9 and the actual heu agreement yield nextColumns E E (r+1)=9, precisely the generic theorem premise with m=r."],
 ["Complete offset-seven call","All original generic hypotheses are supplied by the same parent rows and derived room, including A-low_b=A-back_r."],
 ["Both exceptional alternatives","The returned generic conclusion retains E_b8 with A_b1+9*back, or E_b17 with A_b9, A-back_b1, inner A carry1, next A low0, previous A carry0 and A_r7."],
 ["Literal full audit","The full1 audit expands every old named profile and adds the complete new narrow and physical conclusions. No hidden row predicate replaces the original public type."]
 ].map(([title,detail])=>({title,detail}));
 const report={schema:"p196-independent-offset-seven-actual-r1-source-review-v1",
 status:"PASS_INDEPENDENT_RETAINED_PARENT_SOURCE_API_FULL1_NATIVE_PENDING",reviewer:"/root/verification_route",source_author:"/root",
 packet:packetPin,module:packet.module,endpoints:packet.endpoints,source:P(source),audit:P(audit),
 original_scope_defect:{packet:rejectedPin,kind:"MISSING_LOCAL_PROFILE_NAMESPACE_OPENS",native_failure_claimed:false,resolution:packet.repair},
 parent:{packet:parentPin,source:parent.source,audit:parent.audit,unchanged_complete_domain:true,unchanged_complete_first_conjunct:true},
 generic:{packet:genericPin,source:generic.source,audit:generic.audit,independent_review:genericReviewPin},
 accepted_narrow_dependency:{source:acceptedSourcePin,approval_blob:"59517667f8a62c16aa9486ac7023b0c05c0d1ca0",endpoint:"P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero.actual_reflected_one_zero_following",source_only_api_reuse:true,old_native_runs:0},
 helper_provenance:{growth_identity:{source_packet:genericPin,exact_declaration:P(declaration(source,"growth_identity"))},
 FollowingRows:{source:genericReview.helper_provenance.source,exact_declaration:P(rows)}},
 conjunction_projections:{"1.1.2":{role:"center",text:center},"1.1.1.1.2":{role:"complete repeated-zero profile",text:repeated},"1.2":{role:"actual incoming classification",text:incomingResult}},
 check_count:checks.length,checks,mathematical_finding_count:findings.length,mathematical_findings:findings,
 reviewed_public_type:header,full_imported_audit:audit,full_imported_example:meta.type_examples[0],
 correction_requested:false,validation_program:P(programText),
 independence:{new_source_author:"/root",new_consumer_reviewer:"/root/verification_route",
 disclosure:"The reviewer authored the earlier upstream Q-column filter. This verdict independently reviews Root's new offset-seven consumer and exact retention of the already separately reviewed parent; it does not claim a new independent review of the reviewer's old filter."},
 execution:{javascript_text_hash_checks:true,host_calls:0,python_runs:0,native_runs:0,old_native_runs:0,provider_acquisitions:0,ref_changes:0,model_enumerations:0},
 limitations:["Static source/API and mathematical review does not assert Lean elaboration or native acceptance.",
 "The omitted namespace scope was found by direct source inspection, not a native compile failure.",
 "Only the exact retained-parent transport and new consumer are approved here. Earlier dependency source and native statuses remain separate.",
 "No global recurrence, original196 occurrence or complete-word realization is asserted."]};
 return {report,raw:J(report),pin:P(J(report)),source,header,audit};
}
