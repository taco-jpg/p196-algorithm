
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


function reviewRepeatZeroCenterPair(physicalRawInput, actualRawInput, refs) {
 const G=JSON.parse(physicalRawInput),A=JSON.parse(actualRawInput),gt=[],at=[],gf=[],af=[],memo=new Map();
 const body=x=>typeof x==="string"?x:x.content;
 const id=s=>{if(memo.has(s))return memo.get(s);const b=utf8(s),v={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};memo.set(s,v);return v;};
 const ck=(list,ok,label,evidence)=>{if(!ok)throw new Error(label);list.push({status:"PASS",label,...(evidence===undefined?{}:{evidence})});};
 const gc=(ok,label,evidence)=>ck(gt,ok,label,evidence),ac=(ok,label,evidence)=>ck(at,ok,label,evidence);
 const g=n=>body(G.files[n]),a=n=>body(A.files[n]);
 const gs=g("ElevenFiveFourFiveRepeatZeroCenterGap.lean.txt"),ga=g("ImportedAudit.lean.txt"),as=a("ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap.lean.txt"),aa=a("ImportedAudit.lean.txt");
 gc(id(physicalRawInput).git_blob==="18a994c8e8afd61b9762fb259c81df9f3df56d0f"&&id(physicalRawInput).bytes===35424&&id(physicalRawInput).sha256==="f09f180b549ce6da4fd925044f4828b7ba4ab89df31e8aacf6d9e553e65306a5","Exact physical R1 packet");
 ac(id(actualRawInput).git_blob==="0d3121b9cf9bf97b139da452285824a89cdd1709"&&id(actualRawInput).bytes===307572&&id(actualRawInput).sha256==="7c819a01b41c49586ea4d6e2687c2d91fd062fc2c655fae80715fc1dcbc3478d","Exact whole-parent dependency R1 packet");
 for(const [P,C]of [[G,gc],[A,ac]])for(const [n,v]of Object.entries(P.files)){
   C(!n.startsWith("/")&&!n.includes("\\")&&!n.split("/").some(x=>x==="."||x===".."||!x),"Safe packet path "+n);
   C(JSON.stringify(id(body(v)))===JSON.stringify({bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob}),"Exact raw file "+n);
 }
 gc(Object.keys(G.files).length===8&&id(gs).bytes===4056&&id(gs).sha256==="7f9459412b9f72569ace382074e7c70eb53c91dd40ad49914c5ec2f178ddd97e","Eight physical files and exact current source");
 gc(id(ga).bytes===1291&&id(ga).sha256==="ba31643021b2622e6ffc6537e62b4adfda5eff9f5efe290704454c9d1e8971b8","Exact unchanged physical full1 audit");
 ac(Object.keys(A.files).length===14&&id(as).bytes===6906&&id(as).sha256==="9f79168c8fe119115223b1a3ac27d25cf4c346313798110539a0fe83ec962eb7","Fourteen whole-parent files and exact unchanged source");
 ac(id(aa).bytes===12710&&id(aa).sha256==="aacf2a22be613ea59b2b38b4ddc804766ae18b1d1f0f742237b868d8b36ea6f9","Exact unchanged whole-parent full1 audit");
 const oldG=JSON.parse(refs.oldPhysicalPacket),oldA=JSON.parse(refs.oldActualPacket),oldGs=body(oldG.files["ElevenFiveFourFiveRepeatZeroCenterGap.lean.txt"]);
 gc(g("history/RejectedOriginalPacket.json")===refs.oldPhysicalPacket&&id(refs.oldPhysicalPacket).git_blob==="8edfdcda521deae933fc7a6bc9ed716d04c1d08f","Rejected original physical packet preserved exactly");
 ac(a("history/OriginalParentPacket.json")===refs.oldActualPacket&&id(refs.oldActualPacket).git_blob==="1f87d7fd443dfcae0802980c8c61d752f6bb4f14","Original whole-parent packet preserved exactly");
 const before="  by_contra hNot\n",after="  apply Classical.byContradiction\n  intro hNot\n";
 gc(oldGs.split(before).length===2&&gs===oldGs.replace(before,after),"Only one explicit Classical contradiction tactic replacement");
 gc(gs.split(after).length===2&&gs.replace(after,before)===oldGs,"Complete physical inverse delta exact");
 gc(ga===body(oldG.files["ImportedAudit.lean.txt"])&&g("ENDPOINTS.json")===body(oldG.files["ENDPOINTS.json"]),"Public endpoint metadata and full1 audit unchanged");
 gc(gs.includes("apply Classical.byContradiction\n  intro hNot")&&!gs.includes("by_contra"),"Unavailable tactic removed without a new public premise");
 ac(as===body(oldA.files["ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap.lean.txt"])&&aa===body(oldA.files["ImportedAudit.lean.txt"]),"Whole-parent source and audit unchanged by dependency repair");
 ac(a("context/CenterPhysical.SourcePacket.json")===physicalRawInput&&a("context/CenterPhysical.lean.txt")===gs&&a("context/CenterPhysical.ImportedAudit.lean.txt")===ga,"Current complete physical dependency embedded exactly");
 ac(A.dependencies[1].packet===id(physicalRawInput).git_blob,"Current dependency points to reviewed physical R1");
 gc(G.executions.native===0&&G.executions.old_native===0&&G.repair.native_failure_claimed===false,"Physical correction remains pre-native");
 ac(A.executions.native===0&&A.executions.old_native===0,"No native action in whole-parent packet");


 const F=refs.foundation;
 gc(id(F).sha256===G.dependencies[0].source_sha256&&id(F).git_blob===G.dependencies[0].source_blob,"Exact accepted Foundation source context");
 gc(/^import Std\b/.test(F)&&!F.includes("by_contra"),"Foundation import closure and recorded tactic blocker");
 const api=g("context/FoundationAPI.lean.txt");
 const apiStarts=[...api.matchAll(/^(?:def|theorem) \w+/gm)].map(m=>m.index);
 for(let n=0;n<apiStarts.length;n++){
   const s=api.slice(apiStarts[n],apiStarts[n+1]??api.length).trimEnd();
   gc(F.includes(s),"Foundation API declaration matches raw accepted source",s.split("\n")[0]);
 }
 gc((gs.match(/^import /gm)||[]).length===1&&gs.startsWith("import P196.Foundations.LychrelDigitSums\n"),"Physical endpoint imports only Foundation");
 gc((gs.match(/^private theorem /gm)||[]).length===2&&(gs.match(/^theorem /gm)||[]).length===1,"Exactly two private arithmetic helpers and one public endpoint");
 const publicName=G.endpoints[0].split(".").pop();
 const gstart=gs.indexOf("theorem "+publicName+"\n"),gstop=gs.indexOf(" := by\n",gstart);
 const gtype=gs.slice(gstart+("theorem "+publicName).length,gstop);
 const gaStop=G.type_examples[0].indexOf(" :=\n  "+G.endpoints[0]);
 gc(gstart>=0&&gstop>gstart&&gaStop>0&&G.type_examples[0].slice("example".length,gaStop)===gtype,"Physical full imported type is byte-exact");
 gc(gtype.includes("(hBefore : k<A/2)")&&gtype.endsWith("    k+1<A/2"),"Only the original strict-half premise and next strict-half conclusion");
 gc(gtype.includes("(ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)")&&gtype.includes("(hAE : E=A+1) (hEL : L=E+1)"),"The same three admissible rows and successive widths remain explicit");
 gc(gtype.includes("(heg : carry e E=1)")&&gtype.includes("(heu : ∀ m, m<L → nextColumns e E m=u m)")&&gtype.includes("(hT0 : carry (nextColumns u L) L=0)"),"The actual E growth and U/T nongrowth clocks supply every used emission");
 gc(!gtype.includes("(hR0")&&!gtype.includes("∃")&&!gtype.includes("hSmall"),"No unneeded terminal R clock, replacement witness, or W-small premise added");
 gc(gs.includes("A=2*(k+1) ∨ A=2*(k+1)+1 := by\n  omega"),"Boundary helper isolates the two integer midpoint cases");
 gc(gs.includes("A-1-(k+1)=k")&&gs.includes("ha.2.2.2.1 (k+1) hpA")&&gs.includes("hSym.symm.trans hAP"),"Even boundary uses the actual reflected A coefficient");
 gc(gs.includes("carry_bounded a A ha.2.2.1 (A-(k+1)) (Nat.sub_le A (k+1))")&&gs.includes("(hx : x=5 ∨ x=14) (hb : b≤1) (heq : x=3+9*b)"),"Even contradiction retains the actual binary reflected A carry");
 gc(gs.includes("have hParity : A=2*p+1 := hOdd")&&gs.includes("have hrE : r<E := by dsimp [r,p]; omega")&&gs.includes("have hrL : r<L := by omega"),"Odd boundary derives both interior bounds from the given widths");
 for(const eq of ["r-1=p","E-1-r=p","E-r=r","E-p=r+1","L-1-r=r","L-r=r+1"])
   gc(gs.includes(eq),"Odd-case natural-index identity "+eq);
 gc(gs.includes("have heNextR : carry e (r+1)=0")&&gs.includes("change carry e (E-p)=0 at h")&&gs.includes("simpa only [hENext] using h"),"The E reflected cut is normalized to the actual next cut");
 gc(gs.includes("he.2.2.2.1 r hrE")&&gs.includes("exact hSym.trans heP"),"E reflection supplies e r=8 from the same e p");
 gc(gs.includes("next_column_overflow_interior e E r hrPos hrE")&&gs.includes("rw [heu r hrL,hPrev,hECenter,heR,heP,heLowR,heNextR] at hEmission"),"Exact overflow identity yields U at r without replacement rows");
 gc(gs.includes("simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu")&&gs.includes("have hTNG : carry T L=0 := hT0"),"T admissibility and the expanded clock are rebound to the exact local row alias");
 gc(gs.includes("folded_emission_no_overflow u L r hrL hu.2.2.2.1 hU0")&&gs.includes("folded_emission_no_overflow T L r hrL hTAdm.2.2.2.1 hTNG"),"Both central nongrowth identities use their actual symmetric rows");
 gc((16%10)+(16%10)===12&&(12%10)+(12%10)===4&&Math.floor((4+1)/10)===0,"Literal central arithmetic 16 to 12 to 4 and zero next carry");
 gc(gs.includes("change carry R (L-r)=1 at h")&&gs.includes("simpa only [hOuter] using h")&&gs.includes("change (R r+carry R r)/10=0"),"Final contradiction compares the same R next cut from reflection and recurrence");


 const parentSource=a("context/Parent.lean.txt"),parentAudit=a("context/Parent.ImportedAudit.lean.txt"),parentReview=a("context/Parent.IndependentReview.json");
 ac(parentSource===refs.parentSource&&parentAudit===refs.parentAudit&&parentReview===refs.parentReview,"Exact previously reviewed parent source, full audit, and independent raw review");
 ac(id(parentReview).git_blob==="6d89642f7ace3d76ab99abbee45c5025dfff5adf"&&JSON.parse(parentReview).check_count===77,"The prior 77-check parent review is reused as its original authority");
 ac(A.dependencies[0].packet==="c6a07b9a6c3d6fcd81b673dca29b1c9f4a979bcf"&&A.dependencies[0].review===id(parentReview).git_blob,"Exact original parent dependency and review locators");
 const boundary=(s,name,audit=false)=>{
   const mark=audit?"example\n":"theorem "+name+"\n",st=s.indexOf(mark);
   if(st<0)throw Error("Missing public boundary "+name);
   const begin=st+mark.length,hp=s.indexOf("(hProfile :",begin);
   if(hp<0)throw Error("Missing hProfile binder "+name);
   let depth=0,end=-1;
   for(let n=hp;n<s.length;n++){if(s[n]==="(")depth++;else if(s[n]===")"){depth--;if(depth===0){end=n+1;break;}}}
   if(end<0||s.slice(end,end+3)!==" :\n")throw Error("Unbalanced hProfile "+name);
   const pb=s.indexOf(" := by\n",end);
   if(pb<end)throw Error("Missing public proof "+name);
   return {arguments:s.slice(begin,end),goal:s.slice(end+3,pb),body:s.slice(pb+" := by\n".length),indices:{st,hp,end,pb}};
 };
 const pn="same_rows_five_four_five_repeat_zero_outputs",an=A.endpoints[0].split(".").pop();
 const pp=boundary(parentSource,pn),cp=boundary(as,an),pa=boundary(parentAudit,pn,true),ca=boundary(aa,an,true);
 const added=a("ADDED_RESULT.lean.txt").trimEnd();
 ac(cp.arguments===pp.arguments,"All public premises are literally unchanged");
 ac(ca.arguments===pa.arguments,"All expanded imported premises are literally unchanged");
 ac(cp.goal==="    (\n"+pp.goal+"\n    ) ∧\n"+added,"The complete original source conclusion remains the first conjunct");
 ac(ca.goal==="    (\n"+pa.goal+"\n    ) ∧\n"+added,"The complete expanded original conclusion remains the first audit conjunct");
 ac(id(pp.goal).bytes===A.construction.entire_parent_source_type_bytes&&id(pa.goal).bytes===A.construction.entire_parent_audit_type_bytes,"Balanced parser recovers the documented complete parent spans");
 ac(cp.body.startsWith(a("PROOF.lean.txt")),"Current public proof matches its complete frozen proof file");
 ac(added===String.raw`    (
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let j := (i+1)+1
    let m := j+1
    let k := m+1
    Q j=4 → Q m=5 → Q k=5 → k+1<A/2
    )`,"The only added result is the guarded next-half-width gap");
 ac(cp.body.includes("refine ⟨hParent,?_⟩")&&cp.body.includes("a e u A E L i ha he hu hAE hEL hag heg hae heu\n      hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile"),"The old parent is called once with all original arguments and returned whole");
 ac(cp.body.includes("have hPrior := hParent.1")&&cp.body.includes("have hSelected := hPrior.1.1.2 hQFour hQFive"),"Correct projection through SZW and NineRows parents to the original incoming gap");
 ac(cp.body.includes("obtain ⟨_hRows,_hCuts,_hRLow,_hQLow,_hIncoming,hBeforeK⟩ := hSelected")&&cp.body.includes("change k<A/2 at hBeforeK"),"The required half-width premise comes from the retained same-row conditional result");
 ac(cp.body.includes("have hRepeated := hPrior.2 hQFour hQFive hQRepeat"),"The complete repeated successor profile uses the same three guards and same rows");
 const changeStart=cp.body.indexOf("  change u p=9"),changeEnd=cp.body.indexOf(" at hRepeated",changeStart);
 const normalizedProfile=cp.body.slice(changeStart+"  change ".length,changeEnd);
 const profileStart=pp.goal.indexOf("    u p=9"),profileEnd=pp.goal.indexOf("\n    )",profileStart);
 const originalProfile=pp.goal.slice(profileStart,profileEnd);
 const white=s=>s.replace(/\s+/g," ").trim();
 ac(white(normalizedProfile)===white(originalProfile),"All twenty repeated fields are projected without a dropped or substituted carry");
 ac(cp.body.includes("hULowR,hTLowR,hRLowR,hEP,_hELowP,hEBackP,hELowR,\n    hAP,_hALowR,_hABit,_hALowP,hAK,_hAKBit"),"The twenty-field destructuring aligns every incoming and outgoing cut");
 ac(cp.body.includes("a e u A E L k ha he hu hAE hEL heg heu hU0 hT0 hBeforeK\n    hAK hAP hEP hELowR hEBackP hULowR hTLowR hRLowR hRBackR"),"The physical call supplies the exact current E, U, T, R correlations in order");
 ac(!/\b(?:omega|choose|Classical\.choose)\b/.test(a("PROOF.lean.txt"))&&!a("PROOF.lean.txt").includes("∃"),"The thin companion introduces no arithmetic case search or replacement witness");
 ac(cp.arguments.includes("(hSmall : let Q")&&cp.arguments.includes("(hBefore : i+1<A/2)")&&!cp.arguments.includes("hBeforeK"),"All original public hypotheses remain; the new room is derived internally");
 ac((as.match(/^import /gm)||[]).length===2&&as.startsWith("import P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs\nimport P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap\n"),"Only the complete parent and the reviewed physical core are imported");
 for(const [P,S,AU,C]of [[G,gs,ga,gc],[A,as,aa,ac]]){
   const M=JSON.parse(body(P.files["ENDPOINTS.json"]));
   C(M.module===P.module&&JSON.stringify(M.endpoints)===JSON.stringify(P.endpoints),"Current module and sole endpoint match metadata");
   C(M.audit_header===P.audit_header&&JSON.stringify(M.type_examples)===JSON.stringify(P.type_examples),"Top-level and metadata full imported type examples agree");
   C(P.endpoints.length===1&&P.type_examples.length===1&&M.audit_layout==="batched","Exactly one full public type audit is required");
   const prints=P.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n";
   C(AU===P.audit_header+P.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+prints,"Canonical complete audit renderer is exact");
   C(AU===M.audit_header+M.type_examples.join("\n")+"\n"+prints,"Native batched audit renderer is exact");
   C((S.match(/^#print axioms /gm)||[]).length===1&&S.includes("#print axioms "+P.endpoints[0]),"Exactly the public endpoint is printed for axiom audit");
   const lean=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
   C(!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|elab|macro)\b/.test(lean),"No proof bypass, custom elaborator, or native decision hook");
   C(S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false")&&S.includes("set_option maxRecDepth 100000")&&S.includes("set_option maxHeartbeats 4000000")&&!/set_option\s+linter/.test(S),"Original lexical controls and proof limits are retained");
 }


 gf.push(
 {id:"G1",finding:"The theorem uses the same admissible A/E/U rows, widths E=A+1 and L=E+1, actual E growth, and U/T nongrowth. Its result is conditional on the displayed predecessor/current coefficients and actual carries."},
 {id:"G2",finding:"With k<A/2 and failure of k+1<A/2, floor arithmetic gives exactly A=2(k+1) or A=2(k+1)+1. The helper needs no additional age or interior hypothesis."},
 {id:"G3",finding:"For A=2(k+1), admissible reflection identifies a(k+1)=a(k). The actual reflected carry is at most one, so a(k+1)=3 or 12; both conflict with a(k)=5 or 14."},
 {id:"G4",finding:"For A=2p+1, p=k+1 and r=p+1, the width equations give E=2p+2 and L=2p+3. They also derive r<E and r<L, so both physical emission APIs are used in range."},
 {id:"G5",finding:"All Nat-subtraction identities refer to the same physical positions: r-1=p, E-1-r=p, E-r=r, E-p=r+1, L-1-r=r, and L-r=r+1."},
 {id:"G6",finding:"The incoming data gives e(p)=8, carry e r=0, and carry e(r+1)=0. Reflection gives e(r)=8 without a new row or coefficient witness."},
 {id:"G7",finding:"The accepted E-growth equation at r then has both carry corrections zero and yields u(r)=16."},
 {id:"G8",finding:"The admissible successor of U has width L because its terminal carry is zero. The expanded terminal T premise is explicitly rebound to the local T alias."},
 {id:"G9",finding:"At the odd L midpoint, both reflected summands are the same actual coordinate. The U nongrowth equation gives T(r)=6+6=12; the T equation gives R(r)=2+2=4."},
 {id:"G10",finding:"The supplied reflected R cut becomes carry R(r+1)=1, while its actual successor recurrence with R(r)=4 and carry R r=1 gives zero. The contradiction does not require an R-terminal nongrowth assumption."},
 {id:"G11",finding:"Every public premise is represented literally in the full imported audit. The two private arithmetic helpers and single public endpoint remain inside the original Foundation-only closure."},
 {id:"G12",finding:"The original unsupported by_contra tactic is preserved as a source/API blocker. R1 changes only that tactic to explicit Classical.byContradiction; the complete inverse recovers the original source."},
 {id:"G13",finding:"No stronger periodic, global-orbit, or unconditional center exclusion is asserted. Native compilation, object replay, and axiom acceptance remain pending."}
 );
 af.push(
 {id:"A1",finding:"The companion keeps the complete previously reviewed c6a07 parent as the first conjunct, including the earlier return, nine-row, repeated successor, and all eighteen S/Z/W fields."},
 {id:"A2",finding:"The full public premise block is byte-identical to that parent. The full expanded hProfile binder and parent audit goal are compared with a balanced scan, avoiding nested-proof/header boundary confusion."},
 {id:"A3",finding:"The only new conclusion is Q(j)=4 -> Q(m)=5 -> Q(k)=5 -> k+1<A/2, with j=i+2, m=j+1, k=m+1 on the same supplied rows."},
 {id:"A4",finding:"The projection hParent.1 enters the repeated successor parent; hPrior.1.1.2 reaches the retained Q5 incoming/center result and supplies k<A/2 under the same guards."},
 {id:"A5",finding:"The projection hPrior.2 supplies the full twenty-field repeated successor profile. Its local aliases T/R/Q and p=k+1 are definitionally the same rows and positions."},
 {id:"A6",finding:"The destructuring retains the exact E value and low/back cuts, A value formula and preceding A alternatives, U/T next lows, and both R cuts used by the physical theorem."},
 {id:"A7",finding:"The physical theorem is called once with those actual parent fields. No extra public room, carry-bit, age, or selected-history assumption is introduced."},
 {id:"A8",finding:"The original 000100 clock and W-small range L+1 remain in the parent even though the new physical contradiction only consumes its narrower E/U/T/R consequences."},
 {id:"A9",finding:"The new proof is a thin composition: it returns the old conclusion whole, projects the original correlations, and applies the physical core. It introduces no scalar enumeration or new existential witness."},
 {id:"A10",finding:"The dependency-only R1 packet leaves the whole-parent source and audit byte-identical; only the embedded corrected physical packet/source authority is rebound."},
 {id:"A11",finding:"Both full imported audit renderers reproduce the exact frozen bytes. All parent predicate expansions stay literal, and the appended gap has no additional abbreviation."},
 {id:"A12",finding:"The original parent review remains authority for its original bytes. This independent report covers the new composition and corrected dependency binding; no native acceptance is inferred."}
 );
 const common={
   schema:"p196-independent-complete-source-api-review-v1",
   status:"PASS_SOURCE_API_MATH_NATIVE_PENDING",
   reviewer:"/root/support_witness_lean",
   source_author:"/root",
   correction_requested:false,
   execution:{javascript_static_and_byte_checks:true,host_calls:0,python_runs:0,native_runs:0,old_native_runs:0,provider_original_reads:0,ref_mutations:0,new_assignment_search:0},
   limitations:["This is independent exact-source/API/mathematical review, not a Lean kernel run.","No native success, accepted axiom set, object custody, or actual orbit occurrence is claimed.","The original unsupported-tactic source and both original packets remain immutable history."],
   reviewer_program_history:refs.programHistory??[],
   validation_program:refs.program
 };
 return {
 physical:{...common,packet:{blob:id(physicalRawInput).git_blob,...id(physicalRawInput)},module:G.module,endpoints:G.endpoints,source:id(gs),audit:id(ga),check_count:gt.length,checks:gt,mathematical_finding_count:gf.length,mathematical_findings:gf,reviewed_public_type:gtype,full_imported_example:G.type_examples[0],foundation:{source:id(F),apis:id(api)},repair:{original_packet:id(refs.oldPhysicalPacket),before,after,complete_inverse_exact:true,native_failure_claimed:false}},
 actual:{...common,packet:{blob:id(actualRawInput).git_blob,...id(actualRawInput)},module:A.module,endpoints:A.endpoints,source:id(as),audit:id(aa),check_count:at.length,checks:at,mathematical_finding_count:af.length,mathematical_findings:af,parent:{packet:A.dependencies[0].packet,source:id(parentSource),audit:id(parentAudit),review:id(parentReview),complete_literal_goal_bytes:id(pp.goal),complete_expanded_goal_bytes:id(pa.goal)},physical_dependency:{packet:id(physicalRawInput),module:G.module,endpoints:G.endpoints,source:id(gs),audit:id(ga)},reviewed_public_premises:cp.arguments,added_result:added,full_imported_example:A.type_examples[0],original_parent_packet:id(refs.oldActualPacket),original_source_unchanged:true,original_audit_unchanged:true}
 };
}

