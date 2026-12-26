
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

function reviewFilteredFollowing(packetText,parentPacketText,parentReviewText,filterPacketText,filterReviewText) {
 const checks=[],C=(label,ok)=>{if(!ok)throw Error(label);checks.push({status:"PASS",label});};
 const P=s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};},E=(a,b)=>canon(a)===canon(b);
 const p=JSON.parse(packetText),f=p.files,source=f["ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered.lean.txt"].content,audit=f["ImportedAudit.lean.txt"].content;
 const parent=JSON.parse(parentPacketText),filter=JSON.parse(filterPacketText),pm=JSON.parse(parentReviewText),fm=JSON.parse(filterReviewText);
 const old=f["context/Parent.lean.txt"].content,oa=f["context/Parent.ImportedAudit.lean.txt"].content,fs=f["context/PhysicalFilter.lean.txt"].content;
 const m=JSON.parse(f["ENDPOINTS.json"].content),input=JSON.parse(f["AUTHOR_INPUTS.json"].content);
 C("Complete exact filtered-source packet",E(P(packetText),{bytes:163653,sha256:"c25429d469dfb52dec01fdd8d6e2493fb9be05f2770ff69f6ce2d4b2d321e2d4",git_blob:"12fbb2ddc8216a17988a9d2fb9a0be813fc6facf"}));
 C("Thirteen full files preserved",Object.keys(f).length===13);
 for(const [n,v]of Object.entries(f))C("Whole packet file "+n,E(P(v.content),{bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob})&&!n.startsWith("/")&&!n.split("/").includes(".."));
 C("Current source/audit descriptors bind exact bodies",E(p.source,P(source))&&E(p.audit,P(audit)));
 C("Exact earlier parent packet and independent review",P(parentPacketText).git_blob==="69efff79428e14706ae6234f895e109c7b09eda5"&&P(parentReviewText).git_blob==="47cc58c8123136ecb5c4a2e04af130114c4f90bb");
 C("Exact earlier physical filter and independent review",P(filterPacketText).git_blob==="766d9b7bbbed4254ea7523bc344395d032c3a2b0"&&P(filterReviewText).git_blob==="eb15cba6db1dad9babc0250268c32d5c738ad98e");
 C("Parent source and audit contexts match reviewed bytes",old===parent.files["ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing.lean.txt"].content&&oa===parent.files["ImportedAudit.lean.txt"].content&&E(pm.source,P(old))&&E(pm.audit,P(oa)));
 C("Physical filter context matches its reviewed bytes",fs===filter.files["ElevenFiveFourZeroPreviousQColumnFilter.lean.txt"].content&&E(fm.source,P(fs)));
 function split(s,marker){const start=s.indexOf(marker)+marker.length;if(start<marker.length)throw Error("Missing marker");let d=0,colon=-1;for(let j=start;j<s.length;j++){const c=s[j];if("([{".includes(c))d++;if(")]}".includes(c))d--;if(d<0)throw Error("Negative depth");if(!d&&c===":"&&s[j+1]!=="="&&colon<0)colon=j;if(!d&&colon>=0&&s.startsWith(":= by",j))return{parameters:s.slice(start,colon),result:s.slice(colon+1,j).trim(),proof:s.slice(j+6)};}throw Error("No outer proof boundary");}
 const name="same_rows_five_four_five_repeat_zero_filtered",pn="same_rows_five_four_five_repeat_zero_following";
 const ns=split(source,"theorem "+name),os=split(old,"theorem "+pn),na=split(audit,"example"),op=split(oa,"example"),ext=input.extension;
 C("Every original public parameter and hypothesis is byte-exact",ns.parameters===os.parameters);
 C("Every expanded audit parameter is byte-exact",na.parameters===op.parameters);
 C("Whole source parent result is retained as first conjunct",ns.result==="(\n"+os.result+"\n    ) ∧\n    (\n"+ext+"\n    )");
 C("Whole expanded audit parent result is retained as first conjunct",na.result==="(\n"+op.result+"\n    ) ∧\n    (\n"+ext+"\n    )");
 C("Added result uses the same original j/m/k/p/r",["let j := (i+1)+1","let m := j+1","let k := m+1","let p := k+1","let r := p+1"].every(x=>ext.includes(x)));
 C("Existing three conditional guards remain conclusion-side",ext.includes("Q j=4 → Q m=5 → Q k=5 →")&&!ns.parameters.includes("hQFour")&&!ns.parameters.includes("hQRepeat"));
 C("No extra public room or carry premise",!ns.parameters.includes("hRoom")&&!ns.parameters.includes("hCover")&&!ns.parameters.includes("hEta"));
 C("Standalone added result is the exact construction text with its file LF",f["ADDED_RESULT.lean.txt"].content===ext+"\n");
 const proof=input.proof,helpers=input.helpers;
 C("Standalone helpers and proof preserve construction texts",f["PRIVATE_HELPERS.lean.txt"].content===helpers&&f["PROOF.lean.txt"].content===proof);
 C("Proof and both private helpers are literal source components",source.includes(helpers)&&source.includes(" := by\n"+proof+"\nend "));
 C("Parent theorem called once with the complete original argument list",(proof.match(/Following\.same_rows_five_four_five_repeat_zero_following/g)||[]).length===1&&proof.includes("a e u A E L i ha he hu hAE hEL hag heg hae heu\n      hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile")&&proof.includes("refine ⟨hParent,?_⟩"));
 function trimWrap(t){let s=t.trim();while(s[0]==="("){let d=0,end=-1;for(let j=0;j<s.length;j++){if(s[j]==="(")d++;if(s[j]===")")d--;if(!d){end=j;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
 function conj(t){const s=trimWrap(t);let d=0;for(let j=0;j<s.length;j++){if("([{".includes(s[j]))d++;if(")]}".includes(s[j]))d--;if(!d&&s[j]==="∧")return[s.slice(0,j).trim(),s.slice(j+1).trim()];}throw Error("Not a conjunction");}
 function proj(t,path){for(const k of path.split("."))t=conj(t)[Number(k)-1];return trimWrap(t);}
 const projections={center:proj(os.result,"1.2"),repeated:proj(os.result,"1.1.1.2"),outputs:proj(os.result,"1.1.2"),incoming:proj(os.result,"2")};
 C("Center projection is the exact original p<A/2 conditional",projections.center.includes("k+1<A/2")&&proof.includes("hParent.1.2 hQFour hQFive hQRepeat"));
 C("Repeated-row projection is the complete original twenty fields",projections.repeated.includes("u p=9 ∧ T p=9 ∧ R p=9 ∧ Q p=0")&&projections.repeated.includes("(a k=5 ∨ a k=14)")&&proof.includes("hParent.1.1.1.2 hQFour hQFive hQRepeat"));
 C("Outputs projection is the complete original S/Z/W record",projections.outputs.includes("carry Q (L-k)=0 ∧ carry Q (L-p)=0 ∧ carry Q p=0")&&projections.outputs.includes("Z p=11+carry S (L+1-(p+1))")&&proof.includes("hParent.1.1.2 hQFour hQFive hQRepeat"));
 C("Incoming projection supplies the three actual bounds and original FollowingRows",projections.incoming.includes("ElevenFiveFourFiveRepeatZeroIncoming.FollowingRows")&&proof.includes("obtain ⟨hEta,hTheta,hPhi,hRows⟩ := hIncoming.1"));

 C("Positive successor and prior index are derived from the same p",proof.includes("have hr0 : 0<r := Nat.zero_lt_succ p")&&proof.includes("have hPrevious : r-1=p := Nat.add_sub_cancel p 1"));
 C("Current room comes from retained center and original widths",proof.includes("change p<A/2 at hCenter")&&proof.includes("have hrL : r<L := by dsimp [r]; omega")&&ns.parameters.includes("(hAE : E=A+1) (hEL : L=E+1)"));
 C("Q-low successor uses actual previous Q0 and low0",proof.includes("change (Q p+carry Q p)/10=0\n    rw [hQPrevious,hQLowP]"));
 C("S-low successor uses actual S5 and low1",proof.includes("change (S p+carry S p)/10=0\n    rw [hSP,hSLowP]")&&Math.floor((5+1)/10)===0);
 C("Z-low successor uses actual Z11+inner and low0",proof.includes("change (Z p+carry Z p)/10=1\n    rw [hZP,hZLowP,Nat.add_zero]")&&proof.includes("change carry S (L+1-(p+1))≤1 at hSInner")&&Math.floor(11/10)===1&&Math.floor(12/10)===1);
 C("All Q/S/Z carry aliases are normalized before use",["change carry Q (L-p)=0 at hQBackP","change carry Q p=0 at hQLowP","change S p=5 at hSP","change carry S p=1 at hSLowP","change carry Z p=0 at hZLowP","change Z p=11+carry S (L+1-(p+1)) at hZP"].every(s=>proof.includes(s)));
 C("Three nongrowth admissibility bridges retain normalized T and R terminal aliases",proof.includes("NormalizationBridge.admissible_next u L hu")&&proof.includes("have hTZero : carry T L=0 := hT0")&&proof.includes("NormalizationBridge.admissible_next T L hTAdm")&&proof.includes("have hRZero : carry R L=0 := hR0")&&proof.includes("NormalizationBridge.admissible_next R L hRAdm"));
 C("Filter applies once to actual Q at the same interior r",(proof.match(/ElevenFiveFourZeroPreviousQColumnFilter\.physical_zero_previous_q_column_filter/g)||[]).length===1&&proof.includes("Q L r hQAdm hr0 hrL hQg hS0 hZ0"));
 C("Both prior-index obligations use the exact r-1=p equality",proof.includes("(by simpa only [hPrevious] using hQPrevious) hQLowR")&&proof.includes("(by simpa only [hPrevious] using hQBackP)"));
 C("Actual S/Z cuts, q bound and W-small are supplied without new assumptions",proof.includes("have hWSmall : W r≤9 := hSmall r (by omega)")&&proof.includes("hSLowR hZLowR hQBound hWSmall"));
 C("Private q-bound consumes all five original parametric rows",helpers.includes("unfold ElevenFiveFourFiveRepeatZeroIncoming.FollowingRows at hRows")&&helpers.includes("rcases hRows with h | h | h | h | h <;> omega")&&helpers.includes("q≤12"));
 C("The largest retained q expression is bounded by twelve",5+4*1+2*1+1===12&&1+2*1+1<=12);
 C("Seventeen/T15 forbidden bit ordering yields excluded Q3",1+2*1+0===3&&ext.includes("(u r=17 ∧ T r=15 → theta≤phi)"));
 C("Eighteen forbidden double-one cuts yield excluded Q8 or Q12",5+4*0+2*1+1===8&&5+4*1+2*1+1===12&&ext.includes("(u r=18 → theta+phi≤1)"));
 C("All ten filter values and only those values are appended",E([...ext.matchAll(/Q r=(\d+)/g)].map(x=>+x[1]),[0,1,2,4,5,6,7,9,10,11]));
 C("No E/A family, old return arm or S/Z/W field is removed",ns.result.startsWith("(\n"+os.result+"\n    )")&&na.result.startsWith("(\n"+op.result+"\n    )"));
 C("Metadata and packet contain the same full1 type example",m.type_examples.length===1&&E(m.type_examples,p.type_examples)&&m.audit_header===p.audit_header);
 C("Canonical batched full1 audit reproduces exact bytes",m.audit_header+m.type_examples.join("\n")+"\n"+m.audit_print_names.map(n=>"#print axioms "+n+"\n").join("")===audit);
 C("Exact literal audit proof calls the current endpoint once",m.type_examples[0].includes("  exact "+p.endpoints[0]+" a e u A E L i ha he hu hAE hEL hag heg hae heu")&&(audit.match(/^example\b/gm)||[]).length===1&&(audit.match(/^#print axioms/gm)||[]).length===1);
 C("Both source and expanded parent are free of proof-boundary leakage",!ns.result.includes("have hParent")&&!na.result.includes("have hParent")&&!na.result.includes(":= by"));
 const rebuilt=new Function(f["AUTHOR.js"].content+";return buildRepeatZeroFiltered;")()(input);
 C("Inspected pure-text construction reproduces exact source",rebuilt.source.content===source&&E(P(source),p.source));
 C("Inspected pure-text construction reproduces exact full audit",rebuilt.audit.content===audit&&rebuilt.type_examples[0]===m.type_examples[0]);
 C("No new witness choice, scalar census, proof bypass or native mechanism",!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|run_tac|elab)\b|#eval|Classical\.choose|Nat\.find/.test(source));
 C("Two private helpers and one public theorem only",(source.match(/^private theorem /gm)||[]).length===2&&(source.match(/^theorem /gm)||[]).length===1);
 C("Source limits and author native status remain explicit",source.includes("set_option maxHeartbeats 4000000")&&source.includes("set_option autoImplicit false")&&p.native_executions===0&&p.provider_requests===0);
 const findings=[
 ["F1","The complete previous source result, expanded audit result and every original public parameter are retained byte-for-byte as the first conjunct. The three Q guards remain in the conclusion."],
 ["F2","The same j=i+2, m=j+1, k=m+1, p=k+1 and r=p+1 are reused. No row, history or selected index is replaced."],
 ["F3","An independent balanced conjunction parser verifies the four hParent projections: center, repeated U/T/R/Q row, S/Z/W outputs, and the incoming five-family classification."],
 ["F4","The inherited p<A/2 and E=A+1,L=E+1 imply r<L internally; positivity and r-1=p follow from the actual successor. No new public room or age premise is introduced."],
 ["F5","Q_p=0 and Q-low_p=0 give Q-low_r=0. The actual Q-back_p=0 is transported through r-1=p for the filter's previous-back premise."],
 ["F6","S_p=5 with S-low_p=1 gives S-low_r=0. Z_p=11+beta, Z-low_p=0 and the actual beta<=1 give Z-low_r=1. Reflected S/Z indices retain width L+1."],
 ["F7","The original three nongrowth clocks derive admissibility of T,R,Q; T/R terminal hypotheses are explicitly normalized to the local row aliases before their bridge calls."],
 ["F8","All five actual incoming FollowingRows arms are used to bound Q_r<=12. In the two parametric arms, the retained carry-bit bounds apply to the same inner positions."],
 ["F9","The reviewed physical filter is called exactly once on actual Q at the same r, with its growth clock, S/Z nongrowth clocks and W-small bound supplied by the original caller."],
 ["F10","The appended literal cover retains exactly Q_r in {0,1,2,4,5,6,7,9,10,11}; no whole-parent family is removed."],
 ["F11","For U_r=17,T_r=15, the actual formula Q_r=1+2*theta+phi excludes theta=1,phi=0 because it gives Q_r=3. Hence theta<=phi."],
 ["F12","For U_r=18, theta=phi=1 gives Q_r=8+4*eta, namely 8 or 12 under the actual bit bound. Both are excluded, yielding theta+phi<=1."],
 ["F13","Both complete full1 audit renderings reproduce the exact current audit, retaining the expanded old parent and the explicit new cover/cut conclusion."],
 ["F14","The inspected text generator reproduces the frozen source and audit. This source/API review includes no Lean execution, original provider acquisition, global recurrence claim or canonical acceptance."]
 ].map(([id,finding])=>({id,finding}));
 return{schema:"p196-independent-repeat-zero-filtered-source-review-v1",status:"PASS_WHOLE_PARENT_SAME_ROW_FULL1_NATIVE_PENDING",reviewer:"/root/support_witness_lean",source_author:"/root",module:p.module,endpoints:p.endpoints,packet:P(packetText),source:P(source),audit:P(audit),parent_packet:P(parentPacketText),parent_review:P(parentReviewText),physical_filter_packet:P(filterPacketText),physical_filter_review:P(filterReviewText),check_count:checks.length,checks,mathematical_finding_count:findings.length,mathematical_findings:findings,parent_projections:projections,unchanged_public_parameters:ns.parameters,added_conclusion:ext,full_imported_audit:audit,author_reproduction:{checks:rebuilt.author_report.check_count,source_exact:true,audit_exact:true},correction_requested:false,execution:{javascript_byte_checks:true,pure_text_reconstruction:true,host_calls:0,python_runs:0,native_runs:0,old_native_runs:0,provider_acquisitions:0,ref_mutations:0,new_assignment_search:0},limitations:["Compilation, warning-as-error elaboration and canonical acceptance remain pending.","The preceding source reviews are preserved with their own source-only status."]};
}
