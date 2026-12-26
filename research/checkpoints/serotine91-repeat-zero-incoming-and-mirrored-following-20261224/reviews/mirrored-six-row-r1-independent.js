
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

function reviewSixRowsR1(packetText,foundationText,e15ReviewText,tenReviewText,blockerText) {
 const checks=[],C=(label,ok)=>{if(!ok)throw Error(label);checks.push({status:"PASS",label});};
 const P=s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};},E=(a,b)=>canon(a)===canon(b);
 const p=JSON.parse(packetText),f=p.files,t=n=>f[n].content,source=t("ElevenFiveFourMirroredFifteenFollowing.lean.txt"),audit=t("ImportedAudit.lean.txt");
 const c=JSON.parse(t("CONSTRUCTION.json")),m=JSON.parse(t("ENDPOINTS.json")),repair=JSON.parse(t("REPAIR.json")),oldPacket=JSON.parse(t("history/ORIGINAL_SOURCE_PACKET.json")),old=t("history/Original_SOURCE.lean.txt");
 C("Exact complete R1 packet",E(P(packetText),{bytes:556311,sha256:"24fad4eb8649b0f17f32085570931e2e3383eff9f21b824f95d29653da8caa0b",git_blob:"1daf747c29ed7d13958f17ef279311d10d9f67f4"}));
 C("All thirty-four current and original files retained",Object.keys(f).length===34);
 for(const [n,v]of Object.entries(f))C("Exact whole packet member "+n,!n.startsWith("/")&&!n.split("/").includes("..")&&E(P(v.content),{bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob}));
 C("Exact original source packet retained",P(t("history/ORIGINAL_SOURCE_PACKET.json")).git_blob==="41f6cc182b9fb752052c4c284906549b0433c080"&&old===oldPacket.files["ElevenFiveFourMirroredFifteenFollowing.lean.txt"].content);
 C("Current and original source pins agree with reversible repair",E(P(source),repair.repaired_source)&&E(P(old),repair.original_source)&&E(P(source),c.source));
 C("Full2 audit is byte-identical to original",audit===oldPacket.files["ImportedAudit.lean.txt"].content&&E(P(audit),repair.audit)&&E(P(audit),c.audit));
 C("Exact Foundation orientation authority",P(foundationText).sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"&&foundationText.includes("theorem column_equation (q : Nat → Nat) (i : Nat) :\n    output q i + 10 * carry q (i + 1) = q i + carry q i := by"));
 C("Original static blocker remains preserved",P(blockerText).git_blob==="cf391a4a1fcd0f97f15a1b6c1bf3815e2930753f");
 C("Exactly four consumer equality-orientation repairs",repair.patches.length===4&&E(repair.patches.map(x=>x.binder),["hECW","hACW","hECZ","hACZ"]));
 let forward=old;
 for(const edit of repair.patches){
  C("Unique original orientation site "+edit.binder,forward.split(edit.before).length===2&&edit.after===edit.before.replace(/column_equation ([ae]) ([wz])$/,"(column_equation $1 $2).symm"));
  forward=forward.replace(edit.before,edit.after);
 }
 C("Complete four-site forward reconstruction",forward===source);
 let inverse=source;for(const edit of repair.patches.slice().reverse())inverse=inverse.replace(edit.after,edit.before);
 C("Complete inverse reproduces every original source byte",inverse===old&&P(source).bytes-P(old).bytes===28);
 function declarations(s){const mm=[...s.matchAll(/^(?:private )?theorem ([A-Za-z_][A-Za-z_0-9]*)\b/gm)],d={};for(let i=0;i<mm.length;i++)d[mm[i][1]]=s.slice(mm[i].index,i+1<mm.length?mm[i+1].index:s.length);return d;}
 const nd=declarations(source),od=declarations(old),header=x=>x.slice(0,x.indexOf(" := by\n"));
 C("Every original theorem name and statement remains exact",E(Object.keys(nd),Object.keys(od))&&Object.keys(nd).every(n=>header(nd[n])===header(od[n])));
 C("Only the incoming physical proof body changes",Object.keys(nd).filter(n=>n!==c.names[1]).every(n=>nd[n]===od[n]));
 C("Public endpoints are exactly full2 original API",E([...source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),c.names)&&c.names.length===2&&E(m.endpoints,c.names.map(n=>c.module+"."+n)));
 const oldc=JSON.parse(oldPacket.files["CONSTRUCTION.json"].content);
 C("Every construction part except incoming proof is unchanged",Object.keys(c.parts).filter(k=>k!=="incoming_public").every(k=>c.parts[k]===oldc.parts[k]));
 C("Construction concatenation reproduces the complete source",Object.values(c.parts).join("")===source);
 C("Full public headers and argument lists are unchanged",E(c.heads,oldc.heads)&&E(c.arguments,oldc.arguments));
 const examples=c.heads.map((h,i)=>h.replace("theorem "+c.names[i],"example")+"  exact "+c.module+"."+c.names[i]+" "+c.arguments[i]+"\n");
 const renderer="import "+c.module+"\n"+c.opens+examples.join("\n")+"\n"+c.names.map(n=>"#print axioms "+c.module+"."+n+"\n").join("");
 C("Construction full2 audit renderer is exact",renderer===audit);
 C("Metadata full2 audit renderer is exact",m.audit_header+m.type_examples.join("\n")+"\n"+m.endpoints.map(n=>"#print axioms "+n+"\n").join("")===audit&&E(m.type_examples,examples));
 C("Source/audit metadata pins bind the current exact bodies",m.source.bytes===P(source).bytes&&m.source.sha256===P(source).sha256&&m.source.git_blob===P(source).git_blob&&m.audit.bytes===P(audit).bytes&&m.audit.sha256===P(audit).sha256);
 C("Two complete expanded examples and two public axiom prints",(audit.match(/^example\b/gm)||[]).length===2&&(audit.match(/^#print axioms /gm)||[]).length===2);
 const originMap={back_equation:"context/ElevenFiveFourMirroredTenFollowing.lean.txt",zero_cut_upper:"context/ElevenFiveFourMirroredTenFollowing.lean.txt",one_cut_lower:"context/ElevenFiveFourMirroredTenFollowing.lean.txt",one_cut_nine_bit:"context/ElevenFiveFourMirroredTenFollowing.lean.txt",growth_identity:"context/ElevenFiveFourMirroredTwelveExclusion.lean.txt",div_one_of_bounds:"context/ElevenFiveFourMirroredTwelveExclusion.lean.txt",incoming_one_six_profile:"context/ElevenFiveFourMirroredFifteenTwelveExclusion.lean.txt"};
 for(const n of c.helper_order)C("Exact reused private declaration "+n,t("copied/"+n+".lean.txt")===c.copied_helpers[n]&&source.includes(c.copied_helpers[n])&&t(originMap[n]).includes(c.copied_helpers[n]));
 C("Selected-order helper block is copied exactly",c.parts.selected_helpers===t("context/SelectedOrderHelpers.lean.txt"));
 const er=JSON.parse(e15ReviewText),tr=JSON.parse(tenReviewText);
 C("Current E15 context matches the independent full1 review",P(e15ReviewText).git_blob==="ec4c8269a7d0c4aeb0d30aa8b5986e647a091331"&&E(er.source,P(t("context/ElevenFiveFourMirroredFifteenTwelveExclusion.lean.txt"))));
 C("Current point-helper context matches the independent TenFollowing review",P(tenReviewText).git_blob==="00b5fd70030a0c93a122dc8dccab936afa36ecef"&&E({bytes:tr.source.bytes,sha256:tr.source.sha256,git_blob:tr.source.git_blob},P(t("context/ElevenFiveFourMirroredTenFollowing.lean.txt"))));

 C("Only exact E6 and E15 public dependencies are imported",E(source.match(/^import .+$/gm),c.imports.map(n=>"import "+n))&&c.imports.length===2);
 C("No imported private ports are called",!source.includes(".physical_twelve_nine_ports")&&t("context/API_VISIBILITY_CORRECTION.json").includes("private theorem"));
 C("Both exclusion endpoints are public in exact supplied contexts",t("context/ElevenFiveFourMirroredTwelveExclusion.lean.txt").includes("\ntheorem physical_six_incoming_twelve_exit_impossible\n")&&t("context/ElevenFiveFourMirroredFifteenTwelveExclusion.lean.txt").includes("\ntheorem physical_fifteen_incoming_twelve_exit_impossible\n"));
 const point=c.parts.point_public,inc=c.parts.incoming_public;
 C("Point uses actual fixed-width admissibility and all three nongrowth clocks",point.includes("have hTNG : carry T L=0 := hT0")&&point.includes("have hRNG : carry R L=0 := hR0")&&point.includes("NormalizationBridge.admissible_next u L hu")&&point.includes("NormalizationBridge.admissible_next T L hTAdm"));
 C("Three inner bits are the actual reflected successor cuts",["let eta := carry u (L-(i+1))","let theta := carry T (L-(i+1))","let phi := carry R (L-(i+1))"].every(x=>point.includes(x))&&(point.match(/:= carry_bounded/g)||[]).length===3);
 C("Point scalar receives exact actual low110/back101 equations",["change 1=(u i+eta)/10 at hUB","change 0=(T i+theta)/10 at hTBq","change 1=(R i+phi)/10 at hRBq","hUB hTBq hRBq hTF hRF hQF hQC"].every(x=>point.includes(x)));
 C("Three actual nongrowth emissions feed the same point scalar",(point.match(/:= folded_emission_no_overflow /g)||[]).length===3&&point.includes("rw [hULow] at hTF")&&point.includes("rw [hTL] at hRF")&&point.includes("rw [hRL,Nat.add_zero] at hQF"));
 C("Scalar completeness explicitly separates U9, T9, R9 and the linear interior",["by_cases hNine : x=9","by_cases hYNine : y=9","by_cases hZNine : z=9","have hMiddle := six_middle_rows"].every(x=>c.parts.point_scalar.includes(x)));
 C("Interior cover uses the four existing Q alternatives only",c.parts.point_scalar.includes("rcases hCover with hNine | hTen | hEleven | hFourteen <;> omega"));
 const expectedRows=[[11,4,9,9,1,0,1],[12,6,14,9,1,1,1],[13,7,15,10,0,0,0],[13,7,15,11,0,0,1],[13,8,17,14,1,0,0],[14,9,9,9,0,0,1]];
 C("Six rows are exactly the supplied original correlated list",E(c.rows.map(r=>[r.u,r.T,r.R,r.Q,r.eta,r.theta,r.phi]),expectedRows)&&E(c.rows,oldc.rows));
 const rowEquations=[];
 c.rows.forEach((r,i)=>{
  const low=[Math.floor((r.u+1)/10),Math.floor((r.T+1)/10),Math.floor(r.R/10)];
  const eqs=[Math.floor((r.u+r.eta)/10)===1,Math.floor((r.T+r.theta)/10)===0,Math.floor((r.R+r.phi)/10)===1,r.T===(r.u+1)%10+(r.u+r.eta)%10,r.R===(r.T+1)%10+(r.T+r.theta)%10,r.Q===r.R%10+(r.R+r.phi)%10,low[0]===1,low[1]===(i===5?1:0),low[2]===(i>=1&&i<=4?1:0)];
  C("Supplied row "+(i+1)+": all nine actual carry/emission equations",eqs.every(Boolean));
  const term="u i="+r.u+" ∧ T i="+r.T+" ∧ R i="+r.R+" ∧ Q i="+r.Q+" ∧ carry u (L-(i+1))="+r.eta+" ∧ carry T (L-(i+1))="+r.theta+" ∧ carry R (L-(i+1))="+r.phi+" ∧ carry u (i+1)="+low[0]+" ∧ carry T (i+1)="+low[1]+" ∧ carry R (i+1)="+low[2];
  C("Full row "+(i+1)+" is literal in source and both imported instances",c.heads[0].includes(term)&&audit.includes(term)&&c.heads[1].includes(term.replaceAll(" i"," z").replaceAll("(i+1)","(z+1)")));
  rowEquations.push({row:r,next_low:low,equation_count:9,passed:true});
 });
 C("Physical following endpoint retains all five previous incoming families",c.heads[1].includes(c.input_at_s)&&E(c.input_at_s,oldc.input_at_s));
 C("Physical room and same-row widths stay explicit and unchanged",c.heads[1].includes("(hRoom : s+3<A)")&&c.heads[1].includes("(hEA : E=A+1) (hLE : L=E+1)")&&c.heads[1].includes("(a e u : Nat → Nat)"));
 C("All internal w/z rooms come from that physical room",["let w := s+1","let z := w+1","have hzNextA : z+1<A := hRoom","have hTwoRoom : w+2<E := Nat.lt_trans hzNextA hAE","have hwPrevious : w-1=s := Nat.add_sub_cancel s 1","have hzPrevious : z-1=w := Nat.add_sub_cancel w 1"].every(x=>inc.includes(x)));
 C("No new Q9 or strict-next-exit premise is added",c.heads[1].includes("(hBefore : s+1<selected)")&&c.heads[1].includes("(hRun : ∀ j, s+2≤j → j<selected →")&&!c.heads[1].includes("(hZBefore"));
 C("The Q cover is derived from the same selected exit and prefix",inc.includes("have hZLe : z≤selected := Nat.succ_le_of_lt hBeforeW")&&inc.includes("have hCover := same_selected_cover Q z z selected"));
 C("All predecessor growth equations use same supplied rows",inc.includes("growth_identity e E w he heg hw0 hwE")&&inc.includes("rw [hwPrevious,heu w hwL,hUW] at hEW")&&inc.includes("growth_identity a A w ha hag hw0 hwA")&&inc.includes("rw [hwPrevious,hae w hwE] at hAW"));
 C("The three incoming w families and the A9 low/back mismatch remain",c.w_families.length===3&&c.w_families.every(s=>c.heads[1].includes(s))&&c.w_families[2].includes("a w=9 ∧ carry a (A-w)=0 ∧ carry a (A-z)=0 ∧ carry a z=1"));
 C("Both E6 and E15 exclusions apply to the same w and selected",inc.includes("e u E L w selected he hu hLE heg heu hU0 hT0 hR0 hTwoRoom")&&(inc.match(/physical_(?:six|fifteen)_incoming_twelve_exit_impossible/g)||[]).length===2);
 C("Incoming E classification retains the e=9 boundary analysis",c.parts.digit_helpers.includes("by_cases hNine : e=9")&&c.parts.digit_helpers.includes("nine_quotient low hLow")&&c.parts.digit_helpers.includes("nine_quotient inner hInner"));
 C("Current E quotient equality uses corrected column orientation",inc.includes("have hECZ := (column_equation e z).symm")&&inc.includes("hEEntry hECZ hEZ")&&inc.includes("hELRec hEBZ hEBalance"));
 C("Current A quotient profiles use corrected column orientation",inc.includes("have hACZ := (column_equation a z).symm")&&inc.includes("change a z+carry a z=output a z+10*ell at hACZ")&&inc.includes("hALRec hABZ hABalance"));
 C("Both exceptional A9 mismatches remain in public profile",c.heads[1].includes("e z=16 ∧ epsilon=1 ∧ a z=9 ∧ alpha=1 ∧ delta=1 ∧ ell=0")&&c.heads[1].includes("e z=5 ∧ epsilon=0 ∧ a z=9 ∧ alpha=0 ∧ delta=0 ∧ ell=1"));
 C("Third incoming arm retains the full actual predecessor and next relation",c.heads[1].includes("epsilon=1 ∧ a z+7=u z ∧ ell=0"));

 const familyData=JSON.parse(t("context/SUPPLIED_A_FAMILIES.json"));
 C("Exactly the original seventeen supplied A-family rows are retained",E(familyData.families,c.supplied_a_families)&&E(c.supplied_a_families,oldc.supplied_a_families)&&c.supplied_a_families.length===17&&familyData.new_assignment_search===false);
 const familyChecks=[];
 for(const [i,row]of c.supplied_a_families.entries()){
  const [aw,abw,alz,ez,az,abz,alNext,inner]=row,eqs=[ez+10*abw===(az+alz)%10+aw+abz,alNext===Math.floor((az+alz)/10),abz===Math.floor((az+Math.min(...inner))/10),abz===Math.floor((az+Math.max(...inner))/10)];
  C("Supplied incoming family "+(i+1)+": growth, low and both inner endpoints",eqs.every(Boolean));
  familyChecks.push({family:row,equation_count:4,passed:true});
 }
 C("Original E17/A7 boundary family survives",c.supplied_a_families.some(x=>E(x,[9,0,1,17,7,0,0,[0,1]])));
 C("Only U12 is excluded after retaining the complete six-row point",inc.includes("exact ⟨hWProfile,hPoint,hNotTwelve,")&&inc.includes("exact False.elim (hNotTwelve hU)"));
 C("Q9 survivors stay strictly before the same selected exit",(inc.match(/same_exit_after_entry_nine Q z selected/g)||[]).length===2&&c.heads[1].includes("(z<selected ∧ u z=11 ∧ T z=4 ∧ R z=9 ∧ Q z=9)")&&c.heads[1].includes("(z<selected ∧ u z=14 ∧ T z=9 ∧ R z=9 ∧ Q z=9)"));
 C("All three Q10/11/14 survivors occur at that selected exit",(inc.match(/same_selected_non_nine Q z z selected/g)||[]).length===3&&[10,11,14].every(q=>c.heads[1].includes("Q z="+q)));
 C("No replacement history, selected witness or global closure claim",!/\bClassical\.choose|\bNat\.find|\bchoose\s|\bexists\s/.test(inc)&&!c.heads[1].includes("NineRunState"));
 C("No proof bypass or unavailable proof engine is introduced",!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|run_tac|elab|by_contra|norm_num|interval_cases|aesop)\b|#eval/.test(source));
 C("All source options and imports agree with the original",E(source.match(/^set_option .+$/gm),old.match(/^set_option .+$/gm))&&E(source.match(/^import .+$/gm),old.match(/^import .+$/gm))&&source.includes("set_option maxHeartbeats 4000000"));
 C("Current packet keeps source-only/native-pending status",p.native_runs===0&&p.assignment_searches===0&&repair.native_runs===0&&repair.assignment_searches===0);
 const findings=[
 ["S1","The current source is the complete original six-row full2 source with exactly four equality symmetries. Every other byte, all original theorem statements and the full imported audit are preserved."],
 ["S2","Foundation column_equation has output+10*nextCarry=current+lowCarry. The hECW,hACW,hECZ,hACZ consumers require its reverse, so the four explicit .symm applications resolve the previously recorded static type-direction defect."],
 ["S3","The first endpoint keeps one admissible U row, three actual nongrowth clocks, the actual low110/back101 cuts, U<=16 and the supplied Q cover. Its inner bits are derived at the actual reflected successor positions."],
 ["S4","The scalar proof excludes U=9 using the resulting T=0 and R-back bound; for U>=10 it normalizes the two U remainders to T+20=2*U+1+eta."],
 ["S5","T=9 gives the retained U14/T9/R9/Q9 row. In T<=8, the R=9 branch gives the U11/T4/R9/Q9 row; R>=10 uses the four existing Q alternatives to derive the remaining four rows."],
 ["S6","All six literal outcomes retain their three actual reflected next bits and all three next low carries. Fifty-four supplied-row equations were checked directly; this is validation of supplied rows, not a new assignment search."],
 ["S7","The second endpoint uses the same canonical a/e/u functions, widths A,E=A+1,L=E+1, two growth clocks and three outgoing nongrowths. Its explicit physical room s+3<A is unchanged."],
 ["S8","Setting w=s+1 and z=w+1 derives all actual interior rooms, predecessor indices and the E6/E15 exclusion room w+2<E. The selected-exit witness is retained."],
 ["S9","The Q_z cover comes from z<=selected and the same supplied Q-nine prefix or endpoint. No additional Q_z=9 or z<selected hypothesis is introduced."],
 ["S10","The complete five previous E/A entry families are retained. Their actual growth equations at w reduce to E_w15/A_w6, E_w15/A_w15 or E_w6/A_w9, with all correlated reflected and low cuts."],
 ["S11","The E6/A9 family keeps its low-next1/back-current0/back-next0 mismatch. The low/back bits are not replaced by fresh parameters."],
 ["S12","E_w6/back0 or E_w15/back1 and the actual next growth equation imply U_z<=16. The point theorem is then applied to the same z and actual U/T/R rows."],
 ["S13","Both public E6 and E15 no-twelve theorems are called with the same w, selected exit, prefix and internally derived room. No imported private theorem is called, and U12 alone is excluded after the full six-row result is retained."],
 ["S14","The E-column reduction preserves the e_z=9 quotient boundary. Actual low/reflected recurrences yield e_z+6=U_z+9*epsilon and nextLowE=epsilon."],
 ["S15","The A_w6 branch retains both ordinary A aliases plus the E_z16/A_z9/back1/next-back1/next-low0 exception."],
 ["S16","The A_w15 branch retains the E_z5/A_z9/back0/next-back0/next-low1 exception as well as every ordinary alias."],
 ["S17","The A_w9 mismatch branch yields epsilon=1,A_z+7=U_z,nextLowA=0. In particular its E_z17/A_z7 possibility survives."],
 ["S18","The seventeen supplied incoming A-family records satisfy their four exact growth/low/reflected endpoint equations. No claim of exhaustive global realization is inferred from that check."],
 ["S19","The U11 and U14 Q9 rows remain strictly before the same selected exit. The three U13 rows with Q10,Q11,Q14 are at that same selected exit; no witness is reselected."],
 ["S20","Seven private helper declarations and the selected-order helper block match the preserved source contexts. The earlier API visibility correction remains explicit and both no-twelve calls use public endpoints."],
 ["S21","Both expanded audit renderers reproduce the exact full2 audit, including all six point rows, incoming aliases, cut equations and selected-position alternatives."],
 ["S22","This verdict is source/API/math review only. The original static orientation blocker remains separately archived; no compiler failure, native success, acceptance, performance improvement or global carry closure is claimed."]
 ].map(([id,finding])=>({id,finding}));
 return{schema:"p196-independent-mirrored-fifteen-following-r1-source-review-v1",status:"PASS_FULL2_SOURCE_API_MATH_FOUR_SYMMETRIES_NATIVE_PENDING",reviewer:"/root/support_witness_lean",source_author:"/root/direct196_frontier",module:c.module,endpoints:m.endpoints,packet:P(packetText),source:P(source),audit:P(audit),original_packet:P(t("history/ORIGINAL_SOURCE_PACKET.json")),original_source:P(old),original_blocker:P(blockerText),dependency_reviews:{E15:P(e15ReviewText),TenFollowing:P(tenReviewText)},check_count:checks.length,checks,mathematical_finding_count:findings.length,mathematical_findings:findings,reviewed_public_heads:c.heads,full_imported_audit:audit,supplied_validation:{row_count:6,row_equation_count:54,rows:rowEquations,A_family_count:17,A_equation_count:68,A_families:familyChecks,new_assignment_search:0},inverse_delta:repair,public_statements_unchanged:true,full_audit_unchanged:true,correction_requested:false,execution:{javascript_byte_and_supplied_equation_checks:true,host_calls:0,python_runs:0,native_runs:0,old_native_runs:0,provider_acquisitions:0,ref_mutations:0,new_assignment_search:0},limitations:["No Lean elaboration, replay, canonical acceptance or performance claim.","The theorem is conditional on its stated same-row physical and selected-prefix premises.","Only four original Eq-orientation sites were repaired; existing actual wrappers need the R1 dependency binding."]};
}
