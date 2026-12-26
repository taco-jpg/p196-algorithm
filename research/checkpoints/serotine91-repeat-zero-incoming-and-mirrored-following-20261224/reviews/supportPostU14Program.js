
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


function reviewPostFourteenFrame(packetRaw,refs){
 const cache=new Map(),P=t=>{if(cache.has(t))return cache.get(t);const b=utf8(t),p={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};cache.set(t,p);return p;},eqv=(a,b)=>canon(a)===canon(b),id=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),raw=v=>typeof v==="string"?v:v.content;
 const checks=[],ck=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,passed:true});};
 const packet=JSON.parse(packetRaw),F=Object.fromEntries(Object.entries(packet.files).map(([k,v])=>[k,raw(v)])),J=k=>JSON.parse(F[k]),C=J("CONSTRUCTION.json"),meta=J("ENDPOINTS.json");
 const source=F["ElevenFiveFourMirroredPostFourteenFrame.lean.txt"],audit=F["ImportedAudit.lean.txt"],point=F["POINT_PROOF.lean.txt"],incoming=F["INCOMING_PROOF.lean.txt"];
 ck("exact complete immutable packet",eqv(P(packetRaw),{bytes:453584,sha256:"7540ad65376182881882f2c3dbe9a8b0d37867aa7abcd93dd5c8c2b4ede1374e",git_blob:"eae9331369be07b7ea99c1e4a7e9c7ec329d34c9"}));
 ck("all37 raw files present",Object.keys(F).length===37);
 const filePins={};for(const[k,v]of Object.entries(packet.files)){filePins[k]=P(F[k]);ck("raw file identity: "+k,eqv(filePins[k],id(v)));}
 ck("exact new full2 source",eqv(P(source),{bytes:35236,sha256:"8cb0adfe5979b9180db657dd292ad3a3e7557321a732a20e97dce91143b678aa",git_blob:"19007dfcfce6d2ba14d612c4aabd1ad506f256aa"}));
 ck("exact full2 audit",eqv(P(audit),{bytes:7927,sha256:"b1ecd6d35c0e249553fad07c7cd86d2840c57e0d23e87c3bd75d8c7ef4b85452",git_blob:"d2ddf8b030ee0679d467e5fb0e8440a4fba95356"}));
 ck("Foundation source API context exact",P(refs.foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 ck("entire source reconstructed from ordered parts",Object.values(C.parts).join("")===source);
 ck("exact sole source import is existing FourteenAdvance",eqv([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance"]));
 ck("both public names are exact",eqv([...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),["physical_low_one_one_zero_back_zero_zero_one","physical_mirrored_post_fourteen_frame"])&&eqv(C.names,["physical_low_one_one_zero_back_zero_zero_one","physical_mirrored_post_fourteen_frame"]));
 ck("two public header files exact",F["POINT_PUBLIC.lean.txt"]===C.heads[0]&&F["INCOMING_PUBLIC.lean.txt"]===C.heads[1]);
 ck("two full public proof bodies reconstruct exactly",C.parts.point_public===C.heads[0]+point+"\n"&&C.parts.incoming_public===C.heads[1]+incoming+"\n");
 ck("complete full2 endpoint metadata",meta.module===C.module&&eqv(meta.endpoints,C.names.map(n=>C.module+"."+n))&&eqv(meta.imports,C.imports)&&meta.type_examples.length===2);
 ck("source/audit pins in construction and endpoint metadata match",eqv(C.source,P(source))&&eqv(C.audit,P(audit))&&eqv(id(meta.source),P(source))&&eqv(id(meta.audit),P(audit)));
 const caller1="u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack hCover";
 const caller2="a e u A E L y selected ha he hu hEA hLE hag heg hae heu hU0 hT0 hR0 hRoom hULow hUBack hTLow hTBack hRLow hRBack hBefore hSelected hExit hPrefix hInput";
 ck("full public caller orders independently bound",eqv(C.arguments,[caller1,caller2]));
 const examples=C.heads.map((h,i)=>h.replace("theorem "+C.names[i],"example")+"  exact "+C.module+"."+C.names[i]+" "+C.arguments[i]+"\n");
 const header="import "+C.module+"\n"+C.opens,prints=C.names.map(n=>"#print axioms "+C.module+"."+n+"\n").join("");
 ck("both complete imported examples reconstructed from literal public headers",eqv(meta.type_examples,examples));
 ck("source-based full2 audit renderer exact",header+examples.join("\n")+"\n"+prints===audit);
 ck("metadata-native full2 audit renderer exact",meta.audit_header+meta.type_examples.join("\n")+"\n"+meta.endpoints.map(n=>"#print axioms "+n+"\n").join("")===audit);
 ck("canonical trimEnd two-LF full2 audit renderer exact",header+examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+prints===audit);
 const manifest=J("MANIFEST.json");
 ck("complete manifest path set",eqv(Object.keys(manifest.files).sort(),Object.keys(F).filter(k=>k!=="MANIFEST.json").sort()));
 ck("all manifest identities match raw files",Object.entries(manifest.files).every(([k,v])=>eqv(P(F[k]),id(v))));
 const contexts={
  fourteen:F["context/ElevenFiveFourMirroredFourteenAdvance.lean.txt"],
  thirteen:F["context/ElevenFiveFourMirroredThirteenFollowing.lean.txt"],
  fifteen:F["context/ElevenFiveFourMirroredFifteenFollowing.r1.lean.txt"],
  u14:F["context/ElevenFiveFourMirroredFifteenFourteenFollowing.r1.lean.txt"]
 };
 ck("existing public lower-eight source and prior independent review exact",P(contexts.fourteen).git_blob==="d1675dc3e4ebb25c33a0801a6cc9fb9573f465e7"&&P(F["context/FourteenAdvance.independent_review.json"]).git_blob==="6d4fc3b64ef83d712a363f5902553df20056fcc7");
 ck("mismatch source context exact",P(contexts.thirteen).git_blob==="194a54f5b0fb001180fb9e0bbaa2da2b2521e95b");
 ck("current six-row R1 context equals independently reviewed held source",contexts.fifteen===refs.sixSource&&P(refs.sixReview).git_blob==="d2ce2b687db7aba04a15f001b5cd100b70a39713");
 ck("current U14 R1 context equals independently reviewed held source",contexts.u14===refs.u14Source&&P(refs.u14Review).git_blob==="c9c519841d50af4ac89d2a3f58d2cd193c19d181");
 ck("13 copied helper names preserve order",eqv(C.helper_order,["back_equation","growth_identity","zero_cut_upper","one_cut_lower","one_cut_nine_bit","incoming_a_base","nine_quotient","growth_balance_offset","cancel_balance_offset","same_exit_after_entry_nine","same_selected_cover","same_selected_non_nine","eight_seventeen_balance"]));
 for(const n of C.helper_order){
  const v=C.copied_helpers[n];
  ck("byte-exact copied private helper: "+n,contexts[v.origin].includes(v.content)&&F["copied/"+n+".lean.txt"]===v.content);
 }
 ck("complete copied helper block reconstructs exactly",C.helper_order.map(n=>C.copied_helpers[n].content).join("")===C.parts.copied_helpers);
 ck("copied-private provenance descriptors exact",J("PROVENANCE.json").copied_helpers.every(v=>eqv(v.pin,P(C.copied_helpers[v.name].content))&&v.origin===C.copied_helpers[v.name].origin));
 const sourceDeclNames=[...source.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]);
 ck("exact private declaration inventory",eqv(sourceDeclNames,C.helper_order.concat(["low_middle_rows","small_six_rows","seven_coefficient_range","one_ten_balance","balanced_e_digit","aligned_offset","aligned_growth_upper","mismatch_next_profile","eight_under_thirteen","fixed_nine_lower","one_ten_above_three","aligned_five_lower","eight_growth_lower"])));
 const rows=[
  {u:1,T:4,R:9,Q:9,eta:1,theta:0,phi:1,next_low:[0,0,0]},
  {u:2,T:6,R:14,Q:9,eta:1,theta:1,phi:1,next_low:[0,0,1]},
  {u:3,T:7,R:15,Q:10,eta:0,theta:0,phi:0,next_low:[0,0,1]},
  {u:3,T:7,R:15,Q:11,eta:0,theta:0,phi:1,next_low:[0,0,1]},
  {u:3,T:8,R:17,Q:14,eta:1,theta:0,phi:0,next_low:[0,0,1]},
  {u:4,T:9,R:9,Q:9,eta:0,theta:0,phi:1,next_low:[0,1,0]},
  {u:9,T:9,R:9,Q:9,eta:0,theta:0,phi:1,next_low:[1,1,0]}
 ];
 ck("seven supplied rows match the complete literal conclusion table",eqv(rows,C.rows)&&eqv(rows,J("SUPPLIED_SEVEN_ROWS.json")));
 const rowLiteral=(r,i)=>"(u "+i+"="+r.u+" ∧ T "+i+"="+r.T+" ∧ R "+i+"="+r.R+" ∧ Q "+i+"="+r.Q+" ∧ carry u (L-("+i+"+1))="+r.eta+" ∧ carry T (L-("+i+"+1))="+r.theta+" ∧ carry R (L-("+i+"+1))="+r.phi+" ∧ carry u ("+i+"+1)="+r.next_low[0]+" ∧ carry T ("+i+"+1)="+r.next_low[1]+" ∧ carry R ("+i+"+1)="+r.next_low[2]+")";
 ck("all seven point output rows retain all ten correlated fields",rows.every(r=>C.heads[0].includes(rowLiteral(r,"i"))));
 ck("all seven main output rows retain all ten correlated fields",rows.every(r=>C.heads[1].includes(rowLiteral(r,"b"))));
 const supplied=[];
 for(const r of rows){
  const d=x=>Math.floor(x/10),m=x=>x%10,equations={
   actual_U_back:d(r.u+r.eta)===0,actual_T_back:d(r.T+r.theta)===0,actual_R_back:d(r.R+r.phi)===1,
   actual_T_emission:r.T===m(r.u+1)+m(r.u+r.eta),actual_R_emission:r.R===m(r.T+1)+m(r.T+r.theta),actual_Q_emission:r.Q===m(r.R)+m(r.R+r.phi),
   actual_next_lows:eqv(r.next_low,[d(r.u+1),d(r.T+1),d(r.R)]),
   supplied_Q_cover:[9,10,11,14].includes(r.Q),
   actual_bits:[r.eta,r.theta,r.phi,...r.next_low].every(b=>b===0||b===1)
  };
  ck("fixed supplied row equations: U"+r.u+" T"+r.T+" R"+r.R+" Q"+r.Q,Object.values(equations).every(Boolean));
  supplied.push({row:r,equations});
 }
 ck("point premises are actual cuts rather than free scalar witnesses",C.heads[0].includes("(hULow : carry u i=1) (hUBack : carry u (L-i)=0)")&&!/\(eta theta phi/.test(C.heads[0]));
 ck("point retains the complete Q9/10/11/14 cover",C.heads[0].includes("(hCover : nextColumns (nextColumns (nextColumns u L) L) L i=9 ∨")&&[10,11,14].every(n=>C.heads[0].includes("L i="+n)));
 ck("point high branch calls the public lower-eight API once",point.split("physical_low_one_one_zero_lower_eight").length-1===1&&point.includes("by_cases hEight : 8≤u i")&&point.includes("u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack hEight"));
 ck("small point branch uses admissibility of same T/R and normalized clocks",point.includes("have hTNG : carry T L=0 := hT0")&&point.includes("have hRNG : carry R L=0 := hR0")&&point.includes("NormalizationBridge.admissible_next T L hTAdm"));
 ck("small scalar explicitly retains T9 wrap",C.parts.small_scalar.includes("by_cases hYNine : y=9")&&C.parts.small_scalar.includes("have hZNine : z=9")&&C.parts.small_scalar.includes("have hThetaZero : theta=0"));
 ck("small scalar explicitly retains R9 wrap",C.parts.small_scalar.includes("by_cases hZNine : z=9")&&C.parts.small_scalar.includes("have hYFour : y=4")&&C.parts.small_scalar.includes("have hXOne : x=1"));
 ck("remaining middle cases normalize both remainders before linear classification",C.parts.small_scalar.includes("Nat.mod_add_div z 10")&&C.parts.small_scalar.includes("Nat.mod_add_div (z+phi) 10")&&C.parts.small_scalar.includes("have hQLinear : q+20=2*z+phi"));
 ck("linear classification retains exactly four middle cases",C.parts.small_scalar.includes("(x=2 ∧ y=6 ∧ z=14 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=1)")&&C.parts.small_scalar.includes("(x=3 ∧ y=8 ∧ z=17 ∧ q=14 ∧ eta=1 ∧ theta=0 ∧ phi=0)"));
 ck("each small point row derives actual next carries directly",point.split("have hULNext : carry u (i+1)").length-1===6&&point.split("have hTLNext : carry T (i+1)").length-1===6&&point.split("have hRLNext : carry R (i+1)").length-1===6);
 ck("main incoming hypotheses retain all three exact modes",C.heads[1].includes("(hInput : "+C.input_m+" ∨ "+C.input_b8+" ∨ "+C.input_b3+")"));
 ck("main result retains all three modes unchanged",C.main_goal.includes("("+C.input_m+" ∨ "+C.input_b8+" ∨ "+C.input_b3+")"));
 ck("physical room is explicit y+2<A with same widths",C.heads[1].includes("(hRoom : y+2<A)")&&C.heads[1].includes("(hEA : E=A+1) (hLE : L=E+1)"));
 ck("same selected exit and prefix retained",C.heads[1].includes("(hBefore : y<selected) (hSelected : selected<L)")&&C.heads[1].includes("(hPrefix : ∀ v, y+1≤v → v<selected →"));
 ck("b may equal selected; same cover is derived including equality",incoming.includes("have hBLe : b≤selected := Nat.succ_le_of_lt hBefore")&&incoming.includes("same_selected_cover Q b b selected (by omega) hBLe hPrefix hExit"));
 ck("same selected nonnine and nine conclusions distinguished",incoming.includes("same_exit_after_entry_nine Q b selected hNine hBLe hExit")&&incoming.includes("same_selected_non_nine Q b b selected (by omega) hBLe hPrefix hNonNine"));
 ck("common E balance uses correctly reversed E column",incoming.includes("have hEColumn := (column_equation e b).symm")&&incoming.includes("hEEntry hEColumn hEGrowth"));
 ck("balanced E digit retains all three quotient ranges including E9",C.parts.digit_helpers.includes("by_cases hSmall : e≤8")&&C.parts.digit_helpers.includes("by_cases hNine : e=9")&&C.parts.digit_helpers.includes("rw [hNine,nine_quotient inner hInner] at hBack"));
 ck("all current reflected and low bits are actual rows",incoming.includes("have hEBack := back_equation e E b he hbE")&&incoming.includes("have hELRec : carry e c=(e b+carry e b)/10 := by rfl")&&incoming.includes("change beta=(a b+gamma)/10 at hABack"));
 ck("aligned A offset consumers retain Foundation forward orientation",incoming.includes("have hAColumn := column_equation a b\n  change output a b+10*ell=a b+carry a b at hAColumn")&&incoming.includes("have hAColumnC := column_equation a c"));
 ck("mismatch A scalar receives exactly a reversed copy",incoming.includes("have hAColumnM := hAColumn.symm")&&incoming.includes("hABackM hALRec hAColumnM hEFromA hEProfile.1 hECarry hURange.2"));
 ck("E1/A9 mismatch mode keeps actual beta0 and nextLow0",C.heads[1].includes("e b=u b+8 ∧ a b+2=u b ∧ epsilon=1 ∧ beta=0 ∧ ell=0"));
 ck("both regular A offsets remain independent conclusions",C.heads[1].includes("a b+beta+8=e b+10*ell")&&C.heads[1].includes("a b+beta+3=e b+10*ell ∧ e b≤13"));
 ck("extra two-column route is conditional only on B3 and Ub9",incoming.includes("have hB3Profile : "+C.input_b3+" →")&&incoming.includes("intro hUNine")&&C.route_goal.length>0&&C.heads[1].includes("(u b=9 → ("));
 ck("B3 supplies E upper13 from actual A growth",incoming.includes("(e b) (output a b) (a y) alpha beta 3\n      (output_bounded a b) hBeta hAY hAGrowth"));
 ck("Ub9 route selects E8 without dropping unrelated E17 cases",incoming.includes("eight_under_thirteen (e b) epsilon hERelNine hEUpper"));
 ck("A b base5 uses same quotient and low recurrence",incoming.includes("cancel_balance_offset (a b) beta 3 5 ell hABalanceEight")&&incoming.includes("(a b) alpha gamma beta ell 5"));
 ck("next U lower8 comes from same E8 growth",incoming.includes("eight_growth_lower (u c) (output e c) (e b) epsilon nu\n      hEBEight hEpsilonZero hEGrowthC"));
 ck("next c point uses actual six cuts supplied at b",incoming.includes("u L c hu hcL hU0 hT0 hR0 hULC hUBC hTLC hTBC hRLC hRBC hLowerC"));
 ck("c is strictly before the same selected exit",incoming.includes("have hCLe : c≤selected := Nat.succ_le_of_lt hBBefore")&&incoming.includes("same_exit_after_entry_nine Q c selected hQCNine hCLe hExit"));
 ck("c E column orientation is explicit",incoming.includes("have hEColumnC := (column_equation e c).symm")&&incoming.includes("hEPair hEColumnC hEGrowthCNine"));
 ck("same A base5 supplies E c lower4",incoming.includes("(e c) (output a c) (a b) beta gamma hBeta hABase.1 hAGrowthC"));
 ck("E c1 is excluded only within the conditional route",incoming.includes("one_ten_above_three (e c) nu hECProfile.1 hNu hECLower"));
 ck("A c base5 uses forward column equality and real quotient cuts",incoming.includes("5 hAColumnC hAGrowthC hAOffsetC")&&incoming.includes("(a c) beta (carry a (A-(c+1))) gamma (carry a (c+1)) 5"));
 ck("all route fields returned in the exact public order",incoming.includes("exact ⟨hBPoint,hBBefore,hEBEight,hEpsilonZero,hELCZero,hABase.1,hABase.2,\n      hCPoint,hCBefore,hECTen,hNuOne,hELNextOne,hACBase.1,hACBase.2⟩"));
 ck("complete parent modes/point/common balances/conditional branches returned",incoming.includes("exact ⟨hInput,hBefore,hSelected,hBLe,hPoint,hAlpha,hBeta,hGamma,hEpsilon,hNu,\n    hEProfile.1,hEProfile.2,hBeforeIf,hAtIf,hMProfile,hB8Profile,hB3Profile⟩"));
 ck("only three direct calls reuse the existing lower-eight endpoint",source.split("ElevenFiveFourMirroredFourteenAdvance.physical_low_one_one_zero_lower_eight").length-1===3);
 ck("no old preceding U14 history endpoint is called",!source.includes("physical_mirrored_fifteen_fourteen_following")&&!C.heads[1].includes("u y=14"));
 ck("literal source guard has no admissions, new axioms, native decision or custom elaboration",!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|elab|macro_rules)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 ck("guard options remain finite and explicit",source.includes("set_option maxRecDepth 100000")&&source.includes("set_option maxHeartbeats 4000000")&&!/(?:maxHeartbeats\s+0|maxRecDepth\s+0|linter\.[A-Za-z]+\s+false)/.test(source));
 ck("recorded zero new native/provider/ref/search activity",packet.native_runs===0&&packet.assignment_searches===0&&J("PROVENANCE.json").execution.native_runs===0&&J("PROVENANCE.json").execution.original_intakes===0);
 const findings=[
  ["scope","Two physical endpoints use only the same actual rows, admissibility, three nongrowth clocks and actual carry locations. The first supplies a seven-row point; the second keeps three incoming modes and a selected exit."],
  ["small-large","At U>=8, the existing lower-eight theorem gives the last U9 row directly. At U<=7 the proof derives the other six rows from actual quotient/emission equations; no scalar assignment search occurs."],
  ["T-wrap","T-back0 yields T<=9. The T9 case forces theta0,R9,phi1,Q9,U4,eta0; it remains a separate row."],
  ["R-wrap","For T<=8 the R equation is linear. R-back1 gives R>=9; its R9 wrap forces phi1,Q9,T4,theta0,U1,eta1 and remains explicit."],
  ["middle","For R>=10, both mod-add-div identities reduce Q to Q+20=2R+phi. The four Q values then force exactly the U2/Q9 and three U3/Q10,11,14 correlated rows."],
  ["next-carries","Each small row derives all three next low carries directly from carry's recurrence. All three reflected cuts remain the actual eta/theta/phi locations."],
  ["selected-cover","b=y+1<=selected is allowed to be equality. The same prefix supplies Qb9 before selected, while the selected certificate supplies Q10/11/14 at equality."],
  ["E-balance","For Eprevious1/back0/low0 or Eprevious10/back1/low1, the growing identity plus the reversed column equation gives Eb+1+epsilon=Ub+10*ELnext."],
  ["E-wrap","The digit lemma separately handles Eb<=8,Eb9,Eb>=10. The Eb9 case is retained, forcing the consistent Ub1/epsilon1/nextLow1 combination; no modulo alias is silently removed."],
  ["common-E","Actual low/back quotient identities give Eb+1=Ub+9epsilon and E-low(c)=epsilon. The five actual bit bounds remain part of the public result."],
  ["mismatch-mode","For E_y1/A_y9, actual A-back_b0 and A-low_b1 give Ab<=9. Ab9 would force Eb9 and epsilon0, contradicting Ub<=9. Therefore Eb=Ub+8,Ab+2=Ub,epsilon1,beta0,ell0."],
  ["B8-mode","The A8/17 mode retains the subtraction-free relation Ab+beta+8=Eb+10ell. It is not incorrectly identified with the A3/12 mode."],
  ["B3-mode","The A3/12 mode retains Ab+beta+3=Eb+10ell. Actual output<=9 and beta<=1 imply Eb<=13."],
  ["conditional-E8","Only in the B3 mode with Ub9 does Eb+1=9+9epsilon and Eb<=13 force Eb8/epsilon0. Both E1/A9 and B8 modes survive elsewhere."],
  ["conditional-A5","The same A quotients then give Ab=5+9beta and A-low(c)=beta. This is a complete current-coordinate frame, without a preceding U14 assumption."],
  ["next-point","E_b8 with old reflected0 gives Uc>=8. The public lower-eight theorem is applied to the actual next cuts from b, yielding Uc=Tc=Rc=Qc9 and all next cuts."],
  ["same-c-exit","b<selected implies c<=selected; Qc9 contradicts the same selected Q10/11/14 cover at equality, so c<selected."],
  ["next-E10","The E c digit profile initially allows1 or10. SAME Aprevious5+9beta growth gives Ec>=4, selecting Ec10 and its reflected/next-low1."],
  ["next-A5","The forward A column identity, delayed growing balance and base5 quotient lemma give Ac=5+9gamma with next low gamma. Both Ac5 and Ac14 remain."],
  ["orientations","E b and E c column identities are explicitly reversed; the mismatch A branch reverses a copied forward identity. The regular growth_balance_offset calls correctly retain the original forward A column orientation."],
  ["provenance-audit","All13 private helper texts are exact supplied-context bytes, including current six-row/U14 R1 contexts. Both complete public types and both full2 audit renderers match all7927 bytes."],
  ["limits","This is source/API/math review with fixed supplied-row corroboration only. No native, old proof execution, provider intake, ref mutation, uniform recurrence or actual orbit realization is claimed."]
 ].map(([id,finding])=>({id,finding}));
 return{schema:"p196-independent-physical-source-review-v1",status:"PASS_FULL2_POST_U14_SEVEN_ROWS_AND_CONDITIONAL_ROUTE_NATIVE_PENDING",reviewer:"support_witness_lean",packet:P(packetRaw),module:C.module,endpoints:meta.endpoints,imports:meta.imports,source:{path:meta.source.path,...P(source)},audit:{path:"ImportedAudit.lean.txt",...P(audit)},checks_passed:checks.length,checks,mathematical_findings:findings.length,findings,public_headers:C.heads,full_imported_type_pins:examples.map(P),supplied_literal_rows:supplied,file_pins:filePins,prior_reviews:[P(F["context/FourteenAdvance.independent_review.json"]),P(refs.sixReview),P(refs.u14Review)],source_corrections_requested:[],execution:{pure_js_reviewer_executed:true,author_checker_executed:false,generated_controller_executed:false,lean_or_python_executed:false,native_runs:0,old_native_runs:0,provider_requests:0,ref_mutations:0,assignment_searches:0},limitations:["Canonical native verification remains pending.","Completeness relies on the displayed symbolic proof candidate; literal row substitution is corroboration only.","The two-column conditional route is not a closed induction or global orbit occurrence."]};
}
