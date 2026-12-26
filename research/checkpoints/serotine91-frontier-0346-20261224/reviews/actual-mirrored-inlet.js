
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

function reviewActualInlet(input,V){
const checks=[],p=s=>{let a=V.utf8(s);return{bytes:a.length,sha256:V.sha256(a),git_blob:V.gitBlob(a)};};
const ck=(name,ok,detail=null)=>{if(!ok)throw Error(name);checks.push({name,pass:true,detail});},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=x=>x.replace(/\s+/g,"");
const fixed=(name,s,n,sha,git)=>{let v=p(s);ck(name+" bytes",v.bytes===n);ck(name+" SHA256",v.sha256===sha);if(git)ck(name+" Git",v.git_blob===git);return v;};
const pp=fixed("actual packet",input.actual,1624149,"77cd2e7c918767c55762bf0c8c6d1900e93feb12270d8896f823f0015bad20e4","097ee36722626afca55b44f5d6b2462a092e601e");
const packet=JSON.parse(input.actual),f=packet.files;
ck("complete18 packet files",Object.keys(f).length===18);
for(const[n,r]of Object.entries(f))for(const[k,v]of Object.entries(p(r.content)))ck("file "+n+" "+k,r[k]===v);
const P="P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredExit",PN="actual196_q_sixteen_five_nine_swapped_r_five_four_mirrored_exit";
const M="P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredInlet",N="actual196_q_sixteen_five_nine_swapped_r_five_four_mirrored_inlet",C="P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore";
const source=f["ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredInlet.lean.txt"].content,audit=f["ImportedAudit.lean.txt"].content,m=JSON.parse(f["ENDPOINTS.json"].content),c=JSON.parse(f["CONSTRUCTION.json"].content),prv=JSON.parse(f["PROVENANCE.json"].content);
const sp=fixed("source",source,51857,"8b268c31baef648c03e2d1a2a2790e041260f6e1d41033fd57d8f422a1a6166e");
const ap=fixed("audit",audit,273749,"27237a46c6f3d062cb01b587008100986c33ceeae67cd109576d2000b937dba4");
const mp=fixed("metadata",f["ENDPOINTS.json"].content,279554,"73c4a2b40bb93c2020bc4c996ccc5adda8710ac97d4092457543a750916737ff");
const parent=f["context/ActualMirroredExit.lean.txt"].content,pm=JSON.parse(f["context/ActualMirroredExit.ENDPOINTS.json"].content),pc=JSON.parse(f["context/ActualMirroredExit.CONSTRUCTION.json"].content);
const parentPin=fixed("retained actual parent",parent,43109,"79b2fce69ab6adcdf9517545a46a517b5da4f9e8e942b44d614f2459a5dac644","a0ea14427c0584ea9f89e6e5125772d140238dd4");
const core=f["context/MirroredInletCore.lean.txt"].content,corePacket=JSON.parse(input.core),coreReview=JSON.parse(input.coreReview);
ck("core exact reviewed source",core===corePacket.files["ElevenFiveFourMirroredInletCore.lean.txt"].content);
ck("core exact reviewed metadata",f["context/MirroredInletCore.ENDPOINTS.json"].content===corePacket.files["ENDPOINTS.json"].content);
ck("current complete core190+18",coreReview.check_count===190&&coreReview.finding_count===18&&eq(coreReview.source,p(core)));
ck("source metadata pin",eq(m.source,sp)&&eq(c.source,sp));
ck("audit metadata pin",eq(m.audit,ap)&&eq(c.audit,ap));
ck("parent provenance exact",eq(prv.actual_parent_source,parentPin));
ck("parent context metadata source",pm.source.sha256===parentPin.sha256&&pm.source.bytes===parentPin.bytes);
ck("new endpoint metadata",m.module===M&&eq(m.endpoints,[M+"."+N])&&eq(m.imports,[P,C]));
const getType=(s,n)=>{let i=s.indexOf("theorem "+n+"\n")+"theorem ".length+n.length+1;return s.slice(i,s.indexOf(" := by\n",i));};
const pt=getType(parent,PN),nt=getType(source,N),split=x=>{let i=x.indexOf(" :\n");return[x.slice(0,i),x.slice(i+3)];};
const[params,oldGoal]=split(pt),[newParams,newGoal]=split(nt);
const[expandedParams,oldExpanded]=split(pm.type_examples[0].slice("example\n".length).split(" := by\n")[0]);
ck("unchanged actual parameter bytes",params===newParams&&params===pc.original_public_arguments&&params===c.original_public_arguments&&params===expandedParams,p(params));
ck("complete parent goal source identity",oldGoal===c.retained_parent_goal,p(oldGoal));
ck("complete expanded parent identity",oldExpanded===c.retained_expanded_parent_goal,p(oldExpanded));
const extra=f["NEW_CONSEQUENCE.lean.txt"].content.trimEnd(),added=f["ADDED_CONCLUSION.lean.txt"].content.trimEnd();
ck("frozen added text",added===c.added_conclusion);
ck("frozen new consequence",extra===c.new_consequence&&extra===c.expanded_new_consequence);
ck("entire old selected result retained",added===pc.added_conclusion.slice(0,-1)+" ∧\n"+extra+")");
ck("entire old expanded selected result retained",c.expanded_added_conclusion===pc.expanded_added_conclusion.slice(0,-1)+" ∧\n"+extra+")");
ck("entire old nested run retained",c.new_piece===pc.new_piece.slice(0,-1)+" ∧\n"+extra+")");
ck("entire old expanded nested run retained",c.expanded_new_piece===pc.expanded_new_piece.slice(0,-1)+" ∧\n"+extra+")");
ck("full parent first conjunct exact",newGoal==="    (\n"+oldGoal+"\n    ) ∧ (\n"+added+"\n    )");
const newExpanded="    (\n"+oldExpanded+"\n    ) ∧ (\n"+c.expanded_added_conclusion+"\n    )";
const example="example\n"+params+" :\n"+newExpanded+" := by\n  exact "+M+"."+N+" t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n";
ck("complete expanded audit example",eq(m.type_examples,[example]));
const opens=pm.audit_header.slice(pm.audit_header.indexOf("\n")+1),header="import "+M+"\n"+opens;
ck("inherited full audit environment",m.audit_header===header);
ck("native audit render",header+example+"\n#print axioms "+M+"."+N+"\n"===audit);
ck("canonical audit render",header+example.trimEnd()+"\n\n#print axioms "+M+"."+N+"\n"===audit);

let ch=core.slice(core.indexOf("theorem physical_five_four_mirrored_inlet"));ch=ch.slice(0,ch.indexOf(" := by"));
const coreResult=ch.slice(ch.indexOf("    u k=9 ∧")+4).replace(/\b(a|e)\b/g,x=>"(columnSum "+x+" "+(x==="a"?"A":"E")+")");
ck("literal full twenty-field core result",coreResult===c.core_result_literal,p(coreResult));
const generic=pc.generic_added_conclusion;
let exitFields=generic.slice(generic.indexOf("∃ t, ")+"∃ t, ".length,-2).trim();
ck("all original exit fields",norm(exitFields)===norm(c.accepted_selected_exit_fields));
let selectedFields=exitFields.replace(/\bt\b/g,"selected");
ck("selected-name alpha inverse",norm(selectedFields.replace(/\bselected\b/g,"t"))===norm(exitFields));
const expected="(u (((x+2)+n)+1)=5 → (let i := ((x+2)+n)\nlet j := (i+1)+1\nlet m := j+1\nlet k := m+1\nQ j=4 → Q m=9 → ("+coreResult+") ∧ (let S := nextColumns Q L\nlet Z := nextColumns S (L+1)\n∀ selected, ("+selectedFields+") → k<selected)))";
ck("independent entire added implication",norm(extra)===norm(expected));
for(const t of ["k≤selected","selected<L","Q selected=10 ∨ Q selected=11 ∨ Q selected=14","Q (selected-1)=9","carry Q selected=0","carry Q (L-(selected-1))=1","carry S selected=1","carry S (L+1-selected)=0","carry Z selected=1","carry Z (L+1-selected)=0","∀ p, k≤p → p<selected → Q p=9"])ck("retained selected field "+t,norm(extra).includes(norm(t)));
const proof=f["PUBLIC_PROOF.lean.txt"].content.trimEnd()+"\n",helpers=f["NEW_HELPERS.lean.txt"].content.trimEnd()+"\n\n";
const copied=parent.slice(parent.indexOf("private theorem five_exit_is_interior"),parent.indexOf("theorem "+PN));
ck("copied original terminal helper",source.includes(copied)&&copied.includes("i+1<A/2"));
const pre="import "+P+"\nimport "+C+"\n\n/-! Retain the full actual mirrored-exit parent. On its SAME U5/Q4/Q9 branch,\nderive the next incoming profile from the actual A/E producers. Strengthen every\nalready supplied exit witness without choosing another exit or adding room. -/\nnamespace "+M+"\n"+opens;
ck("independent complete source reconstruction",pre+copied+helpers+"theorem "+N+"\n"+params+" :\n"+newGoal+" := by\n"+proof+"\n#print axioms "+N+"\n\nend "+M+"\n"===source);
const matches=(s,r)=>[...s.matchAll(r)].map(x=>x[1]);
ck("exact five declarations",eq(matches(source,/^(?:private )?theorem (\w+)/gm),["five_exit_is_interior","selected_entry_room","select_mirrored_nine_row","same_exit_after_entry_nine",N]));
ck("single public theorem",eq(matches(source,/^theorem (\w+)/gm),[N]));
ck("two exact imports",eq(matches(source,/^import (.+)$/gm),[P,C]));

ck("same actual caller",proof.includes("t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal"));
ck("same supplied canonical quantifiers",added.includes("∀ (f a e : Nat → Nat) (F A E : Nat),")&&added.includes("Canonical (orbit 196 (t-3)) f F")&&added.includes("Canonical (orbit 196 (t-2)) a A")&&added.includes("Canonical (orbit 196 (t-1)) e E"));
ck("same x/r selected once",proof.split("hparent.2 h16 hU10 hQ11 f a e F A E hf ha he").length===2);
ck("same n selected once",proof.split("hRun hQNextNine hThirteen").length===2);
const outer="hL30,x,r,hxr,hx13,hcenter,hr,hState,hFour,hBefore,hProfiles,\n    hEA,hLE,hroomA,hroomE,hroomL,hQPorts,hQProfile,hAfter,hNo,hNext,hSecondGap,hNoSecond";
const inner="hEightSeed,hPhaseFour,hFA,hfg,hag,heg,hfa,hae,heu,hFrame,\n    n,hn,hFrameN,hExit,hEarlier,hPoints,hTerminal,hFiveFollowing,hReturned,hReturnedWidth,hFourFollowing,hMirrored";
ck("all old outer fields received",proof.includes("obtain ⟨"+outer+",hRun⟩ :="));
ck("all old outer fields returned",proof.includes("refine ⟨"+outer+",?_⟩"));
ck("all old inner fields received",proof.includes("obtain ⟨"+inner+"⟩ :="));
ck("all old inner fields returned",proof.includes("refine ⟨"+inner+",?_⟩"));
for(const t of ["change carry u L=0 at hcU","change carry T L=0 at hcT","change carry R L=0 at hcR"])ck("normalized actual clock "+t,proof.includes(t));
ck("old U5 guard",proof.includes("intro hFive")&&extra.includes("u (((x+2)+n)+1)=5 →"));
ck("old Q4/Q9 guards",proof.includes("intro hQFour hQNine")&&extra.includes("Q j=4 → Q m=9 →"));
ck("no new public room",!params.includes("hRoom")&&!params.includes("k<A"));
ck("room internally derived",proof.includes("selected_entry_room A x n hx13 hBeforeExit"));
ck("room helper exact index",helpers.includes("(hx : 13≤x) (hBefore : ((x+2)+n)+1<A/2)")&&helpers.includes("((((x+2)+n)+1)+1)+1+1<A"));
ck("same terminal interior helper",proof.includes("(ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n) hTerminal hFive"));
ck("all seven rows considered",helpers.includes("rcases hRows with h1 | h2 | h3 | h4 | h5 | h6 | h7"));
for(const[i,q]of[[1,5],[2,6],[3,7],[5,14],[6,15],[7,16]])ck("typed Q alias row "+i,helpers.includes("have hq : Q m="+q+" := h"+i+".2.2.2.1"));
ck("row4 exact carry projections",helpers.includes("exact ⟨h4.1,h4.2.2.2.2.1,h4.2.2.2.2.2.1,h4.2.2.2.2.2.2⟩"));
ck("same normalized nine hypothesis",helpers.includes("change Q m=9 at hNine"));
ck("next lows retained",helpers.includes("exact ⟨hSelected.1,hSelected.2.1,hSelected.2.2.1,hSelected.2.2.2,hUL,hTL,hRL⟩"));

const required=[
["have hQ4 := (hFourFollowing hFive).2 hQFour","existing Q4 consequence"],
["hOutput,hEAt,_hELM,hEBM,hELK,_hALM,hAAt,hALK,_hABMBound","nineteen-field profile projection"],
["change ElevenSixFourteenSwappedRFiveFourFollowing.FiveFourOutputProfile u L m at hOutput","same output profile"],
["change columnSum e E m=u m+5 at hEAt","same E identity"],
["change carry (columnSum e E) (E-m)=1 at hEBM","same previous E-back"],
["change carry (columnSum e E) k=1 at hELK","same current E-low"],
["change columnSum a A m=u m+9*carry (columnSum a A) (A-m) at hAAt","same A identity"],
["change carry (columnSum a A) k=carry (columnSum a A) (A-m) at hALK","same A-low correlation"],
["hEAt.trans (congrArg (fun z : Nat => z+5) hUMFive)","E10 from same U5"],
["hAAt.trans (congrArg (fun z : Nat => z+9*carry (columnSum a A) (A-m)) hUMFive)","both previous A aliases"],
["NormalizationBridge.canonical_admissible (orbit 196 (t-2)) a A ha","same canonical A"],
["NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he","same canonical E"],
["NormalizationBridge.canonical_admissible (orbit 196 t) d L hd","same canonical current"],
["haAdm heAdm hu hEA hLE hag heg hae heu hcU hcT hcR hkA","unchanged widths clocks and maps"],
["hEPrevious hEBM hELK hAPrevious hALK hULK hUBK hTLK hTBK hRLK hRBK","all physical core arguments"],
["refine ⟨hInlet,?_⟩","whole core result"],
["intro selected hSelectedExit","universal same selected exit"],
["hInlet.2.2.2.1 hSelectedExit.1 hSelectedExit.2.2.1","correct Q9 and selected field projections"]
];for(const[x,n]of required)ck(n,proof.includes(x));
ck("one physical core call",proof.split("ElevenFiveFourMirroredInletCore.physical_five_four_mirrored_inlet").length===2);
ck("no replacement canonical choice",!proof.includes("canonical_exists")&&!proof.includes("Classical.choose"));
ck("no replacement selected exit",!proof.includes("obtain ⟨selected")&&!extra.includes("∃ selected"));
ck("no new selected half bound",!extra.includes("selected<A/2")&&!extra.includes("t<A/2"));
ck("no new parity in Q4 clause",!extra.includes("%2"));
ck("old odd terminal retained",added.includes("OddCenterExitProfile"));
ck("old Q9 parity retained conditionally",added.includes("40+2*r+2*n≤L ∧ 2*x+2*n+14≤L")&&added.includes("r%2=0 ∧ n%2=0"));
ck("no public scalar automation",!/\b(omega|decide|native_decide)\b/.test(proof));
ck("strict exit proof retains equality case",helpers.includes("by_cases hSame : k=t")&&helpers.includes("have hQt : q t=9 := hSame ▸ hNine")&&helpers.includes("rcases hExit with hTen | hEleven | hFourteen <;> omega"));
const q4Pin=fixed("Q4 R1 exact API source",input.q4,23527,"31d8ea7c860e2261379e278481f045069f03a056ccc0aaa65d7a9784b8ac99db");
const definition=n=>{let i=input.q4.indexOf("def "+n);return input.q4.slice(i,input.q4.indexOf("\n\n",i));};
const outputProfile=definition("FiveFourOutputProfile"),nextProfile=definition("FiveFourNextProfile");
ck("seven-row definition current actual cuts",outputProfile.includes("let eta := carry u (L-(m+1))")&&outputProfile.includes("let theta := carry T (L-(m+1))")&&outputProfile.includes("let phi := carry R (L-(m+1))"));
const rows=[...outputProfile.matchAll(/\(u m=(\d+) ∧ T m=(\d+) ∧ R m=(\d+) ∧ Q m=(\d+) ∧ eta=(\d+) ∧ theta=(\d+) ∧ phi=(\d+)\)/g)].map(x=>x.slice(1).map(Number));
const expectedRows=[[5,11,2,5,0,0,1],[5,11,3,6,0,1,0],[5,11,3,7,0,1,1],[5,12,4,9,1,0,1],[6,13,7,14,0,1,0],[6,13,7,15,0,1,1],[6,14,8,16,1,0,0]];
ck("all seven exact retained rows",eq(rows,expectedRows));
ck("only row4 has Q9",rows.filter(x=>x[3]===9).length===1&&rows[3][0]===5);
ck("output successor low cuts",outputProfile.includes("carry u (m+1)=0 ∧ carry T (m+1)=1 ∧ carry R (m+1)=0"));
ck("next-profile exact E/A identities",nextProfile.includes("e m=u m+5 ∧ carry e m=0 ∧ carry e (E-m)=1 ∧ carry e (m+1)=1")&&nextProfile.includes("a m=u m+9*carry a (A-m)")&&nextProfile.includes("carry a (m+1)=carry a (A-m)"));
const fp=fixed("Foundation",input.foundation,218799,"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57");
let fi=input.foundation.indexOf("theorem canonical_admissible"),canonicalAPI=input.foundation.slice(fi,input.foundation.indexOf(":=",fi)).trimEnd();
ck("canonical admissibility exact API",canonicalAPI.includes("(hc : Canonical n d L) : Admissible L (columnSum d L)"));

const abstract=/\b(?:AfterFourNine\w+|NineRunState|OutgoingNineProfile|FirstFourPhaseProfile|AfterFourOutgoingProfile|AfterFourEProfile|AfterFourAProfile|OrdinaryNinePorts|OrdinaryNineStepProfile|SwappedRFrame|SwappedRPoint|OddCenterExitProfile|FiveFollowingProfile|FiveNineReturnProfile|FiveFourNextProfile|FiveFourOutputProfile|FourTailPoint)\b/;
ck("full audit contains no unexpanded profile",!abstract.test(example));
function strip(x){let out="",i=0,d=0;while(i<x.length){if(x.startsWith("/-",i)){d++;i+=2;continue;}if(d){if(x.startsWith("-/",i)){d--;i+=2;}else{if(x[i]==="\n")out+="\n";i++;}continue;}if(x.startsWith("--",i)){let j=x.indexOf("\n",i);i=j<0?x.length:j;continue;}if(x[i]==='"'){out+='""';i++;while(i<x.length){if(x[i]==="\\"){i+=2;continue;}if(x[i++]==='"')break;}continue;}out+=x[i++];}return out;}
for(const[label,raw]of[["source",source],["audit",audit]]){let x=strip(raw);for(const t of ["sorry","admit","native_decide","run_cmd","run_elab","run_meta","addDecl","addAndCompile","implemented_by","unsafe","modifyEnv","setEnv","initialize","builtin_initialize","elab_rules","elab","#eval"])ck(label+" guard "+t,!new RegExp("(?<![\\w.'])"+t+"(?![\\w'])","m").test(x));ck(label+" no axiom declaration",!/^\s*(?:private\s+|protected\s+)?axiom\s/m.test(x));ck(label+" no extern or debug option",!/@\[\s*extern|set_option\s+debug\./m.test(x));ck(label+" balanced parentheses",(x.match(/\(/g)||[]).length===(x.match(/\)/g)||[]).length);}
ck("frozen provenance native0",packet.new_native_runs===0&&prv.native_executions===0&&prv.old_native_executions===0&&prv.assignment_searches===0&&prv.ref_mutations===0);
ck("frozen parent pending status preserved",prv.actual_parent_independent_status==="PENDING");
const findings=[
"The complete actual mirrored-exit parent is the literal first conjunct. Its original caller parameters and supplied canonical F/A/E rows are byte-identical; no new actual premise is introduced.",
"The same x/r pair is obtained once from the original parent and returned with every original outer field. The same n is obtained once from its run and returned with the entire original nested conclusion.",
"The old finite exit, odd U4 terminal family, all earlier points, return profiles, conditional return widths/parities, seven Q4 rows and original mirrored-exit supplier remain unchanged.",
"The only added implication lies inside the old Q(x+1)=9 and U(x+2)=13 branch, then requires the existing selected U5, Q_j4 and Q_m9 guards.",
"The copied five_exit_is_interior helper retains the same terminal disjunction. U5 excludes its old odd-center U4 alternative, giving the unchanged i+1<A/2 bound.",
"Writing i=x+2+n≥15, that bound yields A≥2i+4 and k=i+4<A. Thus physical room is derived internally from the retained witness; no new k<A or age assumption appears publicly.",
"The seven-row selector retains every alternative and types each non-nine coefficient as Q m before contradiction. Q_m9 uniquely selects row4: U5,T12,R4 with next reflected bits(1,0,1).",
"The inherited output profile supplies next lows(0,1,0). The selector preserves these same actual cuts in the order required by the physical core.",
"At m the SAME E identity E_m=U_m+5 gives E10, while A_m=U_m+9*Aback_m retains both A5/14 aliases. The actual E-back1, E-low-at-k1 and A-low-at-k=Aback_m are passed unchanged.",
"Canonical admissibility uses the originally supplied witnesses at t-2,t-1,t. It selects no replacement digit witness and does not alter the original time indices.",
"The physical core receives the original two growth maps, consecutive widths, three normalized nongrowth clocks and all actual inlet carry arguments. Its invocation occurs exactly once.",
"All20 physical output fields are retained literally after the A/E columnSum substitutions. No additional scalar proof, free carry input or realization claim is introduced by this consumer.",
"The original selected exit supplier remains intact. A new universal implication applies to every selected satisfying its whole original field list; no alternative exit is chosen.",
"The selected field list keeps the entry bound, width bound, coefficient10/11/14 cover, previous Q9, all six Q/S/Z carry constraints and the complete intervening-nine certificate.",
"The core gives Q_k9. If a selected exit equalled k, its10/11/14 coefficient would contradict9; together with k≤selected this proves k<selected for that same witness.",
"The exact final projections use core field4 for Q_k9, selected field1 for k≤selected and selected field3 for its exit cover. Every other selected condition remains present in the implication.",
"The Q4 branch gains no invented parity or half-width condition. Previously retained Q9 return parity facts stay under their original guard, and all original odd/boundary cases survive.",
"The source is independently reconstructed, and the full expanded audit is assembled from the exact prior expanded parent plus the literal new implication. Both audit renderers give the same273749 bytes.",
"All18 frozen file bodies, exact source/type metadata, whole proof, copied helper, primary Q4 profiles and Foundation canonical API were checked. No author generator or Lean execution occurred.",
"The actual parent was marked independent-review pending in the frozen provenance; this review preserves that history and certifies the new attachment and its exact API binding, not a new acceptance of the parent.",
"This review was completed from immutable cloud bytes while the host remained offline. Old compilations, replays and native executions remain zero; no host probe, assignment search, controller execution or ref mutation occurred."
];
return{schema:"serotine91-actual-five-four-mirrored-inlet-independent-full1-review-v1",status:"PASS_COMPLETE_ACTUAL_ATTACHMENT_FULL1_SAME_X_R_N_AND_EVERY_SELECTED_EXIT_NO_NATIVE",reviewer:"support_witness_lean",source_author:"direct196_frontier",packet:pp,source:sp,audit:ap,metadata:mp,module:M,endpoint:M+"."+N,full_type_audits:1,original_public_arguments:params,public_argument_pin:p(params),retained_parent_source:parentPin,retained_parent_goal:p(oldGoal),retained_expanded_parent_goal:p(oldExpanded),complete_public_type:p(nt),complete_expanded_audit_type:p(example),added_conclusion:added,new_consequence:extra,physical_core_literal:coreResult,selected_exit_fields:exitFields,public_proof:p(proof),new_helpers:p(helpers),copied_terminal_helper:p(copied),core_full_review:{...p(input.coreReview),checks:190,findings:18},q4_api_source:q4Pin,profile_definitions:{FiveFourOutputProfile:outputProfile,FiveFourNextProfile:nextProfile},foundation:fp,canonical_admissibility_api:canonicalAPI,check_count:checks.length,checks,finding_count:findings.length,findings,executions:{static_javascript_review:true,source_builder:false,lean:false,native_checker:false,generated_controller:false,old_compilations:0,old_replays:0,old_native:0,assignment_searches:0,inverse_orbit_queries:0,host_probes:0,ref_mutations:0},local_complete_report_claimed:false,canonical_acceptance_claimed:false,native_success_claimed:false};
}
function runActualInletReview(input){return reviewActualInlet(input,{utf8,sha256,gitBlob});}
