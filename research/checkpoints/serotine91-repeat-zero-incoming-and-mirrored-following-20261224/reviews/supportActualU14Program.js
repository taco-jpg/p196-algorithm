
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


function reviewActualFourteenSuccessor(packetRaw,refs){
 const cache=new Map(),P=t=>{if(cache.has(t))return cache.get(t);const b=utf8(t),p={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};cache.set(t,p);return p;},same=(a,b)=>canon(a)===canon(b),pinOnly=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),raw=x=>typeof x==="string"?x:x.content;
 const checks=[],ck=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,passed:true});};
 const packet=JSON.parse(packetRaw),F=Object.fromEntries(Object.entries(packet.files).map(([k,v])=>[k,raw(v)])),J=n=>JSON.parse(F[n]),C=J("CONSTRUCTION.json"),meta=J("ENDPOINTS.json");
 const sourceName=C.module.split(".").pop()+".lean.txt",source=F[sourceName],audit=F["ImportedAudit.lean.txt"];
 const pp=JSON.parse(refs.parentPacket),PF=Object.fromEntries(Object.entries(pp.files).map(([k,v])=>[k,raw(v)])),PC=JSON.parse(PF["CONSTRUCTION.json"]),pm=JSON.parse(PF["ENDPOINTS.json"]),parentSource=PF[PC.module.split(".").pop()+".lean.txt"];
 const gp=JSON.parse(refs.genericPacket),GF=Object.fromEntries(Object.entries(gp.files).map(([k,v])=>[k,raw(v)])),GC=JSON.parse(GF["CONSTRUCTION.json"]),gm=JSON.parse(GF["ENDPOINTS.json"]),genericSource=GF["ElevenFiveFourMirroredFifteenFourteenFollowing.lean.txt"];
 const parentReview=JSON.parse(refs.parentReview),genericReview=JSON.parse(refs.genericReview);
 ck("current whole immutable 25-file actual packet",same(P(packetRaw),{bytes:3925884,sha256:"6dd28b0a92903306259a4b57413983e75a8d4bd46754226bb269e7a279c8579c",git_blob:"3ccf8b1d3ada02c534cbce2828c7b68984299d2f"})&&Object.keys(F).length===25);
 const filePins={};for(const [path,v]of Object.entries(packet.files)){filePins[path]=P(F[path]);ck("complete raw identity: "+path,same(filePins[path],pinOnly(v)));}
 ck("exact current source",same(P(source),{bytes:221411,sha256:"dbab20808d21e343b98f27276622d14835ffc5a720d3ceeaf1829e3e9cca11cd",git_blob:"9e7870b606902652151d160fc041078159841ca0"}));
 ck("exact full1 expanded audit",same(P(audit),{bytes:709394,sha256:"c69272288296d64cf1ad8614a18b74afdf9e1462059c9b4ccd2e2487bbb3a007",git_blob:"b9b90bdcb68cd870e2bf33bea1aba99aa071486f"}));
 ck("held whole parent source packet",P(refs.parentPacket).git_blob==="3b6ef1a891e72e8f5dfd8e8d4feb6c3419088e15");
 ck("held completed independent parent review",P(refs.parentReview).git_blob==="61121b9ee03a3a41aace4c3ee1a20f16c6ff84a0"&&parentReview.status==="PASS_FULL1_RETAINED_PARENT_SAME_SELECTED_API_NATIVE_PENDING");
 ck("independent parent report binds exact source and audit",same(pinOnly(parentReview.source),P(parentSource))&&same(pinOnly(parentReview.audit),P(PF["ImportedAudit.lean.txt"])));
 ck("embedded parent source and metadata are exact",F["context/ParentFifteenFollowing.lean.txt"]===parentSource&&F["context/ParentFifteenFollowing.ENDPOINTS.json"]===PF["ENDPOINTS.json"]);
 const projection=J("context/ParentFifteenFollowing.CONSTRUCTION_PROJECTION.json");
 ck("every embedded parent construction projection equals the actual parent",Object.entries(projection).every(([k,v])=>same(v,PC[k])));
 ck("held current physical R1 source packet",P(refs.genericPacket).git_blob==="85b341be5446b101cbabc9b541e8beb2fa1b415b");
 ck("held completed independent current physical R1 review",P(refs.genericReview).git_blob==="c9c519841d50af4ac89d2a3f58d2cd193c19d181"&&genericReview.checks_passed===113&&genericReview.mathematical_findings===18);
 ck("current physical report binds exact source and audit",same(pinOnly(genericReview.current_source),P(genericSource))&&same(pinOnly(genericReview.audit),P(GF["ImportedAudit.lean.txt"])));
 const oldPhysical=F["context/PhysicalFourteenFollowing.lean.txt"],oldGM=J("context/PhysicalFourteenFollowing.ENDPOINTS.json"),oldGC=J("context/PhysicalFourteenFollowing.CONSTRUCTION.json");
 ck("frozen original physical implementation is explicitly retained",P(oldPhysical).git_blob==="b54f369beaefc140ae76e17a9a5f5b60e0b58608");
 const twoEdits=[["have hEColumn := column_equation e y","have hEColumn := (column_equation e y).symm"],["have hAColumn := column_equation a y","have hAColumn := (column_equation a y).symm"]];
 let rebuilt=oldPhysical;for(const [b,a]of twoEdits)rebuilt=rebuilt.replace(b,a);
 ck("historical physical context rebinds by exactly the two reviewed symmetry edits",rebuilt===genericSource);
 ck("physical full public header is byte-identical through R1",oldGC.parts.public_header===GC.parts.public_header&&F["context/PhysicalFourteenFollowing.PUBLIC.lean.txt"]===GC.parts.public_header);
 ck("physical full audit and endpoint metadata type examples unchanged",same(oldGM.type_examples,gm.type_examples)&&same(pinOnly(oldGM.audit),P(GF["ImportedAudit.lean.txt"])));
 ck("module names and original 753-character public argument block retained",C.parent_module===PC.module&&C.parent_name===PC.name&&C.core_module===GC.module&&C.original_public_arguments===PC.original_public_arguments&&C.original_public_arguments.length===753);
 ck("no selected exit/carry/room premise added to public actual callers",!/\b(?:selected|hRoom|hInput|hCover)\b/.test(C.original_public_arguments));
 const parentMarker="theorem "+PC.name+"\n"+PC.original_public_arguments+" :\n",at=parentSource.indexOf(parentMarker),end=parentSource.indexOf(" := by\n",at+parentMarker.length);
 ck("entire complete parent public conclusion retained first",at>=0&&end>at&&C.retained_parent_goal===parentSource.slice(at+parentMarker.length,end));
 const emarker="example\n"+PC.original_public_arguments+" :\n",ep=pm.type_examples[0],eend=ep.indexOf(" := by\n",emarker.length);
 ck("entire expanded parent imported type retained first",ep.startsWith(emarker)&&C.retained_expanded_parent_goal===ep.slice(emarker.length,eend));
 ck("same selected parent sub-conclusion is retained then appended",C.new_piece===PC.new_piece.slice(0,-1)+" ∧\n"+C.new_consequence+")"&&C.expanded_new_piece===PC.expanded_new_piece.slice(0,-1)+" ∧\n"+C.expanded_new_consequence+")");
 ck("all surrounding canonical-row quantifiers and old conclusions are literal parent bytes",C.added_conclusion===PC.added_conclusion.slice(0,-PC.new_piece.length)+C.new_piece&&C.expanded_added_conclusion===PC.expanded_added_conclusion.slice(0,-PC.expanded_new_piece.length)+C.expanded_new_piece);
 ck("new consequence is fully explicit and separately retained",C.new_consequence===C.expanded_new_consequence&&F["NEW_CONSEQUENCE.lean.txt"]===C.new_consequence+"\n");
 ck("same selected certificate uses exact capture-avoiding renaming",C.selected_fields_alpha===PC.selected_fields_alpha&&C.accepted_selected_exit_fields===PC.accepted_selected_exit_fields&&C.selected_fields_alpha===C.accepted_selected_exit_fields.replace(/\bt\b/g,"selected")&&C.new_consequence.includes("∀ selected, ("+C.selected_fields_alpha+")")&&!/\bt\b/.test(C.new_consequence));
 const convert=s=>s.replace(/\ba\b/g,"(columnSum a A)").replace(/\be\b/g,"(columnSum e E)");
 ck("complete physical input instantiated on the same canonical A/E rows",C.physical_input===convert(GC.input_I+" ∨ "+GC.input_II));
 ck("complete physical output instantiated on the same canonical A/E rows",C.physical_goal===convert(GC.goal)&&C.new_consequence.includes(C.physical_goal));
 ck("new U14 guard is conclusion-side only",C.new_consequence.includes("u z=14 → (")&&!C.original_public_arguments.includes("u z=14"));
 ck("old q-equals-selected boundary remains literal",C.new_consequence.includes("(q=selected ∧ (Q q=10 ∨ Q q=11 ∨ Q q=14)) ∨")&&C.public_proof.includes("· exact Or.inl hAtQ"));
 ck("old s/w/z order keeps both weak-boundary positions",C.new_consequence.includes("s≤selected")&&C.new_consequence.includes("w≤selected")&&C.new_consequence.includes("z≤selected"));
 ck("all previous parent branches remain in the first conjunct",C.retained_parent_goal.includes("u z=11")&&C.retained_parent_goal.includes("u z=13")&&C.retained_parent_goal.includes("z=selected")&&C.retained_parent_goal.includes("u z≠12"));
 function declaration(s,n){
  const re=new RegExp("^(?:private )?theorem "+n+"(?=\\s)","m"),m=re.exec(s);if(!m)throw Error("Missing "+n);
  const tail=s.slice(m.index),proof=tail.indexOf(" := by");if(proof<0)throw Error("Missing boundary "+n);
  const next=tail.slice(proof+6).search(/^(?:private )?theorem |^#print axioms |^end /m);
  return{head:tail.slice(0,proof),body:(next<0?tail.slice(proof):tail.slice(proof,proof+6+next)).trimEnd()};
 }
 for(const n of ["five_exit_is_interior","same_exit_after_entry_nine","selected_fifteen_following_room"])ck("copied exact parent helper: "+n,same(declaration(C.copied_helpers,n),declaration(parentSource,n)));
 ck("only one new small private scalar helper",same([...C.new_helpers.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),["fourteen_seventeen_seven"]));
 ck("new scalar helper uses exact retained additive relations",C.new_helpers.includes("(hU : u=14) (hE : e+6=u+9*bit) (hBit : bit=1)")&&C.new_helpers.includes("(hA : a+7=u) : e=17 ∧ a=7"));
 const proof=C.public_proof;
 ck("one complete immediate-parent theorem application",proof.includes(C.parent_name+"\n      t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal")&&proof.split(C.parent_name).length-1===1);
 ck("whole parent is first returned conjunct",proof.includes("refine ⟨hparent,?_⟩"));
 ck("three actual nongrowth aliases normalized before downstream use",["change carry u L=0 at hcU","change carry T L=0 at hcT","change carry R L=0 at hcR"].every(x=>proof.includes(x)));
 ck("same x/r/n witness projections are retained",proof.includes("obtain ⟨hL30,x,r,hxr,hx13,hcenter,hr,hState,hFour,hBefore,hProfiles,")&&proof.includes("n,hn,hFrameN,hExit,hEarlier,hPoints,hTerminal,hFiveFollowing"));
 ck("old final hFifteenFollowing is retained before the new goal",proof.includes("hThirteenAdvance,hSFollowing,hTenFollowing,hFifteenFollowing,?_⟩"));
 ck("actual offset chain is explicit through y=z+1",[
  "let i := ((x+2)+n)","let j := (i+1)+1","let m := j+1","let k := m+1","let p := k+1","let q := p+1","let v := q+1","let s := v+1","let w := s+1","let z := w+1","let y := z+1"
 ].every(x=>proof.includes(x)));
 ck("parent six-row result reused at the same selected variable",proof.includes("hFifteenFollowing hFive hQFour hQNine selected\n    hSelectedExit hBeforeSelected hUPThirteen"));
 ck("all five incompatible U rows are discharged by literal equalities",proof.split("(14 : Nat)≠11").length-1===3&&proof.split("(14 : Nat)≠12").length-1===1&&proof.split("(14 : Nat)≠13").length-1===5);
 ck("sixth U14 row gives exact next low110/back001 and Qz9",proof.includes("exact ⟨hQ,hUL,hUB,hTL,hTB,hRL,hRB⟩")&&projection.physical_goal.includes("u z=14 ∧ T z=9 ∧ R z=9 ∧ Q z=9 ∧ carry u (L-(z+1))=0 ∧ carry T (L-(z+1))=0 ∧ carry R (L-(z+1))=1 ∧ carry u (z+1)=1 ∧ carry T (z+1)=1 ∧ carry R (z+1)=0"));
 ck("z strictly precedes same selected by Q9 versus exit cover",proof.includes("same_exit_after_entry_nine Q z selected\n      hQZNine hZLe hExitAt"));
 ck("both old E15 predecessor aliases supply the same retained E8 profile",proof.split("exact Or.inl ⟨hEEight,hEpsilonZero,hELow.trans hEpsilonZero,hAValue,hALow⟩").length-1===2);
 ck("old E6 mismatch branch carries actual A-back_z0",projection.physical_goal.includes("(columnSum a A) w=9 ∧ carry (columnSum a A) (A-w)=0 ∧ carry (columnSum a A) (A-z)=0 ∧ carry (columnSum a A) z=1")&&proof.includes("have hAZero : carry (columnSum a A) (A-z)=0 := hOld.2.2.2.2.2.1"));
 ck("E17/A7 branch derives only exact additive consequences",proof.includes("fourteen_seventeen_seven (u z) (columnSum e E z) (columnSum a A z)\n            (carry (columnSum e E) (E-z)) hUZFourteen hERel hEpsilonOne hARel"));
 ck("E low is transported by its retained actual reflected equality",proof.includes("hELow.trans hEpsilonOne")&&proof.includes("hELow.trans hEpsilonZero"));
 ck("room is derived from the same selected U5 terminal certificate",proof.includes("(ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n) hTerminal hFive")&&proof.includes("selected_fifteen_following_room A x n hx13 hBeforeExit\n    change z+1<A at hIncomingRoom"));
 ck("all three actual admissibilities use the supplied canonical rows",[
  "NormalizationBridge.canonical_admissible (orbit 196 (t-2)) a A ha",
  "NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he",
  "NormalizationBridge.canonical_admissible (orbit 196 t) d L hd"
 ].every(x=>proof.includes(x)));
 const point="ElevenFiveFourMirroredFifteenFourteenFollowing.physical_mirrored_fifteen_fourteen_following";
 ck("one current public physical API call with exact actual argument order",proof.split(point).length-1===1&&proof.includes("(columnSum a A) (columnSum e E) u A E L z selected haAdm heAdm hu hEA hLE\n        hag heg hae heu hcU hcT hcR hIncomingRoom hUZFourteen\n        hULY hUBY hTLY hTBY hRLY hRBY hZBefore hExitAt hInput"));
 ck("no free carry witness or replacement selected exit",!/\b(?:choose|Classical\.choose|Exists\.choose)\b/.test(proof));
 const expectedSource="import "+C.parent_module+"\nimport "+C.core_module+"\n\n"+C.module_comment+"namespace "+C.module+"\n"+C.opens+C.copied_helpers+C.new_helpers+
  "theorem "+C.name+"\n"+C.original_public_arguments+" :\n    ("+C.retained_parent_goal+") ∧\n"+C.added_conclusion+" := by\n"+proof+
  "\n\n#print axioms "+C.module+"."+C.name+"\n\nend "+C.module+"\n";
 ck("complete source reconstructs exactly from independent explicit formula",expectedSource===source);
 ck("public proof file is exact",F["PUBLIC_PROOF.lean.txt"]===proof);
 const example="example\n"+C.original_public_arguments+" :\n    ("+C.retained_expanded_parent_goal+") ∧\n"+C.expanded_added_conclusion+" := by\n  exact "+C.module+"."+C.name+" t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n";
 const ah="import "+C.module+"\n"+C.opens,canonicalAudit=ah+example+"\n#print axioms "+C.module+"."+C.name+"\n";
 ck("entire expanded full1 audit reconstructs exactly",audit===canonicalAudit);
 ck("metadata full example equals the independently reconstructed complete type",same(meta.type_examples,[example]));
 ck("metadata-native full1 audit renderer is exact",meta.audit_header+meta.type_examples.join("\n")+"\n"+meta.endpoints.map(n=>"#print axioms "+n+"\n").join("")===audit);
 ck("complete canonical trimEnd/two-LF audit renderer is exact",ah+meta.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+meta.endpoints.map(n=>"#print axioms "+n).join("\n")+"\n"===audit);
 ck("current source/audit metadata and construction pins are exact",same(pinOnly(meta.source),P(source))&&same(pinOnly(meta.audit),P(audit))&&same(C.source,P(source))&&same(C.audit,P(audit)));
 ck("exact two source imports and one public endpoint",same([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[C.parent_module,C.core_module])&&same([...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[C.name])&&same(meta.endpoints,[C.module+"."+C.name]));
 ck("source guard has no admissions/custom proof machinery or native decision",!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|elab|macro_rules)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 ck("no guard option changes from parent",C.opens===PC.opens&&!/(?:maxHeartbeats\s+0|maxRecDepth\s+0|linter\.[A-Za-z]+\s+false)/.test(source));
 ck("declared source-only execution remains zero",packet.native_runs===0&&packet.assignment_searches===0&&J("PROVENANCE.json").execution.native_runs===0&&J("PROVENANCE.json").execution.original_intakes===0);
 const mf=J("MANIFEST.json");
 ck("complete manifest set matches all nonmanifest files",same(Object.keys(mf.files).sort(),Object.keys(F).filter(k=>k!=="MANIFEST.json").sort()));
 ck("every manifest descriptor matches raw current bytes",Object.entries(mf.files).every(([k,v])=>same(P(F[k]),pinOnly(v))));
 const findings=[
  {id:"whole-parent",finding:"The full 191108-byte six-row parent's public result is retained literally as the first conjunct, with the identical 753-character original actual196 argument block. No public premise is added."},
  {id:"same-witness",finding:"The same canonical f,a,e,d, widths, x,r,n, selected exit and all retained caller clocks are projected and returned. The added consequence appends to the exact old selected-run result."},
  {id:"guards",finding:"Only the conclusion-side U_z14 branch is strengthened, after the existing U5,Q_j4,Q_m9,p<selected,U_p13,U_s10,Q_s9,Q_w9 guards. None becomes a new actual-orbit premise."},
  {id:"old-boundaries",finding:"The old q=selected arm and the weak s<=selected,w<=selected,z<=selected boundaries remain. All old U11/U13 and other incoming-family branches survive in the retained full parent."},
  {id:"u14-selection",finding:"The six literal outgoing rows leave only the U14/T9/R9/Q9 row under U_z14. It supplies actual y lows110 and backs001; the incompatible U11/U12/U13 rows are rejected by literal equality contradictions."},
  {id:"same-exit-order",finding:"Q_z9 combined with z<=selected and the same selected Q10/11/14 certificate gives z<selected. The physical endpoint subsequently proves y<selected; no replacement exit is chosen."},
  {id:"e8-aliases",finding:"Both previous E_w15/A_w6 and E_w15/A_w15 families yield E_z8, E-back_z0, E-low_y0, A_z=2+9*A-back_z and A-low_y=A-back_z. Both previous aliases remain."},
  {id:"e17-mismatch",finding:"The E_w6/A_w9 mismatch retains E_z+6=U_z+9*epsilon, epsilon1, A_z+7=U_z and actual A-back_z0/A-low_y0. The new three-line scalar helper gives E_z17,A_z7."},
  {id:"projection",finding:"hOld.2.2.2.2.2.1 is exactly A-back_z0 in the seven-field old mismatch profile. hELow transports the actual E-next-low to the selected epsilon value."},
  {id:"room",finding:"The existing U5 terminal certificate excludes the odd-center U4 arm, so i+1<A/2. With i=(x+2)+n and x>=13, A>=2i+4>i+11=z+1; the copied parent room lemma supplies the physical room internally."},
  {id:"canonical",finding:"Canonical_admissible is called on the supplied actual orbit rows at t-2,t-1,t. Existing E=A+1,L=E+1, the same growth agreements, and normalized actual hcU/hcT/hcR are passed unchanged."},
  {id:"physical-api",finding:"The public U14 physical theorem is called once with the exact same rows,z,selected, actual six inlet cuts and retained incoming disjunction. No point scalar proof is duplicated."},
  {id:"implementation-rebind",finding:"The packet preserves the original physical source snapshot. This review binds its unchanged public header/full1 audit to the separately reviewed R1 implementation85b341be with exactly hEColumn/hAColumn symmetry repairs. The actual wrapper source needs no edit."},
  {id:"full-result",finding:"The complete physical result is instantiated literally: U/T/R/Q_y9, all six next cuts, y<selected, all four bit bounds, E_y1-or10, and every A9 mismatch/A8-or17/A3-or12 correlation."},
  {id:"full-audit",finding:"The complete expanded parent and added conclusion reconstruct all709394 audit bytes. Both metadata-native and canonical two-LF renderers match the exact full imported example."},
  {id:"scope",finding:"No incoming-family search, global recurrence, actual orbit occurrence, canonical acceptance, native execution, provider acquisition or ref mutation is claimed. The current result is independent source/API review only."}
 ];
 return {
  schema:"p196-independent-retained-parent-source-review-v1",status:"PASS_FULL1_ACTUAL_U14_SUCCESSOR_SAME_SELECTED_NATIVE_PENDING",reviewer:"support_witness_lean",
  packet:P(packetRaw),module:C.module,endpoints:meta.endpoints,imports:meta.imports,source:{path:sourceName,...P(source)},audit:{path:"ImportedAudit.lean.txt",...P(audit)},
  check_count:checks.length,checks,mathematical_finding_count:findings.length,mathematical_findings:findings,
  prior_parent:{packet:P(refs.parentPacket),review:P(refs.parentReview),source:P(parentSource)},
  current_physical_binding:{packet:P(refs.genericPacket),review:P(refs.genericReview),source:P(genericSource),audit:P(GF["ImportedAudit.lean.txt"]),unchanged_header:P(GC.parts.public_header),historical_source:P(oldPhysical),wrapper_edit_required:false},
  new_consequence:C.new_consequence,public_arguments:C.original_public_arguments,new_public_proof:C.public_proof,
  retained_parent_type:P(C.retained_parent_goal),retained_expanded_parent_type:P(C.retained_expanded_parent_goal),full_imported_example:P(example),file_pins:filePins,
  source_corrections_requested:[],execution:{pure_js_reviewer_executed:true,generated_author_program_executed:false,python_or_lean_executed:false,native_runs:0,old_native_runs:0,provider_requests:0,ref_mutations:0,assignment_searches:0},
  limitations:["Canonical native verification remains pending.","Historical context labels are retained as history; the current implementation binding selects the independently reviewed physical R1.","No actual selected history or global orbit occurrence is asserted by this source review."]
 };
}
