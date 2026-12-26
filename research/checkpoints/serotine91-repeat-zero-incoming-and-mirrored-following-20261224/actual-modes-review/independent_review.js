
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}


/* Independent retained-parent incoming-modes source/API review.
   Entry reviewActualIncomingModes(inputs). Pure text/data only. */
function reviewActualIncomingModes(X){
 const memo=new Map(),pin=s=>{if(memo.has(s))return memo.get(s);const b=utf8(s),r={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};memo.set(s,r);return r;};
 const B=x=>typeof x==="string"?x:x.content,pp=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),norm=s=>s.replace(/\s+/g," ").trim();
 const checks=[],check=(name,ok,evidence)=>{if(!ok)throw Error("Source review check failed: "+name);checks.push({name,passed:true,...(evidence===undefined?{}:{evidence})});};
 const P=JSON.parse(X.packet_raw),F=Object.fromEntries(Object.entries(P.files).map(([k,v])=>[k,B(v)]));
 const parent=JSON.parse(X.parent_packet_raw),PF=Object.fromEntries(Object.entries(parent.files).map(([k,v])=>[k,B(v)]));
 const core=JSON.parse(X.core_packet_raw),CF=Object.fromEntries(Object.entries(core.files).map(([k,v])=>[k,B(v)]));
 const C=JSON.parse(F["CONSTRUCTION.json"]),PC=JSON.parse(F["context/ParentFourNineInlet.CONSTRUCTION_PROJECTION.json"]);
 const CC=JSON.parse(CF["CONSTRUCTION.json"]),D=JSON.parse(F["DELTA_CUSTODY.json"]),E=JSON.parse(F["ENDPOINTS.json"]),CE=JSON.parse(CF["ENDPOINTS.json"]);
 const PR=JSON.parse(X.parent_review_raw),CR=JSON.parse(X.core_review_raw),T=JSON.parse(X.transfer_manifest_raw);
 const short=C.module.split(".").pop(),source=F[short+".lean.txt"],audit=F["ImportedAudit.lean.txt"];
 const parentShort=PC.module.split(".").pop(),parentSource=PF[parentShort+".lean.txt"],parentAudit=PF["ImportedAudit.lean.txt"];
 const coreShort=CC.module.split(".").pop(),coreSource=CF[coreShort+".lean.txt"];
 const packetPin={bytes:9270461,sha256:"0b82d006476f27499c4f77b1e5b6a207e7abfc368b5bd2910d0877d0c14d0b27",git_blob:"c2cb2c1dd80fbca0f037e0a7a3e8bb0a7851f881"};
 const parentPin={bytes:10078690,sha256:"82f1fdc582d20bdb718616b140f077a6ff6dbd88836204ffd2ece11fa3de1697",git_blob:"96f2465f1bd8729b0bedf13d6fa87282d6ed68cb"};
 const corePin={bytes:219090,sha256:"802033d167bd7618a16a8441465a167b5206a54fc46d707940964cbd19f2db2b",git_blob:"05cf7cb287a752ba134a84b113a0b6e4687b1524"};
 const parentReviewPin={bytes:94832,sha256:"982e20afc25df4cdb08497d0b3350d3abe291ebd7ac8672bfb6dc898fdecb1f9",git_blob:"435433dd7c8ea76e810201031a5cd60fb39e5a58"};
 const coreReviewPin={bytes:47317,sha256:"af7cfd697bfaa5de1ef459917cabe0b909a1db639045c6b8fc034290b780128e",git_blob:"e05b62ec00d0594752491f575ea24a1c4228a4a0"};
 for(const [name,raw,pn]of [["current packet",X.packet_raw,packetPin],["complete parent packet",X.parent_packet_raw,parentPin],["physical core packet",X.core_packet_raw,corePin],["exact parent independent review",X.parent_review_raw,parentReviewPin],["exact physical independent review",X.core_review_raw,coreReviewPin]])check("Immutable authority: "+name,eq(pin(raw),pn),pn);
 check("Transfer manifest is exact",eq(pin(X.transfer_manifest_raw),{bytes:3121,sha256:"c1e77f50c12391654b607b939f928243bccdcc88074b3c5d7288bdb2d49ebfec",git_blob:"bf1d092807627b7c4b251f65b9c3543b345ec344"}));
 check("Bounded six-part transfer cardinality",T.parts.length===6&&X.transfer_parts.length===6);
 for(let i=0;i<6;i++)check("Exact raw transfer part "+i,eq(pin(X.transfer_parts[i]),pp(T.parts[i])),pp(T.parts[i]));
 check("Whole actual packet reconstructs exactly",X.transfer_parts.join("")===X.packet_raw);
 const pins={};
 for(const [path,rec]of Object.entries(P.files)){
  check("Exact complete current file: "+path,typeof B(rec)==="string"&&eq(pin(B(rec)),pp(rec))&&!path.startsWith("/")&&!path.includes("\\")&&path.split("/").every(x=>x&&x!=="."&&x!==".."),pp(rec));
  pins[path]=pin(B(rec));
 }
 check("Complete twenty-four-file source packet",Object.keys(F).length===24);
 check("Parent independent verdict covers exact source and full1 audit",PR.status==="PASS_COMPLETE_ACTUAL_SOURCE_API_FULL1_NATIVE_PENDING"&&PR.reviewer==="/root/support_witness_lean"&&PR.checks_passed===216&&PR.mathematical_findings===19&&eq(PR.source_corrections_requested,[])&&eq(PR.source,pin(parentSource))&&eq(PR.audit,pin(parentAudit)));
 check("Physical independent verdict is source-only full1",CR.status==="PASS_SOURCE_API_NATIVE_PENDING"&&CR.reviewer==="Root / Serotine129"&&CR.check_count===187&&CR.semantic_check_count===19&&eq(CR.corrections,[])&&CR.native_executions===0&&eq(CR.source,pin(coreSource))&&eq(CR.audit,pin(CF["ImportedAudit.lean.txt"])));
 check("Raw earlier parent review embedded unchanged",F["context/ParentFourNineInlet.support_source_review.json"]===X.parent_review_raw);
 check("Whole parent source and audit embedded unchanged",F["context/ParentFourNineInlet.lean.txt"]===parentSource&&F["context/ParentFourNineInlet.ImportedAudit.lean.txt"]===parentAudit);
 const actualParentC=JSON.parse(PF["CONSTRUCTION.json"]);
 check("Complete parent construction projection is exact",eq(PC,Object.fromEntries(Object.entries(actualParentC).filter(([k])=>!["source","audit"].includes(k)))));
 for(const [local,original]of [["context/IncomingModes.CONSTRUCTION.json","CONSTRUCTION.json"],["context/IncomingModes.ENDPOINTS.json","ENDPOINTS.json"],["context/IncomingModes.ImportedAudit.lean.txt","ImportedAudit.lean.txt"],["context/IncomingModes."+coreShort+".lean.txt",coreShort+".lean.txt"],["context/IncomingModes.AUTHOR_CHECKS.json","AUTHOR_CHECKS.json"]])check("Exact physical context: "+local,F[local]===CF[original],pin(F[local]));
 check("Module and endpoint names are exact",C.module==="P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredFourNineIncomingModes"&&C.name==="actual196_q_sixteen_five_nine_swapped_r_five_four_mirrored_four_nine_incoming_modes"&&E.module===C.module&&eq(E.endpoints,[C.module+"."+C.name]));
 check("Only the reviewed parent and core are imported",eq(E.imports,[PC.module,CC.module])&&C.parent_module===PC.module&&C.parent_name===PC.name&&C.core_module===CC.module);
 check("All original public arguments remain literal",C.original_public_arguments===PC.original_public_arguments&&C.original_public_arguments.length===753);
 check("Original row namespace opens retained",C.opens===PC.opens);
 const parentGoal="    ("+PC.retained_parent_goal+") ∧\n"+PC.added_conclusion;
 const parentExpanded="    ("+PC.retained_expanded_parent_goal+") ∧\n"+PC.expanded_added_conclusion;
 check("Entire immediate parent goal retained first",C.retained_parent_goal===parentGoal,pin(parentGoal));
 check("Entire expanded immediate parent retained first",C.retained_expanded_parent_goal===parentExpanded,pin(parentExpanded));
 check("Only append a consequence to the entire old selected-run piece",C.new_piece===PC.new_piece.slice(0,-1)+" ∧\n"+C.new_consequence+")"&&PC.new_piece.endsWith(")"));
 check("Expanded selected-run piece has the identical append",C.expanded_new_piece===PC.expanded_new_piece.slice(0,-1)+" ∧\n"+C.expanded_new_consequence+")"&&PC.expanded_new_piece.endsWith(")"));
 check("Whole added conclusion retains its former prefix",C.added_conclusion===PC.added_conclusion.replace(PC.new_piece,C.new_piece)&&PC.added_conclusion.split(PC.new_piece).length===2);
 check("Whole expanded added conclusion retains its former prefix",C.expanded_added_conclusion===PC.expanded_added_conclusion.replace(PC.expanded_new_piece,C.expanded_new_piece)&&PC.expanded_added_conclusion.split(PC.expanded_new_piece).length===2);
 check("Original selected exit fields unchanged",C.accepted_selected_exit_fields===PC.accepted_selected_exit_fields&&C.selected_fields_alpha===PC.selected_fields_alpha);
 check("Selected fields capture-avoiding rename",C.selected_fields_alpha===C.accepted_selected_exit_fields.replace(/\bt\b/g,"selected")&&C.new_consequence.split(C.selected_fields_alpha).length===2&&!/\bt\b/.test(C.selected_fields_alpha));
 check("New consequence already fully explicit",C.new_consequence===C.expanded_new_consequence);
 const specialization=CC.complete_public_goal.replace(/\b(a|e|v)\b/g,v=>({a:"(columnSum a A)",e:"(columnSum e E)",v:"cNext"})[v]);
 check("Complete physical result is specialized literally",C.specialized_core_goal===specialization&&eq(C.parameter_substitution,{a:"(columnSum a A)",e:"(columnSum e E)",v:"cNext"}));
 const oldTerminal="("+PC.specialized_core_goal+") ∧ cNext<E ∧ cNext<selected";
 const newTerminal="("+oldTerminal+") ∧\n    ("+specialization+") ∧ cNext<A";
 check("Only extend the terminal result; retain every guard and exit arm",PC.new_consequence.split(oldTerminal).length===2&&C.new_consequence===PC.new_consequence.replace(oldTerminal,newTerminal));
 check("Delta custody ties all current proof components",D.parent_packet===parentPin.git_blob&&D.core_packet===corePin.git_blob&&D.module===C.module&&D.name===C.name&&D.new_consequence===C.new_consequence&&D.expanded_new_consequence===C.expanded_new_consequence&&D.specialized_core_goal===C.specialized_core_goal&&D.new_helpers===C.new_helpers&&D.proof_prefix===C.proof_prefix&&D.proof_branch_prefix===C.proof_branch_prefix&&C.public_proof===D.proof_prefix+D.proof_branch_prefix+D.proof_tail);
 const reconstructed="import "+C.parent_module+"\nimport "+C.core_module+"\n\n"+C.module_comment+"\nnamespace "+C.module+"\n"+C.opens+C.copied_helpers+C.new_helpers+"\ntheorem "+C.name+"\n"+C.original_public_arguments+" :\n    ("+C.retained_parent_goal+") ∧\n"+C.added_conclusion+" := by\n"+C.public_proof+"\n#print axioms "+C.module+"."+C.name+"\nend "+C.module+"\n";
 check("Full actual source independently reconstructed",source===reconstructed&&eq(pin(source),C.source)&&eq(pin(source),{bytes:586645,sha256:"b3de76cf06f7474798b7915bedc54999098f65493bcb6fd06bd3d6e9f5b0528c",git_blob:"8d558fd9d428308e94ea1a3dfc3b865ddc632732"}));
 const example="example\n"+C.original_public_arguments+" :\n    ("+C.retained_expanded_parent_goal+") ∧\n"+C.expanded_added_conclusion+" := by\n  exact "+C.module+"."+C.name+" t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n";
 check("Complete expanded imported example reconstructed",eq(E.type_examples,[example]),pin(example));
 const rendered=E.audit_header+example+"\n#print axioms "+C.module+"."+C.name+"\n";
 check("Full audit independently reconstructed",audit===rendered&&eq(pin(audit),C.audit)&&eq(pin(audit),{bytes:1284968,sha256:"c64f722b14d1ee8f199b27f789eb22472fac41fe9b9989c333d6f180d93ad0f4",git_blob:"3966ce66a026e9190eb5471323ba1cb45db70ce0"}));
 check("Source and audit metadata binds same full bytes",eq(pp(E.source),pin(source))&&eq(pp(E.audit),pin(audit))&&E.source.path===short+".lean.txt"&&E.audit.path==="ImportedAudit.lean.txt"&&E.audit_layout==="batched");
 check("New proof and consequence text files exact",F["NEW_PROOF.lean.txt"]===C.public_proof&&F["NEW_CONSEQUENCE.lean.txt"]===C.new_consequence+"\n");


 // Match the small attachment proof to the exact retained conjunction positions.
 function unparen(s){s=s.trim();for(;;){if(s[0]!=="(")return s;let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")"&&--d===0){end=i;break;}}if(end!==s.length-1)return s;s=s.slice(1,-1).trim();}}
 function splitTop(s,op){let d=0,out=[],start=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;if(d<0)throw Error("Unbalanced type fragment");if(d===0&&s.slice(i,i+op.length)===op){out.push(s.slice(start,i).trim());start=i+op.length;i+=op.length-1;}}if(d!==0)throw Error("Unbalanced type end");out.push(s.slice(start).trim());return out;}
 function firstGroup(s){s=s.trimStart();if(s[0]!=="(")throw Error("Expected grouped type");let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")"&&--d===0)return s.slice(1,i);}throw Error("Unterminated group");}
 function dropLets(s){while(/^\s*let [^\n]*\n/.test(s))s=s.replace(/^\s*let [^\n]*\n/,"");return s.trim();}
 function tuple(s,anchor){const i=s.indexOf(anchor);if(i<0)throw Error("Tuple absent "+anchor);const a=s.indexOf("⟨",i),b=s.indexOf("⟩",a);return s.slice(a+1,b).split(",").map(v=>v.trim());}
 let run=unparen(PC.new_piece),arrow=run.indexOf("→");arrow=run.indexOf("→",arrow+1);run=run.slice(arrow+1);
 const runFields=splitTop(run,"∧");
 const runNames=["hEightSeed","hPhaseFour","hFA","hfg","hag","heg","hfa","hae","heu","hFrame","n","hn","hFrameN","hExit","hEarlier","hPoints","hTerminal","hFiveFollowing","hReturned","hReturnedWidth","hFourFollowing","hMirrored","hInlet","hPContinuation","hNineAdvance","hNoTwelve","hFourteen","hThirteenAdvance","hSFollowing","hTenFollowing","hFifteenFollowing","hUFourteenFollowing","hPostFourteen","hOffsetNinePair","hSmallRows","hMismatchNine","hFourSmall","hFourNineInlet"];
 check("Exact selected-run conjunction arity",runFields.length===37&&eq(tuple(C.proof_prefix,"obtain ⟨hEightSeed"),runNames));
 check("Every original run witness and clause returned",eq(tuple(C.proof_prefix,"refine ⟨hEightSeed"),[...runNames,"?_"]));
 const outer=tuple(C.proof_prefix,"obtain ⟨hL30");
 check("Same outer witnesses x and r retained",outer[0]==="hL30"&&outer[1]==="x"&&outer[2]==="r"&&outer[outer.length-1]==="hRun"&&eq(tuple(C.proof_prefix,"refine ⟨hL30"),[...outer.slice(0,-1),"?_"]));
 check("Whole original theorem applied on unchanged caller",norm(C.public_proof).includes(PC.module.split(".").pop()+"."+PC.name+" t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal")&&C.public_proof.includes("refine ⟨hparent,?_⟩"));
 check("Same supplied canonical rows",C.public_proof.includes("intro h16 hU10 hQ11 f a e F A E hf ha he")&&C.public_proof.includes("hparent.2 h16 hU10 hQ11 f a e F A E hf ha he"));
 check("Explicit existing U T R clock aliases",["change carry u L=0 at hcU","change carry T L=0 at hcT","change carry R L=0 at hcR"].every(s=>C.public_proof.includes(s)));
 check("The original selected n is reused",runFields[10]==="∃ n, n<A/2-(x+2)"&&C.proof_prefix.includes("hRun hQNextNine hThirteen")&&!/\b(?:choose|Classical\.choose|obtain ⟨selected)\b/.test(C.public_proof));
 check("Canonical A growth projected at the exact position",runFields[4]==="carry (columnSum a A) A=1"&&norm(runFields[7])==="(∀ j, j<E → nextColumns (columnSum a A) A j=columnSum e E j)");
 check("Retained terminal alternative uses same history and phase",runFields[15].includes("OddCenterExitProfile")&&runFields[15].includes("((x+2)+n)+1=A/2")&&runFields[15].includes("alternatingPhase 5 n"));
 const atZ=i=>{check("One U_z guard in retained clause "+i,runFields[i].split("u z=14 →").length===2);return dropLets(firstGroup(runFields[i].slice(runFields[i].indexOf("u z=14 →")+"u z=14 →".length)));};
 const smallGroup=unparen(splitTop(atZ(33),"∧")[0]),small=splitTop(dropLets(smallGroup),"∧");
 const fourRoot=atZ(35);check("Four-small clause has exactly old U_b guard",fourRoot.startsWith("u b=4 →"));
 const four=splitTop(dropLets(unparen(splitTop(fourRoot.slice("u b=4 →".length),"∧")[0])),"∧");
 const nine=splitTop(PC.specialized_core_goal,"∧");
 check("Retained small-row core seventeen fields",small.length===17);
 check("Small-row reflected E alias is actual",smallGroup.includes("let epsilon := carry (columnSum e E) (E-b)"));
 check("Small-row field nine is the needed bit bound",small[8]==="epsilon≤1");
 check("Small-row field eleven is the exact incoming balance",small[10]==="(columnSum e E) b+1=u b+9*epsilon");
 const smallNames=tuple(C.public_proof,"obtain ⟨_hOldInput");
 check("Proof extracts exactly those small-row positions",smallNames.length===17&&smallNames[8]==="hEpsilon"&&smallNames[10]==="hERel"&&C.public_proof.includes("exact ⟨hEpsilon,hERel⟩"));
 check("Retained four-small core nine fields",four.length===9&&four[6]==="u c≠2");
 const fourNames=tuple(C.public_proof,"obtain ⟨_hPoint,_hEpsilon");
 check("Proof uses four-small final incoming field",fourNames.length===9&&fourNames[8]==="hECases");
 const cCases=splitTop(unparen(four[8]),"∨");
 check("Only the original U3 and U4 incoming arms",cCases.length===2&&unparen(cCases[0]).startsWith("u c=3 ∧")&&unparen(cCases[1]).startsWith("u c=4 ∧"));
 check("Both E_c aliases retained in U4 arm",cCases[1].includes("(columnSum e E) c=1 ∧")&&cCases[1].includes("(columnSum e E) c=10 ∧")&&C.public_proof.includes("rcases hFour.2 with hOne | hTen")&&C.public_proof.includes("exact Or.inl hOne.1")&&C.public_proof.includes("exact Or.inr hTen.1"));
 check("U3 arm excluded only under current U4 guard",C.public_proof.includes("((by decide : (4 : Nat)≠3) (hUCFour.symm.trans hThree.1))"));
 check("Retained next-inlet core ten fields",nine.length===10);
 const nineNames=tuple(C.public_proof,"obtain ⟨_hPoint,_hEPrevious");
 check("Exact tenth next-inlet field extracted",nineNames.length===10&&nineNames[9]==="hCases");
 const vCases=splitTop(unparen(nine[9]),"∨");
 check("Both E_cNext alternatives remain available",vCases.length===2&&vCases[0].includes("(columnSum e E) cNext=8")&&vCases[1].includes("(columnSum e E) cNext=17")&&C.public_proof.includes("rcases hCases with hEight | hSeventeen"));
 for(const h of ["hSmallRows","hFourSmall","hFourNineInlet"])check("Supplier reapplied at identical selected exit: "+h,norm(C.public_proof).includes(h+" hFive hQFour hQNine selected hSelectedExit hBeforeSelected hUPThirteen"));
 check("Both auxiliary equality arms contradict the same strict q bound",C.public_proof.split("False.elim ((Nat.ne_of_lt hQBefore) hAtQ.1)").length===3);
 check("The original q=selected arm is returned",C.proof_branch_prefix.includes("· exact Or.inl hAtQ"));
 check("All nested s/w/z guards and inequalities retained",["intro hUSTen hQSNine","intro hQWNine","intro hUZFourteen hUBFour hUCFour hQCNine","refine Or.inr ⟨hQBefore,hVBefore,hSLe,?_⟩","refine ⟨hSBefore,hWLe,?_⟩","refine ⟨hWBefore,hZLe,?_⟩"].every(t=>C.public_proof.includes(t)));
 check("Complete old next-profile returned with the new mode result",C.public_proof.includes("have hNextAll := hYBranch hUZFourteen hUBFour hUCFour hQCNine")&&C.public_proof.endsWith("    exact ⟨hNextAll,hModes,hNextA⟩\n"));
 const offsets={i:0,j:2,m:3,k:4,p:5,q:6,v:7,s:8,w:9,z:10,y:11,b:12,c:13,cNext:14};
 const letLines=C.proof_branch_prefix.match(/^  let [^\n]+$/gm)||[];
 const expectedLets=["  let i := ((x+2)+n)","  let j := (i+1)+1","  let m := j+1","  let k := m+1","  let p := k+1","  let q := p+1","  let v := q+1","  let s := v+1","  let w := s+1","  let z := w+1","  let y := z+1","  let b := y+1","  let c := b+1","  let cNext := c+1"];
 check("Actual index chain unchanged and capture-free",eq(letLines,expectedLets)&&C.new_consequence.includes("let cNext := c+1"));
 check("Same first-five interior helper byte-for-byte",C.copied_helpers===PC.copied_helpers&&C.copied_helpers===F["copied/five_exit_is_interior.lean.txt"]);
 const helperRoom="private theorem incoming_modes_actual_room (A x n : Nat)\n    (hx : 13≤x) (hBefore : ((x+2)+n)+1<A/2) :\n    ((x+2)+n)+14<A := by\n  omega\n\n";
 const helperE="private theorem four_previous_e_cases (e u epsilon : Nat)\n    (hEpsilon : epsilon≤1) (hBalance : e+1=u+9*epsilon) (hFour : u=4) :\n    e=3 ∨ e=12 := by\n  omega\n";
 check("Only two small new Nat lemmas",C.new_helpers===helperRoom+helperE);
 // Universal affine certificate: x=13+dx, i=15+dx+n; A>=2*i+4.
 // A-(i+14)=5+dx+n+slack, so room has margin at least five.
 const coeffI=[15,1,1,0],coeffA=coeffI.map(v=>2*v);coeffA[0]+=4;coeffA[3]=1;
 const difference=coeffA.map((v,i)=>v-coeffI[i]-(i===0?14:0));
 check("Universal affine room certificate",eq(difference,[5,1,1,1]),{variables:["constant","x-13","n","A-(2*i+4)"],lower_bound_of_A_minus_i_plus_14:difference});
 check("Floor-half premise supplies the required doubled bound",2*(1+1)===4&&C.new_helpers.includes("hBefore : ((x+2)+n)+1<A/2"));
 check("Explicit two possible E values satisfy the original equation",3+1===4+9*0&&12+1===4+9*1&&C.public_proof.includes("hBIncoming.1 hBIncoming.2 hUBFour"));
 check("Room derived internally from the same first-five witness",norm(C.public_proof).includes("five_exit_is_interior (columnSum f F) (columnSum a A) (columnSum e E) u F A E L i (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n) hTerminal hFive")&&C.public_proof.includes("incoming_modes_actual_room A x n hx13 hBeforeExit")&&C.public_proof.includes("change cNext<A at hNextA")&&C.public_proof.includes("have hModesRoom : y+3<A := hNextA"));
 check("Admissibility derived from supplied canonical A row",norm(C.public_proof).includes("NormalizationBridge.canonical_admissible (orbit 196 (t-2)) a A ha"));
 const call="ElevenFiveFourMirroredFourNineIncomingModes.physical_mirrored_four_nine_incoming_modes (columnSum a A) (columnSum e E) A E y haAdm hEA hag hae hModesRoom hEBCover hECCover hEVCover";
 check("Single exact physical endpoint application",norm(C.public_proof).includes(call)&&C.public_proof.split("physical_mirrored_four_nine_incoming_modes").length===2);
 const argumentMap=[
 ["a","(columnSum a A)","SAME supplied canonical a"],["e","(columnSum e E)","SAME supplied canonical e"],
 ["A","A","retained width"],["E","E","retained width"],["y","y=i+11","same index chain"],
 ["ha","haAdm","derived from ha"],["hEA","hEA","retained E=A+1"],["hag","hag","run conjunction field five"],["hae","hae","run conjunction field eight"],
 ["hRoom","hModesRoom","internally derived y+3<A"],["hEB","hEBCover","small-row fields nine/eleven and U_b4"],
 ["hEC","hECCover","four-small field nine and U_c4"],["hEV","hEVCover","next-inlet field ten"]
 ];
 check("All thirteen public physical arguments supplied",argumentMap.length===13&&CC.original_public_arguments.includes("(hRoom : y+3<A)")&&CC.original_public_arguments.includes("(hEB : e (y+1)=3 ∨ e (y+1)=12)")&&CC.original_public_arguments.includes("(hEV : e (((y+1)+1)+1)=8 ∨ e (((y+1)+1)+1)=17)"));
 check("Every physical conditional mode remains literal",["mode_m_goal","mode_b8_goal","mode_b3_goal"].every(k=>CC.complete_public_goal.includes(CC[k])));
 check("M E17/A9 keeps zero reflected and inner carries",C.specialized_core_goal.includes("(columnSum e E) cNext=17 ∧ (columnSum a A) cNext=9 ∧ delta=0")&&C.specialized_core_goal.includes("gamma=0 ∧ kappa=0"));
 check("B3 A18 mismatch remains alongside regular A7/16",C.specialized_core_goal.includes("(columnSum a A) cNext=7+9*delta")&&C.specialized_core_goal.includes("(columnSum a A) cNext=18")&&C.specialized_core_goal.includes("gamma=1 ∧ delta=1 ∧ carry (columnSum a A) cNext=0"));


 function stripLean(s){let i=0,d=0,out="";while(i<s.length){if(d){if(s.startsWith("/-",i)){d++;i+=2;}else if(s.startsWith("-/",i)){d--;i+=2;}else{if(s[i]==="\n")out+="\n";i++;}}else if(s.startsWith("/-",i)){d++;i+=2;}else if(s.startsWith("--",i)){let j=s.indexOf("\n",i+2);i=j<0?s.length:j;}else if(s[i]==='"'){out+='""';i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]==='"')break;}}else out+=s[i++];}return out;}
 function balanced(s){const stack=[],pair={")":"(","]":"[","}":"{"};for(const ch of s){if("([{".includes(ch))stack.push(ch);else if(")]}".includes(ch)){if(stack.pop()!==pair[ch])return false;}}return stack.length===0;}
 const clean=stripLean(source),aclean=stripLean(audit);
 const forbidden=/(?<![\w.'])(?:sorry|admit|native_decide)(?![\w'])|^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?axiom\s/m;
 const meta=/set_option\s+debug\.|(?<![\w.'])(?:run_cmd|run_elab|run_meta|addDecl|addAndCompile|implemented_by|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab|#eval)(?![\w'])|@\[\s*extern/m;
 check("Complete source and audit lexical guard compliance",!forbidden.test(clean)&&!meta.test(clean)&&!forbidden.test(aclean)&&!meta.test(aclean));
 check("Full delimiters remain balanced",balanced(clean)&&balanced(aclean));
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].flatMap(m=>m[1].split(/\s+/));
 check("Exact source imports and target-only audit import",eq(imports(clean),E.imports)&&eq(imports(aclean),[C.module]));
 check("One public source declaration and complete full1 audit",[...clean.matchAll(/^theorem /gm)].length===1&&[...aclean.matchAll(/^example(?:\s|:|$)/gm)].length===1&&[...aclean.matchAll(/^#print axioms /gm)].length===1);
 check("One public declaration, three private declarations and three local have proofs",[...clean.matchAll(/^private theorem /gm)].length===3&&[...clean.matchAll(/ := by\n/g)].length===7);
 check("Main attachment proof contains no broad arithmetic tactic",!/\bomega\b|\bnative_decide\b|\bby_contra\b/.test(C.public_proof));
 check("Only source reconstruction code supplied",F["build_source.mjs"].includes('writeFileSync(out+"/"+m.source.path,source)')&&F["build_source.mjs"].includes('writeFileSync(out+"/"+m.audit.path,audit)')&&!/\bexec(?:File|Sync)?\b|\bspawn\b/.test(F["build_source.mjs"]));
 const findings=[
  "All six raw transfer parts reconstruct the exact 9,270,461-byte packet. All 24 frozen files match their full UTF-8/SHA256/Git descriptors.",
  "The complete reviewed 96f parent source, full expanded audit, constructor projection and raw PASS216+19 report are retained exactly.",
  "The physical 05cf source/API is bound to Root's separate PASS187+19 review. That review was linked after the author's packet freeze; no author-pending label is silently rewritten as native acceptance.",
  "All original public arguments are byte-identical. No new age, room, free carry, Q-cover, selected-exit or row-history premise is added.",
  "The entire immediate parent conclusion is returned first. The complete old selected-run piece is retained with only one new consequence appended.",
  "The same x, r and n witnesses are unpacked and returned. Every original selected exit remains universally quantified with the exact alpha-renamed certificate.",
  "The old q=selected branch is returned without strengthening it. Strict q<selected is used only in the existing right branch to reject contradictory auxiliary equality branches.",
  "All existing guards through U_z14, U_b4, U_c4 and Q_c9 remain conclusion-side, on the same supplied row and index chain.",
  "The old small-row core has seventeen fields. Its ninth and eleventh fields supply the actual E-back bit and E_b+1=U_b+9*epsilon, so U_b4 gives exactly E_b3 or12.",
  "The old four-small core has nine fields. Only U_c3 is incompatible with the additional U_c4 guard; both E_c1 and E_c10 are preserved.",
  "The old next-inlet core has ten fields. Its tenth field supplies both E_cNext8 and E_cNext17; the entire all-nine result, all actual cuts and strict selected-exit bound are returned unchanged.",
  "The existing first-five interior helper is copied byte-for-byte and applied at the same terminal witness and alternating phase, ruling out only its incompatible odd-center U4 arm.",
  "For i=x+2+n and x>=13, the old i+1<A/2 premise implies A>=2*i+4. Thus A-(i+14)>=5+(x-13)+n, proving cNext<A internally.",
  "Nested indices satisfy y=i+11, b=i+12, c=i+13 and cNext=i+14, so the physical premise y+3<A is the same derived room by definitional equality.",
  "A admissibility is obtained from the original supplied Canonical (orbit 196 (t-2)) a A; the existing A-growth and A-to-E agreement use the same rows and widths.",
  "The physical endpoint is applied exactly once with all thirteen original arguments, including the three newly derived incoming covers. Its entire result is copied by simultaneous variable substitution.",
  "All M, B8 and B3 branches, every intermediate A alias, the B3 A18 mismatch and all actual low/back/inner carries remain in both the source and full imported type.",
  "The M terminal E17/A9 alternative retains A-back0 and inner0. It is not substituted into the distinct Root E17/A9 frame requiring back1 and inner1.",
  "The public proof performs no new scalar enumeration and no broad omega call. Only two small Nat helpers are added; their room and two-value algebra are separately checked.",
  "The complete 1,284,968-byte audit is independently reconstructed from the literal retained expanded parent and literal new physical result, with one full example and one axiom query.",
  "This is an independent source/API review only. No Lean, checker, Python generator, author script, original provider acquisition, host probe or ref operation ran, and no globally realized orbit or closed recurrence is claimed."
 ];
 return {
  schema:"p196-support-independent-actual-four-nine-incoming-modes-review-v1",
  status:"PASS_COMPLETE_ACTUAL_SOURCE_API_FULL1_NATIVE_PENDING",
  reviewer:"/root/support_witness_lean",source_author:"/root/direct196_frontier",
  packet:packetPin,module:C.module,endpoints:E.endpoints,source:pin(source),audit:pin(audit),metadata:pin(F["ENDPOINTS.json"]),
  parent:{packet:parentPin,source:pin(parentSource),audit:pin(parentAudit),review:parentReviewPin,prior_checks:216,prior_findings:19},
  physical:{packet:corePin,source:pin(coreSource),audit:pin(CF["ImportedAudit.lean.txt"]),review:coreReviewPin,prior_checks:187,prior_findings:19,review_reused:true},
  public_arguments:C.original_public_arguments,public_arguments_pin:pin(C.original_public_arguments),
  retained_parent_type:pin(C.retained_parent_goal),retained_expanded_parent_type:pin(C.retained_expanded_parent_goal),
  full_type_example:pin(example),new_consequence:C.new_consequence,new_proof:C.public_proof,same_selected_fields:C.selected_fields_alpha,
  physical_argument_map:argumentMap,index_offsets:offsets,
  projection_evidence:{run_names:runNames,run_field_count:runFields.length,small_fields:small,four_fields:four,nine_fields:nine},
  room_certificate:{i:"x+2+n",old:"i+1<A/2",x_lower:13,doubled:"2*i+4<=A",consequence:"i+14<A",positive_slack:"5+(x-13)+n+(A-(2*i+4))"},
  preservation:{whole_parent_first:true,all_public_binders:true,same_x_r_n_selected:true,no_new_public_room:true,all_other_arms:true,equality_exits:true,all_correlated_A_E_aliases:true,closed_recurrence_claim:false},
  file_pins:pins,checks_passed:checks.length,checks,mathematical_findings:findings.length,findings,source_corrections_requested:[],
  execution:{pure_javascript_data_checks:true,author_programs_executed:false,host_probes:0,python:0,native:0,old_native:0,provider_original_acquisition:0,ref_actions:0},
  canonical_acceptance_claimed:false,
  independent_program:X.review_program_pin||null,reproduction_inputs:X.reproduction_inputs_pin||null,
  reviewer_program_failure_history:X.reviewer_program_failure_history||[],reviewer_program_adjustments:X.reviewer_program_adjustments||[],
  limitations:["Complete source/API and literal audit checks do not replace canonical compilation, same-object replay or original axiom-audit receipts.","The exact earlier parent and physical source reviews are reused, not duplicated or relabeled as native acceptance."]
 };
}
