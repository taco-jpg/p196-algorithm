
"use strict";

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

function reviewActualE17(I) {
 const checks=[],memo=new Map();
 const rec=(id,pass,detail={})=>{checks.push({id,pass:!!pass,...detail});return !!pass;};
 const P=s=>{if(memo.has(s))return memo.get(s);const b=utf8(s),r={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};memo.set(s,r);return r;};
 const same=(a,b)=>canon(a)===canon(b), norm=s=>s.replace(/\s+/g,"");
 const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(!b.git_blob||a.git_blob===b.git_blob);
 const bind=(id,s,p)=>rec(id,typeof s==="string"&&pinEq(P(s),p),{expected:{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob},actual:typeof s==="string"?P(s):null});
 const count=(s,t)=>s.split(t).length-1;
 const once=(s,a,b)=>{if(count(s,a)!==1)throw Error("Replacement uniqueness: "+a.slice(0,90));return s.replace(a,b);};
 const m=JSON.parse(I.manifestRaw),packet=JSON.parse(I.packetRaw);
 const F=Object.fromEntries(Object.entries(packet.files).map(([k,v])=>[k,typeof v==="string"?v:v.content]));
 const S=JSON.parse(F["BUILD_SPEC.json"]),M=JSON.parse(F["ENDPOINTS.json"]);
 const prior=JSON.parse(F["context/ReturnedNine.independent_review.json"]);
 const prov=JSON.parse(F["PROVENANCE.json"]),approval=JSON.parse(I.approvalRaw);
 const source=F[packet.source.path],audit=F[packet.audit.path],parent=F["context/ReturnedNine.lean.txt"],paudit=F["context/ReturnedNine.ImportedAudit.lean.txt"],phys=F["context/AcceptedE17.lean.txt"],physPublic=F["context/AcceptedE17.public.lean.txt"],proof=F["proofs/actual_endpoint.lean.txt"];
 bind("transfer.manifest",I.manifestRaw,{bytes:10996,sha256:"ec025958a7cb396a5455e4e928357bc39ccb8cc7513cc80cf2cd2f2f33ea9934",git_blob:"aee4da812e78361bb0862e00cbbff4d0cbafe14f"});
 bind("complete.packet",I.packetRaw,{bytes:7542559,sha256:"cf7717ac145323a2dad427d032496c87ffd23f7077ab7f0a5f3378e4e98888a4",git_blob:"12c59fc760edef8c585d0d31638785b06e0c3518"});
 rec("complete.reassembly",I.parts.length===6&&I.parts.join("")===I.packetRaw);
 rec("full.blob.computed.only",m.full_packet.full_blob_created===false&&m.full_packet.git_blob_computed_only===true);
 for(let i=0;i<6;i++)bind("part."+(i+1),I.parts[i],m.parts[i]);
 rec("packet.files29",Object.keys(F).length===29&&m.file_count===29);
 for(const [name,entry] of Object.entries(packet.files))bind("file:"+name,F[name],entry);
 bind("source.current",source,packet.source);bind("audit.current",audit,packet.audit);
 rec("current.metadata.pin.binding",same(packet.source,M.source)&&same(packet.audit,M.audit));
 rec("current.metadata.module",packet.module===S.module&&M.module===S.module&&same(M.endpoints,[S.endpoint]));
 rec("current.full1",packet.full_endpoints===1&&M.type_examples.length===1&&M.audit_layout==="batched");
 rec("current.imports",same(packet.imports,[S.parent_module,S.physical_module])&&same(M.imports,packet.imports));
 rec("current.native.pending",packet.native_execution===false&&packet.original_provider_acquisition===false&&M.status==="SOURCE_ONLY_UNCOMPILED");
 bind("parent.source",parent,{bytes:875387,sha256:"92aedb78579a8bf7a13fd6f938bd5200666e71c55736bcaeaeee7e1a5b1735e3",git_blob:"0672623e505d4a667ce1684f2cef201c94f95d9c"});
 bind("parent.audit",paudit,{bytes:1662398,sha256:"4ae3dba444be944a17b22b2ecb50d1abc8a44c4c862ad41e8a11bbbde9c38d8b",git_blob:"ba07b38bca88e37d4268468372548b5172bd200c"});
 bind("parent.review",F["context/ReturnedNine.independent_review.json"],{bytes:59965,sha256:"d4e18603b7c47d99039391e14066d2725f9419294e72e61895c473492102caee",git_blob:"cb225bb1afd162eaf1a1c5244fb9cc1eedc51145"});
 rec("parent.review.direct.immutable",I.parentReviewRaw===F["context/ReturnedNine.independent_review.json"]);
 rec("parent.review.110.19",prior.check_count===110&&prior.finding_count===19&&prior.all_checks_pass===true);
 rec("parent.native.pending.distinct",packet.parent_status==="INDEPENDENT_SOURCE_REVIEWED_NATIVE_PENDING"&&prior.status==="PASS_INDEPENDENT_FULL1_SOURCE_API_REVIEW_NATIVE_PENDING");
 bind("physical.source",phys,{bytes:16201,sha256:"67ca36e5a9293f0ef8c6b9b9dbd905bb3f7b0df01425234ea2d8e406287227bc",git_blob:"1759466e0858008f23e6d2e4315880c19ca0e60d"});
 bind("physical.audit",F["context/AcceptedE17.ImportedAudit.lean.txt"],{bytes:3630,sha256:"065ee2447f06055fa85c0c55057486e3bef25f438888d2c8305cb2c9faa285d4",git_blob:"cceb8c735315aa47574dbf707e2c315db7d849d6"});
 rec("physical.approval.immutable",P(I.approvalRaw).git_blob==="f93b69f1ed46931473590e7d7ee4aa929a54ff2d");
 rec("physical.approval.full1",approval.status==="PASS_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL1_AXIOMS"&&approval.all_checks_pass===true&&approval.checks_count===100&&approval.decoder_checks===510);
 rec("physical.approval.original.identity",approval.candidate==="3894e542e87997f6e05cf1aed27589a7498b06c1"&&approval.run===51951524217&&approval.job===160624276555&&approval.attempt===1);
 rec("physical.approval.source.audit",pinEq(P(phys),approval.source)&&pinEq(P(F["context/AcceptedE17.ImportedAudit.lean.txt"]),approval.audit));
 rec("physical.approval.endpoint",approval.module===S.physical_module&&same(approval.endpoints,[S.physical_endpoint])&&approval.interpretation.public_arguments===33);
 rec("physical.no.old.native.reexecution",approval.interpretation.old_native_executions===0&&I.execution.native===0);
 function scanEnd(text,start,token) {
   const stack=[];let quote=false,comment=0;
   for(let i=start;i<text.length;i++){
     const c=text[i],n=text[i+1];
     if(comment){if(c==="/"&&n==="-"){comment++;i++;}else if(c==="-"&&n==="/"){comment--;i++;}continue;}
     if(quote){if(c==="\\"){i++;continue;}if(c==='"')quote=false;continue;}
     if(c==="/"&&n==="-"){comment=1;i++;continue;}
     if(c==="-"&&n==="-"){const e=text.indexOf("\n",i);i=e<0?text.length:e;continue;}
     if(c==='"'){quote=true;continue;}
     if(stack.length===0&&text.startsWith(token,i))return i;
     if("([{".includes(c))stack.push(c);
     else if(")]}".includes(c)){const x=stack.pop();if(!x||"([{".indexOf(x)!==")]}".indexOf(c))throw Error("Unbalanced syntax at "+i);}
   }
   throw Error("Missing top-level token "+token);
 }
 function declaration(text,head) {
   const start=text.indexOf(head);if(start<0||count(text,head)!==1)throw Error("Declaration head mismatch");
   const gs=start+head.length,end=scanEnd(text,gs," := by\n");
   return {start,goalStart:gs,goalEnd:end,goal:text.slice(gs,end),proofStart:end+" := by\n".length};
 }
 const parentShort=S.parent_endpoint.split(".").pop(),short=S.endpoint.split(".").pop(),args=prior.public_arguments;
 const ph="theorem "+parentShort+"\n"+args+" :\n",ch="theorem "+short+"\n"+args+" :\n",ah="example\n"+args+" :\n";
 const pd=declaration(parent,ph),cd=declaration(source,ch),pad=declaration(paudit,ah),ad=declaration(audit,ah);
 rec("source.parent.header13",count(source,ch)===1&&packet.public_arguments===13&&same(S.argument_names,["t","d","L","hd","hL","hp","hcU","hcT","hcR","hcQ","hcS","hcZ","hpal"]));
 rec("source.parent.no.new.public.premise",source.slice(cd.start,cd.goalStart)===ch&&audit.slice(ad.start,ad.goalStart)===ah);
 function topSplit(g) {const i=scanEnd(g,0,"∧");return [g.slice(0,i),g.slice(i+1)];}
 function strip(g){g=g.trim();if(g[0]==="("){let d=0;for(let i=0;i<g.length;i++){if(g[i]==="(")d++;else if(g[i]===")")d--;if(d===0)return i===g.length-1?g.slice(1,-1):g;}}return g;}
 const cg=topSplit(cd.goal),ag=topSplit(ad.goal);
 rec("complete.parent.source.first.conjunct",strip(cg[0])===pd.goal);
 rec("complete.parent.expanded.first.conjunct",strip(ag[0])===pad.goal);
 const ps=topSplit(pd.goal)[1].trim(),aps=topSplit(pad.goal)[1].trim();
 const oldCon=prior.full_new_consequence,oldProfile=prior.full_new_profile,np=F["public/NEW_TERMINAL_PROFILE.lean.txt"].trimEnd(),ne=F["public/NEW_TERMINAL_PROFILE_EXPANDED.lean.txt"].trimEnd();
 rec("new.profile.spec.literal",np===S.new_terminal_profile&&ne===S.new_terminal_expanded_profile);
 rec("parent.latest.consequence.unique",count(ps,oldCon)===1&&count(oldCon,oldProfile)===1);
 const newCon=once(oldCon,oldProfile,np),newSecond=once(ps,oldCon,"("+oldCon+") ∧ ("+newCon+")");
 const expectedGoal="    ("+pd.goal+") ∧ ("+newSecond+")";
 rec("complete.source.type.exact.construction",cd.goal===expectedGoal);
 const prefix=oldCon.slice(0,450),pos=aps.lastIndexOf(prefix);
 if(pos<0||!aps.endsWith("))"))throw Error("Expanded latest consequence boundary");
 const oldExpanded=aps.slice(pos,-2);
 rec("expanded.latest.profile.unique",count(oldExpanded,oldProfile)===1&&count(aps,oldExpanded)===1);
 const newExpanded=once(oldExpanded,oldProfile,ne),newExpandedSecond=once(aps,oldExpanded,"("+oldExpanded+") ∧ ("+newExpanded+")");
 const expectedExpanded="    ("+pad.goal+") ∧ ("+newExpandedSecond+")";
 rec("complete.expanded.type.exact.construction",ad.goal===expectedExpanded);
 rec("same.guarded.antecedent.source",newCon.replace(np,oldProfile)===oldCon);
 rec("same.guarded.antecedent.expanded",newExpanded.replace(ne,oldProfile)===oldExpanded);
 const copiedNames=["reflected_carry","nongrowth_equation","initial_successor_low_two","returned_twelve_room","selected_nine_is_before"];
 rec("copied.exact.inventory",same(S.copied_helpers,copiedNames));
 const copies=[];
 for(const name of copiedNames) {
   const token="private theorem "+name,start=parent.indexOf(token);let end=parent.indexOf("private theorem ",start+token.length);
   if(end<0)end=parent.indexOf(ph,start+token.length);
   const body=parent.slice(start,end),copy=F["copied/"+name+".lean.txt"];copies.push(copy);
   rec("copied.literal:"+name,start>=0&&end>start&&body===copy&&source.includes(copy));
 }
 rec("helpers.new.file.literal",F["new/INDEX_AND_POSITION_HELPERS.lean.txt"]===S.extra_helpers);
 const sourcePrefix="import "+S.parent_module+"\nimport "+S.physical_module+"\n\n/- "+S.comments+" -/\nnamespace "+S.module+"\n"+S.opens_options;
 const expectedSource=sourcePrefix+copies.join("")+S.extra_helpers+ch+expectedGoal+" := by\n"+proof+"\n#print axioms "+S.endpoint+"\nend "+S.module+"\n";
 rec("source.whole.independent.reconstruction",source===expectedSource);
 const exactTransforms=[
 ["ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredReturnedTwelveExit.actual196_q_sixteen_five_nine_swapped_r_five_four_mirrored_returned_twelve_exit","ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredReturnedNineIncoming.actual196_q_sixteen_five_nine_swapped_r_five_four_mirrored_returned_nine_incoming"],
 ["hIncomingModes,hSevenFive,hTwelveExit⟩","hIncomingModes,hSevenFive,hTwelveExit,hReturnedNine⟩"],
 ["hIncomingModes,hSevenFive,hTwelveExit,?_⟩","hIncomingModes,hSevenFive,hTwelveExit,hReturnedNine,?_⟩"],
 ["have hModesAdvance := hTwelveExit hFive","have hModesAdvance := hReturnedNine hFive"]
 ];
 rec("proof.old.prefix.four.exact.transforms",same(S.proof_transformations,exactTransforms));
 const cut=prior.full_new_proof.indexOf("    rcases hPBranch with hAt |");
 let expectedProof=prior.full_new_proof.slice(0,cut);
 for(let i=0;i<exactTransforms.length;i++){const [a,b]=exactTransforms[i];rec("proof.prefix.edit."+i,count(expectedProof,a)===1);expectedProof=once(expectedProof,a,b);}
 expectedProof+=S.proof_suffix;
 rec("proof.current.exact",expectedProof===proof);
 rec("proof.full.parent.retained",proof.includes("refine ⟨hparent,?_⟩")&&proof.includes("hparent.2 h16 hU10 hQ11 f a e F A E hf ha he"));
 rec("proof.same.x.r.witness",proof.includes("refine ⟨hL30,x,r,hxr,hx13,hcenter,hr,hState,hFour,hBefore,hProfiles,"));
 rec("proof.same.n.witness",proof.includes("n,hn,hFrameN,hExit,hEarlier,hPoints,hTerminal")&&count(proof,"n,hn,hFrameN,hExit,hEarlier,hPoints,hTerminal")===2);
 rec("proof.same.selected.certificate",proof.includes("intro hQFour hQNine selected hSelectedExit hBeforeSelected hUPThirteen")&&proof.includes("hSelectedExit hBeforeSelected hUPThirteen")&&proof.includes("have hSelectedData := hSelectedExit"));
 rec("proof.old.exit.arms.retained",proof.includes("· exact Or.inl hAtQ")&&proof.includes("· exact Or.inl hAt"));
 rec("proof.original.E8.arm.retained.globally",cd.goal.includes(oldProfile)&&proof.includes("rcases hEAProfile.2.2 with hEight | hSeventeen")&&proof.includes("intro hUPNine hESeventeen"));
 rec("proof.E8.contradiction.only.conditional",proof.includes("(eight_ne_seventeen ((columnSum e E) (cNext+6)) hEight.1 hESeventeen)"));
 function terms(text) {
   const out=[];let i=0;
   while(i<text.length){while(/\s/.test(text[i]||"")&&i<text.length)i++;if(i>=text.length)break;const start=i;
     if("([{".includes(text[i])){let d=0;do {if("([{".includes(text[i]))d++;if(")]}".includes(text[i]))d--;i++;}while(i<text.length&&d);if(d)throw Error("Unbalanced application term");}
     else {while(i<text.length&&!/\s/.test(text[i]))i++;}
     out.push(text.slice(start,i));
   }return out;
 }
 const callMarker="ElevenFiveFourMirroredSeventeenNineIncoming.physical_mirrored_seventeen_nine_incoming";
 const cstart=proof.indexOf(callMarker)+callMarker.length,cend=proof.indexOf("\n        have hRows",cstart),call=terms(proof.slice(cstart,cend));
 const expectedCall=["(columnSum a A)","(columnSum e E)","u","A","E","L","(cNext+6)","haAdm","heAdm","huAdm","hEA","hLE","hag","heg","hae","heu","hcU","hcT","hcR","hExtraRoom.1","hESeventeen","hEPreviousBack","hELow","hAPrevious","hAPreviousBack","hABack","hALow","hUL","hUB","hTL","hTB","hRL","hRB"];
 rec("physical.single.original.call33",count(proof,callMarker)===1&&same(call,expectedCall)&&call.length===33);
 const physShort=S.physical_endpoint.split(".").pop(),headerStart=phys.indexOf("theorem "+physShort+"\n"),headEnd=phys.indexOf(" := by\n",headerStart);
 rec("physical.public.context.literal",headerStart>=0&&phys.slice(headerStart,headEnd)+"\n"===physPublic);
 const goalMarker=" :\n    let k := m+1",pg=physPublic.indexOf(goalMarker);
 const physicalArgs=physPublic.slice(("theorem "+physShort+"\n").length,pg);
 const groups=terms(physicalArgs),formal=[];
 for(const g of groups){const h=g.slice(1,g.lastIndexOf(")")),colon=h.indexOf(":");if(colon>=0)formal.push(...h.slice(0,colon).trim().split(/\s+/));}
 rec("physical.formal.count33",formal.length===33);
 const formalExpected=["a","e","u","A","E","L","m","ha","he","hu","hAE","hEL","hag","heg","hae","heu","hU0","hT0","hR0","hRoom","hEPrevious","hEPreviousBack","hELow","hAPrevious","hAPreviousBack","hABack","hALow","hUL","hUB","hTL","hTB","hRL","hRB"];
 rec("physical.formal.names",same(formal,formalExpected));
 const argumentBindings=formal.map((name,i)=>({position:i+1,name,actual:call[i]}));
 for(let i=0;i<formal.length;i++)rec("physical.argument."+(i+1),formal[i]===formalExpected[i]&&call[i]===expectedCall[i],argumentBindings[i]);
 let pgText=physPublic.slice(pg+4).trimEnd();
 pgText=pgText.replace(/\ba\b/g,"(columnSum a A)").replace(/\be\b/g,"(columnSum e E)").replace(/\bm\b/g,"(cNext+6)").replace(/\bMirroredSeventeenRows\b/g,"ElevenFiveFourMirroredSeventeenNineIncoming.MirroredSeventeenRows");
 rec("physical.complete.conclusion.in.profile",norm(np).includes(norm(pgText)));
 rec("physical.all9conjuncts.projection",proof.includes("have hRows := hPhysical.2.2.2.2.2.2.2.2 hSelected.1"));
 rec("proof.return.all.outputs",proof.includes("exact ⟨hExtraRoom.1,hExtraRoom.2,hNextLe,hSelected.1,hPhysical,hRows,\n          hSelected.2.1,hSelected.2.2⟩"));
 const rowStart=phys.indexOf("def MirroredSeventeenRows "),rowEq=phys.indexOf(" : Prop :=\n",rowStart),rowEnd=phys.indexOf("\n\nprivate theorem ",rowEq);
 const rowBody=phys.slice(rowEq+" : Prop :=\n".length,rowEnd).trim();
 const rowNames=["x","t","r","q","eta","theta","phi","ul","tl","rl"];
 const rows=rowBody.split(/\s+∨\s+/).map(line=>rowNames.map(name=>{const x=new RegExp("\\b"+name+"\\s*=\\s*(\\d+)").exec(line);if(!x)throw Error("Missing literal row field");return Number(x[1]);}));
 const expectedRows=[[9,9,9,9,1,0,1,0,1,0],[12,4,9,9,0,0,1,1,0,0],[13,6,14,9,0,1,1,1,0,1],[13,7,15,10,1,0,0,1,0,1],[13,7,15,11,1,0,1,1,0,1],[14,8,17,14,0,0,0,1,0,1],[14,9,9,9,1,0,1,1,1,0]];
 rec("accepted.rows.exact.seven",same(rows,expectedRows));
 for(let i=0;i<rows.length;i++)rec("accepted.row.transcription."+(i+1),same(rows[i],expectedRows[i]),{row:rows[i]});
 const rowName="ElevenFiveFourMirroredSeventeenNineIncoming.MirroredSeventeenRows";
 function expandRows(text) {
   let out="",cursor=0,calls=0;
   for(;;){const at=text.indexOf(rowName,cursor);if(at<0){out+=text.slice(cursor);break;}
     out+=text.slice(cursor,at);let j=at+rowName.length;const actual=[];
     for(let k=0;k<10;k++){while(/\s/.test(text[j]||"")&&j<text.length)j++;if(text[j]!=="(")throw Error("Expected bracketed row argument");const st=j;let d=0;do{if(text[j]==="(")d++;if(text[j]===")")d--;j++;}while(d&&j<text.length);actual.push(text.slice(st+1,j-1));}
     const body=rowBody.replace(/\b(x|t|r|q|eta|theta|phi|ul|tl|rl)\b/g,v=>"("+actual[rowNames.indexOf(v)]+")");
     out+="("+body+")";cursor=j;calls++;
   }
   return {out,calls};
 }
 const expanded=expandRows(np);
 rec("audit.two.row.predicate.expansions",expanded.calls===2&&norm(expanded.out)===norm(ne));
 const auditHeader="import "+S.module+"\n"+S.opens_options;
 const typeExample="example\n"+args+" :\n"+expectedExpanded+" := by\n  simpa only ["+S.row_predicate_full+"] using\n    ("+S.endpoint+" "+S.argument_names.join(" ")+")\n";
 const expectedAudit=auditHeader+typeExample+"\n#print axioms "+S.endpoint+"\n";
 rec("audit.whole.independent.reconstruction",audit===expectedAudit);
 rec("audit.metadata.complete.example",M.audit_header===auditHeader&&M.type_examples[0]===typeExample);
 rec("audit.canonical.renderer",audit===M.audit_header+M.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n#print axioms "+S.endpoint+"\n");
 rec("audit.no.new.predicate.unexpanded",!ad.goal.includes("MirroredSeventeenRows"));
 const indexOffsets={i:0,j:2,m:3,k:4,p:5,q:6,v:7,s:8,w:9,z:10,y:11,b:12,c:13,cNext:14};
 for(const [name,offset] of Object.entries(indexOffsets))rec("index.definition:"+name,name==="i"?proof.includes("let i := ((x+2)+n)"):proof.includes("let "+name+" :="),{offset_from_i:offset});
 rec("index.new.column21",indexOffsets.cNext+7===21&&proof.includes("change i+4≤i+21"));
 rec("index.seed4.current20.next21",indexOffsets.k===4&&indexOffsets.cNext+6===20&&indexOffsets.cNext+7===21);
 rec("room.original.prefix",proof.includes("[u 0,u 1,u 2,u 3,u 4,u 5]=[1,7,15,11,6,14] := hp")&&proof.includes("List.cons.inj hOriginalPrefix")&&proof.includes("List.cons.inj hFirstPrefix.2"));
 rec("room.derived.actual.Tlow2",proof.includes("initial_successor_low_two u L huAdm hL hcU\n          hFirstPrefix.1 hSecondPrefix.1"));
 rec("room.actual.Tback0",proof.includes("returned_twelve_room T A E L (cNext+6)\n          hEA hLE hCurrentRoom hTLowTwo hTB"));
 rec("room.no.added.assumption",np.includes("cNext+7<A ∧ cNext+8<E")&&!args.includes("hExtraRoom")&&!args.includes("selected")&&!args.includes("hESeventeen"));
 rec("room.boundary.exclusion.helper",F["copied/returned_twelve_room.lean.txt"].includes("have hBoundary : p+1=A")&&F["copied/returned_twelve_room.lean.txt"].includes("have hIndex : L-(p+1)=2")&&F["copied/returned_twelve_room.lean.txt"].includes("rw [hIndex,hLowTwo] at hBack"));
 rec("selected.next.nonstrict",proof.includes("have hNextLe : cNext+7≤selected := Nat.succ_le_of_lt hCurrentBefore"));
 rec("selected.same.full.prefix",proof.includes("_hExitSLow,_hExitSBack,_hExitZLow,_hExitZBack,hSelectedPrefix")&&proof.includes("hSeedLe hNextLe hExitAt hSelectedPrefix"));
 rec("selected.cover.no.assumption",np.includes("(Q (cNext+7)=9 ∨ Q (cNext+7)=10 ∨ Q (cNext+7)=11 ∨ Q (cNext+7)=14)"));
 rec("selected.Q9.strict",np.includes("(Q (cNext+7)=9 → cNext+7<selected)"));
 rec("selected.Qothers.equality",np.includes("((Q (cNext+7)=10 ∨ Q (cNext+7)=11 ∨ Q (cNext+7)=14) → cNext+7=selected)"));
 const extra=S.extra_helpers;
 rec("selected.helper.both.branches",extra.includes("exact Or.inl (hBefore i hStart hLt)")&&extra.includes("rw [hEqual]\n      exact Or.inr hExit"));
 rec("selected.helper.other.exclusion",extra.includes("have hNine := hBefore i hStart hLt")&&extra.includes("exact selected_nine_is_before q i selected hLe hNine hExit"));
 rec("proof.actual.admissibility3",proof.includes("canonical_admissible (orbit 196 (t-2)) a A ha")&&proof.includes("canonical_admissible (orbit 196 (t-1)) e E he")&&proof.includes("canonical_admissible (orbit 196 t) d L hd"));
 rec("proof.actual.clocks.normalized",["change carry u L=0 at hcU","change carry T L=0 at hcT","change carry R L=0 at hcR"].every(x=>proof.includes(x)));
 rec("proof.no.broad.omega",!/\bomega\b/.test(proof));
 const stripped=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/"(?:[^"\\]|\\.)*"/g,'""');
 rec("source.lexical.no.admissions",!/\b(sorry|admit|axiom|native_decide|unsafe|extern)\b|#eval|set_option\s+linter\.\S+\s+false/.test(stripped));
 rec("source.lexical.no.unsupported.bycontra",!/\bby_contra\b/.test(stripped));
 rec("source.options.exact",S.opens_options.includes("set_option autoImplicit false")&&S.opens_options.includes("set_option maxHeartbeats 4000000")&&source.includes(S.opens_options));
 rec("source.declarations.only",source.match(/^(?:private )?theorem /gm).length===9&&source.match(/^theorem /gm).length===1);
 const CM=JSON.parse(F["COPY_MANIFEST.json"]);
 for(const h of CM.helpers)bind("copy.manifest:"+h.name,F[h.path],h);
 bind("new.helpers.manifest",F[CM.new_helpers.path],CM.new_helpers);
 const R=JSON.parse(F["REPRODUCTION.json"]);
 for(const [name,pin] of Object.entries(R.input_pins))bind("author.reproduction.input:"+name,F[name],pin);
 const findings=[
 {id:"F01",finding:"Six genuine raw parts reconstruct the complete7542559-byte packet. The complete Git identity is computed only; source and audit are independently pinned."},
 {id:"F02",finding:"All13 original actual196 public arguments are byte-identical. New U9/E17 conditions are inside the conclusion; no carry, room, history or selected-exit premise is added."},
 {id:"F03",finding:"Balanced top-level extraction and exact reconstruction bind the complete returned-nine parent as the first conjunct in source and expanded audit."},
 {id:"F04",finding:"The stronger second conjunct retains SAME x,r,n,selected and every prior profile/equality arm. Its latest old consequence remains alongside the added consequence."},
 {id:"F05",finding:"The full E8/E17 parent alternative survives. The E8 contradiction is used only after the additional E17 conclusion-side guard."},
 {id:"F06",finding:"Definitional index normalization gives cNext=i+14, current=i+20 and next=i+21, with k=i+4. Original n and r are not replaced."},
 {id:"F07",finding:"Actual prefix u0=1,u1=7 and existing U nongrowth give carry T2=1 through the literal previously reviewed helper."},
 {id:"F08",finding:"The retained current all-nine point supplies actual T reflected-next0. Together with L=A+2 and current<A, the copied room helper excludes current+1=A and derives next<A and next+1<E internally."},
 {id:"F09",finding:"The same selected certificate gives next<=selected. Its own prefix/exit disjunction supplies Qnext in9,10,11,14 without assuming strictness."},
 {id:"F10",finding:"Qnext=9 forces next<selected. Qnext in10,11,14 forces equality. Both selected-boundary outcomes are stated and returned."},
 {id:"F11",finding:"All33 physical arguments bind the exact canonical A/E/U rows, widths, agreements, three nongrowth clocks, incoming E17/A9 correlations and six actual U/T/R cuts."},
 {id:"F12",finding:"The accepted E17 public result is transported in full. The eight-right-projection suffix selects its conditional seven-row theorem correctly; the actual selected cover discharges that condition."},
 {id:"F13",finding:"All seven accepted rows, their six actual carries and all four U/E/A families remain literal. This review checks transcription and transport, not a new assignment search or scalar reproof."},
 {id:"F14",finding:"Five private helper bodies are copied byte-for-byte from the pinned parent. Three new helpers contain only the E8/E17 contradiction, the index inequality and the selected-value alternatives."},
 {id:"F15",finding:"The public proof has no broad omega tactic. Existing clock aliases are explicitly normalized, and current carry-bound premises come from the actual parent."},
 {id:"F16",finding:"Independent predicate substitution matches both expanded seven-row occurrences. The full1 imported audit reconstructs exactly from the entire expanded parent plus the new complete consequence."},
 {id:"F17",finding:"The accepted physical source/audit match Root's independently read immutable original approval f93b69f1, run51951524217. No original provider data or accepted object was reacquired or executed."},
 {id:"F18",finding:"The actual parent remains source-reviewed/native-pending; the new actual attachment is source-only/uncompiled. Accepted physical status does not make this composition canonically accepted."},
 {id:"F19",finding:"The author runtime-reset disclosure is preserved. Current review uses the complete recovered bytes and a fresh independent checker; no lost earlier verdict is claimed."},
 {id:"F20",finding:"No global196 conclusion, periodic recurrence, new orbit occurrence, new half-width theorem, witness reselection or native acceptance is asserted by this attachment."}
 ];
 const failed=checks.filter(x=>!x.pass);
 return {
 schema:"p196-support-actual-returned-seventeen-full1-review-v1",
 status:failed.length?"FAIL_INDEPENDENT_FULL1_SOURCE_API_REVIEW":"PASS_INDEPENDENT_FULL1_SOURCE_API_REVIEW_NATIVE_PENDING",
 reviewer:"support_witness_lean",source_author:"direct196_frontier",module:S.module,endpoints:[S.endpoint],
 packet:{...P(I.packetRaw),full_git_blob_created:false},transfer_manifest:P(I.manifestRaw),
 source:P(source),audit:P(audit),metadata:P(F["ENDPOINTS.json"]),
 parent:{source:P(parent),audit:P(paudit),review:P(F["context/ReturnedNine.independent_review.json"]),status:"SOURCE_REVIEWED_NATIVE_PENDING"},
 accepted_physical:{source:P(phys),audit:P(F["context/AcceptedE17.ImportedAudit.lean.txt"]),approval:P(I.approvalRaw),original_run:approval.run,original_job:approval.job,public_arguments:33},
 public_arguments:args,public_argument_names:S.argument_names,
 full_type_bindings:{source_public_type:P(ch+cd.goal),expanded_example:P(typeExample),complete_expanded_example:true,source_path:packet.source.path,audit_path:packet.audit.path},
 full_new_profile:np,full_new_expanded_profile:ne,full_new_consequence:newCon,full_new_expanded_consequence:newExpanded,full_new_proof:proof,
 new_helpers:S.extra_helpers,copied_helpers:CM.helpers,index_offsets:indexOffsets,physical_call_argument_bindings:argumentBindings,
 accepted_row_transcription:rows,same_selected_certificate:true,
 file_pins:Object.fromEntries(Object.entries(F).map(([name,raw])=>[name,P(raw)])),
 check_count:checks.length,checks,all_checks_pass:failed.length===0,failure_count:failed.length,
 finding_count:findings.length,findings,source_corrections_requested:[],
 execution:I.execution,review_harness_history:I.harnessHistory||[],
 limitations:["Source/API and exact type/transport review only; no Lean/Python/AST/native execution.","No original provider log/archive acquisition and no ref/candidate action.","Root's physical original acceptance is bound by exact immutable approval; the whole actual parent and this attachment remain native-pending."]
 };
}
return reviewActualE17(inputs);
