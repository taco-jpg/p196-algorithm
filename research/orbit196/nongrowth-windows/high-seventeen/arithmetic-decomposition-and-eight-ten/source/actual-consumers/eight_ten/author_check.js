"use strict";
function check(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,afterArrows,spine,compact};")();
 const checks=[],findings=[],calls=[];
 const ok=(name,test,details)=>{if(!test)throw Error(name);checks.push({name,pass:true,...(details===undefined?{}:{details})});};
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};},same=(raw,p)=>{const q=pin(raw);return q.git_blob===p.git_blob&&q.bytes===p.bytes&&q.sha256===p.sha256;};
 for(const[k,v]of Object.entries(O))ok("whole-output-"+k,same(v.raw,v.pin));
 for(const[k,v]of Object.entries({parent:I.parent,old_one:I.old_one,old_small:I.old_small,old32:I.old32,frame:I.frame,...I.suppliers})){
  ok("whole-source-"+k,same(v.source.raw,v.source.pin));ok("whole-audit-"+k,same(v.audit.raw,v.audit.pin));
 }
 ok("whole-Foundation",same(I.foundation.raw,I.foundation.pin));
 for(const[k,v]of Object.entries(I.suppliers)){
  ok("whole-reproduction-"+k,same(v.reproduction.raw,v.reproduction.pin));
  const r=JSON.parse(v.reproduction.raw);
  ok("source-in-reproduction-"+k,r.files.some(x=>x.git_blob===v.source.pin.git_blob));
  ok("audit-in-reproduction-"+k,r.files.some(x=>x.git_blob===v.audit.pin.git_blob));
 }
 const S=O.source.raw,T=O.audit.raw,d=P.decl(S,"theorem "+I.endpoint),pd=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),ad=P.decl(T,"example"),pad=P.decl(I.parent.audit.raw,"example");
 ok("original24",d.names.length===24,{names:d.names});ok("exact-original-domain",d.domain===pd.domain);
 ok("exact-audit-domain",ad.domain===pad.domain);
 ok("entire-source-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===pd.header);
 const inv=T.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(I.module+"."+I.endpoint).join(I.parent.module+"."+I.parent.endpoint).replace(I.auditNewPal,I.auditOldPal);
 ok("entire-audit-inverse",inv===I.parent.audit.raw);
 const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),ao=P.prop(I.auditOldPal),an=P.prop(I.auditNewPal);
 ok("same-future-Pal",P.compact(now.left.raw)===P.compact(old.left.raw));
 ok("whole-parent-result-left",now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
 ok("whole-audit-parent-left",an.right.kind==="and"&&P.compact(an.right.left.raw)===P.compact(ao.right.raw));
 ok("exact-new-extra",P.compact(now.right.right.raw)===P.compact(I.extra));
 ok("exact-audit-new-extra",P.compact(an.right.right.raw)===P.compact(I.extra));
 const extra=P.afterArrows(now.right.right,I.guards);
 ok("exact-eight-conclusion-guards",I.guards.length===8&&I.guards[7]==="columnSum f U 16=8");
 ok("same-eight-row-definitions",extra.raw.startsWith(I.futureLets));
 const body=P.prop(extra.raw.slice(I.futureLets.length).trim());
 ok("three-whole-result-tuples",body.kind==="and"&&body.right.kind==="and");
 const fields=[body.left,body.right.left,body.right.right];
 const spec=(raw,map)=>raw.replace(/\b[A-Za-z_][A-Za-z_0-9]*\b/g,x=>map[x]??x);
 const contracts=[
 ["222",I.suppliers[222].endpoint,{k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",N:"(N+1)",i:"17"}],
 ["219",I.suppliers[219].endpoint,{d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",N:"(U+3)",i:"16"}],
 ["220",I.suppliers[220].endpoint,{f:"ff",a:"aa",e:"ee",d:"dd",N:"U",i:"17"}]
 ];
 for(let i=0;i<3;i++){const[id,ep,map]=contracts[i],r=P.decl(I.suppliers[id].source.raw,"theorem "+ep).result;ok("complete-result-"+id,P.compact(fields[i].raw)===P.compact(spec(r,map)));}
 const base=P.project(old.right,I.paths.base),ten=P.afterArrows(P.project(old.right,I.paths.ten),I.guards.slice(0,7)),older=P.afterArrows(P.project(old.right,I.paths.older),I.guards.slice(0,7).concat("columnSum f U 16≠9"));
 const room=P.afterArrows(P.project(base,I.paths.base_room),[I.guards[0]]);
 ok("retained16-room",P.compact(P.spine(room)[0].raw)==="16≤N");
 const f8=P.afterArrows(P.project(base,I.paths.base_F8),[I.guards[0]]);
 ok("same-F8zero",P.compact(P.spine(f8)[0].raw)==="columnSumfU8=0");
 const joined=P.afterArrows(P.project(base,I.paths.base_joined),I.guards.slice(0,6)),forward=P.project(joined,[2,2,2]);
 ok("S-back16-exact",P.compact(P.project(forward,[2,2,1]).raw)==="backCarryss((U+3)+1)16=0");
 ok("V-back16-exact",P.compact(P.project(forward,[2,2,2,1]).raw)==="backCarryvv((U+3)+1)16=0");
 const tenTail=P.project(ten,[2,2,2,2,2]);
 const oldLets=I.futureLets+"\n    let vv := nextColumns ss ((U+3)+1)";
 ok("retained-nine-definitions",tenTail.raw.startsWith(oldLets));
 const tt=P.prop(tenTail.raw.slice(oldLets.length).trim());
 const tenFields=Array.from({length:5},(_,i)=>P.project(ten,Array(i).fill(2).concat(1))).concat([tt.left,tt.right.left,tt.right.right]);
 ok("eight-retained-ten-fields",tenFields.length===8&&tt.kind==="and"&&tt.right.kind==="and");
 const modeFields=P.spine(tenFields[5]);
 const modeExpected=["dd15=8","uu15=17","rr15=14","qq15=10","ss15=4","backCarrydd(U+3)16=0","backCarryuu(U+3)16=0","backCarryrr(U+3)16=1","backCarryqq(U+3)15=1","carrydd16=0","carryuu16=1","carryrr16=1","carryqq16=1","carryss16=0"];
 for(let i=0;i<modeExpected.length;i++)ok("exact-mode-field-"+i,P.compact(modeFields[i].raw)===modeExpected[i]);
 const grow=tenFields[7],growthFields=P.spine(grow);
 ok("growth-A-low17",P.compact(growthFields[3].raw)==="carryaa(16+1)=0");
 const conditional=growthFields[4];ok("growth-range-conditional",conditional.kind==="arrow");
 const grown=P.spine(conditional.right);
 ok("growth-F-back16",P.compact(grown[0].raw)==="backCarryffU16=0");
 ok("growth-A-back16",P.compact(grown[1].raw)==="backCarryaa(U+1)16=0");
 const alternatives=[];let gn=grown[2];while(gn.kind==="or"){alternatives.push(gn.left);gn=gn.right;}alternatives.push(gn);
 const eight=P.spine(alternatives[2]);
 const eightExpected=["ff16=8","aa16=9","ee16=12","dd16=4","carryff(16+1)=0","carryee(16+1)=1","backCarryee(U+2)16=1"];
 ok("four-retained-growth-arms",alternatives.length===4);
 for(let i=0;i<eightExpected.length;i++)ok("F16-eight-field-"+i,P.compact(eight[i].raw)===eightExpected[i]);
 const oldFields=P.spine(older);
 ok("old32-common-lowK",P.compact(oldFields[6].raw)==="carry(columnSumkK)(16+1)=0");
 ok("old32-common-lowJ",P.compact(oldFields[7].raw)==="carry(columnSumjJ)(16+1)=1");
 ok("old32-common-lowC",P.compact(oldFields[8].raw)==="carry(columnSumcC)(16+1)=1");
 const oldCases=[];let oc=oldFields[10];while(oc.kind==="or"){oldCases.push(oc.left);oc=oc.right;}oldCases.push(oc);
 const of=P.spine(oldCases[2]);
 const opExpected=["(columnSumfU)16=8","(columnSumjJ)16=18","(columnSumcC)16=17","(columnSumbB)16=14","carry(columnSumbB)(16+1)=1","backCarry(columnSumkK)(N+1)(16+1)=1","backCarry(columnSumjJ)(N+1)(16+1)=1","backCarry(columnSumcC)(N+1)(16+1)=0","backCarry(columnSumbB)(N+1)(16+1)=0"];
 for(let i=0;i<opExpected.length;i++)ok("older-F8-field-"+i,P.compact(of[i].raw)===opExpected[i]);
 ok("literal-five-canonical-helpers",S.includes(I.donor.literal_helpers)&&I.parent.source.raw.includes(I.donor.literal_helpers));
 ok("literal-canonical-map-block",I.proof.includes(I.donor.canonical_frame));
 ok("literal-room-proof",I.proof.includes(I.donor.room_proof));
 ok("literal-public-frame-prefix-block",I.proof.includes(I.donor.prefix_frame));
 ok("same-witness-tuple",I.proof.includes("⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
 ok("same-cut",I.proof.includes("⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
 ok("room17-internally-derived",I.proof.includes("have hRoom17 : 17<N")&&I.proof.includes("have hIndex : U-1-2=15"));
 ok("no-added-room-caller",!d.domain.includes("17<N"));
 ok("two-S-current-back-bits",I.proof.includes("hSL16 hSB16 hVB16"));
 ok("zero-arm-eliminated-by-D17",I.proof.includes("exact False.elim (hNoEleven hZero.2.2.2.1)"));
 function terms(raw){
  const pairs={"(":")","[":"]","{":"}","⟨":"⟩"},stack=[],out=[];let start=-1;
  for(let i=0;i<=raw.length;i++){const c=raw[i]||" ";if(start<0&&!/\s/.test(c))start=i;if(pairs[c])stack.push(pairs[c]);else if(stack.length&&c===stack[stack.length-1])stack.pop();if(start>=0&&/\s/.test(c)&&!stack.length){out.push(raw.slice(start,i));start=-1;}}
  if(stack.length)throw Error("argument delimiters");return out;
 }
 const callsSpec=[
 ["219","NongrowingFourTenSmallFuture.nongrowing_two_zero_backs_small","nongrowing_two_zero_backs_small",12,"\n  have hFour :=",["ss","vv","((U+3)+1)","16","hSA","hVA","(by omega)","hSNG","rfl","hSL16","hSB16","hVB16"]],
 ["219","NongrowingFourTenSmallFuture.physical_four_ten_small_future","physical_four_ten_small_future",27,"\n  have hFourCopy",["dd","uu","rr","qq","ss","(U+3)","16","hDA","hUA","hRA","hQA","(by decide)","(by omega)","hDNG","hUNG","hRNG","hQG","rfl","rfl","rfl","rfl","hD16","⟨hDL16,hUL16,hRL16,hQL16⟩","⟨hDB16,hUB16,hRB16⟩","hQ15","hQB15","hSBound.1"]],
 ["220","ThreeGrowingEightNineTwelveFrame.three_growing_eight_nine_twelve_frame","three_growing_eight_nine_twelve_frame",22,"\n  have hNoEleven",["ff","aa","ee","dd","U","17","hAdmF","hAA","hEA","hDA","(by decide)","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","⟨hF16,hA16,hE16⟩","⟨hFL17,hAL17,hEL17⟩","⟨hFB16,hAB16,hEB16⟩","hDB17"]],
 ["221","NongrowingElevenBackOneZeroOne.nongrowing_eleven_back_one_zero_one_impossible","nongrowing_eleven_back_one_zero_one_impossible",15,"\n  have hOneTen",["dd","uu","rr","(U+3)","17","hDA","hUA","hRA","(by omega)","hDNG","hUNG","rfl","rfl","⟨hDL17,hUL17⟩","⟨hDB17,hUB17,hRB17⟩"]],
 ["222","FourNongrowingOneTenFrame.four_nongrowing_one_ten_frame","four_nongrowing_one_ten_frame",23,"\n  exact ⟨hFinal",["(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","(N+1)","17","hkA","hjA","hcA","hbA","(by omega)","hKNG","hJNG","hCNG","hBNG","(hKJ 17 (by omega))","(hJC 17 (by omega))","(hCB 17 (by omega))","(hBF 17 (by omega))","⟨hKL17,hJL17,hCL17,hFollowingPorts.1⟩","hFollowingPorts.2","hOneTen"]]
 ];
 for(const[id,marker,name,arity,stop,expected]of callsSpec){
  const pos=I.proof.indexOf(marker),end=I.proof.indexOf(stop,pos),args=terms(I.proof.slice(pos+marker.length,end)),decl=P.decl(I.suppliers[id].source.raw,"theorem "+name);
  ok("complete-call-"+name,args.length===arity&&decl.names.length===arity);
  for(let i=0;i<arity;i++)ok(name+"-argument-"+decl.names[i],P.compact(args[i])===P.compact(expected[i]),{term:args[i],type:decl.groups.find(g=>g.names.includes(decl.names[i])).type});
  calls.push({name,arity,arguments:args});
 }
 ok("all-four-adjacent-older-maps17",["hKJ","hJC","hCB","hBF"].every(x=>I.proof.includes("("+x+" 17 (by omega))")));
 ok("no-new-guard",!I.proof.includes("DoubleLowGuard")&&!I.proof.includes("hGuards"));
 ok("no-new-selected-frame",!I.extra.includes("FullProfiledRun"));
 ok("no-new-canonical-witness",!I.proof.includes("canonical_exists"));
 ok("no-unchecked-command",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)(\s|$)/m.test(S));
 ok("no-unavailable-tactic",!S.includes("by_contra"));
 ok("source-axioms",S.includes("#print axioms "+I.endpoint));
 ok("audit-full-application",T.includes("exact "+I.module+"."+I.endpoint+" "+d.names.join(" ")));
 ok("audit-axioms",T.includes("#print axioms "+I.module+"."+I.endpoint));
 findings.push(
 {id:"A1",text:"All24 callers and the entire e665 parent remain exact under source/audit inverses; the same witnesses and stop are retained."},
 {id:"A2",text:"Every new guard is conclusion-side inside the existing Pal branch. No width, guard17, selected-frame or tail premise is added."},
 {id:"A3",text:"SAME F symmetry derives17<N internally from the retained16≤N and existingF2/F14/F15 values."},
 {id:"A4",text:"The exact whole parent supplies currentS16/V16 reflected zeros and lowS16zero separately. Both reflected bits are required."},
 {id:"A5",text:"Supplier219 full12 derives S16≤4 from the same nongrowing S→V row. Its full27 then gives U/R16nine,Q16zero,S16one and following actual carry ports."},
 {id:"A6",text:"The F16eight arm of the retained full21 fixes A16nine,E16twelve,D16four and the exact previous/next low and reflected bits."},
 {id:"A7",text:"Supplier220 full22 gives three F17 alternatives. Supplier221 full15 rejects the zero alternative because it would force D17eleven."},
 {id:"A8",text:"The full32 older F16eight row supplies lowKJCB17=0111 and backKJCB17=1100 on the same canonical rows."},
 {id:"A9",text:"Supplier222 full23 consumes the remaining F17one/ten alternatives and forces F17ten, K/J/C/B17=15/10/1/4, with all outgoing carry ports."},
 {id:"A10",text:"The complete full23, full27 and full22 results are retained literally in the new conclusion, including correlated free ports."},
 {id:"A11",text:"F16six/seven/nine and the separate nine-arm/cut8 branches retain their complete parent conclusions; this theorem narrows only F16eight."},
 {id:"A12",text:"The four new suppliers are author-only in these saved inputs; no independent or native status is inferred. Existing full32 and frame reviews are reused."},
 {id:"A13",text:"No supplier proof, old census, old producer or native Lean execution is replayed. This report covers the new composition only."},
 {id:"A14",text:"Two complete identical cloud reports and builds are reproducible from saved inputs; native compilation remains a separate gate."}
 );
 return{schema:"p196-one-five-two-eight-ten-actual24-author-report-v1",status:"AUTHOR_PASS_SOURCE_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks_count:checks.length,findings_count:findings.length,checks,findings,calls,authority:{parent:I.parent.authority,suppliers:Object.fromEntries(Object.entries(I.suppliers).map(([k,v])=>[k,v.authority])),old32:I.old32.authority,frame:I.frame.authority},native:0};
}