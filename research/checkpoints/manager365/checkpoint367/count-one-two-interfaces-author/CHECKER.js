function checkTwoInterfaces(I,M){
 const {H,P}=Function(I.TOOLS)(),checks=[],ids={},owners={};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(id,p)=>checks.push({id,pass:p===true});
 const has=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const clean=s=>s===null?null:s.slice(0,P.scanLean(s).trimEnd().length).trimEnd();
 const norm=s=>P.scanLean(s).replace(/\s+/g," ").trim();
 for(const[role,id]of Object.entries(M.inputs)){
  ck("input/"+role+"/present",typeof I[role]==="string");
  if(typeof I[role]==="string"){ids[role]=H.ident(I[role]);owners[ids[role].git_blob]=I[role];ck("input/"+role+"/identity",eq(ids[role],id));}
 }
 const A=JSON.parse(I.API),B=JSON.parse(I.PARENT_API),C=JSON.parse(I.DONOR_API),G=JSON.parse(I.GENERATOR),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),T=JSON.parse(I.ARGUMENT),L=JSON.parse(I.LATER_PARENT),PB=JSON.parse(I.PARENT_BOUNDARY);
 const PR=JSON.parse(I.PARENT_RECEIPT),DR=JSON.parse(I.DONOR_RECEIPT),DPR=JSON.parse(I.DONOR_PEER_RECEIPT),FPR=JSON.parse(I.FIVE_PEER_RECEIPT);
 const ns="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenTenTwoInterfaces";
 const state=A.declarations[3],loc=A.declarations[4],con=A.declarations[5],data=A.declarations[6],end=A.declarations[7];
 const oldState=B.declarations[3],oldCon=B.declarations[5],oldData=B.declarations[6],oldEnd=B.declarations[7];
 const all=[...A.declarations,...A.used_contracts],parentAll=[...B.declarations,...B.used_contracts],donorAll=[...C.declarations,...C.used_contracts];
 const additions=donorAll.filter(d=>!parentAll.some(x=>x.qualified===d.qualified));
 const shared=A.donor.shared_contract;
 ck("source/exact",ids.SOURCE.git_blob==="4729a4691073ce08c9addd2b80f1146311652813");
 ck("source/namespace",eq(I.SOURCE.split("\n").filter(x=>/^namespace\b/.test(x)),["namespace "+ns]));
 ck("source/end",eq(I.SOURCE.split("\n").filter(x=>/^end\b/.test(x)),["end "+ns]));
 ck("source/two-imports",eq([...I.SOURCE.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),[B.module,"P196."+C.declarations[0].namespace]));
 ck("source/import-bindings",eq(A.direct_imports,[{module:B.module,source:ids.PARENT_SOURCE},{module:"P196."+C.declarations[0].namespace,source:ids.DONOR_SOURCE}]));
 ck("source/options",/^set_option autoImplicit false$/m.test(I.SOURCE)&&/^set_option Elab\.async false$/m.test(I.SOURCE));
 ck("source/no-forbidden",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(P.scanLean(I.SOURCE)));
 ck("source/no-new-selection",!/\b(Classical\.choose|Nat\.find)\b/.test(P.scanLean(I.SOURCE)));
 ck("api/359-contracts",A.declarations.length===8&&A.used_contracts.length===351&&all.length===359);
 ck("api/74-owners",new Set(all.map(d=>d.owner)).size===74);
 ck("api/333-parent-literal",eq(A.used_contracts.slice(0,333),parentAll));
 ck("api/18-donor-additions",additions.length===18&&eq(A.used_contracts.slice(333),additions));
 ck("api/qualified-unique",new Set(all.map(d=>d.qualified)).size===all.length);
 for(const d of all){
  ck("contract/"+d.qualified+"/owner-present",typeof owners[d.owner]==="string");
  if(typeof owners[d.owner]!=="string")continue;
  const actual=P.apiDecl(owners[d.owner],d.name,d.owner);actual.body=clean(actual.body);actual.declaration=clean(actual.declaration);
  for(const k of Object.keys(actual))ck("contract/"+d.qualified+"/"+k,eq(actual[k],d[k]));
 }
 for(const[k,role]of[["source","SOURCE"],["public","PUBLIC"],["full","FULL"],["generator","GENERATOR"]])ck("api/identity/"+k,eq(A[k],ids[role]));
 ck("api/own-namespace",A.declarations.every(d=>d.namespace===ns&&d.qualified===ns+"."+d.name));
 ck("api/arities",eq(A.declarations.map(d=>d.arity),[6,6,7,12,17,14,12,17]));
 ck("api/local17",eq(loc.args,["L","W","P","a","r","u","v","q","h","p","g","s","system","nine","room","profile","qTwelve"]));
 ck("api/local-result",norm(loc.type)===norm(state.name+" "+state.args.join(" ")));
 ck("api/local-profile",loc.binders.includes("(profile : "+oldState.name+" L W P a r u v q h p g s)"));
 ck("api/original17",end.binders===oldEnd.binders&&eq(end.args,oldEnd.args)&&eq(A.original17,oldEnd.args));
 ck("api/whole-parent-first",norm(end.type)===norm("("+oldEnd.type+") ∧ "+data.name+" "+data.args.join(" ")));
 ck("api/per-input-parent-first",con.body.startsWith(oldCon.name+" L W P a r u v q h p g i s j ∧"));
 ck("api/local-parent-first",state.body.startsWith(oldState.name+" L W P a r u v q h p g s ∧"));
 ck("api/Data-binders",data.binders===oldData.binders);
 ck("api/full-supplier-result",con.body.includes(A.donor.result_at_f));
 ck("parent/api",eq(A.original17_parent.api,ids.PARENT_API));
 ck("parent/selection",eq(PR.selected.source,ids.PARENT_SOURCE)&&eq(PR.selected.api,ids.PARENT_API)&&eq(PR.selected.public,ids.PARENT_PUBLIC)&&eq(PR.selected.full,ids.PARENT_FULL));
 ck("parent/complete-receipt",eq(A.original17_parent.complete,PR.complete)&&eq(A.original17_parent.receipt,ids.PARENT_RECEIPT));
 ck("parent/full-records",eq(A.original17_parent.endpoint,oldEnd)&&eq(A.original17_parent.data,oldData)&&eq(A.original17_parent.consumer,oldCon));
 ck("parent/history-pending",A.parent_peer_at_source_publication==="ROOT_D14B_REVIEW_ACTIVE_PENDING"&&A.parent_peer_now===A.parent_peer_at_source_publication&&S.scope.parent_peer_at_construction===A.parent_peer_at_source_publication);
 ck("parent/later-closure",L.closed_parent.source.git_blob===ids.PARENT_SOURCE.git_blob&&L.closed_parent.passed===1308&&L.closed_parent.total===1308&&eq(L.applies_to,ids.SOURCE));
 ck("parent/later-eight-members",L.member_readbacks.length===8&&L.member_readbacks.every(x=>x.whole_read===true&&typeof x.identity.git_blob==="string"));
 ck("parent/boundary-identity",eq(A.original17_parent.proof_boundary_qualification,ids.PARENT_BOUNDARY)&&eq(V.historical_boundary,ids.PARENT_BOUNDARY));
 ck("parent/boundary-proof",eq(H.ident(PB.proof_body.text),PB.proof_body.identity)&&I.PARENT_SOURCE.slice(PB.proof_body.source_offset_utf16,PB.proof_body.source_offset_utf16+PB.proof_body.text.length)===PB.proof_body.text);
 ck("parent/boundary-queries",PB.following_commands.list.length===5&&eq(H.ident(PB.following_commands.text),PB.following_commands.identity));
 ck("parent/boundary-reconstruction",PB.proof_body.text+PB.separator+PB.following_commands.text===oldEnd.body);
 ck("donor/44-complete",donorAll.length===44);
 ck("donor/26-shared-literal",donorAll.filter(d=>parentAll.some(x=>x.qualified===d.qualified)).length===26);
 for(const d of donorAll){const p=parentAll.find(x=>x.qualified===d.qualified);if(p)ck("donor/shared/"+d.qualified,eq(d,p));}
 ck("donor/identities",eq(A.donor.source,ids.DONOR_SOURCE)&&eq(A.donor.api,ids.DONOR_API)&&eq(A.donor.full,ids.DONOR_FULL));
 ck("donor/complete-receipt",eq(A.donor.complete,DR.complete)&&eq(A.donor.receipt,ids.DONOR_RECEIPT));
 ck("donor/closed-peer",eq(DPR.source,ids.DONOR_SOURCE)&&DPR.checks===1612&&DPR.passed===1612&&eq(A.donor.peer.receipt,ids.DONOR_PEER_RECEIPT)&&eq(A.donor.peer.decision,ids.DONOR_PEER_DECISION));
 ck("donor/generic20",shared.arity===20&&eq(shared,donorAll.find(d=>d.qualified===shared.qualified)));
 ck("donor/original20-args",eq(shared.args,["L","W","P","a","r","u","v","q","h","p","g","k","n","system","before","inside","qOne","qEight","flat","actual"]));
 ck("donor/call-once",(end.body.match(/earlier_q_one_backward_seventeen_one_previous_physical/g)||[]).length===1);
 ck("donor/five-cut-contract",eq(A.five_cut_helper.contract,all.find(d=>d.name==="actual_five_cut_high_predecessor"))&&A.five_cut_helper.contract.arity===20);
 ck("donor/five-cut-peer",eq(A.five_cut_helper.closed_decision,ids.FIVE_PEER_DECISION)&&eq(A.five_cut_helper.closed_receipt,ids.FIVE_PEER_RECEIPT)&&FPR.status==="PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 ck("donor/five-cut-once",(loc.body.match(/actual_five_cut_high_predecessor/g)||[]).length===1);
 ck("donor/no-pending837",!I.SOURCE.includes("837d1f750a10cbd42f352118ab7932f7e94c491a")&&A.direct_imports.length===2);
 for(const c of A.copied_private){
  const d=A.declarations.find(x=>x.name===c.name),o=B.declarations.find(x=>x.name===c.name);
  ck("copy/"+c.name+"/literal",d.declaration===o.declaration&&c.declaration===o.declaration);
  ck("copy/"+c.name+"/identity",eq(H.ident(c.declaration),c.identity));
  ck("copy/"+c.name+"/owner",c.owner===ids.PARENT_SOURCE.git_blob&&eq(c.owner_identity,ids.PARENT_SOURCE));
  ck("copy/"+c.name+"/source-span",I.SOURCE.slice(c.source_span.offset_utf16,c.source_span.offset_utf16+c.source_span.length_utf16)===c.declaration);
  ck("copy/"+c.name+"/parent-span",I.PARENT_SOURCE.slice(c.owner_span.offset_utf16,c.owner_span.offset_utf16+c.owner_span.length_utf16)===c.declaration);
 }
 function auditCounts(body){
  let args=0,terminal=0,recursive=0,constructor=0;
  const blocks=P.assertionBlocks(body);
  for(const b of blocks){
   const t=P.scanLean(b);args+=P.binderArgs(t.slice(7,P.topColon(t))).length;
   let depth=0,at=-1;for(let j=0;j<t.length-1;j++){if("([{".includes(t[j]))depth++;else if(")]}".includes(t[j]))depth--;else if(depth===0&&t[j]===":"&&t[j+1]==="="){at=j;break;}}
   if(at<0)throw Error("assertion boundary");
   const proof=t.slice(at+2).trim();
   if(/^(?:by\s+)?(?:exact\s+)?(?:Iff\.)?rfl\s*$/.test(proof))terminal++;
   else if(/\brfl\b/.test(proof))recursive++;
   else if(/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(proof))constructor++;
  }
  return{assertions:blocks.length,arguments:args,terminal,recursive,constructor,complete_bodies:terminal+recursive+constructor};
 }
 const counts={public:auditCounts(I.PUBLIC),full:auditCounts(I.FULL),parent:auditCounts(I.PARENT_FULL),donor:auditCounts(I.DONOR_FULL)};
 ck("audit/public5-72-3",eq(counts.public,{assertions:5,arguments:72,terminal:3,recursive:0,constructor:0,complete_bodies:3}));
 ck("audit/full689-7874-399",eq(counts.full,{assertions:689,arguments:7874,terminal:393,recursive:5,constructor:1,complete_bodies:399}));
 ck("audit/parent673-7610-393",eq(counts.parent,{assertions:673,arguments:7610,terminal:387,recursive:5,constructor:1,complete_bodies:393}));
 ck("audit/donor475-4904-269",eq(counts.donor,{assertions:475,arguments:4904,terminal:263,recursive:5,constructor:1,complete_bodies:269}));
 for(const k of Object.keys(counts))ck("audit/count-binding/"+k,eq(counts[k],A.counts[k]));
 for(const role of["PUBLIC","FULL"]){
  ck("audit/"+role+"/autoImplicit_false",/^set_option autoImplicit false$/m.test(I[role]));
  ck("audit/"+role+"/Elab_async_false",/^set_option Elab\.async false$/m.test(I[role]));
  const scan=P.scanLean(I[role]),first=scan.search(/^\s*(?:set_option|open|example|namespace|#print|#check)\b/m),imports=[...scan.matchAll(/^import\s+.+$/gm)];
  ck("audit/"+role+"/leading-imports-only",imports.every(m=>m.index<first));
  ck("audit/"+role+"/import-count",imports.length===(role==="PUBLIC"?1:112));
  ck("audit/"+role+"/namespace-commands",I[role].split("\n").filter(x=>/^(?:open|namespace|end)\b/.test(x)).every(x=>/^(?:namespace|end)\s+[A-Za-z0-9_.]+$/.test(x)||/^open\s+[A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*(?:\s+\([A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*\))?$/.test(x)));
 }
 ck("audit/generator-options",/^set_option autoImplicit false$/m.test(G.public_prefix)&&/^set_option Elab\.async false$/m.test(G.public_prefix));
 ck("audit/generator-source",eq(G.source,ids.SOURCE));
 ck("audit/public-reconstruction",G.public_prefix+G.public_examples.map(x=>x.text).join("\n\n")+"\n\n"+G.public_suffix_queries.join("\n")+"\n"===I.PUBLIC);
 ck("audit/full-reconstruction",G.full_prefix+I.PARENT_FULL+G.full_suffix===I.FULL&&eq(G.parent_full,ids.PARENT_FULL)&&eq(G.donor_full,ids.DONOR_FULL));
 const pubs=A.declarations.filter(d=>!d.header.startsWith("private ")),pb=P.assertionBlocks(I.PARENT_FULL),db=P.assertionBlocks(I.DONOR_FULL),fb=P.assertionBlocks(I.FULL),ob=P.assertionBlocks(I.PUBLIC);
 ck("audit/five-public",pubs.length===5&&ob.length===5&&G.public_examples.length===5);
 for(const[i,d]of pubs.entries()){
  ck("audit/public-contract/"+i,G.public_examples[i].qualified===d.qualified&&G.public_examples[i].text===P.publicExample(d)&&ob[i]===P.publicExample(d));
  ck("audit/own-query/"+i,G.public_suffix_queries[i]==="#print axioms "+d.qualified&&I.SOURCE.includes("#print axioms "+d.qualified));
  ck("audit/own-scope/"+i,G.public_prefix.indexOf("open "+d.namespace+"\n")>=0);
  ck("audit/own-full/"+i,fb[684+i]===ob[i]);
 }
 ck("source/proof-query-boundary",!/#(?:check|print)\b/.test(end.body)&&!/#(?:check|print)\b/.test(end.declaration));
 for(let i=0;i<pb.length;i++)ck("audit/parent-literal/"+i,pb[i]===fb[i]);
 ck("audit/eleven-donor",G.donor_additional.length===11);
 for(const[i,x]of G.donor_additional.entries()){
  const d=donorAll.find(d=>d.qualified===x.qualified);
  ck("audit/donor/"+i+"/literal",x.text===db[x.index]&&x.text===fb[673+i]);
  ck("audit/donor/"+i+"/full-contract",!!d&&norm(x.text)===norm(P.publicExample(d)));
  ck("audit/donor/"+i+"/namespace",x.opens.includes("open "+d.namespace)&&G.full_suffix.indexOf("open "+d.namespace+"\n")<G.full_suffix.indexOf(x.text));
  ck("audit/donor/"+i+"/query",G.full_suffix.includes("#print axioms "+x.qualified));
 }
 let literal=0,layout=0,novel=0;
 for(let i=0;i<db.length;i++){
  const li=pb.indexOf(db[i]),ni=pb.findIndex(x=>norm(x)===norm(db[i]));
  if(li>=0)literal++;else if(ni>=0)layout++;else novel++;
  ck("audit/donor-coverage/"+i,li>=0||ni>=0||G.donor_additional.some(x=>x.index===i&&x.text===db[i]));
 }
 ck("audit/donor-union",literal===461&&layout===3&&novel===11&&G.donor_overlap.covered===464);
 for(const x of G.donor_overlap.whitespace_only)ck("audit/layout-covered/"+x.index,norm(db[x.index])===norm(pb[x.normalizedParentIndex])&&db[x.index]!==pb[x.normalizedParentIndex]);
 function apply(body,spans){let out=body;for(const x of[...spans].reverse()){if(out.slice(x.offset,x.offset+x.before.length)!==x.before)throw Error("Exact inverse span");out=out.slice(0,x.offset)+x.after+out.slice(x.offset+x.before.length);}return out;}
 for(const[label,part,before,after]of[
  ["data",V.data_adapter,oldData.declaration,data.declaration],
  ["header",V.endpoint_header_adapter,oldEnd.header,end.header],
  ["shared",V.shared_result_adapter,shared.type,A.donor.result_at_f],
  ["full",V.full_audit_extension,I.PARENT_FULL,I.FULL],
  ["public",V.public_audit_creation,"",I.PUBLIC],
  ["creation",V.source_creation,"",I.SOURCE]
 ]){
  ck("inverse/"+label+"/before",eq(H.ident(before),part.before));
  ck("inverse/"+label+"/after",eq(H.ident(after),part.after));
  ck("inverse/"+label+"/forward",apply(before,part.spans)===after);
  ck("inverse/"+label+"/reverse",apply(after,part.reverse_spans)===before);
 }
 ck("inverse/span-counts",eq([V.data_adapter.spans.length,V.endpoint_header_adapter.spans.length,V.shared_result_adapter.spans.length,V.full_audit_extension.spans.length],[2,2,15,2]));
 ck("inverse/copies",eq(V.copied_private,A.copied_private));
 ck("inverse/retention",Object.entries(V.retention).every(([k,v])=>k==="new_original_caller_premises"?v===false:v===true));
 const anchors=[
  ["actual-parent","have kept := profile"],
  ["same-system","have sameSystem := system"],
  ["phase-H9","h (s - 6) = 9"],
  ["phase-actual","have atF := phase.2.2.1"],
  ["v-positive","have vPositive : 0 < s - 7 := by omega"],
  ["t-positive","have tPositive : 0 < s - 8 := by omega"],
  ["w-room","have wRoomA : s - 9 < L := by omega"],
  ["Q-outer","have fQOuter : W - (s - 6) + 1 = W - (s - 7) := by omega"],
  ["Q-inner","have fQInner : W - 1 - (s - 6) = W - (s - 5) := by omega"],
  ["A-t-inner","have tAInner : L - 1 - (s - 8) = L - (s - 7) := by omega"],
  ["A-w-inner","have wAInner : L - 1 - (s - 9) = L - (s - 8) := by omega"],
  ["Q-growing","rw [GrowingAdjacentTransition, fPrevious, fNext, fQOuter, fQInner, hFNine] at qF"],
  ["Q-modes","have qVModes : q (s - 7) = 8 ∨ q (s - 7) = 17 := by"],
  ["R-cell","have rV := actual_ng_cell W r (s - 7) ar endR vRoomW"],
  ["R-actual-cuts","rw [mapR (s - 7) vRoomW, vNext, rFLow, rFBack] at rV"],
  ["U-original","have uVOriginal := actual_ng_cell W u (s - 7) au endU vRoomW"],
  ["V-original","have vVOriginal := actual_ng_cell W v (s - 7) av endV vRoomW"],
  ["trueUV","have trueV : TrueUVAt W u v q (s - 7) := by"],
  ["trueUV-full","refine ⟨uVOriginal, vVOriginal, ?_⟩"],
  ["U-actual-cuts","rw [vNext, uFLow, uFBack] at uV"],
  ["V-actual-back","rw [vNext, vFBack] at vV"],
  ["A-v-growing","have aVEquation := actual_growing_eq L a (s - 7) aa endA vPositive vRoomA"],
  ["A-v-shift","rw [mapA (s - 7) vRoomW, vNext, vPrevious] at aVEquation"],
  ["A-t-both","have aTQuot := folded_carry_transition a L (s - 8) tRoomA aa.2.2.2.1"],
  ["A-t-ordinary","have aTOrdinary := aTQuot.1"],
  ["A-t-reflected","have aTReflected := aTQuot.2"],
  ["A-actual-bits","have aBits := carry_bounded a L aa.2.2.1"],
  ["Q1-V-current","rw [vFLowZero] at vVOrdinary vVEquation"],
  ["cross-one-R5","r (s - 7) = 5 ∧ carry r (s - 7) = 0 ∧ carry r (W - (s - 7)) = 0"],
  ["cross-one-A9","a (s - 8) = 9 ∧ carry a (s - 8) = 0 ∧ carry a (s - 7) = 0"],
  ["cross-one-V-quotient","have vTQuot := (folded_carry_transition v W (s - 8) tRoomW av.2.2.2.1).1"],
  ["cross-one-V-zero","rw [tNext, vVLowZero] at vTQuot"],
  ["cross-one-U-cell","have uT := actual_ng_cell W u (s - 8) au endU tRoomW"],
  ["cross-one-R-cell","have rT := actual_ng_cell W r (s - 8) ar endR tRoomW"],
  ["cross-one-upper","have rTUpper : r (s - 8) ≤ 7 := by omega"],
  ["cross-one-lower","have rTLower : 9 ≤ r (s - 8) := by omega"],
  ["Q10-V-current","rw [vFLowOne] at vVOrdinary vVEquation"],
  ["cross-ten-R8","r (s - 7) = 8 ∧ carry r (s - 7) = 1 ∧ carry r (W - (s - 7)) = 0"],
  ["cross-ten-helper","L W P a r u v q h p g (s - 7) sameSystem vPositive vRoomA\n          rVLowOne rVBackZero uVLowOne uVBackOne vVLowOne"],
  ["cross-ten-lower","have rTLower : 17 ≤ r (s - 8) := by"],
  ["cross-ten-A","a (s - 8) = 1 + 9 * carry a (s - 7) ∧"],
  ["cross-ten-upper","have rTUpper : r (s - 8) ≤ 11 := by omega"],
  ["w-both-quotients","have aWPrior := folded_carry_transition a L (s - 9) wRoomA aa.2.2.2.1"],
  ["w-ordinary","have aWOrdinary := aWPrior.1"],
  ["w-reflected","have aWReflected := aWPrior.2"],
  ["survivor-one","Or.inl ⟨qFOne, seventeen, rVSix, uVThirteen, vVEight,"],
  ["survivor-ten","Or.inr ⟨qFTen, eight, rVSeven, uVSixteen, vVFourteen,"],
  ["A0-retained","by_cases aZero : a (s - 8) = 0"],
  ["A9-retained","carry a (L - (s - 8)) = 1 ∧ carry a (s - 6) = 1"],
  ["both-equations-returned","aVEquation, aTQuot.1, aTQuot.2"]
 ];
 for(const[id,t]of anchors)ck("local/"+id,loc.body.includes(t));
 for(const[a,b]of[
 ["have vPositive","have rV :="],["have tPositive","have aTEquation :="],
 ["have wRoomA","have aWCap"],["have fQOuter","rw [GrowingAdjacentTransition"],
 ["have aTQuot","have aActual"],["have aWOrdinary","have rTLower : 9"]
 ])ck("local/order/"+a+"/"+b,loc.body.indexOf(a)>=0&&loc.body.indexOf(a)<loc.body.indexOf(b));
 ck("local/no-growing-w",!loc.body.includes("actual_growing_eq L a (s - 9)"));
 ck("local/two-w-quotient-uses",(loc.body.match(/have aWPrior := folded_carry_transition/g)||[]).length===2);
 ck("local/two-A0-branches",(loc.body.match(/by_cases aZero : a \(s - 8\) = 0/g)||[]).length===2);
 const endpointAnchors=[
  ["parent-first","have retained := "+oldEnd.name],
  ["first-conjunct","refine ⟨retained, ?_⟩"],
  ["same-supplied","have supplied := retained.2 k hk exited before i highExit"],
  ["same-count","intro count positive bounded walk eighteen"],
  ["same-parent-application","supplied.2 count positive bounded walk eighteen"],
  ["same-guards","intro regularNine uOutZero vOutOne nextVFourteen kappaZero"],
  ["same-countOne","have exactEntry := known.2.2 countOne"],
  ["physical","have physical := (exactEntry.2.2 qTen).1"],
  ["Q8-room","have sharedInside : i + 2 * count - 10 + 2 < k := by omega"],
  ["Q8-same20","L W P a r u v q h p g k (i + 2 * count - 10)\n          old.1.1.1 before sharedInside"],
  ["Q8-own-ports","(by simpa only [sharedF] using actualF)"],
  ["Q8-whole-result","simpa only [sharedF, sharedV, sharedPrevious, sharedTwo] using suppliedEarlier"],
  ["Q12-nine","have nine : 9 ≤ i + 2 * count := by omega"],
  ["actual-room","have lastA := incoming.1.1.2.2.1"],
  ["actual-room-projection","have room := lastA.2.1"],
  ["local-actual-inputs","old.1.1.1 nine room physical qETwelve"],
  ["actual-A8","have aEight : a (i + 2 * count - 6) = 8 := physical.2.1"],
  ["original-accepted","have accepted : EightAcceptedIncoming L a b := old.1.1.2.2.1"],
  ["original-A3","have aThree : a 3 = 12 := accepted.2.2.2.2.2.2.2"],
  ["original-Q4","have qFour : q 4 = 8 := by"],
  ["intrinsic-five","have fFive : 5 ≤ i + 2 * count - 6 := by"],
  ["boundary-three","have notThree : i + 2 * count - 6 ≠ 3 := by"],
  ["boundary-four","have notFour : i + 2 * count - 6 ≠ 4 := by"],
  ["before-bound","have beforeV : i - 8 < k := by omega"],
  ["before-index","have vIndex : 3 + (i - 8) = i + 2 * count - 7 := by omega"],
  ["same-before","have atV := before (i - 8) beforeV"],
  ["same-before-rewrite","rw [vIndex] at atV"],
  ["whole-final","exact ⟨fFive, atV, actualPrevious⟩"]
 ];
 for(const[id,t]of endpointAnchors)ck("endpoint/"+id,end.body.includes(t));
 ck("endpoint/bound-before-query",end.body.indexOf("have fFive : 5 ≤ i + 2 * count - 6 := by")<end.body.indexOf("have atV := before (i - 8)"));
 ck("endpoint/before-original",end.body.includes("old.1.1.1 before sharedInside")&&end.body.includes("before (i - 8) beforeV"));
 ck("endpoint/local-once",(end.body.match(/have actualPrevious := actual_count_one_seventeen_ten_twelve_previous/g)||[]).length===1);
 ck("state/surviving-pairs",state.body.includes("q (s - 6) = 1 ∧ q (s - 7) = 17")&&state.body.includes("q (s - 6) = 10 ∧ q (s - 7) = 8"));
 ck("state/trueUV",state.body.includes("TrueUVAt W u v q (s - 7)"));
 ck("state/A0-A9",state.body.includes("a (s - 8) = 0")&&state.body.includes("a (s - 8) = 9"));
 ck("state/actual-d-retained",state.body.includes("6 + 9 * carry a (s - 6)")&&state.body.includes("7 + 9 * carry a (s - 6)"));
 ck("state/no-free-bits",!/\b(d|rho|sigma)\s*:\s*Nat/.test(state.binders));
 ck("consumer/before-kept",con.body.includes("GrowingCoupledNineAt W P q h p g (s - 7)"));
 ck("data/count-two-kept",data.body.includes("count ≤ 2"));
 ck("data/same-full-walk",data.body.includes("HighDirectFlatWalk W P q h p g u v i (3 + k) count"));
 ck("supply/original17",eq(S.original17,end.args)&&eq(S.local17,loc.args));
 ck("supply/whole-parent",eq(S.whole_parent,A.original17_parent));
 ck("supply/Q8-call",S.Q8_reuse.call_count===1&&S.Q8_reuse.retains_complete_result===true&&eq(S.Q8_reuse.peer,A.donor.peer));
 ck("supply/cross-pairs",eq(S.cross_pairs.map(x=>[x.q_f,x.q_v]),[[1,8],[10,17]]));
 ck("supply/survivors",eq(S.survivors.map(x=>[x.q_f,x.q_v,x.R_v,x.U_v,x.V_v,x.R_cuts,x.U_cuts,x.V_cuts]),[[1,17,6,13,8,[0,0],[1,1],[1,0]],[10,8,7,16,14,[1,0],[1,1],[0,1]]]));
 ck("supply/actual-A-modes",S.shared_actual_A_modes.length===2&&S.shared_actual_A_modes[0].A_t===0&&S.shared_actual_A_modes[1].A_t===9);
 ck("argument/42-topics",T.derivation.length===42&&T.derivation.every((x,i)=>x.index===i+1&&typeof x.topic==="string"&&typeof x.detail==="string"));
 ck("argument/contribution",eq(T.contributions,S.attribution)&&T.remaining===S.unresolved);
 for(const[role,o]of[["API",A],["INVERSE",V],["SUPPLY",S],["ARGUMENT",T],["MANIFEST",M],["LATER_PARENT",L]])for(const k of["native","host","provider","ref","enumeration"])ck("execution/"+role+"/"+k,has(o.execution,k)&&o.execution[k]===0);
 const passed=checks.filter(x=>x.pass).length;
 return{schema:"p196.count_one_seventeen_ten_two_interfaces.report.v1",status:passed===checks.length?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"SOURCE_DATA_CHANGES_REQUIRED",passed,total:checks.length,failed:checks.filter(x=>!x.pass),counts:{inputs:Object.keys(M.inputs).length,contracts:all.length,owners:new Set(all.map(d=>d.owner)).size,topics:T.derivation.length,local_anchors:anchors.length,endpoint_anchors:endpointAnchors.length,audits:counts},source:ids.SOURCE,checks,qualification:"Source/API/identity/complete-audit/inverse comparisons only. No Lean elaboration, native admission, host/provider/ref action or enumeration. Both actual Q12 survivor modes and their A0/A9 cases remain.",execution:{native:0,host:0,provider:0,ref:0,enumeration:0}};
}
return checkTwoInterfaces;
