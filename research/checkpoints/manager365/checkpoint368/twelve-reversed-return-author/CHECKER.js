
function checkTR(I,M){
 const {H,P}=Function(I.HELPERS)(),checks=[];
 const add=(key,pass)=>checks.push({key,pass:pass===true});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const parse=k=>JSON.parse(I[k]),norm=s=>s.replace(/\s+/g," ").trim();
 const A=parse("API"),B=parse("PARENT_API"),G=parse("GENERATOR"),V=parse("INVERSE"),U=parse("SUPPLY"),R=parse("ARGUMENT"),T=parse("HISTORY"),X=parse("RECOVERY"),PP=parse("PARENT_PEER"),PR=parse("PARENT_RECEIPT");
 for(const [role,id]of Object.entries(M.roles))add("input."+role,typeof I[role]==="string"&&same(H.ident(I[role]),id));
 add("input.count",M.input_count===17&&Object.keys(I).length===17&&Object.keys(M.roles).length===17);
 add("source.api-pin",same(H.ident(I.SOURCE),A.source));
 add("public.api-pin",same(H.ident(I.PUBLIC),A.public));
 add("full.api-pin",same(H.ident(I.FULL),A.full));
 const expected=[
 ["Cell","def",6],["actual_ng_cell","theorem",6],["actual_growing_eq","theorem",7],
 ["KappaZeroCountOneTwelveReversedAt","def",12],
 ["actual_count_one_twelve_reversed_return","theorem",18],
 ["KappaZeroCountOneTwelveReversedConsumerAt","def",14],
 ["SeventeenHighEighteenKappaZeroCountOneTwelveReversedData","def",12],
 ["seventeen_high_eighteen_kappa_zero_count_one_twelve_reversed","theorem",17]];
 add("own.exact-order",same(A.declarations.map(d=>[d.name,d.kind,d.arity]),expected));
 for(const d of A.declarations){
  const extracted=P.apiDecl(I.SOURCE,d.name,A.source.git_blob,d.kind);
  for(const f of ["qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"])
   add("own."+d.name+"."+f,same(extracted[f],d[f]));
 }
 const inherited=[...B.declarations,...B.used_contracts];
 add("inherited.count",inherited.length===359&&A.used_contracts.length===359);
 inherited.forEach((r,i)=>{
  add("inherited.whole-contract."+i,same(r,A.used_contracts[i]));
  add("inherited.qualified-owner."+i,r.owner===A.used_contracts[i]?.owner&&r.qualified===A.used_contracts[i]?.qualified);
 });
 add("contracts.total",A.declarations.length+A.used_contracts.length===367);
 add("contracts.owners",new Set([...A.declarations,...A.used_contracts].map(d=>d.owner)).size===75);
 add("closed-parent.source",same(PP.source,H.ident(I.PARENT_SOURCE)));
 add("closed-parent.api",same(PP.api,H.ident(I.PARENT_API)));
 add("closed-parent.public",same(PP.public,H.ident(I.PARENT_PUBLIC)));
 add("closed-parent.full",same(PP.full,H.ident(I.PARENT_FULL)));
 add("closed-parent.report",PP.passed===1504&&PP.total===1504);
 add("closed-parent.complete",same(PR.complete,A.closed_parent_peer.complete));
 add("closed-parent.decision",same(H.ident(I.PARENT_PEER),A.closed_parent_peer.decision));
 add("closed-parent.receipt",same(H.ident(I.PARENT_RECEIPT),A.closed_parent_peer.receipt));
 add("closed-parent.uncompiled",String(PP.status).includes("UNCOMPILED")&&A.closed_parent_peer.status==="SOURCE_PEER_CLOSED_UNCOMPILED");
 const clean=P.scanLean(I.SOURCE),ns=A.declarations[0].namespace;
 const sourceImports=[...clean.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
 add("source.one-direct-import",same(sourceImports,["P196."+B.declarations[0].namespace]));
 add("source.import-metadata",A.direct_imports.length===1&&A.direct_imports[0].module===sourceImports[0]&&same(A.direct_imports[0].source,H.ident(I.PARENT_SOURCE)));
 add("source.namespace-open",clean.includes("namespace "+ns+"\n"));
 add("source.namespace-end",clean.trimEnd().endsWith("end "+ns));
 add("source.autoImplicit",/^set_option autoImplicit false$/m.test(clean));
 add("source.async",/^set_option Elab\.async false$/m.test(clean));
 add("source.no-admission-token",!/\b(?:sorry|admit|axiom|native_decide|by_contra)\b/.test(clean));
 add("source.no-query-enclosure",!/^#(?:check|print|eval)\b/m.test(clean));
 for(let i=0;i<3;i++){
  const d=A.declarations[i],p=B.declarations[i],c=A.copied_private[i];
  add("copy.literal."+i,d.declaration===p.declaration&&c.declaration===p.declaration);
  add("copy.owner."+i,same(c.owner,H.ident(I.PARENT_SOURCE))&&c.owner_contract===p.qualified);
  add("copy.identity."+i,same(H.ident(d.declaration),c.identity));
  add("copy.source-span."+i,I.SOURCE.slice(c.source_span.offset_utf16,c.source_span.offset_utf16+c.source_span.length_utf16)===d.declaration);
  add("copy.parent-span."+i,I.PARENT_SOURCE.slice(c.owner_span.offset_utf16,c.owner_span.offset_utf16+c.owner_span.length_utf16)===p.declaration);
 }
 const leaf=A.declarations[3],local=A.declarations[4],consumer=A.declarations[5],data=A.declarations[6],endpoint=A.declarations[7],oldData=B.declarations.at(-2),oldEnd=B.declarations.at(-1);
 add("original17.binders",endpoint.binders===oldEnd.binders);
 add("original17.args",same(endpoint.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]));
 add("original17.whole-parent-first",endpoint.type==="("+oldEnd.type+") ∧\n    "+data.name+" L W P a r u v q h p g b");
 add("original17.parent-called-once",(endpoint.body.match(/have retained := seventeen_high_eighteen_kappa_zero_count_one_seventeen_ten_two_interfaces/g)||[]).length===1);
 add("original17.retained-first",endpoint.body.includes("refine ⟨retained, ?_⟩"));
 add("data.exact-two-replacement",data.declaration===oldData.declaration.replace(oldData.name,data.name).replace("KappaZeroCountOneSeventeenTenTwoInterfacesAt","KappaZeroCountOneTwelveReversedConsumerAt"));
 add("consumer.whole-first",consumer.body.startsWith("KappaZeroCountOneSeventeenTenTwoInterfacesAt L W P a r u v q h p g i s j ∧"));
 add("leaf.whole-first",leaf.body.startsWith("KappaZeroCountOneSeventeenTenTwelveAt L W P a r u v q h p g s ∧"));
 add("leaf.conditional-only",leaf.body.includes("(q (s - 6) = 10 →"));
 add("local.no-q10-caller-premise",!local.binders.includes("qFTen")&&local.body.startsWith("by\n  refine ⟨known, ?_⟩\n  intro qFTen"));
 add("local18.exact-args",same(local.args,["L","W","P","a","r","u","v","q","h","p","g","s","system","nine","room","known","atV","atT"]));
 function patch(s,spans){for(const x of [...spans].sort((a,b)=>b.offset-a.offset)){if(s.slice(x.offset,x.offset+x.before.length)!==x.before)throw Error("inverse mismatch");s=s.slice(0,x.offset)+x.after+s.slice(x.offset+x.before.length);}return s;}
 for(const [name,before,after,record]of [["data",oldData.declaration,data.declaration,V.data_adapter],["header",oldEnd.header,endpoint.header,V.endpoint_header]]){
  add("inverse."+name+".before",same(H.ident(before),record.before));
  add("inverse."+name+".after",same(H.ident(after),record.after));
  add("inverse."+name+".forward",patch(before,record.spans)===after);
  add("inverse."+name+".reverse",patch(after,record.reverse_spans)===before);
 }
 add("inverse.data-span-count",V.data_adapter.spans.length===2);
 add("inverse.header-span-count",V.endpoint_header.spans.length===3);
 add("inverse.private-copies",same(V.private_copies,A.copied_private));
 const leafAnchors=[
 "q (s - 8) = 1 ∧ r (s - 8) = 9 ∧ u (s - 8) = 9 ∧ v (s - 8) = 0",
 "carry r (s - 8) = 1 ∧ carry r (W - (s - 8)) = 0",
 "carry u (s - 8) = 1 ∧ carry u (W - (s - 8)) = 1",
 "carry v (s - 8) = 0 ∧ carry v (W - (s - 8)) = 0",
 "h (s - 7) = 9 ∧ p (s - 7) = 9 ∧ h (s - 8) = 9 ∧ p (s - 8) = 9",
 "ReversedHNineAt W P q h p g u v (s - 7)",
 "ReversedHNineAt W P q h p g u v (s - 8)",
 "(q (s - 9) = 8 ∨ q (s - 9) = 17)",
 "(a (s - 8) = 0 ∧ a (s - 9) = 9",
 "carry a (s - 8) = 0 ∧ carry a (s - 9) = 0",
 "(a (s - 9) = 18 ∧ carry a (s - 8) = 1",
 "carry a (L - (s - 9)) = 1"
 ];
 leafAnchors.forEach((x,i)=>add("leaf.exact-field."+i,leaf.body.includes(x)));
 const localAnchors=[
 "rcases kept.2.2.2.2.2.2.2 with eight | twelve",
 "have tPositive : 0 < s - 8 := by omega",
 "have tRoomA : s - 8 < L := by omega",
 "have wRoomA : s - 9 < L := by omega",
 "have tRoomW : s - 8 < W := by omega",
 "have wAInner : L - 1 - (s - 9) = L - (s - 8) := by omega",
 "have vQOuter : W - (s - 7) + 1 = W - (s - 8) := by omega",
 "have vQInner : W - 1 - (s - 7) = W - (s - 6) := by omega",
 "have tQOuter : W - (s - 8) + 1 = W - (s - 9) := by omega",
 "have tQInner : W - 1 - (s - 8) = W - (s - 7) := by omega",
 "have aTEquation := actual_growing_eq L a (s - 8) aa endA tPositive tRoomA",
 "rw [mapA (s - 8) tRoomW, tNext, tPrevious] at aTEquation",
 "have aWQuot := folded_carry_transition a L (s - 9) wRoomA aa.2.2.2.1",
 "rw [wNext, wAInner] at aWQuot",
 "have aWOrdinary := aWQuot.1",
 "have aWReflected := aWQuot.2",
 "have rTUpper : r (s - 8) ≤ 10 := by",
 "have rT := actual_ng_cell W r (s - 8) ar endR tRoomW",
 "rw [mapR (s - 8) tRoomW, tNext, rVLow, rVBack] at rT",
 "have uTOriginal := actual_ng_cell W u (s - 8) au endU tRoomW",
 "have vTOriginal := actual_ng_cell W v (s - 8) av endV tRoomW",
 "have trueT : TrueUVAt W u v q (s - 8) := by",
 "refine ⟨uTOriginal, vTOriginal, ?_⟩",
 "rw [tNext, uVLow, uVBack] at uT",
 "rw [tNext, vVLow, vVBack] at vT",
 "have aEarlier :",
 "have fPorts := atF.1.2.1",
 "rw [CoupledPortTransition, fHInner, hFNine, pFNine, hFOut, hFInner,",
 "have qV := atV.2.1",
 "rw [GrowingAdjacentTransition, vNext, vPrevious, vQOuter, vQInner, qVEight] at qV",
 "have hVBound : h (s - 7) ≤ 10 := by",
 "have vPorts := atV.1.2.1",
 "have gVNine := atV.1.1.1",
 "have qTOne : q (s - 8) = 1 := by",
 "have phaseV : ReversedHNineAt W P q h p g u v (s - 7) := by",
 "refine ⟨Or.inl hVNine, pVNine, atV, ?_, ?_, ?_, ?_, trueV, ?_⟩",
 "have qT := atT.2.1",
 "rw [GrowingAdjacentTransition, tNext, tPrevious, tQOuter, tQInner, qTOne] at qT",
 "have hTBound : h (s - 8) ≤ 11 := by omega",
 "have tPorts := atT.1.2.1",
 "have gTNine := atT.1.1.1",
 "have qWModes : q (s - 9) = 8 ∨ q (s - 9) = 17 := by omega",
 "have phaseT : ReversedHNineAt W P q h p g u v (s - 8) := by",
 "refine ⟨Or.inl hTNine, pTNine, atT, ?_, ?_, ?_, ?_, trueT, ?_⟩"
 ];
 localAnchors.forEach((x,i)=>add("local.actual-anchor."+i,local.body.includes(x)));
 add("local.room-before-first-map",local.body.indexOf("have tRoomW :")<local.body.indexOf("have aTEquation :=")&&local.body.indexOf("have wRoomA :")<local.body.indexOf("have aWQuot :="));
 add("local.no-flat-construction",!/\bFlatNineAt\b/.test(local.body));
 add("local.no-transport-selection",!/\b(?:to_existing_exit|Classical\.choose|Nat\.find|Exists\.choose)\b/.test(local.body));
 const endpointAnchors=[
 "intro k hk exited before i highExit",
 "have supplied := retained.2 k hk exited before i highExit",
 "intro count positive bounded walk eighteen",
 "supplied.2 count positive bounded walk eighteen",
 "refine ⟨sameExit, incoming, ?_⟩",
 "intro regularNine uOutZero vOutOne nextVFourteen kappaZero",
 "have known := profileSupply regularNine uOutZero vOutOne nextVFourteen kappaZero",
 "refine ⟨known.1, known.2.1, ?_⟩",
 "have exactEntry := known.2.2 countOne",
 "refine ⟨exactEntry.1, exactEntry.2, ?_⟩",
 "intro qNTen qETwelve",
 "have previous := (exactEntry.2.2 qNTen).2 qETwelve",
 "have fFive := previous.1",
 "have atV := previous.2.1",
 "have actualTwelve := previous.2.2",
 "have beforeT : i - 9 < k := by omega",
 "have tIndex : 3 + (i - 9) = i + 2 * count - 8 := by omega",
 "have atT := before (i - 9) beforeT",
 "rw [tIndex] at atT",
 "have lastA := incoming.1.1.2.2.1",
 "have room := lastA.2.1",
 "old.1.1.1 nine room actualTwelve atV atT"
 ];
 endpointAnchors.forEach((x,i)=>add("endpoint.actual-anchor."+i,endpoint.body.includes(x)));
 add("endpoint.before-after-intrinsic-lower",endpoint.body.indexOf("have fFive :=")<endpoint.body.indexOf("have beforeT :"));
 add("endpoint.no-generic20-repeat",!/\bearlier_q_one_backward_seventeen_one_previous_physical\b/.test(endpoint.body));
 const all=[...A.declarations,...A.used_contracts],contract=n=>all.find(x=>x.name===n);
 const activeNames=["EightEntrySystem","GrowingAdjacentTransition","GrowingCoupledNineAt","CoupledNineAt","CoupledPortTransition","ReversedHNineAt","TrueUVAt","carry_bounded","folded_carry_transition","next_column_no_overflow","next_column_overflow_interior","KappaZeroCountOneSeventeenTenTwelveAt","KappaZeroCountOneSeventeenTenEightAt","KappaZeroCountOneSeventeenTenTwoInterfacesAt","ActualAGrowingWindow","HighEighteenZeroIncomingAt","HighEighteenAncestralZeroInletAt","HighEighteenAncestralCutAt","EightSeventeenOlderData","EightSeventeenCarryData","FlatNineAt"];
 for(const n of activeNames)add("supplier.full-record."+n,!!contract(n)&&typeof contract(n).header==="string"&&typeof contract(n).declaration==="string");
 add("supplier.reversed-H-actual-outlet",contract("ReversedHNineAt").body.includes("carry h (i + 1) = 1 ∧ carry h (P - (i + 1)) = 0"));
 add("supplier.flat-distinct-outlet",contract("FlatNineAt").body.includes("carry h (i + 1) = 0"));
 add("supplier.full-Q-reflection",contract("GrowingAdjacentTransition").body.includes("carry q (W - i + 1)")&&contract("GrowingAdjacentTransition").body.includes("carry q (W - 1 - i)"));
 const publicDecl=A.declarations.filter(d=>!d.declaration.startsWith("private "));
 for(let i=0;i<publicDecl.length;i++){
  add("public.full-example."+i,G.public_examples[i].name===publicDecl[i].name&&G.public_examples[i].text===P.publicExample(publicDecl[i]));
  add("public.axioms-query."+i,G.public_suffix_queries[i]==="#print axioms "+publicDecl[i].qualified);
 }
 const publicBody=G.public_prefix+G.public_examples.map(x=>x.text).join("\n\n")+"\n\n"+G.public_suffix_queries.join("\n")+"\n";
 add("public.regeneration",publicBody===I.PUBLIC);
 const F=G.full_construction;
 add("full.regeneration",F.leading_import+F.separator_before_parent+I.PARENT_FULL+F.separator_before_public_tail+I.PUBLIC.slice(F.public_tail_remove_exact_prefix.length)===I.FULL);
 add("full.parent-pin",same(H.ident(I.PARENT_FULL),F.parent));
 const expectedBlocks=[...P.assertionBlocks(I.PARENT_FULL),...P.assertionBlocks(I.PUBLIC)],blocks=P.assertionBlocks(I.FULL);
 add("full.assertion-count",expectedBlocks.length===694&&blocks.length===694);
 expectedBlocks.forEach((b,i)=>add("full.assertion."+i,blocks[i]===b));
 const queries=s=>[...s.matchAll(/^#(?:print axioms|check)\s+.+$/gm)].map(m=>m[0]);
 add("full.queries-literal",same(queries(I.FULL),[...queries(I.PARENT_FULL),...queries(I.PUBLIC)]));
 const pc=auditCounts(I.PUBLIC,P),fc=auditCounts(I.FULL,P);
 add("public.counts",same(pc,{assertions:5,arguments:73,terminal:3,recursive:0,constructor:0,complete_bodies:3}));
 add("full.counts",same(fc,{assertions:694,arguments:7947,terminal:396,recursive:5,constructor:1,complete_bodies:402}));
 for(const role of ["PUBLIC","FULL"]){
  const s=P.scanLean(I[role]);let nonImport=false,imports=0,late=0;
  for(const line of s.split("\n")){const t=line.trim();if(!t)continue;if(/^import\s+/.test(t)){imports++;if(nonImport)late++;}else nonImport=true;}
  add(role+".leading-imports",imports===(role==="PUBLIC"?1:113)&&late===0);
  add(role+".autoImplicit",/^set_option autoImplicit false$/m.test(s));
  add(role+".async",/^set_option Elab\.async false$/m.test(s));
  const open=s.indexOf("open "+ns+"\n"),first=s.indexOf(G.public_examples[0].text);
  add(role+".own-open-before-own-assertions",open>=0&&first>open);
 }
 for(const[n,o]of[["API",A],["INVERSE",V],["SUPPLY",U],["ARGUMENT",R],["HISTORY",T]])
  for(const mode of ["native","lean","host","provider","ref","enumeration"])
   add("execution."+n+"."+mode,Object.prototype.hasOwnProperty.call(o.execution,mode)&&o.execution[mode]===0);
 add("supply.source",same(U.source,A.source));
 add("supply.api",same(U.api,H.ident(I.API)));
 add("supply.local18",same(U.local18.arguments,local.args));
 add("supply.original17",same(U.original17.arguments,endpoint.args));
 add("argument.source",same(R.source,A.source));
 add("argument.api",same(R.api,H.ident(I.API)));
 add("argument.34-topics",R.topics.length===34);
 add("history.source-unchanged",T.source_changes_after_first_publication===0);
 add("recovery.exact-source",same(X.expected_source,A.source)&&X.outcome==="RECOVERED_EXACT_REMOTE_BODY_NO_RETRY");
 add("obstruction.exact-H-phase",U.obstruction.source_field.includes("1/0")&&U.obstruction.unavailable.includes("0/1"));
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196.count-one-twelve-reversed.report.v1",status:failures.length?"SOURCE_DATA_FINDINGS":"PASS_SOURCE_DATA_UNCOMPILED",source:A.source,total:checks.length,passed:checks.length-failures.length,failures,counts:{own:8,inherited:359,total_contracts:367,owners:75,public:pc,full:fc,inputs:17,topics:34},checks,qualification:"Source/API/DATA comparisons and symbolic source argument only; no Lean elaboration, native execution, inherited proof rerun or complete branch exclusion.",execution:{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0}};
}
function auditCounts(body,P){
 let args=0,terminal=0,recursive=0,constructor=0;
 const blocks=P.assertionBlocks(body);
 for(const b of blocks){
  const t=P.scanLean(b);args+=P.binderArgs(t.slice(7,P.topColon(t))).length;
  let depth=0,at=-1;
  for(let j=0;j<t.length-1;j++){
   if("([{".includes(t[j]))depth++;
   else if(")]}".includes(t[j]))depth--;
   else if(depth===0&&t[j]===":"&&t[j+1]==="="){at=j;break;}
  }
  if(at<0)throw Error("assertion boundary");
  const proof=t.slice(at+2).trim();
  if(/^(?:by\s+)?(?:exact\s+)?(?:Iff\.)?rfl\s*$/.test(proof))terminal++;
  else if(/\brfl\b/.test(proof))recursive++;
  else if(/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(proof))constructor++;
 }
 return{assertions:blocks.length,arguments:args,terminal,recursive,constructor,complete_bodies:terminal+recursive+constructor};
}
return checkTR;