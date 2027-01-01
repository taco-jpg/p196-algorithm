function checkEightPhases(I,M){
 const {H,P}=Function(I.TOOLS)(), checks=[],ids={},owners={};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(id,p)=>checks.push({id,pass:p===true});
 const has=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const clean=s=>s===null?null:s.slice(0,P.scanLean(s).trimEnd().length).trimEnd();
 const norm=s=>P.scanLean(s).replace(/\s+/g," ").trim();
 for(const[role,id]of Object.entries(M.inputs)){
  ck("input/"+role+"/present",typeof I[role]==="string");
  if(typeof I[role]==="string"){
   ids[role]=H.ident(I[role]);owners[ids[role].git_blob]=I[role];
   ck("input/"+role+"/identity",eq(ids[role],id));
  }
 }
 const A=JSON.parse(I.API),B=JSON.parse(I.PARENT_API),G=JSON.parse(I.GENERATOR),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),T=JSON.parse(I.ARGUMENT),R=JSON.parse(I.PARENT_RECEIPT),L=JSON.parse(I.LATER_C422);
 const ns="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenTenEightPhases";
 const state=A.declarations[3],loc=A.declarations[4],con=A.declarations[5],data=A.declarations[6],end=A.declarations[7];
 const oldCon=B.declarations[4],oldData=B.declarations[5],oldEnd=B.declarations[6];
 const all=[...A.declarations,...A.used_contracts],inherited=[...B.declarations,...B.used_contracts];
 const byName=n=>all.find(d=>d.name===n);
 ck("source/exact",ids.SOURCE.git_blob==="d14b78df8c7b4b1cd638ab79edaea69439b4fc0d");
 ck("source/parent",ids.PARENT_SOURCE.git_blob==="c422a4b6a7d1bb5bc1a4318c39a80456d65776e5");
 ck("source/namespace",eq(I.SOURCE.split("\n").filter(x=>/^namespace\b/.test(x)),["namespace "+ns]));
 ck("source/end",eq(I.SOURCE.split("\n").filter(x=>/^end\b/.test(x)),["end "+ns]));
 ck("source/import",eq([...I.SOURCE.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["P196."+oldEnd.namespace]));
 ck("source/import-binding",A.direct_imports.length===1&&A.direct_imports[0].module==="P196."+oldEnd.namespace&&eq(A.direct_imports[0].source,ids.PARENT_SOURCE));
 ck("source/options",/^set_option autoImplicit false$/m.test(I.SOURCE)&&/^set_option Elab\.async false$/m.test(I.SOURCE));
 ck("source/no-forbidden",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(P.scanLean(I.SOURCE)));
 ck("api/333-contracts",A.declarations.length===8&&A.used_contracts.length===325&&all.length===333);
 ck("api/68-owners",new Set(all.map(d=>d.owner)).size===68);
 ck("api/inherited-exact",eq(A.used_contracts,inherited));
 ck("api/qualified-unique",new Set(all.map(d=>d.qualified)).size===all.length);
 for(const d of all){
  if(typeof owners[d.owner]!=="string")throw Error("Missing owner "+d.owner);
  const actual=P.apiDecl(owners[d.owner],d.name,d.owner);actual.body=clean(actual.body);actual.declaration=clean(actual.declaration);
  for(const k of Object.keys(actual))ck("contract/"+d.qualified+"/"+k,eq(actual[k],d[k]));
 }
 for(const[k,role]of[["source","SOURCE"],["public","PUBLIC"],["full","FULL"],["generator","GENERATOR"]])ck("api/identity/"+k,eq(A[k],ids[role]));
 ck("api/own-namespace",A.declarations.every(d=>d.namespace===ns&&d.qualified===ns+"."+d.name));
 ck("api/arities",eq(A.declarations.map(d=>d.arity),[6,6,7,12,20,14,12,17]));
 ck("api/local20",eq(loc.args,["L","W","P","a","r","u","v","q","h","p","g","s","system","nine","room","atF","atZ","profile","aEight","aThree"]));
 ck("api/local-result",norm(loc.type)===norm(state.name+" "+state.args.join(" ")));
 ck("api/local-A3-explicit",loc.binders.includes("(aThree : a 3 = 12)"));
 ck("api/original17",end.binders===oldEnd.binders&&eq(end.args,oldEnd.args)&&eq(A.original17,oldEnd.args));
 ck("api/whole-parent-first",norm(end.type)===norm("("+oldEnd.type+") ∧ "+data.name+" "+data.args.join(" ")));
 ck("api/per-input-parent-first",con.body.startsWith(oldCon.name+" L W P a r u v q h p g i s j ∧"));
 ck("api/Data-binders",data.binders===oldData.binders);
 ck("parent/API",eq(A.original17_parent.api,ids.PARENT_API));
 ck("parent/complete-receipt",eq(A.original17_parent.complete,R.complete)&&eq(A.original17_parent.receipt,ids.PARENT_RECEIPT));
 ck("parent/selection",eq(R.selected.source,ids.PARENT_SOURCE)&&eq(R.selected.api,ids.PARENT_API)&&eq(R.selected.public,ids.PARENT_PUBLIC)&&eq(R.selected.full,ids.PARENT_FULL));
 ck("parent/contracts",eq(A.original17_parent.endpoint,oldEnd)&&eq(A.original17_parent.data,oldData));
 ck("parent/construction-pending",A.parent_peer_at_source_publication==="ROOT_C422_PENDING_AT_D14B_PUBLICATION");
 ck("parent/later-closure-additive",L.closed_parent.source===ids.PARENT_SOURCE.git_blob&&L.closed_parent.passed===1233&&L.closed_parent.total===1233&&eq(L.applies_to,ids.SOURCE)&&eq(A.parent_peer_now,ids.LATER_C422));
 ck("parent/later-whole-members",L.member_readbacks.length===10&&L.member_readbacks.every(x=>x.whole_read===true&&typeof x.identity.git_blob==="string"));
 ck("copies/three",eq(A.copied_private.map(x=>x.name),["Cell","actual_ng_cell","actual_growing_eq"]));
 for(const c of A.copied_private){
  const d=A.declarations.find(x=>x.name===c.name),o=P.apiDecl(I.PARENT_SOURCE,c.name,ids.PARENT_SOURCE.git_blob);
  ck("copy/"+c.name+"/literal",clean(d.declaration)===clean(o.declaration)&&c.declaration===clean(o.declaration));
  ck("copy/"+c.name+"/identity",eq(H.ident(c.declaration),c.identity));
  ck("copy/"+c.name+"/owner",c.owner===ids.PARENT_SOURCE.git_blob&&eq(c.owner_identity,ids.PARENT_SOURCE));
  ck("copy/"+c.name+"/source-span",I.SOURCE.slice(c.source_span.offset_utf16,c.source_span.offset_utf16+c.source_span.length_utf16)===c.declaration);
  ck("copy/"+c.name+"/owner-span",I.PARENT_SOURCE.slice(c.owner_span.offset_utf16,c.owner_span.offset_utf16+c.owner_span.length_utf16)===c.declaration);
 }
 const hp=A.literal_hp_span;
 ck("copy/hp/owner",hp.owner===ids.PARENT_SOURCE.git_blob);
 ck("copy/hp/identity",eq(H.ident(hp.body),hp.identity));
 ck("copy/hp/source-span",I.SOURCE.slice(hp.source_offset,hp.source_offset+hp.body.length)===hp.body);
 ck("copy/hp/owner-span",I.PARENT_SOURCE.slice(hp.owner_offset,hp.owner_offset+hp.body.length)===hp.body);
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
 const counts={public:auditCounts(I.PUBLIC,P),full:auditCounts(I.FULL,P),parent:auditCounts(I.PARENT_FULL,P)};
 ck("audit/public5-75-3",eq(counts.public,{assertions:5,arguments:75,terminal:3,recursive:0,constructor:0,complete_bodies:3}));
 ck("audit/full673-7610-393",eq(counts.full,{assertions:673,arguments:7610,terminal:387,recursive:5,constructor:1,complete_bodies:393}));
 ck("audit/parent668-7535-390",eq(counts.parent,{assertions:668,arguments:7535,terminal:384,recursive:5,constructor:1,complete_bodies:390}));
 for(const k of Object.keys(counts))ck("audit/count-binding/"+k,eq(counts[k],A.counts[k]));
 for(const role of ["PUBLIC","FULL"]){
  ck("audit/"+role+"/autoImplicit_false",/^set_option autoImplicit false$/m.test(I[role]));
  ck("audit/"+role+"/Elab_async_false",/^set_option Elab\.async false$/m.test(I[role]));
 }
 ck("audit/generator/autoImplicit_false",/^set_option autoImplicit false$/m.test(G.public_prefix));
 ck("audit/generator/Elab_async_false",/^set_option Elab\.async false$/m.test(G.public_prefix));
 ck("audit/public-reconstruction",G.public_prefix+G.public_examples.map(x=>x.text).join("\n\n")+"\n\n"+G.public_suffix_queries.join("\n")+"\n"===I.PUBLIC);
 ck("audit/full-reconstruction",G.full_prefix+I.PARENT_FULL+G.full_suffix===I.FULL&&eq(G.parent_full,ids.PARENT_FULL));
 ck("audit/generator-source",eq(G.source,ids.SOURCE));
 const pubs=A.declarations.filter(d=>!d.header.startsWith("private "));
 ck("audit/five-public",pubs.length===5&&G.public_examples.length===5);
 for(const[i,d]of pubs.entries()){
  ck("audit/full-own/"+i,G.public_examples[i].qualified===d.qualified&&G.public_examples[i].text===P.publicExample(d));
  ck("audit/queries/"+i,G.public_suffix_queries[i]==="#print axioms "+d.qualified&&I.SOURCE.includes("#check "+d.qualified));
 }
 const pb=P.assertionBlocks(I.PARENT_FULL),fb=P.assertionBlocks(I.FULL),ob=P.assertionBlocks(I.PUBLIC);
 for(let i=0;i<pb.length;i++)ck("audit/parent-assertion/"+i,pb[i]===fb[i]);
 for(let i=0;i<ob.length;i++)ck("audit/own-assertion/"+i,ob[i]===fb[pb.length+i]);
 for(const role of ["PUBLIC","FULL"]){
  const body=I[role],start=body.indexOf(P.publicExample(state)),opened=body.indexOf("open "+ns+"\n");
  ck("audit/namespace-before/"+role,opened>=0&&start>opened);
  ck("audit/namespace-commands/"+role,body.split("\n").filter(x=>/^(?:open|namespace|end)\b/.test(x)).every(x=>/^(?:namespace|end)\s+[A-Za-z0-9_.]+$/.test(x)||/^open\s+[A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*(?:\s+\([A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*\))?$/.test(x)));
 }
 function apply(body,spans){let out=body;for(const x of [...spans].reverse()){if(out.slice(x.offset,x.offset+x.before.length)!==x.before)throw Error("Exact inverse span");out=out.slice(0,x.offset)+x.after+out.slice(x.offset+x.before.length);}return out;}
 const shared=byName("earlier_q_one_previous_ports");
 for(const[label,part,before,after]of[
 ["data",V.data_adapter,clean(oldData.declaration),clean(data.declaration)],
 ["header",V.endpoint_header_adapter,oldEnd.header,end.header],
 ["shared",V.shared_result_adapter,shared.type,A.shared_consumer.result_at_f],
 ["creation",V.source_creation,"",I.SOURCE]]){
  ck("inverse/"+label+"/before",eq(H.ident(before),part.before));
  ck("inverse/"+label+"/after",eq(H.ident(after),part.after));
  ck("inverse/"+label+"/forward",apply(before,part.spans)===after);
  ck("inverse/"+label+"/reverse",apply(after,part.reverse_spans)===before);
 }
 ck("inverse/two-data-spans",V.data_adapter.spans.length===2&&V.data_adapter.reverse_spans.length===2);
 ck("inverse/two-header-spans",V.endpoint_header_adapter.spans.length===2&&V.endpoint_header_adapter.reverse_spans.length===2);
 ck("inverse/seven-shared-spans",V.shared_result_adapter.spans.length===7&&V.shared_result_adapter.reverse_spans.length===7);
 ck("inverse/shared-substitutions",eq(V.shared_result_adapter.spans.map(x=>[x.before,x.after]),[["(4 + n)","(s - 6)"],["(4 + n)","(s - 6)"],["(3 + n)","(s - 7)"],["(4 + n)","(s - 6)"],["(3 + n)","(s - 7)"],["(3 + n)","(s - 7)"],["(4 + n)","(s - 6)"]]));
 ck("inverse/source-parent",eq(V.source,ids.SOURCE)&&eq(V.parent,ids.PARENT_SOURCE));
 ck("inverse/copies",eq(V.copied_private,A.copied_private)&&eq(V.literal_hp_span,A.literal_hp_span));
 ck("inverse/retention",Object.values(V.retention).every(x=>x===true));
 const anchors=[
  [
    "room/e-positive",
    "have ePositive : 0 < s - 5 := by omega"
  ],
  [
    "room/f-positive",
    "have fPositive : 0 < s - 6 := by omega"
  ],
  [
    "room/v-positive",
    "have vPositive : 0 < s - 7 := by omega"
  ],
  [
    "room/w-positive",
    "have wPositive : 0 < s - 8 := by omega"
  ],
  [
    "room/f-A",
    "have fRoomA : s - 6 < L := by omega"
  ],
  [
    "room/v-A",
    "have vRoomA : s - 7 < L := by omega"
  ],
  [
    "room/w-A",
    "have wRoomA : s - 8 < L := by omega"
  ],
  [
    "Q-outer/n",
    "have nQOuter : W - (s - 4) + 1 = W - (s - 5) := by omega"
  ],
  [
    "Q-outer/e",
    "have eQOuter : W - (s - 5) + 1 = W - (s - 6) := by omega"
  ],
  [
    "Q-outer/f",
    "have fQOuter : W - (s - 6) + 1 = W - (s - 7) := by omega"
  ],
  [
    "Q-inner/f",
    "have fQInner : W - 1 - (s - 6) = W - (s - 5) := by omega"
  ],
  [
    "A-inner/v",
    "have vAInner : L - 1 - (s - 7) = L - (s - 6) := by omega"
  ],
  [
    "band/e",
    "have atE := earlier.1.2.1"
  ],
  [
    "band/n",
    "have atN := earlier.1.2.2.1"
  ],
  [
    "flat/z",
    "have flatZ : FlatNineAt P h p g (s - 3) := earlier.1.1.1.1.1"
  ],
  [
    "R/e18",
    "have rEEighteen : r (s - 5) = 18 := by omega"
  ],
  [
    "Q4/exact",
    "have qFour : q 4 = 8 := ports.2.2.2.2.2.2.2.2.1"
  ],
  [
    "f-five/general",
    "have fAtLeastFive (modes : q (s - 6) = 1 ∨ q (s - 6) = 10) :\n      5 ≤ s - 6 := by"
  ],
  [
    "f-three/A3",
    "have actualThree : a (s - 6) = 12 := by simpa only [index] using aThree"
  ],
  [
    "f-four/Q4",
    "have actualFour : q (s - 6) = 8 := by simpa only [index] using qFour"
  ],
  [
    "e/R-cell",
    "have rE := actual_ng_cell W r (s - 5) ar endR eRoomW"
  ],
  [
    "e/U-cell",
    "have uE := actual_ng_cell W u (s - 5) au endU eRoomW"
  ],
  [
    "e/V-cell",
    "have vE := actual_ng_cell W v (s - 5) av endV eRoomW"
  ],
  [
    "e/Q-range",
    "have qERange : 6 ≤ q (s - 5) ∧ q (s - 5) ≤ 13 := by"
  ],
  [
    "z/HP",
    "have hpZ := atZ.1.2.1"
  ],
  [
    "n/HP",
    "have hpN := atN.1.2.1"
  ],
  [
    "n/Q",
    "have qN := atN.2.1"
  ],
  [
    "n/H1/eQ9",
    "have qENine : q (s - 5) = 9 := by omega"
  ],
  [
    "n/H1/eH12",
    "have hETwelve : h (s - 5) = 12 := by"
  ],
  [
    "n/H1/eH-upper",
    "have hEUpper : h (s - 5) ≤ 10 := by omega"
  ],
  [
    "A/f-physical",
    "have aFEquation := actual_growing_eq L a (s - 6) aa endA fPositive fRoomA"
  ],
  [
    "A/f-map",
    "rw [mapA (s - 6) fRoomW, fNext, fPrevious] at aFEquation"
  ],
  [
    "A/two-quotients",
    "have aVPrior := folded_carry_transition a L (s - 7) vRoomA aa.2.2.2.1"
  ],
  [
    "A/quotient-indices",
    "rw [vNext, vAInner] at aVPrior"
  ],
  [
    "R/f-lower",
    "have rFLower : 8 ≤ r (s - 6) := by"
  ],
  [
    "f/actual-U",
    "have uFOriginal := actual_ng_cell W u (s - 6) au endU fRoomW"
  ],
  [
    "f/actual-V",
    "have vFOriginal := actual_ng_cell W v (s - 6) av endV fRoomW"
  ],
  [
    "f/full-TrueUV",
    "have trueF : TrueUVAt W u v q (s - 6) := by"
  ],
  [
    "record/common-first",
    "refine ⟨kept, aEight, rEEighteen, trueF, aFEquation,\n    aVPrior.1, aVPrior.2, ?_⟩"
  ],
  [
    "Q8/e-H-lower",
    "have hELower : 8 ≤ h (s - 5) := by omega"
  ],
  [
    "Q8/Qf10-R5",
    "have rFFive : r (s - 6) = 5 := by omega"
  ],
  [
    "Q8/full-actual",
    "have actualF : EarlierQOneActualPorts L W a r u v (s - 6) := by"
  ],
  [
    "Q8/five-used",
    "refine ⟨fAtLeastFive qFModes, fRoomA, uFNine, vFZero,"
  ],
  [
    "Q8/flatN",
    "have flatN : FlatNineAt P h p g (s - 4) := by"
  ],
  [
    "Q8/flatE",
    "have flatE : FlatNineAt P h p g (s - 5) := by"
  ],
  [
    "Q8/retained",
    "exact Or.inl ⟨qEEight, flatN, flatE, qFOne, actualF⟩"
  ],
  [
    "Q12/H2-tested",
    "by_cases hTwo : h (s - 5) = 2"
  ],
  [
    "Q12/H2/Qf9",
    "have qFNine : q (s - 6) = 9 := by omega"
  ],
  [
    "Q12/H2/currentQ0",
    "have qELowZero : carry q (s - 5) = 0 := by omega"
  ],
  [
    "Q12/H2/Hf2",
    "have hFTwo : h (s - 6) = 2 := by"
  ],
  [
    "Q12/H2/true-Q",
    "qFNine, qELowZero, qEPorts.2] at qF"
  ],
  [
    "Q12/Hf-bound",
    "have hFUpper : h (s - 6) ≤ 11 := by"
  ],
  [
    "Q12/Hf9",
    "have hFNine : h (s - 6) = 9 := by omega"
  ],
  [
    "Q12/full-ReversedH",
    "have reversedF : ReversedHNineAt W P q h p g u v (s - 6) := by"
  ],
  [
    "Q12/full-record",
    "refine ⟨Or.inl hFNine, pFNine, atF, ?_, ?_, ?_, ?_, trueF, ?_⟩"
  ],
  [
    "Q12/keep-quotients",
    "rcases aVPrior with ⟨ordinary, reflected⟩"
  ],
  [
    "Q12/both-Q",
    "rcases qFModes with one | ten"
  ]
];
 const endpointAnchors=[
  [
    "parent/call",
    "have retained := seventeen_high_eighteen_kappa_zero_count_one_seventeen_ten_seven"
  ],
  [
    "parent/first",
    "refine ⟨retained, ?_⟩"
  ],
  [
    "same/selected-count",
    "supplied.2 count positive bounded walk eighteen"
  ],
  [
    "same/count-one",
    "have exactEntry := known.2.2 countOne"
  ],
  [
    "same/profile",
    "have profile := exactEntry.2.1.2 qTen"
  ],
  [
    "same/A8",
    "have aEight := (exactEntry.2.2 qTen).1"
  ],
  [
    "intrinsic/nine",
    "have nine : 9 ≤ i + 2 * count := by omega"
  ],
  [
    "intrinsic/room",
    "have room := lastA.2.1"
  ],
  [
    "before/f-bound",
    "have beforeF : i - 7 < k := by omega"
  ],
  [
    "before/z-bound",
    "have beforeZ : i - 4 < k := by omega"
  ],
  [
    "before/f-index",
    "have fIndex : 3 + (i - 7) = i + 2 * count - 6 := by omega"
  ],
  [
    "before/z-index",
    "have zIndex : 3 + (i - 4) = i + 2 * count - 3 := by omega"
  ],
  [
    "before/f-same",
    "have atF := before (i - 7) beforeF"
  ],
  [
    "before/z-same",
    "have atZ := before (i - 4) beforeZ"
  ],
  [
    "original/A3-supplier",
    "have accepted : EightAcceptedIncoming L a b := old.1.1.2.2.1"
  ],
  [
    "original/A3-projection",
    "have aThree : a 3 = 12 := accepted.2.2.2.2.2.2.2"
  ],
  [
    "physical/original-arguments",
    "old.1.1.1 nine room atF atZ profile aEight aThree"
  ],
  [
    "physical/full-record",
    "refine ⟨physical, ?_⟩"
  ],
  [
    "shared/actual-bound",
    "have fFive : 5 ≤ i + 2 * count - 6 := actualF.1"
  ],
  [
    "shared/inside",
    "have sharedInside : i + 2 * count - 10 + 2 < k := by omega"
  ],
  [
    "shared/f-index",
    "have sharedF : 4 + (i + 2 * count - 10) = i + 2 * count - 6 := by omega"
  ],
  [
    "shared/e-index",
    "have sharedE : 5 + (i + 2 * count - 10) = i + 2 * count - 5 := by omega"
  ],
  [
    "shared/v-index",
    "have sharedV : 3 + (i + 2 * count - 10) = i + 2 * count - 7 := by omega"
  ],
  [
    "shared/call",
    "Direct196Nongrowth.TwoEntryEarlierQOnePredecessor.earlier_q_one_previous_ports"
  ],
  [
    "shared/same-before",
    "old.1.1.1 before sharedInside"
  ],
  [
    "shared/whole-result",
    "simpa only [sharedF, sharedV] using suppliedEarlier"
  ]
];
 for(const[id,text]of anchors)ck("local/"+id,loc.body.includes(text));
 for(const[id,text]of endpointAnchors)ck("endpoint/"+id,end.body.includes(text));
 ck("source/room-before-first-physical",loc.body.indexOf("have wPositive")<loc.body.indexOf("have rE := actual_ng_cell")&&loc.body.indexOf("have fRoomA")<loc.body.indexOf("have aFEquation :="));
 ck("source/room-before-original-before",end.body.indexOf("have beforeF")<end.body.indexOf("have atF := before")&&end.body.indexOf("have beforeZ")<end.body.indexOf("have atZ := before"));
 ck("source/A3-before-physical",end.body.indexOf("have aThree")<end.body.indexOf("have physical :="));
 ck("source/no-new-traversal",!/\b(?:high_ten_to_existing_exit|one_ten_to_existing_exit|reversed_p_to_existing_exit|reversed_h_to_existing_exit)\b/.test(loc.body+end.body));
 ck("source/shared-exactly-once",(end.body.match(/\.earlier_q_one_previous_ports\b/g)||[]).length===1);
 ck("shared/complete-contract",eq(A.shared_consumer.contract,shared));
 ck("shared/whole-result",norm(con.body)===norm(oldCon.name+" L W P a r u v q h p g i s j ∧ (q (s - 4) = 10 → "+state.name+" L W P a r u v q h p g s ∧ (q (s - 5) = 8 → "+A.shared_consumer.result_at_f+"))"));
 ck("shared/20-inputs",shared.arity===20&&eq(shared.args,["L","W","P","a","r","u","v","q","h","p","g","k","n","system","before","inside","qOne","qEight","flat","actual"]));
 function topAnd(body){
  const t=P.scanLean(body);let depth=0,start=0,out=[];
  for(let i=0;i<t.length;i++){
   if("([{".includes(t[i]))depth++;
   else if(")]}".includes(t[i]))depth--;
   else if(depth===0&&t[i]==="∧"){out.push(t.slice(start,i).trim());start=i+1;}
  }
  out.push(t.slice(start).trim());return out;
 }
 const fields=topAnd(state.body);
 ck("state/common-eight-fields",fields.length===8);
 ck("state/whole-a7-first",fields[0]==="KappaZeroCountOneSeventeenTenAt L W P a r u v q h p g s");
 ck("state/A8-R18",fields[1]==="a (s - 6) = 8"&&fields[2]==="r (s - 5) = 18");
 ck("state/full-TrueUV",fields[3]==="TrueUVAt W u v q (s - 6)");
 ck("state/actual-grow-equation",norm(fields[4])===norm("r (s - 6) + 10 * (carry a (s - 5) + carry a (L - (s - 7))) = a (s - 6) + a (s - 7) + carry a (s - 6) + carry a (L - (s - 6))"));
 ck("state/ordinary-quotient",norm(fields[5])===norm("carry a (s - 6) = (a (s - 7) + carry a (s - 7)) / 10"));
 ck("state/reflected-quotient",norm(fields[6])===norm("carry a (L - (s - 7)) = (a (s - 7) + carry a (L - (s - 6))) / 10"));
 ck("state/Q8-interface",fields[7].includes("q (s - 5) = 8")&&fields[7].includes("EarlierQOneActualPorts L W a r u v (s - 6)"));
 ck("state/Q12-interface",fields[7].includes("q (s - 5) = 12")&&fields[7].includes("ReversedHNineAt W P q h p g u v (s - 6)"));
 ck("state/Q12-correlated-A",fields[7].includes("a (s - 7) = 6 + 9 * carry a (s - 6)")&&fields[7].includes("a (s - 7) = 7 + 9 * carry a (s - 6)"));
 ck("projection/original-A3",topAnd(byName("EightAcceptedIncoming").body).at(-1)==="a 3 = 12");
 ck("projection/original-Q4",topAnd(byName("EightEntryPorts").body)[8]==="q 4 = 8");
 const oldProfile=byName("KappaZeroCountOneSeventeenTenAt"),oldFields=topAnd(oldProfile.body);
 ck("projection/A7or8",oldFields[12]==="(a (s - 6) = 7 ∨ a (s - 6) = 8)");
 ck("projection/A-back0",oldFields[13]==="carry a (L - (s - 6)) = 0");
 ck("projection/R-link",oldFields[14]==="r (s - 5) = 10 + a (s - 6)");
 const path=["KappaZeroCountOneSeventeenAPredecessorAt","KappaZeroCountOneEightExcludedAt","KappaZeroCountOneEightAThirteenAt","KappaZeroCountOneEightPriorTenAt","KappaZeroCountOneEarlierAt"];
 for(let i=0;i<path.length-1;i++)ck("projection/flat-chain/"+i,topAnd(byName(path[i]).body)[0].startsWith(path[i+1]+" "));
 ck("projection/flat-chain/end",topAnd(byName(path.at(-1)).body)[0]==="FlatNineAt P h p g (s - 3)");
 const ex=topAnd(byName("KappaZeroCountOneEightExcludedAt").body);
 ck("projection/same-e-band",ex[1]==="GrowingCoupledNineAt W P q h p g (s - 5)");
 ck("projection/same-n-band",ex[2]==="GrowingCoupledNineAt W P q h p g (s - 4)");
 ck("supply/source",eq(S.source,ids.SOURCE));
 ck("supply/inputs",eq(S.original_inputs,end.args)&&eq(S.local_inputs,loc.args));
 ck("supply/whole-history",S.original_parent_first.whole_conclusion_literal===true&&S.original_parent_first.selected_count_reused===true&&S.original_parent_first.new_traversals===0);
 ck("supply/before-f",S.intrinsic_indices.before_f.argument==="i-7"&&S.intrinsic_indices.before_f.bound==="i-7<k"&&S.intrinsic_indices.before_f.identity==="3+(i-7)=s-6");
 ck("supply/before-z",S.intrinsic_indices.before_z.argument==="i-4"&&S.intrinsic_indices.before_z.bound==="i-4<k"&&S.intrinsic_indices.before_z.identity==="3+(i-4)=s-3");
 ck("supply/five-internal",S.intrinsic_indices.f_at_least_five.includes("A3=12")&&S.intrinsic_indices.f_at_least_five.includes("Q4=8")&&S.intrinsic_indices.no_new_original_room===true);
 ck("supply/remaining",eq(S.conclusion.remaining,A.scope.remaining)&&S.conclusion.no_reversed_to_flat_cast===true&&S.conclusion.no_new_traversal===true&&S.conclusion.no_added_original_premise===true);
 ck("supply/shared-once",S.shared_consumer.uses===1&&S.shared_consumer.full_result_retained===true&&S.shared_consumer.actual_n==="s-10");
 ck("supply/real-d",S.physical_record.Q12.profiles.length===2&&S.physical_record.Q12.profiles.every(x=>x.d==="actual carry a(f), both0and1 retained"));
 ck("argument/source",eq(T.source,ids.SOURCE));
 ck("argument/43-topics",T.topics.length===43&&new Set(T.topics.map(x=>x.id)).size===43&&T.topics.every(x=>typeof x.text==="string"&&x.text.length>20));
 ck("argument/correlations",eq(T.complete_case_correlations.map(x=>[x.q_e,x.q_f,x.R,x.U,x.V,x.current_R,x.current_U,x.current_V,x.A_v,x.betaA_v]),[[8,1,9,9,0,[0,1],[1,1],[0,0],"1+9*d","d"],[12,1,14,9,0,[0,1],[1,1],[0,0],"6+9*d","d"],[12,10,15,11,4,[0,1],[1,1],[1,0],"7+9*d","d"]]));
 ck("argument/all-survivors-open",T.unresolved.startsWith("No whole A8/R18 exclusion")&&T.unresolved.includes("both actual alphaA(f)"));
 for(const[role,obj]of[["API",A],["INVERSE",V],["SUPPLY",S],["ARGUMENT",T],["PARENT_RECEIPT",R],["LATER_C422",L]]){
  for(const k of["native","host","provider","ref","enumeration"])ck("execution/"+role+"/"+k,has(obj.execution,k)&&obj.execution[k]===0);
 }
 const passed=checks.filter(x=>x.pass).length;
 return{schema:"p196.count_one_seventeen_ten_eight.report.v1",status:passed===checks.length?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"SOURCE_DATA_CHANGES_REQUIRED",passed,total:checks.length,failed:checks.filter(x=>!x.pass),counts:{inputs:Object.keys(M.inputs).length,contracts:all.length,owners:new Set(all.map(d=>d.owner)).size,topics:T.topics.length,local_anchors:anchors.length,endpoint_anchors:endpointAnchors.length,audits:counts},source:ids.SOURCE,checks,qualification:"Source/API/identity/inverse/audit comparisons only. No Lean elaboration or native admission; no provider, host, ref or enumeration action.",execution:{native:0,host:0,provider:0,ref:0,enumeration:0}};
}
return checkEightPhases;
