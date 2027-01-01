function checkSevenExclusion(I,M){
 const {H,P}=Function(I.TOOLS)(), checks=[], ids={},owners={};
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
 const A=JSON.parse(I.API),B=JSON.parse(I.PARENT_API),G=JSON.parse(I.GENERATOR),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),T=JSON.parse(I.ARGUMENT),R=JSON.parse(I.PARENT_RECEIPT),L=JSON.parse(I.LATER_A7);
 const ns="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenTenSevenExclusion";
 const loc=A.declarations[3],con=A.declarations[4],data=A.declarations[5],end=A.declarations[6];
 const oldCon=B.declarations[5],oldData=B.declarations[6],oldEnd=B.declarations[7];
 const all=[...A.declarations,...A.used_contracts],inherited=[...B.declarations,...B.used_contracts];
 ck("source/exact",ids.SOURCE.git_blob==="c422a4b6a7d1bb5bc1a4318c39a80456d65776e5");
 ck("source/parent",ids.PARENT_SOURCE.git_blob==="a7a6bad6ef72b001513d48af34935ebd45e2f96f");
 ck("source/namespace",eq(I.SOURCE.split("\n").filter(x=>/^namespace\b/.test(x)),["namespace "+ns]));
 ck("source/end",eq(I.SOURCE.split("\n").filter(x=>/^end\b/.test(x)),["end "+ns]));
 ck("source/import",eq([...I.SOURCE.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["P196."+oldEnd.namespace]));
 ck("source/import-binding",A.direct_imports.length===1&&A.direct_imports[0].module==="P196."+oldEnd.namespace&&eq(A.direct_imports[0].source,ids.PARENT_SOURCE));
 ck("source/options",/^set_option autoImplicit false$/m.test(I.SOURCE)&&/^set_option Elab\.async false$/m.test(I.SOURCE));
 ck("source/no-forbidden",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(P.scanLean(I.SOURCE)));
 ck("api/325-contracts",A.declarations.length===7&&A.used_contracts.length===318&&all.length===325);
 ck("api/67-owners",new Set(all.map(d=>d.owner)).size===67);
 ck("api/inherited-exact",eq(A.used_contracts,inherited));
 ck("api/qualified-unique",new Set(all.map(d=>d.qualified)).size===all.length);
 for(const d of all){
  if(typeof owners[d.owner]!=="string")throw Error("Missing owner "+d.owner);
  const actual=P.apiDecl(owners[d.owner],d.name,d.owner);actual.body=clean(actual.body);actual.declaration=clean(actual.declaration);
  for(const k of Object.keys(actual))ck("contract/"+d.qualified+"/"+k,eq(actual[k],d[k]));
 }
 for(const[k,role]of[["source","SOURCE"],["public","PUBLIC"],["full","FULL"],["generator","GENERATOR"]])ck("api/identity/"+k,eq(A[k],ids[role]));
 ck("api/own-namespace",A.declarations.every(d=>d.namespace===ns&&d.qualified===ns+"."+d.name));
 ck("api/arities",eq(A.declarations.map(d=>d.arity),[6,6,7,19,14,12,17]));
 ck("api/local19",eq(loc.args,["L","W","P","a","r","u","v","q","h","p","g","s","system","nine","room","atF","atZ","profile","aSeven"]));
 ck("api/local-False",loc.type==="False");
 ck("api/original17",end.binders===oldEnd.binders&&eq(end.args,oldEnd.args)&&eq(A.original17,oldEnd.args));
 ck("api/whole-parent-first",norm(end.type)===norm("("+oldEnd.type+") ∧ "+data.name+" "+data.args.join(" ")));
 ck("api/per-input-parent-first",con.body.startsWith(oldCon.name+" L W P a r u v q h p g i s j ∧"));
 ck("api/conditional-A8-R18",con.body.endsWith("(q (s - 4) = 10 → a (s - 6) = 8 ∧ r (s - 5) = 18)"));
 ck("api/Data-binders",data.binders===oldData.binders);
 ck("parent/API",eq(A.original17_parent.api,ids.PARENT_API));
 ck("parent/complete-receipt",eq(A.original17_parent.complete,R.complete)&&eq(A.original17_parent.receipt,ids.PARENT_RECEIPT));
 ck("parent/selection",eq(R.selected.source,ids.PARENT_SOURCE)&&eq(R.selected.api,ids.PARENT_API)&&eq(R.selected.public,ids.PARENT_PUBLIC)&&eq(R.selected.full,ids.PARENT_FULL));
 ck("parent/contracts",eq(A.original17_parent.endpoint,oldEnd)&&eq(A.original17_parent.data,oldData));
 ck("parent/construction-pending",A.parent_peer_at_construction.status==="ROOT_A7_SOURCE_PEER_PENDING");
 ck("parent/later-closure-additive",L.closed_parent.source===ids.PARENT_SOURCE.git_blob&&L.closed_parent.passed===1231&&L.closed_parent.total===1231&&eq(L.applies_to.source,ids.SOURCE)&&eq(L.applies_to.api,ids.API));
 ck("copies/three",eq(A.copied_private.map(x=>x.name),["Cell","actual_ng_cell","actual_growing_eq"]));
 for(const c of A.copied_private){
  const d=A.declarations.find(x=>x.name===c.name),o=P.apiDecl(I.PARENT_SOURCE,c.name,ids.PARENT_SOURCE.git_blob);
  ck("copy/"+c.name+"/literal",clean(d.declaration)===clean(o.declaration)&&c.declaration===clean(o.declaration));
  ck("copy/"+c.name+"/identity",eq(H.ident(c.declaration),c.identity));
  ck("copy/"+c.name+"/owner",c.owner===ids.PARENT_SOURCE.git_blob&&eq(c.owner_identity,ids.PARENT_SOURCE));
  ck("copy/"+c.name+"/source-span",I.SOURCE.slice(c.source_span.offset_utf16,c.source_span.offset_utf16+c.source_span.length_utf16)===c.declaration);
  ck("copy/"+c.name+"/owner-span",I.PARENT_SOURCE.slice(c.owner_span.offset_utf16,c.owner_span.offset_utf16+c.owner_span.length_utf16)===c.declaration);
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
 const counts={public:auditCounts(I.PUBLIC,P),full:auditCounts(I.FULL,P),parent:auditCounts(I.PARENT_FULL,P)};
 ck("audit/public4-62-2",eq(counts.public,{assertions:4,arguments:62,terminal:2,recursive:0,constructor:0,complete_bodies:2}));
 ck("audit/full668-7535-390",eq(counts.full,{assertions:668,arguments:7535,terminal:384,recursive:5,constructor:1,complete_bodies:390}));
 ck("audit/parent664-7473-388",eq(counts.parent,{assertions:664,arguments:7473,terminal:382,recursive:5,constructor:1,complete_bodies:388}));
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
 ck("audit/four-public",pubs.length===4&&G.public_examples.length===4);
 for(const[i,d]of pubs.entries()){
  ck("audit/full-own/"+i,G.public_examples[i].qualified===d.qualified&&G.public_examples[i].text===P.publicExample(d));
  ck("audit/queries/"+i,G.public_suffix_queries[i]==="#print axioms "+d.qualified&&I.SOURCE.includes("#check "+d.qualified));
 }
 const pb=P.assertionBlocks(I.PARENT_FULL),fb=P.assertionBlocks(I.FULL),ob=P.assertionBlocks(I.PUBLIC);
 for(let i=0;i<pb.length;i++)ck("audit/parent-assertion/"+i,pb[i]===fb[i]);
 for(let i=0;i<ob.length;i++)ck("audit/own-assertion/"+i,ob[i]===fb[pb.length+i]);
 for(const role of ["PUBLIC","FULL"]){
  const body=I[role],start=body.indexOf(P.publicExample(loc)),opened=body.indexOf("open "+ns+"\n");
  ck("audit/namespace-before/"+role,opened>=0&&start>opened);
  ck("audit/namespace-commands/"+role,body.split("\n").filter(x=>/^(?:open|namespace|end)\b/.test(x)).every(x=>/^(?:namespace|end)\s+[A-Za-z0-9_.]+$/.test(x)||/^open\s+[A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*(?:\s+\([A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*\))?$/.test(x)));
 }
 function apply(body,spans){let out=body;for(const x of [...spans].reverse()){if(out.slice(x.offset,x.offset+x.before.length)!==x.before)throw Error("Exact inverse span");out=out.slice(0,x.offset)+x.after+out.slice(x.offset+x.before.length);}return out;}
 for(const[label,part,before,after]of[
 ["data",V.data_adapter,clean(oldData.declaration),clean(data.declaration)],
 ["header",V.endpoint_header_adapter,oldEnd.header,end.header],
 ["creation",V.source_creation,"",I.SOURCE]]){
  ck("inverse/"+label+"/before",eq(H.ident(before),part.before));
  ck("inverse/"+label+"/after",eq(H.ident(after),part.after));
  ck("inverse/"+label+"/forward",apply(before,part.spans)===after);
  ck("inverse/"+label+"/reverse",apply(after,part.reverse_spans)===before);
 }
 ck("inverse/two-data-spans",V.data_adapter.spans.length===2&&V.data_adapter.reverse_spans.length===2);
 ck("inverse/two-header-spans",V.endpoint_header_adapter.spans.length===2&&V.endpoint_header_adapter.reverse_spans.length===2);
 ck("inverse/source-parent",eq(V.source,ids.SOURCE)&&eq(V.parent,ids.PARENT_SOURCE));
 ck("inverse/copies",eq(V.copied_private,A.copied_private));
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
    "room/e-W",
    "have eRoomW : s - 5 < W := by omega"
  ],
  [
    "room/f-W",
    "have fRoomW : s - 6 < W := by omega"
  ],
  [
    "room/v-W",
    "have vRoomW : s - 7 < W := by omega"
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
    "shift/n-Q",
    "have nQOuter : W - (s - 4) + 1 = W - (s - 5) := by omega"
  ],
  [
    "shift/e-Q",
    "have eQOuter : W - (s - 5) + 1 = W - (s - 6) := by omega"
  ],
  [
    "shift/f-Q",
    "have fQOuter : W - (s - 6) + 1 = W - (s - 7) := by omega"
  ],
  [
    "shift/v-A",
    "have vAInner : L - 1 - (s - 7) = L - (s - 6) := by omega"
  ],
  [
    "shift/w-A",
    "have wAInner : L - 1 - (s - 8) = L - (s - 7) := by omega"
  ],
  [
    "same/e-band",
    "have atE := earlier.1.2.1"
  ],
  [
    "same/n-band",
    "have atN := earlier.1.2.2.1"
  ],
  [
    "same/z-flat",
    "have flatZ : FlatNineAt P h p g (s - 3) := earlier.1.1.1.1.1"
  ],
  [
    "same/R17",
    "have rESeventeen : r (s - 5) = 17 := by omega"
  ],
  [
    "actual/e-R",
    "have rE := actual_ng_cell W r (s - 5) ar endR eRoomW"
  ],
  [
    "actual/e-U",
    "have uE := actual_ng_cell W u (s - 5) au endU eRoomW"
  ],
  [
    "actual/e-V",
    "have vE := actual_ng_cell W v (s - 5) av endV eRoomW"
  ],
  [
    "domain/e-Q",
    "have qESmall : q (s - 5) ≤ 5 ∨ q (s - 5) = 9 := by"
  ],
  [
    "actual/z-HP",
    "have hpZ := atZ.1.2.1"
  ],
  [
    "actual/n-HP",
    "have hpN := atN.1.2.1"
  ],
  [
    "domain/n-three",
    "have nModes :"
  ],
  [
    "actual/n-Q",
    "rw [GrowingAdjacentTransition, nPrevious, nNext, nQOuter, nQInner, qTen] at qN"
  ],
  [
    "n-H1/lower",
    "have hETwelve : h (s - 5) = 12 := by"
  ],
  [
    "n-H1/upper",
    "have hEUpper : h (s - 5) ≤ 10 := by"
  ],
  [
    "n-H4/Q3",
    "q (s - 5) = 3 := by"
  ],
  [
    "e-H/lower",
    "have hELower : 3 ≤ h (s - 5) := by omega"
  ],
  [
    "e-H4",
    "have eFour :"
  ],
  [
    "f-Q1-10",
    "have qFModes : q (s - 6) = 1 ∨ q (s - 6) = 10 := by omega"
  ],
  [
    "actual/f-Q",
    "rw [GrowingAdjacentTransition, fPrevious, fNext, fQOuter, fQInner, qEPorts.2] at qF"
  ],
  [
    "f-H/upper",
    "have hFUpper : h (s - 6) ≤ 11 := by"
  ],
  [
    "f-H9",
    "have hFNine : h (s - 6) = 9 := by omega"
  ],
  [
    "v-Q8-17",
    "have qVModes : q (s - 7) = 8 ∨ q (s - 7) = 17 := by"
  ],
  [
    "actual/f-R",
    "have rF := actual_ng_cell W r (s - 6) ar endR fRoomW"
  ],
  [
    "actual/f-U",
    "have uF := actual_ng_cell W u (s - 6) au endU fRoomW"
  ],
  [
    "actual/f-V",
    "have vF := actual_ng_cell W v (s - 6) av endV fRoomW"
  ],
  [
    "f-correlations",
    "have fModes :"
  ],
  [
    "actual/f-A",
    "have aFEquation := actual_growing_eq L a (s - 6) aa endA fPositive fRoomA"
  ],
  [
    "A/v-quotients",
    "have aVPrior := folded_carry_transition a L (s - 7) vRoomA aa.2.2.2.1"
  ],
  [
    "A/v-cuts",
    "rw [vNext, vAInner, aFBackZero] at aVPrior"
  ],
  [
    "A/v-correlation",
    "a (s - 7) + 7 = r (s - 6) + 9 * carry a (s - 6)"
  ],
  [
    "actual/v-A",
    "have aVEquation := actual_growing_eq L a (s - 7) aa endA vPositive vRoomA"
  ],
  [
    "A/w-quotients",
    "have aWPrior := folded_carry_transition a L (s - 8) wRoomA aa.2.2.2.1"
  ],
  [
    "R/upper",
    "have rVUpper : r (s - 7) ≤ r (s - 6) + 3 := by"
  ],
  [
    "actual/v-R",
    "have rV := actual_ng_cell W r (s - 7) ar endR vRoomW"
  ],
  [
    "actual/v-U",
    "have uV := actual_ng_cell W u (s - 7) au endU vRoomW"
  ],
  [
    "actual/v-V",
    "have vV := actual_ng_cell W v (s - 7) av endV vRoomW"
  ],
  [
    "R/Q1-lower",
    "have rVLower : 15 ≤ r (s - 7) := by"
  ],
  [
    "R/Q10-lower",
    "have rVLower : 17 ≤ r (s - 7) := by"
  ]
],endpointAnchors=[
  [
    "whole-first",
    "refine ⟨retained, ?_⟩"
  ],
  [
    "same-count",
    "supplied.2 count positive bounded walk eighteen"
  ],
  [
    "per-input-first",
    "refine ⟨exactEntry.1, exactEntry.2, ?_⟩"
  ],
  [
    "conditional-Q10",
    "have profile := exactEntry.2.2 qTen"
  ],
  [
    "intrinsic-s",
    "have nine : 9 ≤ i + 2 * count := by omega"
  ],
  [
    "actual-room",
    "have lastA := incoming.1.1.2.2.1"
  ],
  [
    "before-f-bound",
    "have beforeF : i - 7 < k := by omega"
  ],
  [
    "before-z-bound",
    "have beforeZ : i - 4 < k := by omega"
  ],
  [
    "before-f-index",
    "have fIndex : 3 + (i - 7) = i + 2 * count - 6 := by omega"
  ],
  [
    "before-z-index",
    "have zIndex : 3 + (i - 4) = i + 2 * count - 3 := by omega"
  ],
  [
    "before-f-call",
    "have atF := before (i - 7) beforeF"
  ],
  [
    "before-z-call",
    "have atZ := before (i - 4) beforeZ"
  ],
  [
    "A-alternative",
    "profile.2.2.2.2.2.2.2.2.2.2.2.2.1"
  ],
  [
    "R-correlation",
    "profile.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1"
  ],
  [
    "original-system",
    "old.1.1.1 nine room atF atZ profile seven"
  ],
  [
    "retained-A8",
    "exact ⟨aEight, by omega⟩"
  ]
];

 for(const[id,text]of anchors)ck("anchor/"+id,loc.body.includes(text));
 for(const[id,text]of endpointAnchors)ck("endpoint/"+id,end.body.includes(text));
 ck("endpoint/old-call-once",(end.body.match(/have retained := seventeen_high_eighteen_kappa_zero_count_one_seventeen_ten\b/g)||[]).length===1);
 ck("endpoint/before-supplied-first",end.body.indexOf("have atF := before")<end.body.indexOf("False.elim")&&end.body.indexOf("have atZ := before")<end.body.indexOf("False.elim"));
 ck("room/before-first-map",loc.body.indexOf("have wRoomA")<loc.body.indexOf("have rE := actual_ng_cell"));
 ck("room/reflection-before-A",loc.body.indexOf("have wAInner")<loc.body.indexOf("have aFEquation"));
 ck("scope/no-flat-n-f-cast",!loc.body.includes("FlatNineAt P h p g (s - 4)")&&!loc.body.includes("FlatNineAt P h p g (s - 6)"));
 ck("scope/no-new-traversal",!/\b(?:high_ten_to_existing_exit|one_ten_to_existing_exit|reversed_p_to_existing_exit)\b/.test(loc.body+end.body));
 function topAnd(body){
  const t=P.scanLean(body);let depth=0,start=0,out=[];
  for(let i=0;i<t.length;i++){
   if("([{".includes(t[i]))depth++;
   else if(")]}".includes(t[i]))depth--;
   else if(depth===0&&t[i]==="∧"){out.push(t.slice(start,i).trim());start=i+1;}
  }
  out.push(t.slice(start).trim());return out;
 }
 const oldProfile=B.declarations.find(x=>x.name==="KappaZeroCountOneSeventeenTenAt");
 const fields=topAnd(oldProfile.body);
 ck("projection/A7-or8",fields[12]==="(a (s - 6) = 7 ∨ a (s - 6) = 8)");
 ck("projection/A-back0",fields[13]==="carry a (L - (s - 6)) = 0");
 ck("projection/R-link",fields[14]==="r (s - 5) = 10 + a (s - 6)");
 const byName=n=>all.find(d=>d.name===n);
 const path=["KappaZeroCountOneSeventeenAPredecessorAt","KappaZeroCountOneEightExcludedAt","KappaZeroCountOneEightAThirteenAt","KappaZeroCountOneEightPriorTenAt","KappaZeroCountOneEarlierAt"];
 for(let i=0;i<path.length-1;i++)ck("projection/flat-chain/"+i,topAnd(byName(path[i]).body)[0].startsWith(path[i+1]+" "));
 ck("projection/flat-chain/end",topAnd(byName(path.at(-1)).body)[0]==="FlatNineAt P h p g (s - 3)");
 const excluded=topAnd(byName("KappaZeroCountOneEightExcludedAt").body);
 ck("projection/same-e-band",excluded[1]==="GrowingCoupledNineAt W P q h p g (s - 5)");
 ck("projection/same-n-band",excluded[2]==="GrowingCoupledNineAt W P q h p g (s - 4)");
 ck("supply/source-api",eq(S.source,ids.SOURCE)&&eq(S.api,ids.API));
 ck("supply/inputs",eq(S.original_inputs,end.args)&&eq(S.local_inputs,loc.args));
 ck("supply/whole-history",S.original_parent_first.whole_conclusion_literal===true&&S.original_parent_first.selected_count_reused===true&&S.original_parent_first.new_traversals===0);
 ck("supply/before-f",S.intrinsic_indices.before_f.argument==="i-7"&&S.intrinsic_indices.before_f.bound==="i-7<k"&&S.intrinsic_indices.before_f.identity==="3+(i-7)=s-6");
 ck("supply/before-z",S.intrinsic_indices.before_z.argument==="i-4"&&S.intrinsic_indices.before_z.bound==="i-4<k"&&S.intrinsic_indices.before_z.identity==="3+(i-4)=s-3");
 ck("supply/remaining",eq(S.conclusion.retained,A.scope.remaining)&&S.conclusion.no_phase_cast===true&&S.conclusion.no_flat_n_assumption===true);
 ck("argument/source",eq(T.source,ids.SOURCE));
 ck("argument/39-topics",T.topics.length===39&&new Set(T.topics.map(x=>x.id)).size===39&&T.topics.every(x=>typeof x.text==="string"&&x.text.length>20));
 ck("argument/correlations",eq(T.complete_case_correlations.map(x=>[x.q_f,x.r_f,x.u_f,x.v_f,x.current_R,x.current_U,x.current_V,x.r_v_upper,x.r_v_lower]),[[1,11,4,10,[1,1],[1,0],[0,1],14,15],[10,12,6,14,[1,1],[1,0],[1,1],15,17]]));
 ck("argument/A8-open",T.unresolved.startsWith("The A8/R18 successor remains"));
 for(const[role,obj]of[["API",A],["INVERSE",V],["SUPPLY",S],["ARGUMENT",T],["PARENT_RECEIPT",R],["LATER_A7",L]]){
  for(const k of["native","host","provider","ref","enumeration"])ck("execution/"+role+"/"+k,has(obj.execution,k)&&obj.execution[k]===0);
 }
 const passed=checks.filter(x=>x.pass).length;
 return{schema:"p196.count_one_seventeen_ten_seven.report.v1",status:passed===checks.length?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"SOURCE_DATA_CHANGES_REQUIRED",passed,total:checks.length,failed:checks.filter(x=>!x.pass),counts:{inputs:Object.keys(M.inputs).length,contracts:all.length,owners:new Set(all.map(d=>d.owner)).size,topics:T.topics.length,local_anchors:anchors.length,endpoint_anchors:endpointAnchors.length,audits:counts},source:ids.SOURCE,checks,qualification:"Source/API/identity/inverse/audit comparisons only. No Lean elaboration or native admission; no provider, host, ref or enumeration action.",execution:{native:0,host:0,provider:0,ref:0,enumeration:0}};
}
return checkSevenExclusion;
