
function reviewFF325(I,M){
 const {H,P}=Function(I.HELPERS)(), checks=[];
 const parse=k=>JSON.parse(I[k]),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const add=(key,pass)=>checks.push({key,pass:pass===true});
 const norm=s=>s.replace(/\s+/g," ").trim();
 const key=r=>r.owner+"\u0000"+r.qualified;
 const A=parse("API"),G=parse("GENERATOR"),V=parse("INVERSE"),RC=parse("REVIEW_CONTRACTS"),
 CP=parse("CLOSED_PARENT_CONTRACTS"),CQ=parse("CLOSED_Q3_CONTRACTS"),MM=parse("REVIEW_MATH");
 for(const [role,id] of Object.entries(M.roles))add("identity."+role,typeof I[role]==="string"&&same(H.ident(I[role]),id));
 add("input.count",Object.keys(I).length===M.input_count&&Object.keys(M.roles).length===M.input_count);
 const own=A.declarations, S=I.SOURCE, clean=P.scanLean(S);
 add("fresh.count",own.length===4);
 add("fresh.order",same(own.map(d=>[d.name,d.kind,d.arity]),[
 ["KappaZeroCountTwoSeventeenOneThreeExcludedAt","def",12],
 ["actual_count_two_seventeen_one_three_excluded","theorem",17],
 ["SeventeenHighEighteenKappaZeroCountTwoSeventeenOneThreeExcludedData","def",12],
 ["seventeen_high_eighteen_kappa_zero_count_two_seventeen_one_three_excluded","theorem",17]]));
 for(const d of own){
  const got=P.apiDecl(S,d.name,A.source.git_blob,d.kind);
  for(const f of ["qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"])
   add("fresh."+d.name+"."+f,same(got[f],d[f]));
  add("fresh."+d.name+".whole-review-record",RC.fresh.some(x=>same(x,d)));
 }
 const sourceImports=[...clean.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
 add("source.direct-imports",same(sourceImports,A.direct_imports.map(x=>x.module)));
 add("source.exact-two-imports",sourceImports.length===2);
 for(const [i,role] of ["PARENT_SOURCE","Q3_SOURCE"].entries())add("source.import-owner."+i,same(H.ident(I[role]),A.direct_imports[i].source));
 add("source.autoImplicit",/^set_option autoImplicit false$/m.test(clean));
 add("source.async",/^set_option Elab\.async false$/m.test(clean));
 add("source.namespace",clean.includes("namespace "+own[0].namespace+"\n"));
 add("source.end",clean.trimEnd().endsWith("end "+own[0].namespace));
 add("source.no-admission-token",!/\b(?:sorry|admit|axiom|native_decide|by_contra)\b/.test(clean));
 add("source.no-source-query",!/^#(?:check|print|eval)\b/m.test(clean));
 const providers={};
 for(const p of new Set(A.inherited_contract_refs.map(x=>x.provider))){const x=parse(p);providers[p]=[...(x.declarations||[]),...(x.used_contracts||[])];}
 const closedP=[...CP.own,...CP.imported],closedQ=[...CQ.own,...CQ.inherited];
 const closedPM=new Map(closedP.map(r=>[key(r),r])),closedQM=new Map(closedQ.map(r=>[key(r),r]));
 const inherited=[];
 for(const ref of A.inherited_contract_refs){
  const r=providers[ref.provider].find(r=>r.owner===ref.owner&&r.qualified===ref.qualified);
  add("inherited.identity."+ref.qualified,!!r&&same(H.ident(JSON.stringify(r)),ref.record_identity));
  const p=r&&closedPM.get(key(r)),q=r&&closedQM.get(key(r));
  add("inherited.closed-complete-record."+ref.qualified,!!r&&((!!p&&same(p,r))||(!!q&&same(q,r))));
  if(r)inherited.push(r);
 }
 add("inherited.counts",inherited.length===333&&closedP.length===325&&own.length+inherited.length===337);
 add("inherited.distinct",new Set(inherited.map(key)).size===333);
 add("inherited.all-parent",closedP.every(p=>inherited.some(r=>same(p,r))));
 add("inherited.q3-only-eight",inherited.filter(r=>!closedPM.has(key(r))).length===8);
 add("inherited.owners",new Set([...own,...inherited].map(r=>r.owner)).size===74);
 add("inherited.review-joins",RC.closed_inherited_joins.length===333&&RC.closed_inherited_joins.every(j=>{
  const r=inherited.find(x=>x.owner===j.owner&&x.qualified===j.qualified);
  return !!r&&same(H.ident(JSON.stringify(r)),j.record_identity)&&
   j.closed_parent===closedPM.has(key(r))&&j.closed_q3===closedQM.has(key(r));
 }));
 for(const r of RC.critical_reused)add("critical.exact."+r.name,inherited.some(x=>same(x,r)));
 const all=[...own,...inherited],decl=n=>all.find(r=>r.name===n), critical=n=>RC.critical_reused.find(r=>r.name===n);
 const leaf=own[0],local=own[1],data=own[2],endpoint=own[3];
 const parent=parse("PARENT_API").declarations, oldData=parent.find(d=>d.name==="SeventeenHighEighteenKappaZeroCountTwoSeventeenOnePreviousData");
 const oldEndpoint=parent.find(d=>d.name==="seventeen_high_eighteen_kappa_zero_count_two_seventeen_one_previous");
 add("same17.binders",endpoint.binders===oldEndpoint.binders);
 add("same17.args",same(endpoint.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]));
 add("same17.whole-parent-first",endpoint.type==="("+oldEndpoint.type+") ∧\n    SeventeenHighEighteenKappaZeroCountTwoSeventeenOneThreeExcludedData L W P a r u v q h p g b");
 add("same17.parent-call-once",(endpoint.body.match(/have retained := seventeen_high_eighteen_kappa_zero_count_two_seventeen_one_previous/g)||[]).length===1);
 add("same17.retained-first",endpoint.body.includes("refine ⟨retained, ?_⟩"));
 add("leaf.whole-previous-first",leaf.body==="KappaZeroCountTwoSeventeenOnePreviousAt L W P a r u v q h p g s ∧\n  (q (s - 8) = 1 → q (s - 9) ≠ 3)");
 add("data.exact-two-name-replacement",data.declaration===oldData.declaration
  .replace("SeventeenHighEighteenKappaZeroCountTwoSeventeenOnePreviousData","SeventeenHighEighteenKappaZeroCountTwoSeventeenOneThreeExcludedData")
  .replace("KappaZeroCountTwoSeventeenOnePreviousAt","KappaZeroCountTwoSeventeenOneThreeExcludedAt"));
 function patch(s,spans){let out=s;for(const x of [...spans].sort((a,b)=>b.offset-a.offset)){if(out.slice(x.offset,x.offset+x.before.length)!==x.before)throw Error("inverse span mismatch");out=out.slice(0,x.offset)+x.after+out.slice(x.offset+x.before.length);}return out;}
 for(const [label,before,after,inv] of [
  ["data",oldData.declaration,data.declaration,V.data_adapter],
  ["endpoint-header",oldEndpoint.header,endpoint.header,V.endpoint_header_adapter]
 ]){
  add("inverse."+label+".before",same(H.ident(before),inv.before));
  add("inverse."+label+".after",same(H.ident(after),inv.after));
  add("inverse."+label+".forward",patch(before,inv.spans)===after);
  add("inverse."+label+".reverse",patch(after,inv.reverse_spans)===before);
 }
 const boundary=critical("EarlierQOneBackwardBoundaryAt"),back=critical("KappaZeroCountTwoBackwardPhaseAt");
 add("projection.lower.boundary-first",boundary.body.startsWith("7 ≤ w ∧"));
 add("projection.lower.back-index",norm(back.body).startsWith("KappaZeroCountTwoPredecessorAt L W P a r u v q h p g s ∧ EarlierQOnePreviousHistoryAt L W P a r u v q h p g (s - 6) ∧ EarlierQOneBackwardBoundaryAt L W P a r u v q h p g (s - 6) ∧"));
 add("projection.lower.previous-first",critical("KappaZeroCountTwoSeventeenOnePreviousAt").body.startsWith("KappaZeroCountTwoEightOneExcludedAt"));
 add("projection.lower.excluded-first",critical("KappaZeroCountTwoEightOneExcludedAt").body.startsWith("KappaZeroCountTwoBackwardPhaseAt"));
 add("projection.lower.local",local.body.includes("have base := known.1.1\n  have lower : 7 ≤ s - 6 := base.2.2.1.1"));
 add("projection.physical.same",local.body.includes("have physical := known.2 earlierOne"));
 add("projection.room.incoming-first",critical("HighEighteenZeroIncomingAt").body.startsWith("HighEighteenAncestralZeroInletAt"));
 add("projection.room.zero-first",critical("HighEighteenAncestralZeroInletAt").body.startsWith("HighEighteenAncestralCutAt"));
 add("projection.room.cut-window-order",norm(critical("HighEighteenAncestralCutAt").body).startsWith("HighEighteenDepartureExitData W P q h p g u v s ∧ ActualAGrowingWindow L W a r (s - 1) ∧ ActualAGrowingWindow L W a r s ∧"));
 add("projection.room.window",critical("ActualAGrowingWindow").body.startsWith("0 < s ∧ s + 1 < L ∧ W = L + 1"));
 add("projection.system.older",critical("EightSeventeenOlderData").body.startsWith("(EightSeventeenCarryData"));
 add("projection.system.carry",critical("EightSeventeenCarryData").body.startsWith("EightEntrySystem L W P a r u v q h p g ∧"));
 const prev=decl("actual_earlier_seventeen_one_three_previous"),impossible=decl("actual_earlier_seventeen_one_three_impossible");
 add("actual18.arity",prev.arity===18);
 add("actual18.room-type",prev.header.includes("(lower : 7 ≤ w)")&&prev.header.includes("(room : w < L)"));
 add("actual18.same-physical",prev.header.includes("(known : EarlierSeventeenOnePreviousPhysicalAt L W P a r u v q h p g w)"));
 add("actual18.nineE",prev.header.includes("(atE : GrowingCoupledNineAt W P q h p g (w - 3))"));
 add("actual18.Q3",prev.header.includes("(qThree : q (w - 3) = 3)"));
 add("actual17.arity",impossible.arity===17);
 add("actual17.room-type",impossible.header.includes("(lower : 7 ≤ w)")&&impossible.header.includes("(room : w < L)"));
 add("actual17.same-previous",impossible.header.includes("(previous : EarlierSeventeenOneThreePreviousAt L W P a r u v q h p g w)"));
 add("actual17.nineT",impossible.header.includes("(atT : GrowingCoupledNineAt W P q h p g (w - 4))"));
 add("actual17.False",impossible.type==="False");
 const localAnchors=[
 "have eIndex : s - 6 - 3 = s - 9 := by omega",
 "have tIndex : s - 6 - 4 = s - 10 := by omega",
 "L W P a r u v q h p g (s - 6) system lower (by omega) physical",
 "(by simpa only [eIndex] using atE)",
 "(by simpa only [eIndex] using qThree)",
 "L W P a r u v q h p g (s - 6) system lower (by omega) previous",
 "(by simpa only [tIndex] using atT)"
 ];
 localAnchors.forEach((a,i)=>add("local.anchor."+i,local.body.includes(a)));
 const endpointAnchors=[
 "intro k hk exited before i highExit",
 "have supplied := retained.2 k hk exited before i highExit",
 "intro count positive bounded walk eighteen",
 "supplied.2 count positive bounded walk eighteen",
 "refine ⟨sameExit, incoming, ?_⟩",
 "intro regularNine uOutZero vOutOne nextVFourteen kappaZero",
 "have known := profileSupply regularNine uOutZero vOutOne nextVFourteen kappaZero",
 "refine ⟨known.1, known.2.1, ?_⟩",
 "have exactEntry := known.2.2 countTwo",
 "have base := exactEntry.2.1.1",
 "have lower : 7 ≤ i + 2 * count - 6 := base.2.2.1.1",
 "have lastA := incoming.1.1.2.2.1",
 "have room := lastA.2.1",
 "have eBefore : i + 2 * count - 12 < k := by omega",
 "have tBefore : i + 2 * count - 13 < k := by omega",
 "have eIndex : 3 + (i + 2 * count - 12) = i + 2 * count - 9 := by omega",
 "have tIndex : 3 + (i + 2 * count - 13) = i + 2 * count - 10 := by omega",
 "have atE := before (i + 2 * count - 12) eBefore",
 "have atT := before (i + 2 * count - 13) tBefore",
 "rw [eIndex] at atE","rw [tIndex] at atT",
 "refine ⟨exactEntry.1, ?_⟩",
 "(i + 2 * count) old.1.1.1 room exactEntry.2 atE atT"
 ];
 endpointAnchors.forEach((a,i)=>add("endpoint.anchor."+i,endpoint.body.includes(a)));
 add("endpoint.room-before-use",endpoint.body.indexOf("have room :=")<endpoint.body.indexOf("have atE :=")&&endpoint.body.indexOf("have lower :")<endpoint.body.indexOf("have eBefore :"));
 add("endpoint.no-generic20-replay",!/\bearlier_q_one_backward_seventeen_one_previous_physical\b/.test(endpoint.body));
 add("endpoint.no-new-selection",!/\b(?:choose|Classical\.choose|Nat\.find)\b/.test(endpoint.body));
 const publicOwn=own.filter(d=>!d.declaration.startsWith("private "));
 add("public.example-count",G.public_examples.length===3);
 for(let i=0;i<publicOwn.length;i++){
  add("public.qualified-example."+i,G.public_examples[i].name===publicOwn[i].name&&G.public_examples[i].text===P.publicExample(publicOwn[i]));
  add("public.axiom-query."+i,G.public_suffix_queries[i]==="#print axioms "+publicOwn[i].qualified);
 }
 const publicBuilt=G.public_prefix+G.public_examples.map(x=>x.text).join("\n\n")+"\n\n"+G.public_suffix_queries.join("\n")+"\n";
 add("public.whole-regeneration",publicBuilt===I.PUBLIC);
 const raw=G.full_components.map(c=>I[c.role]).join(G.full_separator);
 add("full.raw-identity",same(H.ident(raw),G.full_raw_identity)&&same(H.ident(raw),V.full_header.raw));
 const normalized=Function(I.NORMALIZER)()(raw,P.scanLean(raw));
 add("full.whole-normalization",normalized.body===I.FULL);
 add("full.header-exact",normalized.header===V.full_header.header);
 add("full.import-spans",same(normalized.spans,V.full_header.spans));
 let recovered=I.FULL.slice(V.full_header.header.length);
 for(const x of [...V.full_header.spans].sort((a,b)=>a.offset-b.offset))recovered=recovered.slice(0,x.offset)+x.text+recovered.slice(x.offset);
 add("full.header-inverse",recovered===raw);
 const expectedAssertions=[...P.assertionBlocks(I.PARENT_FULL),...P.assertionBlocks(I.Q3_PUBLIC),...P.assertionBlocks(I.PUBLIC)],actualAssertions=P.assertionBlocks(I.FULL);
 add("full.assertion-count",actualAssertions.length===681&&expectedAssertions.length===681);
 expectedAssertions.forEach((b,i)=>add("full.literal-assertion."+i,actualAssertions[i]===b));
 const queries=s=>[...s.matchAll(/^#(?:print axioms|check)\s+.+$/gm)].map(m=>m[0]);
 add("full.queries-order",same(queries(I.FULL),[...queries(I.PARENT_FULL),...queries(I.Q3_PUBLIC),...queries(I.PUBLIC)]));
 const pc=auditCounts(I.PUBLIC,P),fc=auditCounts(I.FULL,P);
 add("public.counts",same(pc,{assertions:3,arguments:41,terminal:2,recursive:0,constructor:0,complete_bodies:2}));
 add("full.counts",same(fc,{assertions:681,arguments:7767,terminal:386,recursive:5,constructor:1,complete_bodies:392}));
 for(const role of ["PUBLIC","FULL"]){
  const scanned=P.scanLean(I[role]),lines=scanned.split("\n");let nonImport=false,imports=0,late=0;
  for(const line of lines){const t=line.trim();if(!t)continue;if(/^import\s+/.test(t)){imports++;if(nonImport)late++;}else nonImport=true;}
  add(role+".zero-late-imports",late===0);
  add(role+".leading-import-count",imports===(role==="PUBLIC"?1:113));
  add(role+".autoImplicit",/^set_option autoImplicit false$/m.test(scanned));
  add(role+".async",/^set_option Elab\.async false$/m.test(scanned));
  add(role+".own-namespace-open-before-own-first",scanned.indexOf("open "+own[0].namespace)<scanned.indexOf(G.public_examples[0].text));
 }
 const later=parse("LATER_Q3_BINDING"),pr=parse("CLOSED_PARENT_RECEIPT"),qr=parse("CLOSED_Q3_RECEIPT");
 add("history.q3-pending-literal",A.parents.q3_peer==="PENDING_AT_SOURCE_CONSTRUCTION");
 add("history.parent-pending-literal",A.parents.parent_peer_at_source_construction==="PENDING");
 add("history.later-applies-source",same(later.applies_to,A.source));
 add("history.later-api",same(later.api,H.ident(I.API)));
 add("history.later-q3-decision",same(later.closed_q3.decision,H.ident(I.CLOSED_Q3_DECISION)));
 add("history.later-q3-receipt",same(later.closed_q3.receipt,H.ident(I.CLOSED_Q3_RECEIPT)));
 add("history.parent-corrected-full",same(A.parents.full,H.ident(I.PARENT_FULL)));
 add("history.parent-corrected-api",same(A.parents.api,H.ident(I.PARENT_API)));
 add("history.parent-receipt-source",same(pr.source,H.ident(I.PARENT_SOURCE)));
 add("history.parent-receipt-full",same(pr.selected_full,H.ident(I.PARENT_FULL)));
 add("history.parent-receipt-api",same(pr.selected_api,H.ident(I.PARENT_API)));
 add("history.closed-parent-checks",pr.checks.passed===2304&&pr.checks.total===2304);
 add("history.closed-q3-checks",qr.checks.passed===2240&&qr.checks.independent===2240);
 for(const [name,o] of [["API",A],["REVIEW_CONTRACTS",RC],["REVIEW_MATH",MM],["LATER",later]])
  for(const mode of ["native","lean","host","provider","ref","enumeration"])
   add("execution."+name+"."+mode,
    mode==="lean"&&(name==="REVIEW_CONTRACTS"||name==="REVIEW_MATH")
      ? o.status==="SOURCE_API_SCOPE_ONLY_UNCOMPILED"
      : Object.prototype.hasOwnProperty.call(o.execution,mode)&&o.execution[mode]===0);
 add("math.topics",MM.topics.length===24&&MM.candidate_findings.length===0);
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196.independent.ff325.report.v1",status:failures.length?"SOURCE_CHECK_FINDINGS":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",source:A.source,total:checks.length,passed:checks.length-failures.length,failures,counts:{fresh:4,inherited:333,total_contracts:337,source_owners:74,inputs:M.input_count,math_topics:24,public:pc,full:fc},checks,qualification:"Text/DATA identities and source/API inspection only. No elaboration, native execution, parent proof rerun or whole-cone readiness claim.",execution:{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0}};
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
return reviewFF325;