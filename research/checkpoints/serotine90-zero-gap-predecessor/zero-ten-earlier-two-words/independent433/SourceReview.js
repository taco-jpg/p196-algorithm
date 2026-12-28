function reviewActualEarlierTwoWords(I,U){
  const observations=[],group=(name,items,detail)=>observations.push({name,pass:Object.values(items).every(x=>x===true),items,detail});
  const body=r=>I.pool[I.roles[r]].body,s=body("source"),a=body("audit"),p=body("parent_source"),
    ranks=body("rank_source"),transport=body("transport_source"),prefix=body("prefix_semantic_source"),global=body("global_interface");
  const C=JSON.parse(body("construction")),V=JSON.parse(body("inverse")),F=JSON.parse(body("first")),
    AR=JSON.parse(body("author_review")),AC=JSON.parse(body("author_checks")),PM=JSON.parse(body("parent_map"));
  const name="global_not_nine_three_nongrowing_zero_ten_earlier_two_words",
    parentName="global_not_nine_three_nongrowing_zero_ten_earlier_five_words",
    ns="Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierTwoWords",
    pns="Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierFiveWords",
    rankns="P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates",norm=x=>x.trim().replace(/\s+/g," ");
  function decl(x,n){
    const tok="theorem "+n,start=x.indexOf(tok),at=x.indexOf(" := by",start);
    if(start<0||at<0)throw Error("Missing declaration "+n);
    const type=x.slice(start+tok.length,at),sep=type.indexOf(" :\n"),ps=at+" := by".length,
      next=x.slice(ps).search(/\n(?:private theorem |theorem |#print |end )/);
    return {type,header:type.slice(0,sep),result:type.slice(sep+3),proof:x.slice(ps,next<0?x.length:ps+next)};
  }
  function splitAnd(x){let depth=0;for(let k=0;k<x.length;k++){if(x[k]==="(")depth++;if(x[k]===")")depth--;if(depth===0&&x[k]==="∧")return {first:x.slice(0,k).trim(),second:x.slice(k+1).trim()};}throw Error("Top conjunction missing");}
  const D=decl(s,name),P=decl(p,parentName),S=splitAnd(D.result),PS=splitAnd(P.result),
    RK=decl(s,"rank_lookups"),AGE=decl(s,"age_rank_impossible"),AP=decl(s,"actual_prefix_not_ranked");
  const ids=Object.entries(I.pool).map(([sha,x])=>{const r=U.rawIdentity(U.utf8Encode(x.body));return {sha,pass:r.computed_git_blob===sha&&r.computed_git_blob===x.record.computed_git_blob&&r.bytes===x.record.bytes&&r.sha256===x.record.sha256};});
  group("whole frozen custody",{bodies:ids.length===I.whole_bodies&&ids.every(x=>x.pass),
    selected:I.roles.source==="4b0753bb82ffd845e3b2c1875a748d5e7ecbee43"&&I.roles.audit==="65384923fdfbb43a069c04cfef2766ebd0641b0c",
    first:F.source_body===s&&F.audit_body===a},ids);
  group("original8 and whole parent",{
    header:norm(D.header)===norm(P.header)&&norm(D.header)==="(t ell W : Nat) (d e g : Nat → Nat) (hCommon : CommonFrame t ell d) (hK3 : K3NotNine t ell W d e g)",
    whole_first:S.first.startsWith("(")&&S.first.endsWith(")")&&S.first.slice(1,-1).trim()===P.result.trim(),
    strengthened_tail:norm(S.second)===norm(PS.second+" ∧ "+C.new_condition),
    construction:norm(D.result)===norm(C.full_result)});
  function tuple(pre){const k=D.proof.indexOf(pre),e=D.proof.indexOf("⟩",k);if(k<0||e<0)throw Error("Missing witness tuple");return D.proof.slice(k+pre.length,e).replace(/\s+/g,"").split(",");}
  const got=tuple("obtain ⟨"),ret=["a","N",...tuple("refine ⟨a,N,")],last=ret.pop(),
    expected=[...PM.retained_names,"hBFiveWords"];
  group("SAME98 and conditional boundary",{
    same:got.length===98&&JSON.stringify(got)===JSON.stringify(expected)&&JSON.stringify(ret)===JSON.stringify(expected)&&last==="?_",
    one_parent:(D.proof.match(new RegExp(pns.replace(/\./g,"\\.")+"\\."+parentName,"g"))||[]).length===1,
    operands:D.proof.includes("t ell W d e g hCommon hK3")&&D.proof.includes("hParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen"),
    inlets:C.new_condition.startsWith("(columnSum p L j=7 → L=2*j+3 →")&&D.proof.includes("intro hSeven hMinimal"),
    no_new_witness:!D.proof.includes("canonical_exists")});
  group("saved three-root rank extraction",{
    roots:ranks.includes("def finiteRoots : List Word := [[5,3,2,4,9],[5,3,2,4,14],[5,7,12,4,4]]")&&ranks.includes("finiteRoots.map (lookup rankTree) = [some 2,some 2,some 4]"),
    reuse:RK.proof.includes("have h := "+rankns+".root_ranks")&&!/\b(?:decide|native_decide|prefixPredecessors)\b/.test(RK.proof),
    projections:RK.proof.includes("have hTail := (List.cons.inj h).2")&&RK.proof.includes("have hLast := (List.cons.inj hTail).2")&&RK.proof.includes("exact ⟨(List.cons.inj h).1,(List.cons.inj hTail).1,(List.cons.inj hLast).1⟩"),
    ordered_values:norm(RK.type).includes("[5,3,2,4,9] = some 2 ∧")&&norm(RK.type).includes("[5,3,2,4,14] = some 2 ∧")&&norm(RK.type).includes("[5,7,12,4,4] = some 4")});
  group("exact numeric transport and natural age",{
    supplier:transport.includes("theorem numeric_time_le_rank (tree : RankTree)")&&transport.includes("(hwidths : tree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true))")&&transport.includes("Canonical (orbit n t) d L → 5 ≤ L →"),
    call:norm(AP.proof).includes("P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rank "+rankns+".rankTree "+rankns+".checked_rows "+rankns+".checked_widths 196 (by decide : 0<196) (t-8) b K r hb hKFive hActualLookup"),
    canonical:AP.type.includes("(hb : Canonical (orbit 196 (t-8)) b K)"),
    width:AP.proof.includes("have hKFive : 5≤K := Nat.le_trans (by decide : 5≤29) hK"),
    age:norm(AGE.type)==="(t r : Nat) (hAge : 110≤t) (hRank : t-8≤r) (hSmall : r≤4) : False"&&AGE.proof.trim()==="omega",
    common:global.includes("def CommonFrame (T ell : Nat) (D : Digits) : Prop :=\n  110 ≤ T ∧")});
  const expansion="change [columnSum b K 0,columnSum b K 1,columnSum b K 2,\n          columnSum b K 3,columnSum b K 4]";
  group("actual five-prefix identities and three exclusions",{
    definition:prefix.includes("def segment (q : Nat → Nat) (start : Nat) : Nat → List Nat\n  | 0 => []\n  | n + 1 => q start :: segment q (start + 1) n")&&prefix.includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"),
    expansions:D.proof.split(expansion).length-1===3,
    rewrites:(D.proof.match(/rw \[h0,h1,h2,h3,h4\]/g)||[]).length===3,
    same_actual:(D.proof.match(/actual_prefix_not_ranked t K b hb hCommon\.1 hK29/g)||[]).length===3,
    ordered_calls:D.proof.includes("[5,3,2,4,9] 2 hRankFirst (by decide : 2≤4) hWord")&&D.proof.includes("[5,3,2,4,14] 2 hRankSecond (by decide : 2≤4) hWord")&&D.proof.includes("[5,7,12,4,4] 4 hRankThird (by decide : 4≤4) hWord")});
  const condition="(columnSum p L j=7 → L=2*j+3 → (columnSum b K 0=5 ∧ columnSum b K 1=7 ∧ columnSum b K 2=12 ∧ columnSum b K 3=9 ∧ ((columnSum b K 4=4 ∧ carry (columnSum b K) 5=0 ∧ backCarry (columnSum b K) K 5=0) ∨ (columnSum b K 4=9 ∧ carry (columnSum b K) 5=1 ∧ backCarry (columnSum b K) K 5=0))) ∧ (columnSum a N 1=15 ∧ carry (columnSum b K) 3=1 ∧ carry (columnSum b K) 4=1 ∧ backCarry (columnSum b K) K 2=1 ∧ backCarry (columnSum b K) K 4=0))";
  group("two words and complete correlated fringe",{
    result:norm(C.new_condition)===condition,
    survivors:D.proof.includes("exact ⟨h0,h1,h2,h3,Or.inl ⟨h4,hLow5,hBack5⟩⟩")&&D.proof.includes("exact ⟨h0,h1,h2,h3,Or.inr ⟨h4,hLow5,hBack5⟩⟩"),
    projection:D.proof.includes("have hThree : columnSum b K 3=9 := hTwo.2.2.2.1"),
    contradictions:(D.proof.match(/hBThree\.symm\.trans hThree/g)||[]).length===2,
    retained_phase:D.proof.includes("exact ⟨hAOne,hLowThree,hLowFour,hBackTwo,hBackFour⟩")&&D.proof.trim().endsWith("exact ⟨hTwo,hPhase⟩")});
  const examples=[...a.matchAll(/\nexample\b/g)].map(m=>m.index),atypes=examples.map(k=>a.slice(k+"\nexample".length,a.indexOf(" := by",k)));
  if(atypes.length!==2)throw Error("Expected complete full8/full17 audit pair");
  const a2sep=atypes[1].indexOf(" :\n"),a2header=atypes[1].slice(0,a2sep),a2result=atypes[1].slice(a2sep+3);
  const applicationHeader=norm(D.header+" (p : Nat→Nat) (L : Nat) (hHistory : EarlierHistory t W g p L) (hEleven : columnSum g W 0=11) (hcU : carry (columnSum p L) L=0) (hcT : carry (T (columnSum p L) L) L=0) (hcR : carry (R (columnSum p L) L) L=0) (hZero : columnSum g W 1=0) (hGTen : columnSum g W 2=10)");
  group("full imported audits",{
    full8:norm(atypes[0])===norm(D.type),
    full17:norm(a2header)===applicationHeader&&norm(a2result)===norm(C.selected_result),
    exact_calls:a.includes("exact "+ns+"."+name+" t ell W d e g hCommon hK3")&&a.includes("(Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierTwoWords."+name+"\n    t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hZero hGTen"),
    axiom_queries:s.includes("#print axioms "+name)&&a.includes("#print axioms "+ns+"."+name)});
  const inverseDetails=V.stages.map(stage=>{
    const before=V.bodies[stage.before].body,after=V.bodies[stage.after].body,x=stage.span;
    return {pair:stage.pair,pass:before.slice(x.start,x.start+x.from.length)===x.from&&before.slice(0,x.start)+x.to+before.slice(x.start+x.from.length)===after&&after.slice(0,x.start)+x.from+after.slice(x.start+x.to.length)===before&&after===(stage.pair==="source"?s:a)};
  });
  group("complete additive inverse",{
    counts:V.pairs===2&&V.positions===2&&V.stages.length===2&&Object.keys(V.bodies).length===3,
    exact_bodies:Object.entries(V.bodies).every(([sha,x])=>U.rawIdentity(U.utf8Encode(x.body)).computed_git_blob===sha),
    both_directions:inverseDetails.every(x=>x.pass),no_correction:V.source_corrections===0},inverseDetails);
  group("author history and late closed parent retained",{
    first8:AC.total===8&&AC.passed===8&&AC.failed===0&&AR.observations.invocations===1,
    preparation:Array.isArray(AR.preparation_history)&&AR.preparation_history.length===1,
    parent_peer:I.roles.parent_peer_index==="b762cafaa4f456e2885d8bf7c150fba4f3f937b3"&&I.roles.parent_peer_review==="3a04d48c1e6db4bb9f2a2d52065ba030d5c5fe32",
    new_review_only:I.author_replay===0&&I.ancestor_replay===0&&I.rank_replay===0&&I.native===0});
  group("bounded integration proof footprint",{
    private3:(s.match(/^private theorem /gm)||[]).length===3,
    public_solver0:!/\b(?:omega|induction|native_decide|prefixPredecessors|canonical_exists|sorry|admit)\b/.test(D.proof),
    no_rank_recomputation:!/\b(?:native_decide|sorry|admit)\b/.test(s)&&!RK.proof.includes("decide"),
    manual14:JSON.parse(body("peer_manual")).topics.length===14});
  const failed=observations.filter(x=>!x.pass);
  return {schema:"p196.actual-earlier-two-words.independent433.observations.v1",status:failed.length?"SOURCE_COMPARISON_FAILED":"PASS_SOURCE_ONLY_UNCOMPILED",
    total:observations.length,passed:observations.length-failed.length,failed:failed.length,observations,failed_observations:failed,
    whole_body_observations:ids.length,author_replay:0,ancestor_replay:0,rank_replay:0,native:0};
}
