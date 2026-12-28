function reviewISixComposition436(input,U) {
  const observations=[];
  const body=r=>input.pool[input.roles[r]].body;
  const doc=r=>JSON.parse(body(r));
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=s=>s.replace(/\s+/g," ").trim();
  const assert=(condition,message)=>{if(!condition)throw new Error(message);};
  function group(name,f) {
    try { const evidence=f(); observations.push({name,pass:true,evidence}); }
    catch(e) { observations.push({name,pass:false,error:String(e.message||e)}); }
  }
  function declaration(s,marker) {
    const a=s.indexOf(marker); assert(a>=0,"declaration marker "+marker);
    const b=s.indexOf(" := by",a); assert(b>a,"declaration proof boundary "+marker);
    return {type:s.slice(a+marker.length,b).trim(),proof:s.slice(b+6)};
  }
  function resultFromType(type) {
    const a=type.indexOf("(hWord :"); assert(a>=0,"hWord boundary");
    const b=type.indexOf(")) :\n",a); assert(b>a,"full hWord closing boundary");
    return {args:type.slice(0,b+2).trim(),result:type.slice(b+6).trim()};
  }
  const s=body("source"),a=body("audit"),p=body("parent_source"),f=body("finite_source");
  const name="i_two_prefixes_six_j_parents";
  const expectedArgs=String.raw`(n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (j i : Nat → Nat) (J K : Nat)
    (hj : Canonical (orbit n (t - 1)) j J)
    (hi : Canonical (orbit n t) i K) (hK : 5 ≤ K)
    (hWord : columnSum i K 0 = 7 ∧ columnSum i K 1 = 15 ∧
      columnSum i K 2 = 14 ∧ columnSum i K 3 = 6 ∧
      (columnSum i K 4 = 2 ∨ columnSum i K 4 = 7))`;
  const partition={
    nongrowing:[[3,17,16,12,10],[3,17,16,12,13]],
    second_eight:[[16,8,6,0,2],[16,8,6,0,11],[16,8,6,0,7],[16,8,6,0,16],
      [16,8,15,0,2],[16,8,15,0,11],[16,8,15,0,7],[16,8,15,0,16],
      [16,8,15,9,11],[16,8,15,9,16]],
    second_seventeen_six:[[16,17,6,0,2],[16,17,6,0,11],[16,17,6,0,7],[16,17,6,0,16]]
  };
  const survivors=[[16,17,15,0,2],[16,17,15,0,11],[16,17,15,0,7],
    [16,17,15,0,16],[16,17,15,9,11],[16,17,15,9,16]];
  group("01 exact whole-body bindings",()=>{
    for(const [sha,w] of Object.entries(input.pool)){
      const r=U.rawIdentity(U.utf8Encode(w.body,33554432));
      assert(r.computed_git_blob===sha,"pool key "+sha);
      for(const k of ["bytes","computed_git_blob","sha256"])assert(r[k]===w.record[k],"identity "+sha+" "+k);
    }
    assert(input.roles.source==="6430c74034bb6501f16003d938f87e505500c1ac","selected source");
    assert(input.roles.audit==="8b0a071754eb703bd739cfcdec0faf80c7906121","selected audit");
    assert(input.roles.parent_source==="31cc77dc9b6d5a076394d753fb7a753bec780ccb","repaired I22");
    assert(input.roles.finite_source==="66297128d478d14e4332fa841448d4ee71394183","fixed J16");
    return {whole_bodies:Object.keys(input.pool).length,identity_fields:3};
  });
  group("02 full12 imported audit and explicit scope",()=>{
    const st=declaration(s,"theorem "+name).type;
    const at=declaration(a,"example").type;
    assert(st===at,"complete source and audit type");
    assert(norm(resultFromType(st).args)===norm(expectedArgs),"ordered full12 header");
    assert(a.includes("exact "+name+" n t hn ht j i J K hj hi hK hWord"),"audit full application");
    assert(a.includes("#print axioms "+name),"audit axiom query");
    assert(s.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization"),"source backCarry namespace");
    assert(a.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization"),"audit backCarry namespace");
    assert(s.includes("open SevenColumnProjection"),"wordPrefix namespace");
    assert(s.match(/^private theorem /gm).length===4,"four helpers");
    assert(s.match(/^theorem /gm).length===1,"one public theorem");
    return {arity:12,public:1,private:4,full_audit:true};
  });
  group("03 complete I22 first conjunct retained",()=>{
    const oldType=declaration(p,"theorem i_two_prefixes_j_parents").type;
    const old=resultFromType(oldType);
    assert(norm(old.args)===norm(expectedArgs.replace("(ht : 6 ≤ t)","(ht : 1 ≤ t)")),"parent full12 header");
    const now=resultFromType(declaration(s,"theorem "+name).type).result;
    assert(now.startsWith("("+old.result+") ∧\n"),"exact complete parent first conjunct");
    assert(doc("author_input").parent_result===old.result,"author parent-result binding");
    assert(s.includes("refine ⟨hWhole,?_⟩"),"retention before destructuring");
    assert(s.includes("rcases hWhole with ⟨_,_,_,_,hFree,hCases⟩"),"six outer fields");
    return {retained_parent_characters:old.result.length,whole_map_width_and_all22:true};
  });
  group("04 same canonical operands and age boundary",()=>{
    const t=norm(s);
    assert(t.includes("P196.Direct196Nongrowth.ITwoPrefixesJParents.i_two_prefixes_j_parents n t hn hTime.1 j i J K hj hi hK hWord"),"exact parent full12 call");
    assert(t.includes("P196.Direct196Nongrowth.JSixteenFiniteRankCertificate.numeric_after_five_no_sixteen_j_roots n (t - 1) hn hTime.2 j J hj hJ5"),"exact finite full8 call");
    assert(t.includes("have hJ5 : 5 ≤ J := Nat.le_trans (by decide : 5 ≤ 8) hWhole.2.1"),"width projection");
    assert(t.includes("private theorem preceding_age (t : Nat) (ht : 6 ≤ t) : 1 ≤ t ∧ 5 ≤ t - 1 := by omega"),"one-Nat clock helper");
    const ft=declaration(f,"theorem numeric_after_five_no_sixteen_j_roots").type;
    assert(norm(ft)===norm(String.raw`(n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ finiteJRoots)`),"finite full8 interface");
    return {same_witness:"j,J,hj",caller_age:6,predecessor_age:5,no_new_width:true};
  });
  group("05 exact finite partition and six literal survivors",()=>{
    const m=f.match(/^def finiteJRoots : List Word := (\[[^\n]+\])$/m);
    assert(m,"finite root declaration");
    const roots=JSON.parse(m[1]);
    const excluded=Object.values(partition).flat();
    const keys=xs=>xs.map(x=>JSON.stringify(x)).sort();
    assert(roots.length===16&&new Set(keys(roots)).size===16,"sixteen distinct finite roots");
    assert(same(keys(roots),keys(excluded)),"2+10+4 partition equals exact root list");
    assert(same(doc("author_input").excluded_partition,partition),"frozen partition binding");
    assert(same(doc("author_input").survivors,survivors),"six frozen survivor words");
    assert(survivors.every(x=>!new Set(keys(roots)).has(JSON.stringify(x))),"survivors disjoint from excluded roots");
    assert(same(doc("manual").correlated_survivors.map(x=>x.j_prefix),survivors),"manual correlated table");
    return {nongrowing:2,second_eight:10,second_seventeen_six:4,survivors:6,operation:"literal list comparison only"};
  });
  group("06 membership proofs and conjunction projections",()=>{
    const t=norm(s);
    for(const n of ["nongrowing_j_member","second_eight_j_member","second_seventeen_six_j_member"])
      assert(t.includes("private theorem "+n+" (q : Nat → Nat)"),"helper "+n);
    assert(t.includes("rcases hNG with ⟨_,_,hQ0,hQ1,hQ2,hQ3,_,_,_,_,_,_,_,_,_,hTail⟩"),"nongrowing sixteen-field destructuring");
    assert(t.includes("hTail.elim (fun z => Or.inl z.2.1) (fun z => Or.inr z.2.1)"),"nongrowing tail projection");
    assert(t.includes("rcases hGrowing with ⟨hGrow,hKJ,hQ0,hLow1,hSecond,hBranches⟩"),"growing six-field destructuring");
    assert(t.includes("second_eight_j_member (columnSum j J) hQ0 hEight.1 hReduced"),"second-eight contradiction inlet");
    assert(t.includes("second_seventeen_six_j_member (columnSum j J) hQ0 hQ1 hSix.1 hQ3 hLast"),"second17/third6 contradiction inlet");
    assert((s.match(/False\.elim \(hNoFinite/g)||[]).length===3,"three finite-exclusion compositions");
    assert((s.match(/rw \[h0,h1,h2,h3,h4\]/g)||[]).length===4,"four fixed membership proof spans");
    return {helper_assessments:4,finite_contradictions:3,no_inverse_or_rank_evaluation:true};
  });
  group("07 correlated surviving constructors and free reflected5",()=>{
    const t=norm(s);
    assert(t.includes("rcases hFifteen with ⟨hQ2,hLow3,hBack2⟩"),"third15 port extraction");
    assert(t.includes("exact ⟨hGrow,hKJ,hQ0,hQ1,hQ2,hLow1,hLow2,hLow3,hBack1,hBack2, Or.inl ⟨hQ3,hLow4,hBack3,hTail⟩,hFree⟩"),"zero-fourth complete constructor");
    assert(t.includes("rcases hNine with ⟨hQ2,hLow3,hBack2,hQ3,hLow4,hBack3,hBack4,hLow5,hTail⟩"),"nine-fourth nine-field extraction");
    assert(t.includes("exact ⟨hGrow,hKJ,hQ0,hQ1,hQ2,hLow1,hLow2,hLow3,hBack1,hBack2, Or.inr ⟨hQ3,hLow4,hBack3,hBack4,hLow5,hTail⟩,hFree⟩"),"nine-fourth complete constructor");
    const out=resultFromType(declaration(s,"theorem "+name).type).result;
    assert(out.endsWith("backCarry (columnSum j J) J 5 ≤ 1"),"last free reflected5 bound");
    assert(doc("manual").correlated_survivors.every(x=>x.back5==="free <=1"),"no stronger fifth-bit assignment");
    return {zero_fourth_cases:4,nine_fourth_cases:2,retained_tails:true,free_back5:true};
  });
  group("08 history and source-only dependency boundary",()=>{
    const ar=doc("author_review"),ac=doc("author_checks"),ai=doc("author_input");
    assert(ar.source_comparison_invocations===1&&ar.first_pass===true&&ar.passed===8,"author invocation record");
    assert(ac.passed===8&&Array.isArray(ac.failed)&&ac.failed.length===0&&ac.observations.length===8,"author literal first8/8");
    assert(ai.preparation.source_or_audit_writes_before_correction===0&&ai.preparation.source_comparison_invocations===0,"rejected preparation before writes");
    assert(ai.preparation.cause.includes("coerced the offset to NaN"),"exact retained preparation cause");
    assert(input.roles.late_j_peer_index==="47e4bf00e2133621b3792c83a0bc6edce7e8f1b2"&&input.roles.late_j_peer_review==="bc3699352acfc521a324157d08ad6df7bfa7bf18","external closed J16 peer");
    assert(doc("late_j_peer_review").status==="PASS_SOURCE_ONLY_QUALIFIED_NO_SELECTED_CORRECTION","qualified late peer preserved");
    assert(s.match(/^import .+$/gm).join("\n")==="import P196.Direct196Nongrowth.ITwoPrefixesJParents\nimport P196.Direct196Nongrowth.JSixteenFiniteRankCertificate","two exact imports");
    assert(a.match(/^import .+$/gm).join("\n")==="import P196.Direct196Nongrowth.ITwoPrefixesSixJParents","audit import");
    assert(!/\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\b|^\s*#eval\b/m.test(s),"no proof hole or native evaluator");
    return {author_first_pass:8,pre_write_history_retained:true,late_j_peer:"qualified closed, reused without execution",native:0,old_comparisons:0};
  });
  return {schema:"p196-I-six-J-independent436-source-checks-v1",
    source_only:true,invocation:1,observations,total:observations.length,
    passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass),
    native_execution:0,lean_execution:0,author_replay:0,ancestor_replay:0,
    inverse_evaluation:0,rank_propagation:0};
}
