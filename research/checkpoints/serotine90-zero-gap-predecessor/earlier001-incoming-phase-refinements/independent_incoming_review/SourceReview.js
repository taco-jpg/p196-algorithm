function reviewIncoming001(I) {
  const f=Object.fromEntries(I.files.map(x=>[x.key,x.body]));
  const n=x=>x.replace(/\s+/g," ").trim(), out=[];
  const check=(name,predicate,evidence)=>out.push({name,status:predicate?"PASS":"FAIL",evidence});
  function header(s,name) {
    const m="theorem "+name, i=s.indexOf(m);
    if(i<0)throw Error("Missing theorem "+name);
    const start=i+m.length, end=s.indexOf(" := by\n",start);
    if(end<0)throw Error("Missing terminal proof delimiter "+name);
    return s.slice(start,end);
  }
  function binders(h) {
    let p=0; const names=[];
    for(;;) {
      while(p<h.length&&/\s/.test(h[p]))p++;
      if(h[p]===":")return {names,result:h.slice(p+1)};
      if(h[p]!=="(")throw Error("Unexpected binder syntax at "+p);
      let a=++p,d=1;
      while(p<h.length&&d){if(h[p]==="(")d++;if(h[p]===")")d--;if(d)p++;}
      if(d)throw Error("Unclosed binder");
      const b=h.slice(a,p),c=b.indexOf(":");
      if(c<0)throw Error("Missing binder type");
      names.push(...b.slice(0,c).trim().split(/\s+/));p++;
    }
  }
  function audits(s) {
    const a=[];let p=0;
    while((p=s.indexOf("\nexample\n",p))>=0) {
      const start=p+"\nexample".length,end=s.indexOf(" := by\n",start);
      if(end<0)throw Error("Missing complete audit separator");
      a.push(s.slice(start,end));p=end+7;
    }
    return a;
  }
  const names=[
    ["physical_small_head_plus_two_third_le_twelve",["q","N","k","hq","hN","hGrow","hk","h0","h1"]],
    ["no_output_prefix_one_three_thirteen",["q","N","hq"]],
    ["nongrowing_two_seven_seven_inverse",["q","N","hq","hZero","hp"]],
    ["numeric_after_one_no_one_three_thirteen",["n","t","hn","ht","u","L","hu"]],
    ["canonical_two_seven_seven_incoming_growth",["n","t","hn","ht","a","u","N","L","ha","hu","hWord"]],
    ["canonical_two_four_high_incoming_nongrowth",["n","t","hn","ht","a","u","N","L","ha","hu","z","hz","hWord"]]
  ];
  const ca=audits(f.auditCore001);
  check("six_complete_core_types_and_audits",ca.length===6&&names.every(([name,args],i)=>{
    const h=header(f.core001,name),parsed=binders(h);
    return n(h)===n(ca[i])&&parsed.names.join(" ")===args.join(" ")&&
      n(f.auditCore001).includes(name+" "+args.join(" "))&&
      f.auditCore001.includes("#print axioms P196.Direct196Nongrowth.Earlier001IncomingPhases."+name);
  }),"Arity9/3/5/7/11/13, complete conclusions, exact ordered operands; header extraction retains all internal let bindings.");
  const an="actual196001_nine_nine_incoming_phases",ah=header(f.actual001,an),aa=audits(f.auditActual001);
  const args=["T","L","W","p","g","hT","hp","hg","hL","hu0","hcU","hcV","hcR","hG0","hG1","hG2"];
  check("complete_actual16_type_and_audit",aa.length===1&&n(ah)===n(aa[0])&&binders(ah).names.join(" ")===args.join(" ")&&n(f.auditActual001).includes(an+" "+args.join(" ")),"All16 antecedents and the complete three-part result are retained.");
  const old=binders(header(f.prevActual001,"actual196001_second_profiles")).result;
  const third=binders(header(f.third001,"physical001_nine_nine_third_profiles")).result.replace(/\bg\b/g,"gRaw");
  const result=binders(ah).result;
  check("whole_old_second_and_third_retention",n(result).includes(n(old))&&n(result).includes(n(third))&&f.actual001.includes("refine ⟨hOld, hThird, ?_⟩"),"Entire old actual-second and physical-third conclusions, with only local g→gRaw alpha-renaming, survive as first two conjuncts.");
  check("one_full14_offset_call",binders(header(f.matched001,"physical_matched_growing_offset")).names.length===14&&
    (f.core001.match(/GrowingMatchedOffset\.physical_matched_growing_offset/g)||[]).length===1&&
    n(f.core001).includes(n("q N 1 k 2 1 hq ⟨by decide, hOne⟩ hGrow"))&&
    f.core001.includes("h1 ⟨by decide, by decide⟩")&&
    f.core001.includes("backCarry, Nat.reduceSub, Nat.sub_zero"),
    "Same row and width; index1/base k/offset2/phase1; all14 hypotheses used.");
  check("all_three_growth_and_bound_inlets",
    f.core001.includes("(ho : k + 10*c = a + 1) (hr : 1 = (a+b)/10)")&&
    f.core001.includes("(he : x + 10*b = d + (2+9*b) + r)")&&
    f.core001.includes("(hd : d ≤ 9) (hb : b ≤ 1) (hr : r ≤ 1)")&&
    f.core001.includes("rw [hMatched.1] at hBalance"),
    "Outer equation selects q0=k+9 and low1=1; matched offset and actual third balance give output≤12.");
  check("nongrowing277_exact_ports",
    f.core001.includes("even_no_overflow_inverse q N 0 1")&&
    f.core001.includes("have hRef1 : 0 = (q 1 + carry q (N-2))/10")&&
    f.core001.includes("have hRef2 : 1 = (q 2 + carry q (N-3))/10")&&
    f.core001.includes("(he : 7 + 10*(c+1) = 2*a+b)")&&
    f.core001.includes("exact ⟨hN, hFirst.1, hQ1, hThird.1⟩"),
    "The second reflected incoming carry changes from0 to1; the third ordinary next carry remains in the equation and forces13.");
  check("positive_age133_and277",
    header(f.core001,"numeric_after_one_no_one_three_thirteen").includes("(ht : 1 ≤ t)")&&
    header(f.core001,"canonical_two_seven_seven_incoming_growth").includes("(ht : 2 ≤ t)")&&
    f.core001.includes("numeric_after_one_no_one_three_thirteen n (t-1) hn hClock.2 a N ha hPrev"),
    "No-output133 applies at positive predecessor age; the277 conclusion requires t≥2.");
  check("2414_2417_phase_scope",
    header(f.core001,"canonical_two_four_high_incoming_nongrowth").includes("(hz : z = 14 ∨ z = 17)")&&
    f.core001.includes("input_width_ge_four q N 2 4 z hq hRaw hTail.1 hTail.2.1")&&
    f.core001.includes("exact False.elim ((Nat.not_lt_of_ge hZ) hTail.2.2)"),
    "Both high tails exceed12; short-width room is derived from actual prefix symmetry.");
  check("same_canonical_maps_and_clocks",
    f.core001.includes("canonical_columns_agree")&&f.core001.includes("(hm i hi').symm.trans (hSame i hi')")&&
    f.actual001.includes("(T-6)-1 = T-7 ∧ T-7+1 = T-6")&&
    f.actual001.includes("have hGMap : ∀ i, i < W")&&
    f.actual001.includes("have hAMap : ∀ i, i < L")&&
    (f.actual001.match(/obtain ⟨a, N, ha⟩ := canonical_exists/g)||[]).length===1&&
    f.actual001.includes("196 (T-6) (by decide) hClock.2.1 a p N L haPrev hp")&&
    f.actual001.includes("196 (T-6) (by decide) hClock.2.2.1 a p N L haPrev hp"),
    "One canonical predecessor is shared by both phase results; full active maps and exact T−7/T−6/T−3 clocks remain.");
  const ancestry=result.slice(result.lastIndexOf("let u :="));
  check("all_four_branches_and_unrestricted249",
    ["u 1=4 ∧ u 2=9","u 1=4 ∧ u 2=14","u 1=4 ∧ u 2=17","u 1=7 ∧ u 2=7"].every(x=>result.includes(x))&&
    ancestry.includes("u 1 = 7 ∧ u 2 = 7")&&
    ancestry.includes("u 1 = 4 ∧ (u 2 = 14 ∨ u 2 = 17)")&&!ancestry.includes("u 2 = 9"),
    "No whole U branch is removed; only277 and2414/2417 have the new phase implications.");
  const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("proof_structure_and_native_limit",!/\b(sorry|admit|axiom|unsafe|partial|native_decide)\b/.test(clean(f.core001+"\n"+f.actual001))&&
    !/\bomega\b/.test(f.core001.slice(f.core001.indexOf("\ntheorem ")))&&
    !/\bomega\b/.test(f.actual001.slice(f.actual001.indexOf("\ntheorem ")))&&
    I.native_invocations===0,
    "No admitted/custom-axiom/unsafe/native-decide tokens; all seven public proofs contain zero omega calls. Native0.");
  const first=JSON.parse(I.author_history.first_checks.body),focused=JSON.parse(I.author_history.focused_checks.body);
  check("original_author_failure_preserved",first.counts.total===18&&first.counts.passed===16&&first.counts.failed===2&&
    focused.counts.total===3&&focused.counts.passed===3&&focused.selected_source_changes===0,
    "Original author16/18 plus focused3/3 remains distinct from this independent first invocation. No author checker is replayed.");
  return {schema:"p196.incoming001.independent-checks.v1",invocation:1,checks:out,passed:out.filter(x=>x.status==="PASS").length,total:out.length,native_invocations:0,conclusion:out.every(x=>x.status==="PASS")?"SOURCE_CHECKS_PASS_NOT_LEAN_VERIFIED":"SOURCE_CHECK_FAILURE"};
}
