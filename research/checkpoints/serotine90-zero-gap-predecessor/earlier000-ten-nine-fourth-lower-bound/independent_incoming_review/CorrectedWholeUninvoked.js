function reviewFourth(I) {
  const f=Object.fromEntries(I.files.map(x=>[x.key,x.body]));
  const n=x=>x.replace(/\s+/g," ").trim(), out=[];
  function check(name,yes,evidence){out.push({name,status:yes?"PASS":"FAIL",evidence});}
  function head(s,name){
    const mark="theorem "+name,st=s.indexOf(mark);
    if(st<0)throw Error("Missing theorem");
    const a=st+mark.length,b=s.indexOf(" := by\n",a);
    if(b<0)throw Error("Missing terminal proof delimiter");
    return s.slice(a,b);
  }
  function parse(h){
    let p=0;const names=[];
    while(p<h.length){
      while(/\s/.test(h[p]||"")&&p<h.length)p++;
      if(h[p]===":")return{names,binders:h.slice(0,p),result:h.slice(p+1)};
      if(h[p]!=="(")throw Error("Bad binder");
      const start=++p;let depth=1;
      while(p<h.length&&depth){if(h[p]==="(")depth++;if(h[p]===")")depth--;if(depth)p++;}
      if(depth)throw Error("Unclosed binder");
      const group=h.slice(start,p),colon=group.indexOf(":");
      if(colon<0)throw Error("Untyped binder");
      names.push(...group.slice(0,colon).trim().split(/\s+/));p++;
    }
    throw Error("No theorem result");
  }
  const theorem="physical000_ten_nine_third_nine_or_seventeen";
  const h=head(f.ref000Source,theorem),p=parse(h);
  const args=["u","L","hu","hL","hu0","hcU","hcV","hcR","hG","hG1","hu2","hu3"];
  check("full12_contract",p.names.join(" ")===args.join(" ")&&h.includes("(hL : 4 ≤ L)")&&h.includes("(hu2 : u 2 = 4) (hu3 : 9 ≤ u 3)"),"Exactly12 explicit inputs, including the strengthened width and two fourth-column antecedents.");
  const auditStart=f.ref000Audit.indexOf("\nexample\n")+"\nexample".length;
  const auditEnd=f.ref000Audit.indexOf(" :=\n  "+theorem,auditStart);
  check("complete_imported_audit",auditEnd>auditStart&&n(f.ref000Audit.slice(auditStart,auditEnd))===n(h)&&n(f.ref000Audit).includes(theorem+" "+args.join(" ")),"Complete type, entire result, all12 supplied arguments.");
  const old=parse(head(f.ref000Old,"physical000_ten_nine_third_profiles"));
  const expectedBinder=n(old.binders.replace("(hL : 3 ≤ L)","(hL : 4 ≤ L)")+" (hu2 : u 2 = 4) (hu3 : 9 ≤ u 3)");
  check("only_explicit_premise_delta",n(p.binders)===expectedBinder&&!/\b(Canonical|orbit|Terminal|Prefix)\b/.test(p.binders),"Old full10 antecedents preserved except3≤L becomes4≤L; only U2=4 and U3≥9 added.");
  const endpoint="(nextColumns (nextColumns (nextColumns u L) L) L 2 = 9 ∨ nextColumns (nextColumns (nextColumns u L) L) L 2 = 17)";
  check("literal_entire_old_result_first",n(p.result)===n("("+old.result.trim()+") ∧ "+endpoint)&&f.ref000Source.includes("refine ⟨hOld, ?_⟩"),"The full old result is the literal first conjunct; the only additional conclusion is the exact9∨17 endpoint.");
  check("whole_profile_suppliers",parse(head(f.ref000Scalar,"four_output_profile")).names.length===9&&parse(head(f.ref000Second,"physical000_ten_nine_profile")).names.length===10&&
    n(f.ref000Source).includes(n("physical000_ten_nine_third_profiles u L hu (three_le L hL) hu0 hcU hcV hcR hG hG1"))&&
    f.ref000Source.includes("hP hu2")&&f.ref000Source.includes("exact hNine.2.2.2.2.2")&&
    f.ref000Source.includes("obtain ⟨_, _, _, _, _, _, hLowU2, hLowV2, _⟩ := hPorts"),
    "Old full10, scalar full9 and exact full10 low-port supplier; ninth branch supplies G2=9 directly.");
  check("all_fourth_reflected_indices",
    ["u L 3 h3 hu.2.2.2.1","v L 3 h3 hv.2.2.2.1","r L 3 h3 hr.2.2.2.1"].every(x=>f.ref000Source.includes("folded_carry_transition "+x))&&
    f.ref000Source.includes("L - 1 - 3 = L - 4")&&
    f.ref000Source.includes("have hU3Equation : 0 = (u 3 + carry u (L - 4)) / 10")&&
    f.ref000Source.includes("hu3 hU3Equation"),
    "Index3 is in range; reflected current/next carries are L−3/L−4. The supplied lower bound fixes U3=9 and next reflected carry0.");
  check("ordinary_next_carries_kept",
    ["have hLowU3 : carry u 3 = 0","have hLowU4 : carry u 4 = 0","have hLowV3 : carry v 3 = 0","have hLowV4 : carry v 4 = 1"].every(x=>f.ref000Source.includes(x))&&
    f.ref000Source.includes("carry u 4 + carry u (L - 3)")&&
    f.ref000Source.includes("carry v 4 + carry v (L - 3)"),
    "All ordinary i3/i4 carries are derived, especially V4=1. Both carry terms remain in each nongrowing emission.");
  check("same_physical_balance_chain",
    ["have hV3 : v 3 = 18","have hBackV3 : carry v (L - 3) = 1","have hR3Balance : r 3 + 20 = 36 + carry v (L - 4)","have hR3 : r 3 = 16 + carry v (L - 4)","have hBackR3 : carry r (L - 3) = 1"].every(x=>f.ref000Source.includes(x))&&
    f.ref000Source.includes("simpa only [hBackV3, hBackR3, Nat.reduceMul, Nat.reduceAdd] using hOutput"),
    "V3=18 forces reflected V3=1; R3=16+bit forces reflected R3=1; existing correlated G2 formula becomes17.");
  check("carry_bounded_curried_application",
    n(f.foundation).includes(n("theorem carry_bounded (q : Nat → Nat) (L : Nat) (hq : ∀ i, i < L → q i ≤ 18) : ∀ i, i ≤ L → carry q i ≤ 1"))&&
    f.ref000Source.includes("carry_bounded v L hv.2.2.1 (L - 4) (Nat.sub_le L 4)")&&
    f.ref000Source.includes("carry_bounded r L hr.2.2.1 (L - 4) (Nat.sub_le L 4)")&&
    f.ref000Source.includes("using admissible_next u L hu")&&f.ref000Source.includes("using admissible_next v L hv"),
    "Three declaration binders plus the universally quantified index and its bound make five application arguments. Both physical rows are admissible at the unchanged width.");
  const clean=f.ref000Source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("proof_structure",!/\b(sorry|admit|axiom|unsafe|partial|native_decide)\b/.test(clean)&&
    !/\bomega\b/.test(clean.slice(clean.indexOf("\ntheorem ")))&&
    (clean.match(/private theorem/g)||[]).length===8,
    "Eight small private helpers; maximum3 scalar Nat variables; public omega0 and no admitted/custom-axiom/unsafe/native-decide tokens.");
  check("Std_only_tactic_evidence",
    f.foundation.startsWith("import Std\n")&&/\brcases\b/.test(f.foundation)&&/\bobtain\b/.test(f.foundation)&&
    I.official_macro_evidence.nat_simprocs.registered_names.join(",")==="Nat.reduceAdd,Nat.reduceMul"&&
    I.official_macro_evidence.nat_simprocs.registration==="builtin_dsimproc"&&
    I.official_macro_evidence.builtin_root.imports_nat_module===true&&!/\bMathlib\b/.test(f.ref000Source),
    "Accepted Std-only Foundation already uses rcases/obtain; official Lean4.19 source registers both numeral simplifiers. Native elaboration remains pending.");
  const a=JSON.parse(I.author_history.first_checks.body),b=JSON.parse(I.author_history.focused_checks.body);
  check("author_history_honest",a.pass_count===11&&a.fail_count===1&&b.pass_count===3&&b.fail_count===0&&b.source_edits===0&&b.audit_edits===0,
    "Retain author11/12 first plus focused3/3 carry_bounded observer repair. No author checker replay.");
  return {schema:"p196.physical000-fourth.independent-checks.v1",invocation:1,checks:out,passed:out.filter(x=>x.status==="PASS").length,total:out.length,native_invocations:0,conclusion:out.every(x=>x.status==="PASS")?"SOURCE_CHECKS_PASS_NOT_LEAN_VERIFIED":"SOURCE_CHECK_FAILURE"};
}
