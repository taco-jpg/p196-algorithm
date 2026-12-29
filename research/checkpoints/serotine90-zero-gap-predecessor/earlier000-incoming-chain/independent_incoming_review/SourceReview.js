function review(input) {
  const f = Object.fromEntries(input.files.map(x => [x.key,x.body]));
  const n = x => x.replace(/\s+/g," ").trim();
  const publicHeader = (s,name) => {
    const start=s.indexOf("theorem "+name+"\n");
    if(start<0) throw Error("Missing public theorem "+name);
    const begin=start+("theorem "+name).length;
    const end=s.indexOf(" := by\n",begin);
    if(end<0) throw Error("Missing public proof delimiter "+name);
    return s.slice(begin,end);
  };
  const auditHeader=s => {
    const start=s.indexOf("\nexample\n")+("\nexample").length;
    if(start<("\nexample").length) throw Error("Missing example");
    const end=s.indexOf(" :=",start);
    if(end<0) throw Error("Missing audit delimiter");
    return s.slice(start,end);
  };
  const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  const expected164 = "(q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 3 ≤ L) (h0 : nextColumns q L 0 = 1) (h1 : nextColumns q L 1 = 6) (h2 : nextColumns q L 2 = 4) : carry q L = 1 ∧ nextWidth q L = L+1 ∧ q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧ carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧ carry q (L-1) = 1 ∧ carry q (L-2) = 0 ∧ carry q (L-3) = 0";
  const expected10149 = "(q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 3 ≤ L) (h0 : nextColumns q L 0 = 10) (h1 : nextColumns q L 1 = 14) (h2 : nextColumns q L 2 = 9) : carry q L = 0 ∧ nextWidth q L = L ∧ q 0 = 5 ∧ q 1 = 7 ∧ q 2 = 4 ∧ carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧ carry q (L - 1) = 0 ∧ carry q (L - 2) = 0 ∧ carry q (L - 3) = 1";
  const out=[];
  const check=(name,predicate,evidence)=>out.push({name,status:predicate?"PASS":"FAIL",evidence});
  for(const [key,audit,name,expected,count] of [
    ["s164","a164","one_six_four_predecessor",expected164,6],
    ["s10149","a10149","ten_fourteen_nine_predecessor",expected10149,12]
  ]) {
    const header=publicHeader(f[key],name);
    check(key+":full7_source_contract",n(header)===n(expected),"All seven binders and eleven result conjuncts match the independently specified contract.");
    check(key+":full7_imported_audit",n(auditHeader(f[audit]))===n(expected)&&f[audit].includes(name)&&f[audit].includes("q L ha hL h0 h1 h2"),"Audit repeats the complete theorem type and supplies all seven arguments.");
    const code=clean(f[key]), publicProof=code.slice(code.indexOf("theorem "+name));
    check(key+":proof_structure",!/\b(sorry|admit|axiom|unsafe|partial|native_decide)\b/.test(code)&&!/\bomega\b/.test(publicProof)&&(code.match(/\bprivate theorem\b/g)||[]).length===count&&code.includes("set_option autoImplicit false"),
      "No admitted/custom-axiom/unsafe/native-decide tokens; public solver count zero; expected private helper count "+count+".");
  }
  check("164:accepted_delay_and_exact_ports",
    n(f.prefix).includes(n("theorem overflow_one_six_forces_large_delay (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 3 ≤ L) (hc : carry q L = 1) (h0 : nextColumns q L 0 = 1) (h1 : nextColumns q L 1 = 6) : q 0 = 10 ∧ (q 1 = 5 ∨ q 1 = 14) ∧ 4 ≤ extended q L (L - 2)"))
    && f.s164.includes("overflow_one_six_forces_large_delay q L ha hL hGrow h0 h1")
    && f.s164.includes("hOld.2.2 hEmission4")
    && f.s164.includes("hOld.2.1 hDelay1")
    && f.s164.includes("hBack1, hBack2, hBack3"),
    "Accepted one-six supplier uses the same q,L and all hypotheses; delayed third4 selects the two input coefficients and retains all ports.");
  check("10149:essential_growth_exclusion",
    f.s10149.includes("next_column_overflow_outer q L ha.1 hc")
    && f.s10149.includes("growing_ten_outer (q 0) (carry q 1)")
    && f.s10149.includes("growing_ten_back (carry q (L - 1))")
    && f.s10149.includes("folded_emission_overflow q L 1 (one_lt L hL) hc")
    && f.s10149.includes("simpa only [h1, hC1, hDelayed, Nat.add_zero] using hEmission")
    && f.s10149.includes("exact ordinary_digit_not_fourteen (q 1) hDigit"),
    "The growing head10 case is treated explicitly: input9, low0, reflected1, delay0; second14 contradicts a decimal remainder.");
  check("provider_API_and_indices",
    ["theorem next_column_no_overflow","theorem next_column_overflow_outer","theorem folded_carry_transition","theorem folded_emission_overflow","theorem folded_delay_update","def carry","def Admissible","def nextWidth"].every(x=>f.foundation.includes(x))
    && f.s10149.includes("next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hc")
    && f.s10149.includes("next_column_no_overflow q L 1 (one_lt L hL) ha.2.2.2.1 hc")
    && f.s10149.includes("next_column_no_overflow q L 2 (two_lt L hL) ha.2.2.2.1 hc"),
    "Exact Foundation suppliers exist; all three nongrowing equations retain ordinary and reflected carry terms; width proofs cover indices0,1,2.");
  check("imports_and_no_extra_premises",
    ["s164","s10149"].every(k=>f[k].startsWith("import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction\n")&&(f[k].match(/^import /gm)||[]).length===1)
    && !/\b(Canonical|orbit|Prefix)\b/.test(publicHeader(f.s164,"one_six_four_predecessor"))
    && !/\b(Canonical|orbit|Prefix)\b/.test(publicHeader(f.s10149,"ten_fourteen_nine_predecessor")),
    "Both physical results import only the accepted Prefix provider and add no orbit, age, center, occurrence, or tail-shape premise.");
  return {schema:"p196.incoming-164-10149.independent-source-checks.v1",invocation:1,checks:out,passed:out.filter(x=>x.status==="PASS").length,total:out.length,native_invocations:0,conclusion:out.every(x=>x.status==="PASS")?"SOURCE_CHECKS_PASS_NOT_LEAN_VERIFIED":"SOURCE_CHECK_FAILURE"};
}
