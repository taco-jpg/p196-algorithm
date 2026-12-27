function build(input) {
  const module = "P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor";
  const list = a => "[" + a.join(",") + "]";
  const qs = list(Array.from({length:6},(_,i)=>"q "+i));
  const ls = list(Array.from({length:7},(_,i)=>"carry q "+i));
  const bs = list(Array.from({length:7},(_,i)=>"backCarry q L "+i));
  const ns = list(Array.from({length:6},(_,i)=>"nextColumns q L "+i));
  const types = {
    nongrowing_predecessor_prefix: qs+" = [5,2,16,5,2,4] ∧\n    "+ls+" = [0,0,0,1,0,0,0] ∧\n    "+bs+" = [0,0,1,0,0,0,1]",
    growing_predecessor_prefix: "backCarry q L 2 ≤ 1 ∧\n    "+qs+" = [9,15,6+9*backCarry q L 2,14,9,9] ∧\n    "+ls+" = [0,0,1,backCarry q L 2,1,1,1] ∧\n    "+bs+" = [1,1,backCarry q L 2,1,0,0,0] ∧\n    backOutput q L 5 = 9"
  };
  const header = (name,growing) => "theorem "+name+"\n    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 6 ≤ L)\n    (hg : carry q L = "+(growing?1:0)+")\n    (hp : "+ns+" = [10,5,12,11,4,9]) :\n    "+types[name]+" := by\n";
  const start = growing => {
    const a=[];
    for(let i=0;i<5;i++) a.push("  rcases List.cons.inj hp with ⟨hn"+i+", hp⟩");
    a.push("  have hn5 := (List.cons.inj hp).1");
    a.push("  have hl0 : carry q 0 = 0 := rfl");
    a.push("  have hb0 : backCarry q L 0 = "+(growing?1:0)+" := by simpa only [backCarry, Nat.sub_zero] using hg");
    return a;
  };
  function frame(a,i,growing) {
    const n=i+1;
    a.push("  have hqBound"+i+" : q "+i+" ≤ 18 := ha.2.2.1 "+i+" (by omega)");
    a.push("  have hlBound"+n+" := low_bit q L "+n+" ha (by omega)");
    a.push("  have hbBound"+n+" := back_bit q L "+n+" ha");
    a.push("  have hlFrame"+i+" := low_bounds q "+i);
    a.push("  change 10 * carry q "+n+" ≤ q "+i+" + carry q "+i+" ∧\n    q "+i+" + carry q "+i+" ≤ 10 * carry q "+n+" + 9 at hlFrame"+i);
    a.push("  have hbFrame"+i+" := back_bounds q L "+i+" ha (by omega)");
    a.push("  change 10 * backCarry q L "+i+" ≤ q "+i+" + backCarry q L "+n+" ∧\n    q "+i+" + backCarry q L "+n+" ≤ 10 * backCarry q L "+i+" + 9 at hbFrame"+i);
    if(!growing) {
      a.push("  have he"+i+" := ng_relation q L "+i+" ha (by omega) hg");
      a.push("  change nextColumns q L "+i+" + 10 * (carry q "+n+" + backCarry q L "+i+") =\n    2 * q "+i+" + carry q "+i+" + backCarry q L "+n+" at he"+i);
    } else if(i===0) a.push("  have he0 := next_column_overflow_outer q L ha.1 hg");
    else {
      a.push("  have he"+i+" := g_relation q L "+i+" ha (by omega) (by omega) hg");
      a.push("  change nextColumns q L "+i+" + 10 * (carry q "+n+" + backCarry q L "+(i-1)+") =\n    q "+i+" + q "+(i-1)+" + carry q "+i+" + backCarry q L "+i+" at he"+i);
    }
    a.push("  rw [hn"+i+"] at he"+i);
  }
  const ng=start(false), qv=[5,2,16,5,2,4], lv=[0,0,0,1,0,0,0], bv=[0,0,1,0,0,0,1];
  for(let i=0;i<6;i++){
    frame(ng,i,false);
    ng.push("  have hs"+i+" : q "+i+" = "+qv[i]+" ∧ carry q "+(i+1)+" = "+lv[i+1]+" ∧ backCarry q L "+(i+1)+" = "+bv[i+1]+" := by omega");
    ng.push("  rcases hs"+i+" with ⟨hq"+i+", hl"+(i+1)+", hb"+(i+1)+"⟩");
  }
  ng.push("  exact ⟨by rw [hq0,hq1,hq2,hq3,hq4,hq5],\n    by rw [hl0,hl1,hl2,hl3,hl4,hl5,hl6],\n    by rw [hb0,hb1,hb2,hb3,hb4,hb5,hb6]⟩");
  const g=start(true);
  frame(g,0,true);
  g.push("  have hs0 : q 0 = 9 ∧ carry q 1 = 0 ∧ backCarry q L 1 = 1 := by omega");
  g.push("  rcases hs0 with ⟨hq0,hl1,hb1⟩");
  frame(g,1,true);
  g.push("  have hs1 : q 1 = 15 ∧ carry q 2 = 1 := by omega");
  g.push("  rcases hs1 with ⟨hq1,hl2⟩");
  frame(g,2,true);
  g.push("  have hq2 : q 2 = 6 + 9 * backCarry q L 2 := by omega");
  g.push("  have hl3 : carry q 3 = backCarry q L 2 := by omega");
  frame(g,3,true);
  g.push("  have hq3param : q 3 = 5 + 9 * backCarry q L 3 := by omega");
  g.push("  have hl4param : carry q 4 = backCarry q L 3 := by omega");
  frame(g,4,true);
  g.push("  have hs4 : q 4 = 9 ∧ carry q 5 = 1 ∧ backCarry q L 3 = 1 ∧ backCarry q L 4 = 0 ∧ backCarry q L 5 = 0 := by omega");
  g.push("  rcases hs4 with ⟨hq4,hl5,hb3,hb4,hb5⟩");
  g.push("  have hq3 : q 3 = 14 := by omega");
  g.push("  have hl4 : carry q 4 = 1 := by omega");
  frame(g,5,true);
  g.push("  have hs5 : q 5 = 9 ∧ carry q 6 = 1 ∧ backCarry q L 6 = 0 := by omega");
  g.push("  rcases hs5 with ⟨hq5,hl6,hb6⟩");
  g.push("  have hDelayed : backOutput q L 5 = 9 := by\n    have h := back_column_equation q L 5 ha.2.2.2.1 (by omega)\n    omega");
  g.push("  exact ⟨hbBound2, by rw [hq0,hq1,hq2,hq3,hq4,hq5],\n    by rw [hl0,hl1,hl2,hl3,hl4,hl5,hl6],\n    by rw [hb0,hb1,hb3,hb4,hb5,hb6], hDelayed⟩");
  const gHelper = "private theorem g_relation (q : Nat → Nat) (L i : Nat)\n    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L) (hg : carry q L = 1) :\n    nextColumns q L i + 10 * (carry q (i+1) + backCarry q L (i-1)) =\n      q i + q (i-1) + carry q i + backCarry q L i := by\n  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg\n  have hind : L - i + 1 = L - (i-1) := by omega\n  simpa only [backCarry, hind] using he\n\n";
  const source = "import P196.Foundations.LychrelDigitSums\n\n/-! Source-only formalization of the saved three-row inverse prefix.\nThe original DATA is reused; no old rank/census producer is replayed.\nThe actual reflected carry bit at column2 remains correlated in the growing branch.\nNo actual196 occurrence or whole first-hit exclusion is asserted. -/\nnamespace "+module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+input.literal_helpers+gHelper+header("nongrowing_predecessor_prefix",false)+ng.join("\n")+"\n\n"+header("growing_predecessor_prefix",true)+g.join("\n")+"\n\n#print axioms "+module+".nongrowing_predecessor_prefix\n#print axioms "+module+".growing_predecessor_prefix\n\nend "+module+"\n";
  const auditHead="import "+module+"\n\nopen DecimalDigits FoldedDecimal DecimalZeroGap\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
  const audit = auditHead+["nongrowing_predecessor_prefix","growing_predecessor_prefix"].map((n,i)=>header(n,i===1).replace("theorem "+n,"example").replace(" := by\n"," :=\n  @"+module+"."+n+" q L ha hL hg hp\n")).join("\n")+"\n#print axioms "+module+".nongrowing_predecessor_prefix\n#print axioms "+module+".growing_predecessor_prefix\n";
  return {source,audit,endpoints:{module,full_endpoints:2,arities:[6,6],names:Object.keys(types),return_types:types,old_data_authority:input.old_data_authority,helper_donor:input.helper_donor,status:"SOURCE_ONLY_UNCOMPILED"}};
}