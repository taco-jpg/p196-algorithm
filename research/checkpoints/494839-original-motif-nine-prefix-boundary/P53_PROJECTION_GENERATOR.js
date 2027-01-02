function buildP53Boundary(oldSource,data) {
  if(data.cycle.period!==12||data.cycle.length!==59)throw Error("Unexpected saved P53 witness");
  const rows=data.cycle.prefixes.map(xs=>xs.slice(0,53));
  const state=s=>"⟨"+[s.overflow,s.low,s.high,s.delay,s.started?"true":"false"].join(", ")+ "⟩";
  const natList=xs=>"["+xs.join(", ")+"]";
  const traces=data.cycle.edges.map(e=>e.states.slice(1,54));
  const cuts=data.cycle.edges.map(e=>e.states[53]);
  const block=[
    "/-- Literal cut53 projection of the existing MultiwallRecharge P53 witness. -/",
    "private def p53Rows : List (List Nat) := [",
    rows.map(natList).join(",\n"),"]","",
    "private def p53Traces : List (List State) := [",
    traces.map(xs=>"["+xs.map(state).join(", ")+"]").join(",\n"),"]","",
    "private def p53Cuts : List State := ["+cuts.map(state).join(", ")+"]","",
    "private def p53Growth (n : Nat) : Nat := "+natList(data.calendar)+".getD n 0",
    "private def p53Word (n : Nat) : List Nat := p53Rows.getD n []",
    "private def p53Cut (n : Nat) : State := p53Cuts.getD n (initial 0)",
    "private def p53Trace (n : Nat) : List State := p53Traces.getD n []","",
    "/-- The old certificate checker, with its soundness transported to current PairPath. -/",
    "private def p53Check (s t : State) : List Nat → List Nat → List State → Bool",
    "  | [], [], [] => decide (s = t)",
    "  | a :: as, b :: bs, p :: ps =>",
    "      decide (Transition s a p) && decide (emit s a p.high = b) && p53Check p t as bs ps",
    "  | _, _, _ => false","",
    "private theorem p53_check_sound (s t : State) (as bs : List Nat) (ps : List State)",
    "    (h : p53Check s t as bs ps = true) : PairPath s as bs t := by",
    "  induction as generalizing s bs ps with",
    "  | nil =>",
    "    cases bs <;> cases ps <;> simp [p53Check] at h",
    "    subst t",
    "    exact PairPath.nil s",
    "  | cons a as ih =>",
    "    cases bs with",
    "    | nil => simp [p53Check] at h",
    "    | cons b bs =>",
    "      cases ps with",
    "      | nil => simp [p53Check] at h",
    "      | cons p ps =>",
    "        simp only [p53Check, Bool.and_eq_true, decide_eq_true_eq] at h",
    "        rw [← h.1.2]",
    "        exact PairPath.cons h.1.1 (ih p bs ps h.2)","",
    "private theorem p53_checked :",
    "    ∀ j : Fin 12,",
    "      p53Growth j.val ≤ 1 ∧",
    "      p53Check (initial (p53Growth j.val)) (p53Cut j.val)",
    "        (p53Word j.val) (p53Word (j.val + 1)) (p53Trace j.val) = true ∧",
    "      Transition (p53Cut j.val) 9 (p53Cut j.val) ∧",
    "      emit (p53Cut j.val) 9 (p53Cut j.val).high = 9 := by",
    "  decide","",
    "private theorem p53_step (j : Nat) (hj : j < 12) :",
    "    NinePrefixTransition (p53Word j) (p53Word (j + 1)) := by",
    "  obtain ⟨hg, hp, hl, he⟩ := p53_checked ⟨j, hj⟩",
    "  refine ⟨p53Growth j, hg, p53Cut j,",
    "    p53_check_sound (initial (p53Growth j)) (p53Cut j)",
    "      (p53Word j) (p53Word (j + 1)) (p53Trace j) hp, ?_⟩",
    "  have hloop : PairPath (p53Cut j) [9]",
    "      [emit (p53Cut j) 9 (p53Cut j).high] (p53Cut j) :=",
    "    PairPath.cons hl (PairPath.nil (p53Cut j))",
    "  simpa only [he] using hloop","",
    "/-- Existing P53 exterior data gives a genuine current-PairPath prefix return.",
    "No terminal right cap or complete MotifEdge return is asserted. -/",
    "theorem p53_prefix_cycle :",
    "    ∃ xs : Nat → List Nat, xs 12 = xs 0 ∧",
    "      (∀ j, j ≤ 12 → (xs j).length = 53) ∧",
    "      (∀ j, j < 12 → NinePrefixTransition (xs j) (xs (j + 1))) := by",
    "  refine ⟨p53Word, ?_, ?_, p53_step⟩",
    "  · decide",
    "  · intro j hj",
    "    have h : ∀ i : Fin 13, (p53Word i.val).length = 53 := by decide",
    "    exact h ⟨j, by omega⟩","",
    "/-- Prefix-only acyclicity fails; complete suffix and terminal data are essential. -/",
    "theorem not_nine_prefix_acyclic : ¬ NinePrefixAcyclic := by",
    "  intro h",
    "  obtain ⟨xs, hclose, _hwidth, hstep⟩ := p53_prefix_cycle",
    "  exact h 12 xs (by omega) hclose hstep","",
    "#print axioms P196.OriginalMotifNinePrefixBoundary.p53_prefix_cycle",
    "#print axioms P196.OriginalMotifNinePrefixBoundary.not_nine_prefix_acyclic",""
  ].join("\n");
  const source=oldSource
    .replace("The acyclicity predicate below is an OPEN research obligation, not a theorem.\nA separate finite JavaScript probe is exploratory and supplies no Lean credit.",
      "The prior prefix-only acyclicity candidate is refuted by the existing P53 data.\nThe final theorem supplies its missing current-PairPath projection; this file\ndoes not import or replay the old full MultiwallRecharge/Valid theorem suite.")
    .replace("/-- This is only the formal statement of the open all-size prefix obligation. -/",
      "/-- The prior prefix-only candidate, refuted below by the existing P53 witness. -/")
    .replace("#print axioms P196.OriginalMotifNinePrefixBoundary.preserving_nine_growth_prefix_last", "#print axioms P196.OriginalMotifNinePrefixBoundary.NinePrefixTransition\n#print axioms P196.OriginalMotifNinePrefixBoundary.NinePrefixAcyclic\n#print axioms P196.OriginalMotifNinePrefixBoundary.preserving_nine_growth_prefix_last")
    .replace("end P196.OriginalMotifNinePrefixBoundary",block+"\nend P196.OriginalMotifNinePrefixBoundary");
  return {source,rows,cuts,traces};
}