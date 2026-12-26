import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileFiniteCutClause

/-! Finite separation of a false least-reachability assignment.
The reference assignment selects a cut and existing false positive atoms.
Native DFA.start is already fixed at state 0. This draft is not yet compiled. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

elab "separatorAcceptedMemVertices" : term =>
  pure (Lean.mkConst (Lean.mkPrivateNameCore
    `P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachDepth
    `Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.ReachDepth.mem_vertices))

elab "separatorAcceptedOutputLt" : term =>
  pure (Lean.mkConst (Lean.mkPrivateNameCore
    `P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTailNativeWitness
    `Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.NativeWitness.native_output_lt))

noncomputable def rcCandidates (N : Nat) : List (ReachDepth.Cell N) := by
  classical
  exact (ReachDepth.vertices N).filter (fun c => decide (profileRep c.1 = c.1))

def stepCandidates (N : Nat) : List (Fin N × Nat × Fin N) :=
  (List.ofFn (fun a : Fin N => a)).flatMap fun a =>
    (List.range 19).flatMap fun letter =>
      (List.ofFn (fun p : Fin N => p)).map fun p => (a, (letter, p))

noncomputable def defectCut {N : Nat} (reference : DFA N)
    (referenceRc : Nat → Fin N → Fin N → Prop) : List (ReachDepth.Cell N) := by
  classical
  exact (rcCandidates N).filter (fun c =>
    decide (referenceRc c.1 c.2.1 c.2.2 ∧ ¬ Reach reference c.1 c.2.1 c.2.2))

noncomputable def falseRcKeys {N : Nat}
    (referenceRc : Nat → Fin N → Fin N → Prop) : List (ReachDepth.Cell N) := by
  classical
  exact (rcCandidates N).filter (fun c => decide (¬ referenceRc c.1 c.2.1 c.2.2))

noncomputable def falseStepKeys {N : Nat} (reference : DFA N) :
    List (Fin N × Nat × Fin N) := by
  classical
  exact (stepCandidates N).filter (fun d =>
    decide (¬ reference.step d.1 d.2.1 = d.2.2))

private theorem mem_rcCandidates {N : Nat} (c : ReachDepth.Cell N) :
    c ∈ rcCandidates N ↔ c.1 < 45 ∧ profileRep c.1 = c.1 := by
  classical
  have hvertices : c ∈ ReachDepth.vertices N ↔ c.1 < 45 := by
    constructor
    · intro h
      simp only [ReachDepth.vertices, List.mem_flatMap, List.mem_map] at h
      obtain ⟨i, hi, ab, _hab, he⟩ := h
      have hfirst : i = c.1 := congrArg Prod.fst he
      simpa only [hfirst] using List.mem_range.mp hi
    · exact separatorAcceptedMemVertices c
  simp only [rcCandidates, List.mem_filter, decide_eq_true_eq, hvertices]

private theorem canonical_mem_rcCandidates {N : Nat} (i : Nat) (hi : i < 45)
    (a b : Fin N) : (profileRep i, (a, b)) ∈ rcCandidates N := by
  apply (mem_rcCandidates _).2
  exact ⟨IncomingProfile.Quotient.Table.rep_retraction.bounded i hi,
    IncomingProfile.Quotient.Table.rep_retraction.idempotent i hi⟩

private theorem mem_stepCandidates {N : Nat} (d : Fin N × Nat × Fin N) :
    d ∈ stepCandidates N ↔ d.2.1 < 19 := by
  rcases d with ⟨a, letter, p⟩
  constructor
  · intro h
    simp only [stepCandidates, List.mem_flatMap, List.mem_map] at h
    obtain ⟨a', _ha, letter', hl, p', _hp, he⟩ := h
    have hletter : letter' = letter := congrArg (fun d => d.2.1) he
    simpa only [hletter] using List.mem_range.mp hl
  · intro hl
    apply List.mem_flatMap.mpr
    refine ⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨letter, List.mem_range.mpr hl, ?_⟩
    exact List.mem_map.mpr ⟨p, List.mem_ofFn.mpr ⟨p, rfl⟩, rfl⟩

private theorem mem_defectCut {N : Nat} (reference : DFA N)
    (referenceRc : Nat → Fin N → Fin N → Prop) (c : ReachDepth.Cell N) :
    c ∈ defectCut reference referenceRc ↔
      c ∈ rcCandidates N ∧ referenceRc c.1 c.2.1 c.2.2 ∧
        ¬ Reach reference c.1 c.2.1 c.2.2 := by
  classical
  simp only [defectCut, List.mem_filter, decide_eq_true_eq]

private theorem mem_falseRcKeys {N : Nat}
    (referenceRc : Nat → Fin N → Fin N → Prop) (c : ReachDepth.Cell N) :
    c ∈ falseRcKeys referenceRc ↔
      c ∈ rcCandidates N ∧ ¬ referenceRc c.1 c.2.1 c.2.2 := by
  classical
  simp only [falseRcKeys, List.mem_filter, decide_eq_true_eq]

private theorem mem_falseStepKeys {N : Nat} (reference : DFA N)
    (d : Fin N × Nat × Fin N) :
    d ∈ falseStepKeys reference ↔
      d ∈ stepCandidates N ∧ ¬ reference.step d.1 d.2.1 = d.2.2 := by
  classical
  simp only [falseStepKeys, List.mem_filter, decide_eq_true_eq]

/-- Every possible entering native edge contains a selected positive atom. -/
theorem separator_covers_native_edges {N : Nat} (reference : DFA N)
    (referenceRc : Nat → Fin N → Fin N → Prop) :
    ∀ c, c ∈ defectCut reference referenceRc → profileRep c.1 = c.1 →
    ∀ i, i < 45 → ∀ letter, letter < 19 →
    ∀ out, (c.1, out) ∈ stepRows i letter →
    ∀ a b : Fin N, (profileRep i, (a, b)) ∉ defectCut reference referenceRc →
      (profileRep i, (a, b)) ∈ falseRcKeys referenceRc ∨
      (a, (letter, c.2.1)) ∈ falseStepKeys reference ∨
      (b, (out, c.2.2)) ∈ falseStepKeys reference := by
  classical
  intro c hc hfixed i hi letter hl out hrow a b houtside
  have hpreviousCarrier := canonical_mem_rcCandidates i hi a b
  by_cases hprevious : referenceRc (profileRep i) a b
  · have hpreviousReach : Reach reference (profileRep i) a b := by
      apply Classical.byContradiction
      intro hnot
      exact houtside ((mem_defectCut reference referenceRc _).2
        ⟨hpreviousCarrier, hprevious, hnot⟩)
    by_cases hin : reference.step a letter = c.2.1
    · by_cases hout : reference.step b out = c.2.2
      · have hreach : Reach reference c.1 c.2.1 c.2.2 :=
          (reach_unfold reference c.1 c.2.1 c.2.2).2
            (Or.inr ⟨hfixed, i, hi, letter, hl, out, hrow, a, b,
              hpreviousReach, hin, hout⟩)
        exact False.elim (((mem_defectCut reference referenceRc c).1 hc).2.2 hreach)
      · apply Or.inr
        apply Or.inr
        apply (mem_falseStepKeys reference _).2
        exact ⟨(mem_stepCandidates _).2
          (separatorAcceptedOutputLt i letter hi hl (c.1, out) hrow), hout⟩
    · apply Or.inr
      apply Or.inl
      exact (mem_falseStepKeys reference _).2 ⟨(mem_stepCandidates _).2 hl, hin⟩
  · exact Or.inl ((mem_falseRcKeys referenceRc _).2 ⟨hpreviousCarrier, hprevious⟩)

/-- Canonical Rc keys and native-alphabet transition keys only.
This is a key-domain statement, not a DIMACS allocation certificate. -/
theorem separator_key_domains {N : Nat} (reference : DFA N)
    (referenceRc : Nat → Fin N → Fin N → Prop) :
    (∀ c, c ∈ falseRcKeys referenceRc →
      c.1 < 45 ∧ profileRep c.1 = c.1) ∧
    (∀ d, d ∈ falseStepKeys reference → d.2.1 < 19) := by
  constructor
  · intro c hc
    exact (mem_rcCandidates c).1 ((mem_falseRcKeys referenceRc c).1 hc).1
  · intro d hd
    exact (mem_stepCandidates d).1 ((mem_falseStepKeys reference d).1 hd).1

/-- One finite clause is valid for every supported witness of the original DFA type.
Reference Rc needs neither CutSupport nor forward rows. -/
theorem separator_valid_for_native_DFA {N : Nat} (reference : DFA N)
    (referenceRc : Nat → Fin N → Fin N → Prop)
    (pivot : ReachDepth.Cell N) (hpivot : pivot ∈ rcCandidates N)
    (htrue : referenceRc pivot.1 pivot.2.1 pivot.2.2)
    (hunreachable : ¬ Reach reference pivot.1 pivot.2.1 pivot.2.2)
    (M : DFA N) (rc : Nat → Fin N → Fin N → Prop)
    (hcuts : CutSupport M rc) :
    ¬ rc pivot.1 pivot.2.1 pivot.2.2 ∨
      (∃ c, c ∈ falseRcKeys referenceRc ∧ rc c.1 c.2.1 c.2.2) ∨
      (∃ d, d ∈ falseStepKeys reference ∧ M.step d.1 d.2.1 = d.2.2) := by
  have hstart : M.start = reference.start := rfl
  have hseed : ∀ c, c ∈ defectCut reference referenceRc →
      ¬ Seed M c.1 c.2.1 c.2.2 := by
    intro c hc hs
    have hsRef : Seed reference c.1 c.2.1 c.2.2 :=
      ⟨hs.1, hs.2.1.trans hstart, hs.2.2.trans hstart⟩
    exact ((mem_defectCut reference referenceRc c).1 hc).2.2
      ((reach_unfold reference c.1 c.2.1 c.2.2).2 (Or.inl hsRef))
  exact finite_cut_cover_clause M rc hcuts
    (defectCut reference referenceRc) (falseRcKeys referenceRc)
    (falseStepKeys reference) hseed
    (separator_covers_native_edges reference referenceRc) pivot
    ((mem_defectCut reference referenceRc pivot).2 ⟨hpivot, htrue, hunreachable⟩)

/-- All selected positive atoms and the negative pivot atom are false. -/
theorem separator_falsified_by_reference {N : Nat} (reference : DFA N)
    (referenceRc : Nat → Fin N → Fin N → Prop)
    (pivot : ReachDepth.Cell N)
    (htrue : referenceRc pivot.1 pivot.2.1 pivot.2.2) :
    ¬ (¬ referenceRc pivot.1 pivot.2.1 pivot.2.2 ∨
      (∃ c, c ∈ falseRcKeys referenceRc ∧ referenceRc c.1 c.2.1 c.2.2) ∨
      (∃ d, d ∈ falseStepKeys reference ∧ reference.step d.1 d.2.1 = d.2.2)) := by
  intro h
  rcases h with hp | ⟨c, hc, hrc⟩ | ⟨d, hd, hstep⟩
  · exact hp htrue
  · exact ((mem_falseRcKeys referenceRc c).1 hc).2 hrc
  · exact ((mem_falseStepKeys reference d).1 hd).2 hstep

#print axioms separator_covers_native_edges
#print axioms separator_key_domains
#print axioms separator_valid_for_native_DFA
#print axioms separator_falsified_by_reference
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator
