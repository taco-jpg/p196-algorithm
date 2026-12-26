import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCutExactness

/-! A finite positive-literal cover of an original native cut.
This is a source-only draft. Its imported CutExactness and LoopCut modules
still require their original strict compilation and official verification.

The conclusion is one negative Rc literal followed by finite positive Rc
and DFA-transition disjunctions. Each possible entering native edge must
be covered by at least one of its three existing positive atoms. No new
collector, rank, edge variable, emitter, or complete CNF equivalence is
introduced. Numeric use additionally requires exact existing-ID legality
for every listed Rc/transition key. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause

open Agent107.FoldedDFA
open NativeVendor

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A selected cell in a seed-free finite cut needs one literal from any
finite cover of all genuine entering edges. Coverage is purely structural:
for each original native row and each outside predecessor coordinate,
at least its Rc key, its input transition key, or its output transition
key must occur in the selected positive lists.

The lists may contain duplicates; soundness does not imply compactness.
The native numeric layer must separately check representative/letter/ID
domains before interpreting these lists as already allocated literals. -/
theorem finite_cut_cover_clause {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (hcuts : CutSupport M rc)
    (cut rcKeys : List (ReachDepth.Cell N))
    (stepKeys : List (Fin N × Nat × Fin N))
    (hseed : ∀ c, c ∈ cut → ¬ Seed M c.1 c.2.1 c.2.2)
    (hcover :
      ∀ c, c ∈ cut → profileRep c.1 = c.1 →
      ∀ i, i < 45 → ∀ letter, letter < 19 →
      ∀ out, (c.1, out) ∈ stepRows i letter →
      ∀ a b : Fin N, (profileRep i, (a, b)) ∉ cut →
        (profileRep i, (a, b)) ∈ rcKeys ∨
        (a, (letter, c.2.1)) ∈ stepKeys ∨
        (b, (out, c.2.2)) ∈ stepKeys)
    (pivot : ReachDepth.Cell N) (hpivot : pivot ∈ cut) :
    ¬ rc pivot.1 pivot.2.1 pivot.2.2 ∨
      (∃ c, c ∈ rcKeys ∧ rc c.1 c.2.1 c.2.2) ∨
      (∃ d, d ∈ stepKeys ∧ M.step d.1 d.2.1 = d.2.2) := by
  classical
  by_cases hp : rc pivot.1 pivot.2.1 pivot.2.2
  · have hnonempty : ∃ c, c ∈ cut ∧ rc c.1 c.2.1 c.2.2 :=
      ⟨pivot, hpivot, hp⟩
    rcases hcuts (fun c => c ∈ cut) hnonempty with hhasSeed | hincoming
    · obtain ⟨c, hc, hs⟩ := hhasSeed
      exact False.elim (hseed c hc hs)
    · rcases hincoming with ⟨c, hc, _hcurrent, hfixed,
        i, hi, letter, hl, out, hrow, a, b,
        ⟨hprevious, houtside⟩, hin, hout⟩
      rcases hcover c hc hfixed i hi letter hl out hrow a b houtside with
        hrcKey | hinKey | houtKey
      · exact Or.inr (Or.inl
          ⟨(profileRep i, (a, b)), hrcKey, hprevious⟩)
      · exact Or.inr (Or.inr
          ⟨(a, (letter, c.2.1)), hinKey, hin⟩)
      · exact Or.inr (Or.inr
          ⟨(b, (out, c.2.2)), houtKey, hout⟩)
  · exact Or.inl hp

/-- Existing d keys for one fixed native row/source pair. The first list is
the selected first-coordinate projection excluding the reference destination;
the second list is the selected vertical slice at that destination. -/
def row_transition_keys {N : Nat} (a b : Fin N) (letter out : Nat)
    (inputDests outputDests : List (Fin N)) : List (Fin N × Nat × Fin N) :=
  inputDests.map (fun p => (a, (letter, p))) ++
    outputDests.map (fun q => (b, (out, q)))

/-- A concrete rectangular cover of one fixed target fiber. No possible
target pair outside the finite cut must be enumerated to form these keys.
The native row and its two transition roles stay fixed at the call site. -/
theorem native_row_projection_covers {N : Nat}
    (cut : List (ReachDepth.Cell N)) (target : Nat)
    (a b referenceInput : Fin N) (letter out : Nat)
    (inputDests outputDests : List (Fin N))
    (hinput : ∀ c, c ∈ cut → c.1 = target →
      c.2.1 ≠ referenceInput → c.2.1 ∈ inputDests)
    (hslice : ∀ c, c ∈ cut → c.1 = target →
      c.2.1 = referenceInput → c.2.2 ∈ outputDests)
    (c : ReachDepth.Cell N) (hc : c ∈ cut) (htarget : c.1 = target) :
    (a, (letter, c.2.1)) ∈
        row_transition_keys a b letter out inputDests outputDests ∨
      (b, (out, c.2.2)) ∈
        row_transition_keys a b letter out inputDests outputDests := by
  classical
  by_cases hleft : c.2.1 = referenceInput
  · apply Or.inr
    simp only [row_transition_keys, List.mem_append, List.mem_map]
    exact Or.inr ⟨c.2.2, hslice c hc htarget hleft, rfl⟩
  · apply Or.inl
    simp only [row_transition_keys, List.mem_append, List.mem_map]
    exact Or.inl ⟨c.2.1, hinput c hc htarget hleft, rfl⟩

/-- Every selected d key is false under the reference transition pair.
The output-slice condition and the pair's exclusion from the cut justify
the output literals; no assumption about unrelated incoming edges is used. -/
theorem native_row_projection_false {N : Nat} (reference : DFA N)
    (cut : List (ReachDepth.Cell N)) (target : Nat)
    (a b referenceInput referenceOutput : Fin N) (letter out : Nat)
    (inputDests outputDests : List (Fin N))
    (hin : reference.step a letter = referenceInput)
    (hout : reference.step b out = referenceOutput)
    (houtside : (target, (referenceInput, referenceOutput)) ∉ cut)
    (hinput : ∀ p, p ∈ inputDests → p ≠ referenceInput)
    (hslice : ∀ q, q ∈ outputDests →
      (target, (referenceInput, q)) ∈ cut) :
    ∀ d, d ∈ row_transition_keys a b letter out inputDests outputDests →
      ¬ reference.step d.1 d.2.1 = d.2.2 := by
  intro d hd
  simp only [row_transition_keys, List.mem_append, List.mem_map] at hd
  rcases hd with ⟨p, hp, he⟩ | ⟨q, hq, he⟩
  · subst d
    change ¬ reference.step a letter = p
    intro h
    exact hinput p hp (h.symm.trans hin)
  · subst d
    change ¬ reference.step b out = q
    intro h
    have hqref : q = referenceOutput := h.symm.trans hout
    apply houtside
    simpa only [hqref] using hslice q hq

#print axioms finite_cut_cover_clause
#print axioms native_row_projection_covers
#print axioms native_row_projection_false

end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause
