import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCutSeparator

/-! Compact negative-transition separators for the original native DFA.
The earlier separator allows arbitrary reference Rc. Choosing the constantly
true relation eliminates every positive Rc escape. A mismatching positive
transition is then represented by the negative reference transition in the
same total deterministic row. No numeric allocation or execution is asserted. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- One negative Rc pivot and one negative reference-transition literal per
native DFA column. The two finite indices are exactly Fin N and Fin 19. -/
def Clause {N : Nat} (reference : DFA N) (pivot : ReachDepth.Cell N)
    (M : DFA N) (rc : Nat → Fin N → Fin N → Prop) : Prop :=
  ¬ rc pivot.1 pivot.2.1 pivot.2.2 ∨
    ∃ a : Fin N, ∃ letter : Fin 19,
      M.step a letter.val ≠ reference.step a letter.val

/-- If the pivot is unreachable in the reference DFA, every supported witness
satisfies the compact negative-transition clause. No reference Rc assignment
is required, and no positive Rc escape remains. -/
theorem valid_for_native_DFA {N : Nat} (reference : DFA N)
    (pivot : ReachDepth.Cell N) (hpivot : pivot ∈ rcCandidates N)
    (hunreachable : ¬ Reach reference pivot.1 pivot.2.1 pivot.2.2)
    (M : DFA N) (rc : Nat → Fin N → Fin N → Prop)
    (hcuts : CutSupport M rc) : Clause reference pivot M rc := by
  classical
  rcases separator_valid_for_native_DFA reference (fun _ _ _ => True)
      pivot hpivot True.intro hunreachable M rc hcuts with
      hnegative | ⟨c, hc, _hrc⟩ | ⟨d, hd, hstep⟩
  · exact Or.inl hnegative
  · have hfiltered :
        c ∈ (rcCandidates N).filter (fun _ => decide (¬ True)) := hc
    have hfalse : ¬ True := of_decide_eq_true (List.mem_filter.mp hfiltered).2
    exact False.elim (hfalse True.intro)
  · have hfiltered : d ∈ (stepCandidates N).filter
        (fun d => decide (¬ reference.step d.1 d.2.1 = d.2.2)) := hd
    have hfalse : ¬ reference.step d.1 d.2.1 = d.2.2 :=
      of_decide_eq_true (List.mem_filter.mp hfiltered).2
    have hletter : d.2.1 < 19 :=
      (separator_key_domains reference (fun _ _ _ => True)).2 d hd
    apply Or.inr
    refine ⟨d.1, ⟨d.2.1, hletter⟩, ?_⟩
    intro hequal
    exact hfalse (hequal.symm.trans hstep)

/-- The same reference transition table cannot satisfy the clause while
keeping the selected pivot true. Arbitrary changes to other Rc cells do not
provide an escape from this clause. -/
theorem falsified_by_reference {N : Nat} (reference : DFA N)
    (pivot : ReachDepth.Cell N) (referenceRc : Nat → Fin N → Fin N → Prop)
    (htrue : referenceRc pivot.1 pivot.2.1 pivot.2.2) :
    ¬ Clause reference pivot reference referenceRc := by
  intro hclause
  rcases hclause with hnegative | ⟨a, letter, hdifferent⟩
  · exact hnegative htrue
  · exact hdifferent rfl

#print axioms valid_for_native_DFA
#print axioms falsified_by_reference
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact
