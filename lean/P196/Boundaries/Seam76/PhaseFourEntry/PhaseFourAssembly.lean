import P196.Boundaries.Seam76.PhaseFourEntry.PhaseFourSupply

namespace N76FlexibleCaps.PhaseFourEntry
open Agent120.Neutral MovingWall N76CycleLift N76Construction
open N76FlexibleCaps.TerminalFiveEntry
set_option Elab.async false

/-- Three original checks on the same complete junction words, with no
independent actual-carry premise. -/
theorem three_original_entries (q r s : Nat) (P : List Nat) (hq : q≤1)
    (hr : r≤1) (hs : s≤1) (hP : ∀ x ∈ P,x≤18) :
    let V := fourthMiddle q r P
    mwedgeOK 10 (localEdge 4 (fourthSource q r s P)
      (flexiblePredecessor q (resetCoreWith (7+r) V)))=true ∧
    mwedgeOK 10 (localEdge 5 (flexiblePredecessor q (resetCoreWith (7+r) V))
      (flexibleSource (2*q+1) (mixedOne (resetCoreWith (7+r) V))))=true ∧
    mwedgeOK 10 (localEdge 6 (flexibleSource (2*q+1) (mixedOne (resetCoreWith (7+r) V)))
      (incomingTail 16 5 (((10+2*q) :: attainedWord q (7+r) V) ++ [10,4])))=true := by
  have hV := (fourth_middle_summary q r P hq hr hP).2
  obtain ⟨h5,h6⟩ := two_flexible_original_entries q (7+r) (fourthMiddle q r P)
    (by omega) (by omega) hV
  exact ⟨phase4_flexible_supply q r s P hq hr hs hP,h5,h6⟩

theorem four_entry_words_width18 (q r s : Nat) (P : List Nat) (hq : q≤1)
    (hr : r≤1) (hs : s≤1) (hP : ∀ x ∈ P,x≤18) (hlen : P.length=6) :
    let V := fourthMiddle q r P
    (fourthSource q r s P).length=18 ∧
    (flexiblePredecessor q (resetCoreWith (7+r) V)).length=18 ∧
    (flexibleSource (2*q+1) (mixedOne (resetCoreWith (7+r) V))).length=18 ∧
    (incomingTail 16 5 (((10+2*q) :: attainedWord q (7+r) V) ++ [10,4])).length=18 := by
  obtain ⟨hVl,hV⟩ := fourth_middle_summary q r P hq hr hP
  have h0 : (fourthSource q r s P).length=18 := by simp [fourthSource,hlen]
  exact ⟨h0,flexible_entry_width18 q (7+r) (fourthMiddle q r P)
    (by omega) (by omega) hV (by omega)⟩

#print axioms three_original_entries
#print axioms four_entry_words_width18
end N76FlexibleCaps.PhaseFourEntry
