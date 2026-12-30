import P196.Boundaries.Seam76.PhaseFourEntry.LeftReset
namespace N76FlexibleCaps.PhaseFourEntry
open Agent120.Neutral MovingWall N76CycleLift N76Construction
open N76FlexibleCaps.TerminalFiveEntry
set_option Elab.async false

/-! Reuse the already proved inner_one_two_tail transform. The new left
source and reset provide its actual hypotheses without copying its proof. -/
def leftEntryWord (V : List Nat) : List Nat := inner (mixedOne (leftResetCore V))

theorem left_entry_ports (V : List Nat) (hV : ∀ x ∈ V,x≤18) :
    (leftEntryWord V).length=V.length+5 ∧ (∀ x ∈ leftEntryWord V,x≤18) ∧
    (norm 10 (10 :: leftEntryWord V) 1).2=0 ∧
    ∃ B, (∀ x ∈ B,x≤18) ∧ leftEntryWord V=B ++ [3,9] := by
  obtain ⟨hR,hlo,hhi,hTlen,D,hD,hT⟩ := left_reset_summary V hV
  obtain ⟨B,hB,hform⟩ := inner_one_two_tail D hD
  have hU : leftEntryWord V=B ++ [3,9] := by rw [leftEntryWord,hT,hform]
  have hbound := (inner_summary (mixedOne (leftResetCore V)) (mixed_one_summary _).2).2
  refine ⟨?_,hbound,?_,B,hB,hU⟩
  · have hlen := (inner_summary (mixedOne (leftResetCore V)) (mixed_one_summary _).2).1
    change (inner (mixedOne (leftResetCore V))).length=V.length+5
    omega
  · rw [hU]
    have hc := norm_carry_le_one 10 (by decide) B 1 hB (by decide)
    have hd : (3+(norm 10 B 1).2)/10=0 := by omega
    simp [norm,norm_append,hd]

theorem two_left_original_entries (V : List Nat) (hV : ∀ x ∈ V,x≤18) :
    mwedgeOK 10 (localEdge 5 (leftPredecessor (leftResetCore V))
      (lowNineSource (mixedOne (leftResetCore V))))=true ∧
    mwedgeOK 10 (localEdge 6 (lowNineSource (mixedOne (leftResetCore V)))
      (incomingTail 16 5 ((10 :: leftEntryWord V) ++ [10,4])))=true :=
  ⟨phase5_left_reset_entry V hV,phase6_low_nine_entry _ (mixed_one_summary _).2⟩

theorem left_entry_width18 (V : List Nat) (hV : ∀ x ∈ V,x≤18) (hlen : V.length=7) :
    (leftPredecessor (leftResetCore V)).length=18 ∧
    (lowNineSource (mixedOne (leftResetCore V))).length=18 ∧
    (incomingTail 16 5 ((10 :: leftEntryWord V) ++ [10,4])).length=18 := by
  have h0 : (leftPredecessor (leftResetCore V)).length=18 := by
    simp [leftPredecessor,leftResetCore,hlen]
  obtain ⟨h5,h6⟩ := two_left_original_entries V hV
  have h1 := (accepted_width_eq 5 (by decide) _ _ h5).trans h0
  have h2 := (accepted_width_eq 6 (by decide) _ _ h6).trans h1
  exact ⟨h0,h1,h2⟩

#print axioms left_entry_ports
#print axioms two_left_original_entries
#print axioms left_entry_width18
end N76FlexibleCaps.PhaseFourEntry
