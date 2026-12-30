import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowCaps
import P196.Boundaries.Scalar240.SavedCandidates.SavedFiveSpecial52
import P196.Boundaries.Scalar240.WidthBounds.WidthFour

/-!
The phase53 projection [12,18] has a unique predecessor in the existing
phase52 three-prefix table, with inward carry1. This is a76-valuation
inverse check over the already retained38 rows, not a new five-cell census.

The physical consumer reuses the separately supplied phase52 exclusion.
SOURCE-ONLY DRAFT: compilation, official replay and axiom audit pending.
-/
namespace W20ScalarT240.PrefixWindow45.SavedFivePhase53
open W20ScalarT240.ExceptionalPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Existing38 phase52 triples, each with the two possible inward carries. -/
private def predecessor53Check : Bool :=
  domain52.all fun Q =>
    (List.range 2).all fun c =>
      let Z := observedNext 52 Q c
      decide (partialEdgeB 52 Q Z c = true → Z = [12,18] →
        Q = [13,8,9] ∧ c = 1)

private theorem predecessor53_checked : predecessor53Check = true := by
  decide +kernel

/-- The same accepted edge determines both the predecessor and its inlet. -/
theorem phase52_bad53_predecessor (Q : List Nat) (c : Nat)
    (hQ : Q ∈ domain52)
    (h : partialEdgeB 52 Q [12,18] c = true) :
    Q = [13,8,9] ∧ c = 1 := by
  have hh := h
  simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq] at hh
  have hc : c ≤ 1 := hh.1.1.2
  have hout : observedNext 52 Q c = [12,18] := by
    have ho := hh.2
    unfold observedNext
    have ha : advance 52 = 1 := by decide
    simp only [if_pos ha, Bool.and_eq_true, decide_eq_true_eq] at ho ⊢
    exact ho.2
  have hall := predecessor53_checked
  unfold predecessor53Check at hall
  have hrow := List.all_eq_true.mp hall Q hQ
  have hbit := List.all_eq_true.mp hrow c (List.mem_range.mpr (by omega))
  have himp : partialEdgeB 52 Q (observedNext 52 Q c) c = true →
      observedNext 52 Q c = [12,18] → Q = [13,8,9] ∧ c = 1 :=
    of_decide_eq_true hbit
  rw [hout] at himp
  exact himp h rfl

/-- Exact actual-prefix transfer. The omitted suffix carry stays at time b+52. -/
theorem caps_phase53_bad_excluded_of_phase52
    (width : Nat) (rows : List (List Nat))
    (hw : 4 ≤ width) (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (h52 : (rows.getD (b+52) []).take 3 ≠ [13,8,9]) :
    (rows.getD (b+53) []).take 2 ≠ [12,18] := by
  have profile := caps_offset_profile width rows hw hc b hb
  intro hbad
  have he := caps_window_partial_edge width rows hc b hb 52 (by decide)
    3 (by decide) (by omega)
  change partialEdgeB 52 ((rows.getD (b+52) []).take 3)
    ((rows.getD (b+53) []).take 2)
    (norm ((rows.getD (b+52) []).drop 3).reverse (scalarCarry (b+52))).2 = true
    at he
  rw [hbad] at he
  have hprevious := phase52_bad53_predecessor _ _ profile.phase52 he
  exact h52 hprevious.1

/-- Composition with the independently owned phase52 special-triple cut. -/
theorem caps_phase53_bad_excluded (width : Nat) (rows : List (List Nat))
    (hw : 4 ≤ width) (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+53) []).take 2 ≠ [12,18] :=
  caps_phase53_bad_excluded_of_phase52 width rows hw hc b hb
    (W20ScalarT240.PrefixWindow45.SavedFiveSpecial52.caps_phase52_special_excluded
      width rows hw hc b hb)

/-- The checked existing width bound removes any extra width premise. -/
theorem caps_phase53_bad_excluded_of_caps (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+53) []).take 2 ≠ [12,18] :=
  caps_phase53_bad_excluded width rows (caps_width_four width rows hc) hc b hb

#print axioms phase52_bad53_predecessor
#print axioms caps_phase53_bad_excluded_of_phase52
#print axioms caps_phase53_bad_excluded
#print axioms caps_phase53_bad_excluded_of_caps

end W20ScalarT240.PrefixWindow45.SavedFivePhase53
