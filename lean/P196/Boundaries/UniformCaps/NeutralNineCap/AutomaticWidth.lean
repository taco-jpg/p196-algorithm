import P196.Boundaries.UniformCaps.NeutralNineCap.Charge
import P196.Boundaries.UniformCaps.UniformCapAccounting.AutomaticWidth

/-!
Automatic width and nonemptiness for the original neutral RIGHT predicate.
The transmitted carry remains the arbitrary actual C t at every row.
No nonempty, positive-width, fixed-width or fixed-carry premise is added.
-/
namespace NeutralNineCap
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76UniformCapAccounting
open Agent2Exterior PaperMod11

set_option autoImplicit false
set_option Elab.async false

private theorem neutral_right_frame_shape (f : CapFrame) (c d v : Nat)
    (hf : Shape f) (hc : c≤1) : Shape (rightFrame f c d v) := by
  refine ⟨hc,hf.highIn,hf.lowHead0,hf.lowHead1,?_,hf.highRight,?_,?_⟩
  · rfl
  · simpa only [rightFrame,List.length_replicate] using hf.highSum
  · simpa only [rightFrame,List.length_replicate] using hf.targetSum

/-- Each actual padded edge preserves the free RIGHT width. -/
theorem returning_neutral_step_width (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (t : Nat) (ht : t<228) :
    (Q t).length=(Q ((t+1)%228)).length := by
  obtain ⟨hc,ha⟩ := h t ht
  have hf := neutral_right_frame_shape (tableFrame (t%76)) (C t) (9*C t) 9
    (table_shape (t%76) (Nat.mod_lt _ (by decide))) hc
  have hw := accepted_shape_width _ _ _ hf ha
  simp only [List.length_append,List.length_cons,List.length_nil] at hw
  exact Nat.add_left_cancel hw

/-- Constant width follows from the actual indexed edges, not an extra
choice of width. The step theorem also retains the genuine227-to0 edge. -/
theorem returning_neutral_constant_width (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) : ConstantCapWidth Q := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : t<228 := by omega
    have hw := returning_neutral_step_width C Q h t hn
    rw [Nat.mod_eq_of_lt ht] at hw
    exact hw.symm.trans (ih hn)

/-- Empty root would be the forbidden two-nine source at the actual
nonmoving even phase0. The successor is left completely arbitrary. -/
theorem returning_neutral_root_nonempty (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) : Q 0≠[] := by
  intro hzero
  obtain ⟨hc,ha⟩ := h 0 (by decide)
  have hn := no_pure_nine_right 0 (C 0) 0 (Q 1)
    (by decide) (by decide) (by decide) hc
  apply hn
  simpa [hzero] using ha

theorem returning_neutral_positive_width (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) : 0<(Q 0).length := by
  have hn := returning_neutral_root_nonempty C Q h
  have hz : (Q 0).length≠0 := by
    intro hz
    exact hn (List.length_eq_zero.mp hz)
  omega

/-- Every actual row is nonempty under ReturningNeutralRightCap alone. -/
theorem returning_neutral_rows_nonempty (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) : ∀ t, t<228 → Q t≠[] := by
  intro t ht hzero
  have hw := returning_neutral_constant_width C Q h t ht
  apply returning_neutral_root_nonempty C Q h
  apply List.length_eq_zero.mp
  simpa only [hzero,List.length_nil] using hw.symm

/-- The same actual transmitted carry is complementary to the full
reverse RIGHT exit at every original edge, with no nonempty premise. -/
theorem returning_neutral_actual_opposition (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (t : Nat) (ht : t<228) :
    C t+exitCarry (Q t).reverse (tableFrame (t%76)).highIn=1 := by
  obtain ⟨hc,ha⟩ := h t ht
  exact accepted_neutral_opposition (tableFrame (t%76)) (C t)
    (Q t) (Q ((t+1)%228))
    (table_shape (t%76) (Nat.mod_lt _ (by decide))) hc
    (returning_neutral_rows_nonempty C Q h t ht)
    (returning_neutral_rows_nonempty C Q h ((t+1)%228)
      (Nat.mod_lt _ (by decide))) ha

/-- Reuse of the accepted all-phase charge law without its former separate
width and positivity hypotheses; no new charge arithmetic is performed. -/
theorem returning_neutral_all_phase_charge_automatic
    (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (t : Fin 228) :
    alternatingSum (Q t)%11=neutralPhaseResidue (Q 0).length t :=
  returning_neutral_all_phase_charge C Q
    (returning_neutral_constant_width C Q h)
    (returning_neutral_positive_width C Q h) h t

#print axioms returning_neutral_step_width
#print axioms returning_neutral_constant_width
#print axioms returning_neutral_root_nonempty
#print axioms returning_neutral_positive_width
#print axioms returning_neutral_rows_nonempty
#print axioms returning_neutral_actual_opposition
#print axioms returning_neutral_all_phase_charge_automatic
end NeutralNineCap
