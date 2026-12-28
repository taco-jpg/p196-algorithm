import P196.NeutralNineCap.EightBulkCutPeriod
import P196.N152CarrySeparation.RenewalPrefixBarrier

/-! Width transport for the actual right cap at every spatial cut.
Only the existing original-frame shape and accepted-length theorem are
used. No constant-width premise, finite table or cap identification is
introduced. The inverse time shift reindexes the complete cap cycle.
-/
namespace NeutralNineCap.EightBulkWidth

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.FrontierZeroCycle NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Rotation preserves the length of the existing eight-cell word. -/
theorem wordAt_length (r t : Nat) : (wordAt r t).length=8 := by
  have hl : (if EightBulkRotation.phase t%2=0 then eightEven else eightOdd).length=8 := by
    split <;> rfl
  have hsmall : ¬ (8:Nat)≤1 := by decide
  simp only [wordAt,List.rotateLeft,hl,hsmall,ite_false,List.length_append,
    List.length_drop,List.length_take]
  omega

/-- The actual selected pads have the original one-cell border geometry
at every cut and time. The synthetic interface keeps its original length. -/
theorem right_frame_geometry (r t : Nat) :
    RenewalPrefixBarrier.Geometry (rightFrameAtCut r t) := by
  have hf := table_shape (t%76) (Nat.mod_lt _ (by decide))
  simp only [RenewalPrefixBarrier.Geometry,rightFrameAtCut,
    PeriodicCapGluing.rightFrame,List.length_replicate]
  exact ⟨hf.lowHead0,hf.lowHead1,hf.highSum,
    (by rw [hf.highRight]; exact hf.highSum),hf.highSum,
    (by rw [hf.highRight]; exact hf.highSum),hf.targetSum⟩

/-- Every accepted actual cut edge preserves the arbitrary tail width. -/
theorem accepted_cap_length (r t : Nat) (R Z : List Nat)
    (h : Accept (rightFrameAtCut r t)
      (wordAt r t++R) (wordAt r (t+1)++Z)) : Z.length=R.length := by
  have hw := RenewalPrefixBarrier.accepted_length (rightFrameAtCut r t)
    (wordAt r t++R) (wordAt r (t+1)++Z) (right_frame_geometry r t) h
  simp only [List.length_append,wordAt_length] at hw
  omega

/-- Constant width follows from the actual edges of the complete return.
It is a conclusion, including every row before the true closing edge. -/
theorem returning_right_caps_width (period r : Nat) (R : Nat → List Nat)
    (h : ReturningRightCapsAt period r R) :
    ∀ t, t<period → (R t).length=(R 0).length := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
      intro ht
      have hp : t<period := by omega
      have hw := accepted_cap_length r t (R t) (R ((t+1)%period)) (h t hp)
      rw [Nat.mod_eq_of_lt ht] at hw
      exact hw.trans (ih hp)

/-- Reindexing the complete cap cycle preserves the original root width.
This holds at every new index, including the transported root. -/
theorem backShiftCaps_width (period r : Nat) (R : Nat → List Nat)
    (hp : 0<period) (h : ReturningRightCapsAt period r R) (t : Nat) :
    (backShiftCaps period r R t).length=(R 0).length := by
  unfold backShiftCaps
  exact returning_right_caps_width period r R h _ (Nat.mod_lt _ hp)

/-- The existing complete all-cut transport retains the original free
width at its new root. No shorter cap period is assumed. -/
theorem returning_to_zero_with_root_width (k r : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCapsAt (304*k) r R) :
    EightBulkMass.ReturningRightCaps (304*k) (backShiftCaps (304*k) r R) ∧
    (backShiftCaps (304*k) r R 0).length=(R 0).length := by
  exact ⟨EightBulkCutPeriod.returning_right_caps_multiple_to_zero k r R hk h,
    backShiftCaps_width (304*k) r R (by omega) h 0⟩

#print axioms wordAt_length
#print axioms right_frame_geometry
#print axioms accepted_cap_length
#print axioms returning_right_caps_width
#print axioms backShiftCaps_width
#print axioms returning_to_zero_with_root_width

end NeutralNineCap.EightBulkWidth
