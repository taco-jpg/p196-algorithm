import P196.NeutralNineCap.EightBulkOneCellPeel

/-! Conditional finite-width descent for the actual eight-band return.
The small-width exclusion and all-row wide-cap head rigidity are explicit
premises. The checked peel, width transport and inverse cut transport are
reused. No computational graph result is imported as a theorem.
-/
namespace NeutralNineCap.EightBulkWidthDescent

open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkOneCellPeel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem cut_zero_of_base (period : Nat) (R : Nat → List Nat)
    (h : EightBulkMass.ReturningRightCaps period R) :
    ReturningRightCapsAt period 0 R := by
  intro t ht
  have hh := h t ht
  simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,
    Nat.zero_mod,Nat.add_zero,existingEightCutWordNext] using hh

/-- Small-width exclusion plus all-row head rigidity for wide complete
returns excludes every finite root width at cut zero. The same positive
period304*k is preserved at each strict width decrease. -/
theorem no_returning_at_zero_of_small_exclusion_and_head_rigidity
    (k : Nat) (hk : 0<k)
    (hsmall : ∀ R : Nat → List Nat, (R 0).length≤6 →
      ¬ ReturningRightCapsAt (304*k) 0 R)
    (hhead : ∀ R : Nat → List Nat,
      ReturningRightCapsAt (304*k) 0 R → 7≤(R 0).length →
      ∀ t, t<304*k → (R t).headD 0=(wordAt 0 t).headD 0)
    (R : Nat → List Nat) :
    ¬ ReturningRightCapsAt (304*k) 0 R := by
  have main : ∀ n, ∀ S : Nat → List Nat, (S 0).length=n →
      ¬ ReturningRightCapsAt (304*k) 0 S := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro S hs hS
      by_cases hle : (S 0).length≤6
      · exact hsmall S hle hS
      · have hwide : 7≤(S 0).length := by omega
        let Q : Nat → List Nat := fun t => (S t).tail
        have hprefix : ∀ t, t<304*k →
            S t=(wordAt 0 t).headD 0::Q t := by
          intro t ht
          have hw := returning_right_caps_width (304*k) 0 S hS t ht
          have hpos : 0<(S t).length := by omega
          have he := hhead S hS hwide t ht
          cases hr : S t with
          | nil =>
              simp only [hr,List.length_nil] at hpos
              omega
          | cons a xs =>
              simp only [hr,List.headD_cons] at he
              simp only [Q,hr,List.tail_cons,he]
        obtain ⟨hzero,hdrop⟩ :=
          returning_to_zero_peel_one_with_width k 0 S Q hk hS hprefix
        let Z := backShiftCaps (304*k) (0+1) Q
        have hZ : ReturningRightCapsAt (304*k) 0 Z :=
          cut_zero_of_base (304*k) Z hzero
        have hless : (Z 0).length<n := by
          dsimp only [Z]
          omega
        exact ih (Z 0).length hless Z rfl hZ
  exact main (R 0).length R rfl

/-- The same two cut-zero hypotheses exclude complete returns at every
spatial cut. Only the accepted whole-period cut reindexing is used. -/
theorem no_returning_all_cuts_of_small_exclusion_and_head_rigidity
    (k : Nat) (hk : 0<k)
    (hsmall : ∀ R : Nat → List Nat, (R 0).length≤6 →
      ¬ ReturningRightCapsAt (304*k) 0 R)
    (hhead : ∀ R : Nat → List Nat,
      ReturningRightCapsAt (304*k) 0 R → 7≤(R 0).length →
      ∀ t, t<304*k → (R t).headD 0=(wordAt 0 t).headD 0)
    (r : Nat) (R : Nat → List Nat) :
    ¬ ReturningRightCapsAt (304*k) r R := by
  intro h
  let S := backShiftCaps (304*k) r R
  have hS : ReturningRightCapsAt (304*k) 0 S :=
    cut_zero_of_base (304*k) S
      (EightBulkCutPeriod.returning_right_caps_multiple_to_zero k r R hk h)
  exact no_returning_at_zero_of_small_exclusion_and_head_rigidity
    k hk hsmall hhead S hS

#print axioms no_returning_at_zero_of_small_exclusion_and_head_rigidity
#print axioms no_returning_all_cuts_of_small_exclusion_and_head_rigidity

end NeutralNineCap.EightBulkWidthDescent
