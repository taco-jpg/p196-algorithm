import P196.NeutralNineCap.EightBulkResidualRootClassification
import P196.NeutralNineCap.EightBulkFixedPeriodWidth
import P196.NeutralNineCap.EightBulkCutPeriod

/-! An exact global reduction for the original returning-cap question.
Root classification keeps the same returned family. The separate accepted
fixed-period deletion theorem may then choose a different, smaller family
at that same period; the root classification is applied anew to that family.

The remaining condition is universal in the temporal multiplier m.
The bound76000^(2736*m) is not a width bound uniform in m. No finite
verification, cap construction, or implication from an actual196 orbit
to this returning-cap model is asserted.
-/
namespace NeutralNineCap.EightBulkGlobalResidualCondition
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkResidualRootClassification

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- This is the precise remaining all-period exclusion condition.
Every row and every complete physical edge, including closure, remains
in ReturningRightCaps. The seven root cases alone do not imply a return. -/
def ResidualExclusion : Prop :=
  ∀ (m : Nat) (S : Nat → List Nat), 0<m →
    4≤(S 0).length →
    (S 0).length≤76000^(2736*m) →
    (S 0).headD 0=0 →
    ResidualRoot (word 0++S 0) →
    ¬ EightBulkMass.ReturningRightCaps (2736*m) S

/-- Existential version of the exact bounded residual condition.
Its negation is equivalent to ResidualExclusion, not assumed here. -/
def BoundedResidualReturn : Prop :=
  ∃ (m : Nat) (S : Nat → List Nat), 0<m ∧
    EightBulkMass.ReturningRightCaps (2736*m) S ∧
    4≤(S 0).length ∧ (S 0).length≤76000^(2736*m) ∧
    (S 0).headD 0=0 ∧ ResidualRoot (word 0++S 0)

/-- Any original return reduces to a bounded residual return at the same
physical period. No shorter time period or changed physical frame is used. -/
theorem returning_reduces_to_bounded_residual
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    ∃ (m : Nat) (S : Nat → List Nat), k=9*m ∧ 0<m ∧
      EightBulkMass.ReturningRightCaps (2736*m) S ∧
      4≤(S 0).length ∧ (S 0).length≤76000^(2736*m) ∧
      (S 0).headD 0=0 ∧ ResidualRoot (word 0++S 0) := by
  obtain ⟨m,hkm⟩ := EightBulkPeriod.returning_right_caps_laps_divisible9 k R h
  have hm : 0<m := by omega
  have hperiod : 304*k=2736*m := by omega
  obtain ⟨S,hS,hwidth⟩ := EightBulkFixedPeriodWidth.bounded_return_same_period
    (304*k) R (by omega) h
  obtain ⟨hmin,hhead,hroot⟩ := returning_root_classification k S hk hS
  refine ⟨m,S,hkm,hm,?_,hmin,?_,hhead,hroot⟩
  · simpa only [hperiod] using hS
  · simpa only [hperiod] using hwidth

/-- The original positive whole-clock existence question is equivalent
to the explicitly bounded residual existence question. This equivalence
does not decide either side. -/
theorem positive_return_iff_bounded_residual :
    (∃ (k : Nat) (R : Nat → List Nat), 0<k ∧
      EightBulkMass.ReturningRightCaps (304*k) R) ↔
      BoundedResidualReturn := by
  constructor
  · rintro ⟨k,R,hk,h⟩
    obtain ⟨m,S,_hkm,hm,hS,hmin,hwidth,hhead,hroot⟩ :=
      returning_reduces_to_bounded_residual k R hk h
    exact ⟨m,S,hm,hS,hmin,hwidth,hhead,hroot⟩
  · rintro ⟨m,S,hm,hS,_hmin,_hwidth,_hhead,_hroot⟩
    refine ⟨9*m,S,by omega,?_⟩
    have he : 304*(9*m)=2736*m := by omega
    simpa only [he] using hS

private theorem cut_zero_of_return
    (k : Nat) (R : Nat → List Nat)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    EightBulkCuts.ReturningRightCapsAt (304*k) 0 R := by
  intro t ht
  have hs := h t ht
  simpa only [EightBulkCuts.right_frame_time,EightBulkCuts.wordAt_time,
    EightBulkCuts.cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,
    existingEightTailWordNext] using hs

/-- Complete arbitrary-width, all-spatial-cut exclusion is equivalent to
the one remaining bounded residual condition. All periods m>0 remain
quantified; no finite collection of period checks proves this statement. -/
theorem all_cuts_exclusion_iff_residual_exclusion :
    (∀ (k r : Nat) (R : Nat → List Nat), 0<k →
      ¬ EightBulkCuts.ReturningRightCapsAt (304*k) r R) ↔
      ResidualExclusion := by
  constructor
  · intro hAll m S hm _hmin _hwidth _hhead _hroot hS
    have he : 304*(9*m)=2736*m := by omega
    have hbase : EightBulkMass.ReturningRightCaps (304*(9*m)) S := by
      simpa only [he] using hS
    exact hAll (9*m) 0 S (by omega) (cut_zero_of_return (9*m) S hbase)
  · intro hResid k r R hk h
    have hbase := EightBulkCutPeriod.returning_right_caps_multiple_to_zero
      k r R hk h
    obtain ⟨m,S,_hkm,hm,hS,hmin,hwidth,hhead,hroot⟩ :=
      returning_reduces_to_bounded_residual k
        (EightBulkCuts.backShiftCaps (304*k) r R) hk hbase
    exact hResid m S hm hmin hwidth hhead hroot hS

#print axioms returning_reduces_to_bounded_residual
#print axioms positive_return_iff_bounded_residual
#print axioms all_cuts_exclusion_iff_residual_exclusion
end NeutralNineCap.EightBulkGlobalResidualCondition
