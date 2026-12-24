import P196.UniformCapLeftTailDynamics.OpeningHeads
import P196.UniformCapAccounting.AutomaticWidth

/-! Small-width boundaries for the root-third-fifteen branch. The existing
automatic charge and physical opening-head theorems are reused. No cap
census or replacement of a nonexistent inward coefficient is involved. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge Agent2Exterior

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem fifteen_width_four_charge (a : Nat)
    (ha : a=8 ∨ a=17 ∨ a=18) :
    ¬ (alternatingSum [a,15,6,2]%11=leftPhaseResidue 4 0 0) := by
  rcases ha with rfl|rfl|rfl <;> decide +kernel

private theorem fifteen_width_six_charge (a : Nat)
    (ha : a=8 ∨ a=17 ∨ a=18) :
    ¬ (alternatingSum [a,18,9,15,6,2]%11=leftPhaseResidue 6 0 0) := by
  rcases ha with rfl|rfl|rfl <;> decide +kernel

/-- The true root third15 already requires width at least five, before
any argument invokes a true fourth or fifth source coefficient. -/
theorem returning_left_root_fifteen_width_five (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (P0 : List Nat)
    (hroot : Q 0=P0++[15,6,2]) : 5≤(Q 0).length := by
  cases P0 with
  | nil =>
      have hr : Q 0=15::[6,2] := by
        simpa only [List.nil_append] using hroot
      have hh := UniformCapOpeningHeads.returning_left_root_head
        0 Q h (⟨0,by decide⟩ : Fin 3) 15 [6,2] hr
      omega
  | cons a A =>
      cases A with
      | nil =>
          have hr : Q 0=a::[15,6,2] := by
            simpa only [List.cons_append,List.nil_append] using hroot
          have hh := UniformCapOpeningHeads.returning_left_root_head
            0 Q h (⟨0,by decide⟩ : Fin 3) a [15,6,2] hr
          have hc := returning_left_all_phase_charge_automatic
            0 Q h (⟨0,by decide⟩ : Fin 228)
          rw [hr] at hc
          change alternatingSum [a,15,6,2]%11=leftPhaseResidue 4 0 0 at hc
          exact False.elim (fifteen_width_four_charge a hh hc)
      | cons b B =>
          rw [hroot]
          simp only [List.length_append,List.length_cons,List.length_nil]
          omega

/-- The adjacent changes by nine cancel exactly in alternating charge,
for every identical earlier prefix, not merely modulo eleven. -/
theorem root_fifteen_merge_same_alternating_sum (P : List Nat) :
    alternatingSum (P++[18,9,15,6,2])=
      alternatingSum (P++[18,0,6,6,2]) := by
  rw [alternatingSum_append,alternatingSum_append]
  rfl

/-- Conditional on the genuine five-cell shape, width five violates the
actual odd-width charge; width six violates charge and the allowed head. -/
theorem returning_left_root_fifteen_shape_width_seven (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (P : List Nat)
    (hroot : Q 0=P++[18,9,15,6,2]) : 7≤(Q 0).length := by
  cases P with
  | nil =>
      have hr : Q 0=[18,9,15,6,2] := by
        simpa only [List.nil_append] using hroot
      have hc := returning_left_all_phase_charge_automatic
        0 Q h (⟨0,by decide⟩ : Fin 228)
      rw [hr] at hc
      change alternatingSum [18,9,15,6,2]%11=leftPhaseResidue 5 0 0 at hc
      have hbad : ¬ (alternatingSum [18,9,15,6,2]%11=leftPhaseResidue 5 0 0) := by
        decide +kernel
      exact False.elim (hbad hc)
  | cons a A =>
      cases A with
      | nil =>
          have hr : Q 0=a::[18,9,15,6,2] := by
            simpa only [List.cons_append,List.nil_append] using hroot
          have hh := UniformCapOpeningHeads.returning_left_root_head
            0 Q h (⟨0,by decide⟩ : Fin 3) a [18,9,15,6,2] hr
          have hc := returning_left_all_phase_charge_automatic
            0 Q h (⟨0,by decide⟩ : Fin 228)
          rw [hr] at hc
          change alternatingSum [a,18,9,15,6,2]%11=leftPhaseResidue 6 0 0 at hc
          exact False.elim (fifteen_width_six_charge a hh hc)
      | cons b B =>
          rw [hroot]
          simp only [List.length_append,List.length_cons,List.length_nil]
          omega

#print axioms returning_left_root_fifteen_width_five
#print axioms root_fifteen_merge_same_alternating_sum
#print axioms returning_left_root_fifteen_shape_width_seven
end UniformCapLeftTailDynamics
