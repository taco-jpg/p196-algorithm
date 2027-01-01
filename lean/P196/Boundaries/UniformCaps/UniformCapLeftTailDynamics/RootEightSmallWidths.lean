import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightFourthZero
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.OpeningHeads

/-! The root-third-eight boundary uses existing actual charge and head
theorems. No missing fourth cell is inserted into a physical window.
This source is pending compilation and official replay. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge Agent2Exterior

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem eight_width_three_rejected (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hroot : Q 0=[8,6,2]) : False := by
  have hc := returning_left_all_phase_charge_automatic 0 Q h (⟨0,by decide⟩ : Fin 228)
  rw [hroot] at hc
  change alternatingSum [8,6,2]%11=leftPhaseResidue 3 0 0 at hc
  have hbad : ¬ (alternatingSum [8,6,2]%11=leftPhaseResidue 3 0 0) := by
    decide +kernel
  exact hbad hc

/-- Every actual root ending [8,6,2] has width at least five, an actual
fourth coefficient zero, and the same next-row suffix [8,14,8]. -/
theorem returning_left_root_eight_shape (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (P0 : List Nat)
    (hroot : Q 0=P0++[8,6,2]) :
    5≤(Q 0).length ∧
      ∃ P R, P≠[] ∧ Q 0=P++[0,8,6,2] ∧ Q 1=R++[8,14,8] := by
  have hP0ne : P0≠[] := by
    intro he
    exact eight_width_three_rejected Q h
      (by simpa only [he,List.nil_append] using hroot)
  have hP0len : 1≤P0.length := by
    cases he : P0 with
    | nil => exact False.elim (hP0ne he)
    | cons a A => simp
  have hw4 : 4≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨_,P,R,hQ0,hQ1⟩ := returning_left_root_eight_fourth_zero Q h hw4 P0 hroot
  have hPne : P≠[] := by
    intro he
    have hhead : Q 0=0::[8,6,2] := by
      simpa only [he,List.nil_append] using hQ0
    have hh := UniformCapOpeningHeads.returning_left_root_head
      0 Q h (⟨0,by decide⟩ : Fin 3) 0 [8,6,2] hhead
    omega
  have hPlen : 1≤P.length := by
    cases he : P with
    | nil => exact False.elim (hPne he)
    | cons a A => simp
  have hw5 : 5≤(Q 0).length := by
    rw [hQ0]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  exact ⟨hw5,P,R,hPne,hQ0,hQ1⟩

theorem checked_left_root_eight_shape (rows : List (List Nat))
    (h : leftRowsB 0 rows=true) (P0 : List Nat)
    (hroot : rowFn rows 0=P0++[8,6,2]) :
    5≤(rowFn rows 0).length ∧
      ∃ P R, P≠[] ∧ rowFn rows 0=P++[0,8,6,2] ∧ rowFn rows 1=R++[8,14,8] := by
  exact returning_left_root_eight_shape (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

#print axioms returning_left_root_eight_shape
#print axioms checked_left_root_eight_shape
end UniformCapLeftTailDynamics
