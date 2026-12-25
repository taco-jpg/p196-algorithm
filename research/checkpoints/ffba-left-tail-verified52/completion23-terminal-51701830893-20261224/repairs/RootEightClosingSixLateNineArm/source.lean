import P196.UniformCapLeftTailDynamics.RootEightClosingSixLowNextObstruction
import P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowInletOne
import P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowPhaseFiveOne

/-! Thin composition of the complementary prefix obstructions.
Every conclusion concerns the original full returning Q; no new return,
free inlet, changed root, or truncated closing edge is introduced. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningSixthInternal OpeningThirdInternal
open OpeningSixthContinuationInternal
open ClosingSixCoupling ClosingSixFirstLow
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def ClosingSixLateNineArm (Q : Nat → List Nat) : Prop :=
  exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn=0 ∧
  exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn=1 ∧
  thirdInlet Q 5=1 ∧ tail2 (Q 5)=10 ∧
  tail2 (Q 6)=2 ∧ thirdOutlet Q 7=1 ∧
  tail1 (Q 9)=9 ∧ tail0 (Q 9)=12 ∧
  thirdOutlet Q 9=0 ∧ thirdOutlet Q 10=1 ∧
  PhaseNineOtherArithmetic.NinePair (tail2 (Q 9)) (thirdInlet Q 9)
    (thirdOutlet Q 11)

theorem returning_left_root_eight_fifth_six_twelve_late_nine_arm
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[12,6,0,8,6,2]) :
    ClosingSixLateNineArm Q := by
  have hin1 := returning_left_root_eight_fifth_six_twelve_first_inlet_zero
    Q h P0 hroot
  have hin3 := returning_left_root_eight_fifth_six_twelve_first_low_third_inlet_one
    Q h P0 hroot hin1
  have hin5 := returning_left_root_eight_fifth_six_twelve_phase5_inlet_one
    Q h P0 hroot hin1 hin3
  have hc5 : thirdInlet Q 5=1 := hin5
  let R := prefix5 (Q 1)
  let B := N152CarrySeparation.NeutralRunInverse.aligned R 1 0
  let C := phase2Prefix B
  let D := N152CarrySeparation.NeutralRunInverse.aligned C 1 1
  let k := exitCarry C 1
  let E := phase4Prefix D k
  have ht := returning_left_root_eight_fifth_six_twelve_first_low_prefix
    Q h P0 hroot hin1
  rcases ht with ⟨_,_,_,_,_,_,_,_,hprefix3,_,_,hrow4,_,hrow5,
    _,_,_,_,_,_,_,_⟩
  change prefix4 (Q 3)=C at hprefix3
  change Q 4=D++[5+k,4,14,14] at hrow4
  change Q 5=E++[9+k,9,10] at hrow5
  have hk : k=1 := by
    change exitCarry (prefix4 (Q 3)) 1=1 at hin3
    rw [hprefix3] at hin3
    exact hin3
  have hw : 5≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have h4form : Q 4=(D++[5+k])++[4,14,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow4
  have hz4 : tail1 (Q 4)=14 := by
    rw [h4form]
    exact (opening_append_tails (D++[5+k]) 4 14 14).2.2.1
  have hx4 : tail0 (Q 4)=14 := by
    rw [h4form]
    exact (opening_append_tails (D++[5+k]) 4 14 14).2.2.2
  have hw5 : tail2 (Q 5)=10 := by
    rw [hrow5,hk]
    exact (opening_append_tails E 10 9 10).2.1
  have hz5 : tail1 (Q 5)=9 := by
    rw [hrow5]
    exact (opening_append_tails E (9+k) 9 10).2.2.1
  have hx5 : tail0 (Q 5)=10 := by
    rw [hrow5]
    exact (opening_append_tails E (9+k) 9 10).2.2.2
  have late := returning_phase5_nine_ten_late_cases Q h hw 1 (by decide)
    hz4 hx4 hw5 hz5 hx5
  have hu : tail2 (Q 6)=2 := by
    have hh := late.1
    rw [hc5] at hh
    omega
  have hlast : tail0 (Q 9)=12 := late.2.1
  have hlateCases := late.2.2
  unfold PhaseFiveNineTen.LateCases at hlateCases
  have remaining : thirdOutlet Q 7=1 ∧ tail1 (Q 9)=9 ∧
      thirdOutlet Q 9=0 ∧ thirdOutlet Q 10=1 ∧
      PhaseNineOtherArithmetic.NinePair (tail2 (Q 9)) (thirdInlet Q 9)
        (thirdOutlet Q 11) := by
    rcases hlateCases with h0 | h1 | h2
    · omega
    · omega
    · exact h2.2
  exact ⟨hin1,
    returning_left_root_eight_fifth_six_twelve_first_low_third_inlet_one
      Q h P0 hroot hin1,
    hc5,hw5,hu,remaining.1,remaining.2.1,hlast,remaining.2.2.1,
    remaining.2.2.2.1,remaining.2.2.2.2⟩

theorem checked_left_root_eight_fifth_six_twelve_late_nine_arm
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[12,6,0,8,6,2]) :
    ClosingSixLateNineArm (rowFn rows) :=
  returning_left_root_eight_fifth_six_twelve_late_nine_arm (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

#print axioms returning_left_root_eight_fifth_six_twelve_late_nine_arm
#print axioms checked_left_root_eight_fifth_six_twelve_late_nine_arm
end UniformCapLeftTailDynamics
