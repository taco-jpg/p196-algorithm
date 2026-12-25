import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTenOnePins
import P196.UniformCapLeftTailDynamics.RootEightClosingSixLateNineArm

/-! Complete first-low prefix bounds leave two correlated actual arms.
All lower rows, inlets and outlets belong to the original return Q. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningSixthInternal OpeningThirdInternal
open OpeningSixthContinuationInternal ClosingSixCoupling ClosingSixFirstLow
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ClosingSixFirstLow
theorem phase4_one_last_upper (D : List Nat) (hD : bounded D) :
    (phase4Prefix D 1).getLastD 0≤16 := by
  by_cases he : D=[]
  · rw [he]
    decide
  · have hl := existingFirstLowShiftedLast D 0 0
      (5+1+exitCarry D 0) (1+exitCarry D.reverse 0) he
    change (phase4Prefix D 1).getLastD 0=
      6+exitCarry D 0+(D.getLastD 0+0)%10 at hl
    have hc : exitCarry D 0≤1 := exit_bound D 0 (by decide) hD
    have hm : (D.getLastD 0+0)%10≤9 :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    omega
end ClosingSixFirstLow

def ClosingSixThirteenFourteenArm (Q : Nat → List Nat) : Prop :=
  (tail3 (Q 5)=13 ∧ fourthInlet Q 5=1 ∧ tail3 (Q 6)=8 ∧
    tail2 (Q 7)=10 ∧ thirdInlet Q 7=0 ∧ tail3 (Q 8)=0 ∧
    tail2 (Q 9)=5 ∧ thirdInlet Q 9=1 ∧ thirdOutlet Q 11=1) ∨
  (tail3 (Q 5)=14 ∧ fourthInlet Q 5=0 ∧ tail3 (Q 6)=9 ∧
    fourthInlet Q 6=0 ∧ tail2 (Q 7)=11 ∧
    tail3 (Q 8)=2+thirdInlet Q 7 ∧ tail2 (Q 9)=7+thirdInlet Q 7 ∧
    thirdInlet Q 9=0 ∧ thirdOutlet Q 11=0)

theorem returning_left_root_eight_fifth_six_twelve_thirteen_fourteen_arm
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[12,6,0,8,6,2]) :
    ClosingSixThirteenFourteenArm Q := by
  have ha := returning_left_root_eight_fifth_six_twelve_late_nine_arm Q h P0 hroot
  rcases ha with ⟨hin1,hin3,hc5,hw5,_,ha7,_,_,_,_,hpair⟩
  let R := prefix5 (Q 1)
  let B := N152CarrySeparation.NeutralRunInverse.aligned R 1 0
  let C := phase2Prefix B
  let D := N152CarrySeparation.NeutralRunInverse.aligned C 1 1
  let k := exitCarry C 1
  let E := phase4Prefix D k
  have ht := returning_left_root_eight_fifth_six_twelve_first_low_prefix
    Q h P0 hroot hin1
  rcases ht with ⟨_,_,_,_,_,_,_,_,hprefix3,_,_,_,_,hrow5,
    hprefix5,_,_,_,_,_,hDb,_⟩
  change prefix4 (Q 3)=C at hprefix3
  change Q 5=E++[9+k,9,10] at hrow5
  change prefix3 (Q 5)=E at hprefix5
  change bounded D at hDb
  have hk : k=1 := by
    change exitCarry (prefix4 (Q 3)) 1=1 at hin3
    rw [hprefix3] at hin3
    exact hin3
  have hv5 : tail3 (Q 5)≤16 := by
    change (prefix3 (Q 5)).getLastD 0≤16
    rw [hprefix5]
    change (phase4Prefix D k).getLastD 0≤16
    rw [hk]
    exact phase4_one_last_upper D hDb
  have hw : 5≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hz5 : tail1 (Q 5)=9 := by
    rw [hrow5]
    exact (opening_append_tails E (9+k) 9 10).2.2.1
  have hx5 : tail0 (Q 5)=10 := by
    rw [hrow5]
    exact (opening_append_tails E (9+k) 9 10).2.2.2
  exact returning_phase5_ten_one_bounded_fourth_pins Q h hw hv5
    hw5 hz5 hx5 hc5 ha7 hpair

theorem checked_left_root_eight_fifth_six_twelve_thirteen_fourteen_arm
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[12,6,0,8,6,2]) :
    ClosingSixThirteenFourteenArm (rowFn rows) :=
  returning_left_root_eight_fifth_six_twelve_thirteen_fourteen_arm (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

#print axioms ClosingSixFirstLow.phase4_one_last_upper
#print axioms returning_left_root_eight_fifth_six_twelve_thirteen_fourteen_arm
#print axioms checked_left_root_eight_fifth_six_twelve_thirteen_fourteen_arm
end UniformCapLeftTailDynamics
