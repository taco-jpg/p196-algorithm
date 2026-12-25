import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTenZeroPins
import P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowZero

/-! The complete same-return prefix excludes the zero phase-five inlet
in the k=1 arm. Existing shifted-prefix arithmetic is reused directly. -/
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

namespace ClosingSixFirstLow
theorem phase4_one_last_lower (D : List Nat) :
    6≤(phase4Prefix D 1).getLastD 0 := by
  by_cases he : D=[]
  · rw [he]
    decide
  · have hl := existingFirstLowShiftedLast D 0 0
      (5+1+exitCarry D 0) (1+exitCarry D.reverse 0) he
    change (phase4Prefix D 1).getLastD 0=
      6+exitCarry D 0+(D.getLastD 0+0)%10 at hl
    omega
end ClosingSixFirstLow

theorem returning_left_root_eight_fifth_six_twelve_phase5_inlet_one
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[12,6,0,8,6,2])
    (hin1 : exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn=0)
    (hin3 : exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn=1) :
    exitCarry (prefix3 (Q 5)) (tableFrame 5).lowIn=1 := by
  let R := prefix5 (Q 1)
  let B := N152CarrySeparation.NeutralRunInverse.aligned R 1 0
  let C := phase2Prefix B
  let D := N152CarrySeparation.NeutralRunInverse.aligned C 1 1
  let k := exitCarry C 1
  let E := phase4Prefix D k
  have ht := returning_left_root_eight_fifth_six_twelve_first_low_prefix
    Q h P0 hroot hin1
  rcases ht with ⟨_,_,_,_,_,_,_,_,hprefix3,_,_,hrow4,_,hrow5,
    hprefix5,_,_,_,_,_,_,hEb⟩
  change prefix4 (Q 3)=C at hprefix3
  change Q 4=D++[5+k,4,14,14] at hrow4
  change Q 5=E++[9+k,9,10] at hrow5
  change prefix3 (Q 5)=E at hprefix5
  change bounded E at hEb
  have hk : k=1 := by
    change exitCarry (prefix4 (Q 3)) 1=1 at hin3
    rw [hprefix3] at hin3
    exact hin3
  have hlarge : 6≤E.getLastD 0 := by
    change 6≤(phase4Prefix D k).getLastD 0
    rw [hk]
    exact phase4_one_last_lower D
  have hlast : tail3 (Q 5)=E.getLastD 0 := by
    change (prefix3 (Q 5)).getLastD 0=E.getLastD 0
    rw [hprefix5]
  have hb : thirdInlet Q 5≤1 := by
    change exitCarry (prefix3 (Q 5)) 1≤1
    rw [hprefix5]
    exact exit_bound E 1 (by decide) hEb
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
  have hn : thirdInlet Q 5≠0 := by
    intro hz
    have hp := returning_phase5_ten_zero_prefix_pins Q h hw
      hz4 hx4 hw5 hz5 hx5 hz
    have hh := hp.1
    rw [hlast] at hh
    omega
  change thirdInlet Q 5=1
  omega

theorem checked_left_root_eight_fifth_six_twelve_phase5_inlet_one
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[12,6,0,8,6,2])
    (hin1 : exitCarry (prefix5 (rowFn rows 1)) (tableFrame 1).lowIn=0)
    (hin3 : exitCarry (prefix4 (rowFn rows 3)) (tableFrame 3).lowIn=1) :
    exitCarry (prefix3 (rowFn rows 5)) (tableFrame 5).lowIn=1 :=
  returning_left_root_eight_fifth_six_twelve_phase5_inlet_one (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot hin1 hin3

#print axioms ClosingSixFirstLow.phase4_one_last_lower
#print axioms returning_left_root_eight_fifth_six_twelve_phase5_inlet_one
#print axioms checked_left_root_eight_fifth_six_twelve_phase5_inlet_one
end UniformCapLeftTailDynamics
