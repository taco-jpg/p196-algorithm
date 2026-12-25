import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenPrefixEdges
import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenEarlierInlet
import P196.UniformCapLeftTailDynamics.RootEightClosingSixGeneralPrefix

/-! One actual root and its physical closing predecessor determine the
complete first four prefix words. Both scan directions and all selected
pads remain attached to the same ReturningLeftCap. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open RootEightPhaseFiveArithmetic ClosingSixEighteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev SixEighteenWholePrefix (Q : Nat → List Nat) (P : List Nat) : Prop :=
  let A := ClosingSixEighteenPrefix.openingPrefix P
  let B := aligned A 1 1
  let C := ClosingSixEighteenPrefix.phase2Prefix B
  let D := aligned C 1 0
  (∃ S, Q 227=(6::S)++[18,12,9,13,12] ∧
    bounded S ∧ exitCarry S 0=1 ∧ exitCarry S.reverse 1=0 ∧
    P=aligned S 0 1 ∧ prefix5 (Q 227)=6::S ∧
    exitCarry (prefix5 (Q 227)) 1=1 ∧ bounded P) ∧
  Q 1=A++[15,6,8,14,8] ∧ exitCarry A 1=1 ∧
  exitCarry A.reverse 1=1 ∧
  Q 2=B++[11,13,17,8,17] ∧
  Q 3=C++[6,12,16,16] ∧ exitCarry C 1=0 ∧
  exitCarry C.reverse 0=1 ∧ Q 4=D++[13,5,14,14]

theorem returning_left_root_eight_fifth_six_eighteen_whole_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hroot : Q 0=P++[18,6,0,8,6,2]) :
    SixEighteenWholePrefix Q P := by
  let A := ClosingSixEighteenPrefix.openingPrefix P
  let B := aligned A 1 1
  let C := ClosingSixEighteenPrefix.phase2Prefix B
  let D := aligned C 1 0
  have h0 := h 0 (by decide)
  change Accept (leftFrame (tableFrame 0) 0 2 4)
    (Q 0++[2,2]) (Q 1++[4,4]) at h0
  rw [hroot] at h0
  have hrow1 : Q 1=A++[15,6,8,14,8] :=
    phase0_six_eighteen_successor P (Q 1)
      (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h0)
  have hA1 : exitCarry A 1=1 := by
    have hx := (returning_left_root_eight_fifth_six_eighteen_opening
      Q h P hroot).2.2.1
    change exitCarry (prefix5 (Q 1)) 1=1 at hx
    rw [hrow1] at hx
    simpa only [prefix5,prefix4,prefix3,List.dropLast_append_cons,
      List.dropLast_cons₂,List.dropLast_single,List.append_nil] using hx
  have h1 := h 1 (by decide)
  change Accept (leftFrame (tableFrame 1) 0 4 8)
    (Q 1++[4,4]) (Q 2++[8,8]) at h1
  rw [hrow1] at h1
  obtain ⟨hrow2,hAr⟩ := phase1_fifteen_six_high_prefix A (Q 2) hA1
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h1)
  change Q 2=B++[11,13,17,8,17] at hrow2
  have h2 := h 2 (by decide)
  change Accept (leftFrame (tableFrame 2) 0 8 16)
    (Q 2++[8,8]) (Q 3++[16,16]) at h2
  rw [hrow2] at h2
  have hrow3 : Q 3=C++[6,12,16,16] :=
    phase2_eleven_thirteen_prefix B (Q 3)
      (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2)
  have hC1 : exitCarry C 1=0 := by
    have hx := returning_left_root_eight_fifth_six_eighteen_phase3_inlet_zero
      Q h P hroot
    change exitCarry (prefix4 (Q 3)) 1=0 at hx
    rw [hrow3] at hx
    simpa only [prefix4,prefix3,List.dropLast_append_cons,
      List.dropLast_cons₂,List.dropLast_single,List.append_nil] using hx
  have h3 := h 3 (by decide)
  change Accept (leftFrame (tableFrame 3) 1 7 14)
    (Q 3++[16,16]) (Q 4++[14,14]) at h3
  rw [hrow3] at h3
  obtain ⟨hrow4,hCr⟩ := phase3_six_twelve_low_prefix C (Q 4) hC1
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3)
  change Q 4=D++[13,5,14,14] at hrow4
  refine ⟨?_,hrow1,hA1,hAr,hrow2,hrow3,hC1,hCr,hrow4⟩
  obtain ⟨S,hs,hb,hf,hr,hP,hpf,he,hpb⟩ :=
    returning_left_root_eight_fifth_six_closing_prefix Q h P 18 hroot
  change Q 227=(6::S)++[18,12,9,13,12] at hs
  change exitCarry S 0=1 at hf
  change exitCarry (prefix5 (Q 227)) 1=1 at he
  exact ⟨S,hs,hb,hf,hr,hP,hpf,he,hpb⟩

theorem checked_left_root_eight_fifth_six_eighteen_whole_prefix
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (hroot : rowFn rows 0=P++[18,6,0,8,6,2]) :
    SixEighteenWholePrefix (rowFn rows) P :=
  returning_left_root_eight_fifth_six_eighteen_whole_prefix (rowFn rows)
    (returning_left_of_checked 0 rows h) P hroot

#print axioms returning_left_root_eight_fifth_six_eighteen_whole_prefix
#print axioms checked_left_root_eight_fifth_six_eighteen_whole_prefix
end UniformCapLeftTailDynamics
