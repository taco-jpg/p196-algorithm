import P196.UniformCapLeftTailDynamics.RootEightClosingSeventeenRelayEdges
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTenTenPrefix
import P196.UniformCapLeftTailDynamics.RootEightClosingSeventeenEighteenPrefix

/-! The same actual fifth-phase prefix continues through the complete
phase-six and moving-seven physical words. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningSixthInternal OpeningThirdInternal
open ClosingSeventeenRelay
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ClosingSeventeenRelay
def FifteenTenRelay (Q : Nat → List Nat) (E : List Nat) : Prop :=
  let V := N152CarrySeparation.NeutralRunInverse.aligned E 1 1
  let K := elevenPrefix V
  bounded E ∧ Q 6=V++[11,2,2] ∧ prefix3 (Q 6)=V ∧ bounded V ∧
  exitCarry E.reverse 1=0 ∧ Q 7=K++[4,4] ∧ bounded K ∧
  ∃ T B : List Nat, K=8::T ∧ bounded T ∧ exitCarry T.reverse 0=1 ∧
    Q 8=N152CarrySeparation.NeutralRunInverse.aligned T 0 0++
      [8+exitCarry T 0,8,8] ∧
    ((E=3::B ∧ exitCarry B.reverse 1=0 ∧ V.headD 0=7) ∨
     (E=7::B ∧ exitCarry B.reverse 1=1 ∧ V.headD 0=16))

def eighteenthFifthPrefix (P : List Nat) : List Nat :=
  let R := ClosingSixSeventeenOpening.openingPrefix (P++[18])
  let B := N152CarrySeparation.NeutralRunInverse.aligned R 1 1
  let C := ClosingSixSeventeenOpening.phase2Prefix B
  let D := N152CarrySeparation.NeutralRunInverse.aligned C 1 0
  ShiftedZeroPrefix.word D (ClosingSeventeenEighteen.phase4Pad D)
end ClosingSeventeenRelay

theorem returning_phase5_fifteen_ten_relay
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (E : List Nat) (hrow5 : Q 5=E++[15,10,10])
    (hc5 : exitCarry E 1=0) : FifteenTenRelay Q E := by
  let V := N152CarrySeparation.NeutralRunInverse.aligned E 1 1
  let K := elevenPrefix V
  have h5 := h 5 (by decide)
  change Accept (leftFrame (tableFrame 5) 1 1 2)
    (Q 5++[10,10]) (Q 6++[2,2]) at h5
  rw [hrow5] at h5
  have h5cap : Accept (leftFrame (tableFrame 5) 1 1 2)
      (E++[15,10,10,10,10]) (Q 6++[2,2]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h5
  have hEb : bounded E := by
    intro x hx
    exact h5cap.1 x (List.mem_append_left _ hx)
  have hr5 := PhaseFiveTenTenPrefix.phase5_ten_ten_whole_prefix E (Q 6) 15
    (by decide) (by decide) (by rw [hc5]; decide) h5cap
  have hrow6 : Q 6=V++[11,2,2] := by
    simpa only [hc5,Nat.reduceAdd,Nat.reduceMod] using hr5.1
  have hprefix6 : prefix3 (Q 6)=V := by
    rw [hrow6]
    exact (opening_append_tails V 11 2 2).1
  have h6 := h 6 (by decide)
  change Accept (leftFrame (tableFrame 6) 0 2 4)
    (Q 6++[2,2]) (Q 7++[4,4]) at h6
  rw [hrow6] at h6
  have h6cap : Accept (leftFrame (tableFrame 6) 0 2 4)
      (V++[11,2,2,2,2]) (Q 7++[4,4]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h6
  have hVb : bounded V := by
    intro x hx
    exact h6cap.1 x (List.mem_append_left _ hx)
  have hrow7 : Q 7=K++[4,4] := phase6_eleven_two_prefix V (Q 7) h6cap
  have h7 := h 7 (by decide)
  change Accept (leftFrame (tableFrame 7) 0 4 8)
    (Q 7++[4,4]) (Q 8++[8,8]) at h7
  rw [hrow7] at h7
  have h7cap : Accept (leftFrame (tableFrame 7) 0 4 8)
      (K++[4,4,4,4]) (Q 8++[8,8]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h7
  have hKb : bounded K := by
    intro x hx
    exact h7cap.1 x (List.mem_append_left _ hx)
  obtain ⟨T,hK,hT,hTrev,hrow8⟩ := phase7_four_four_prefix K (Q 8) h7cap
  obtain ⟨B,hheads⟩ := eleven_aligned_head E V T hEb hVb rfl hr5.2 hK
  exact ⟨hEb,hrow6,hprefix6,hVb,hr5.2,hrow7,hKb,
    T,B,hK,hT,hTrev,hrow8,hheads⟩

theorem returning_left_root_eight_fifth_six_seventeen_eighteen_relay
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hroot : Q 0=P++[18,17,6,0,8,6,2]) :
    FifteenTenRelay Q (eighteenthFifthPrefix P) := by
  have ht := returning_left_root_eight_fifth_six_seventeen_eighteen_prefix
    Q h P hroot
  dsimp only [ClosingSeventeenEighteen.Trace] at ht
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hrow5,_,_,hc5,_,_,_,_,_⟩ := ht
  exact returning_phase5_fifteen_ten_relay Q h (eighteenthFifthPrefix P) hrow5 hc5

theorem checked_left_root_eight_fifth_six_seventeen_eighteen_relay
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (hroot : rowFn rows 0=P++[18,17,6,0,8,6,2]) :
    FifteenTenRelay (rowFn rows) (eighteenthFifthPrefix P) :=
  returning_left_root_eight_fifth_six_seventeen_eighteen_relay
    (rowFn rows) (returning_left_of_checked 0 rows h) P hroot

#print axioms returning_phase5_fifteen_ten_relay
#print axioms returning_left_root_eight_fifth_six_seventeen_eighteen_relay
#print axioms checked_left_root_eight_fifth_six_seventeen_eighteen_relay
end UniformCapLeftTailDynamics
