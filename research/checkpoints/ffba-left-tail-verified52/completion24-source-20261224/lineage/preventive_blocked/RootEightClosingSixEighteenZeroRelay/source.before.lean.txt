import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenRelayEdges
import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenWholePrefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTenTenPrefix

/-! The same sixth-eighteen prefix reaches the actual moving-seven border.
The prefix remaining after its forced head eight has forward exit zero
and reverse exit one. No return is assigned to an image prefix. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningSixthInternal OpeningThirdInternal OpeningSixthContinuationInternal
open ClosingSixEighteenRelay
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ClosingSixEighteenRelay
abbrev ZeroTenRelay (Q : Nat → List Nat) (E : List Nat) : Prop :=
  let V := aligned E 1 1
  let K := zeroPrefix V
  bounded E ∧ exitCarry E 1=1 ∧ exitCarry E.reverse 1=0 ∧
  Q 6=V++[0,2,2] ∧ bounded V ∧ Q 7=K++[2,4] ∧ bounded K ∧
  ∃ T, K=8::T ∧ bounded T ∧ exitCarry T 0=0 ∧
    exitCarry T.reverse 0=1 ∧ Q 8=aligned T 0 0++[4,8,8]

def eighteenthFifthPrefix (P : List Nat) : List Nat :=
  let A := ClosingSixEighteenPrefix.openingPrefix P
  let B := aligned A 1 1
  let C := ClosingSixEighteenPrefix.phase2Prefix B
  let D := aligned C 1 0
  phase4Prefix D
end ClosingSixEighteenRelay

theorem returning_phase5_nine_ten_zero_relay
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length) (E : List Nat)
    (hrow5 : Q 5=E++[9,10,10]) (hc5 : exitCarry E 1=1) :
    ZeroTenRelay Q E := by
  let V := aligned E 1 1
  let K := zeroPrefix V
  have h5 := h 5 (by decide)
  change Accept (leftFrame (tableFrame 5) 1 1 2)
    (Q 5++[10,10]) (Q 6++[2,2]) at h5
  rw [hrow5] at h5
  have h5cap : Accept (leftFrame (tableFrame 5) 1 1 2)
      (E++[9,10,10,10,10]) (Q 6++[2,2]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h5
  have hEb : bounded E := by
    intro x hx
    exact h5cap.1 x (List.mem_append_left _ hx)
  have hr5 := PhaseFiveTenTenPrefix.phase5_ten_ten_whole_prefix E (Q 6) 9
    (by decide) (by decide) (by rw [hc5]; decide) h5cap
  have hrow6 : Q 6=V++[0,2,2] := by
    simpa only [hc5,Nat.reduceAdd,Nat.reduceMod] using hr5.1
  have ht6 := opening_append_tails V 0 2 2
  have hw6 : tail2 (Q 6)=0 := by rw [hrow6]; exact ht6.2.1
  have hz6 : tail1 (Q 6)=2 := by rw [hrow6]; exact ht6.2.2.1
  have hx6 : tail0 (Q 6)=2 := by rw [hrow6]; exact ht6.2.2.2
  obtain ⟨_,_,_,hw8,_,_,_,_⟩ :=
    returning_phase6_small_two_phase9_sixteen_ports Q h hw (by omega) hz6 hx6
  rw [hw6] at hw8
  change tail2 (Q 8)=4 at hw8
  have h6 := h 6 (by decide)
  change Accept (leftFrame (tableFrame 6) 0 2 4)
    (Q 6++[2,2]) (Q 7++[4,4]) at h6
  rw [hrow6] at h6
  have h6cap : Accept (leftFrame (tableFrame 6) 0 2 4)
      (V++[0,2,2,2,2]) (Q 7++[4,4]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h6
  have hVb : bounded V := by
    intro x hx
    exact h6cap.1 x (List.mem_append_left _ hx)
  have hrow7 : Q 7=K++[2,4] := phase6_zero_two_prefix V (Q 7) h6cap
  have h7 := h 7 (by decide)
  change Accept (leftFrame (tableFrame 7) 0 4 8)
    (Q 7++[4,4]) (Q 8++[8,8]) at h7
  rw [hrow7] at h7
  have h7cap : Accept (leftFrame (tableFrame 7) 0 4 8)
      (K++[2,4,4,4]) (Q 8++[8,8]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h7
  have hKb : bounded K := by
    intro x hx
    exact h7cap.1 x (List.mem_append_left _ hx)
  obtain ⟨T,hK,hT,hTr,hrow8⟩ := phase7_two_four_prefix K (Q 8) h7cap
  have hTzero : exitCarry T 0=0 := by
    have he : tail2 (Q 8)=4+exitCarry T 0 := by
      rw [hrow8]
      exact (opening_append_tails (aligned T 0 0) (4+exitCarry T 0) 8 8).2.1
    omega
  rw [hTzero] at hrow8
  change Q 8=aligned T 0 0++[4,8,8] at hrow8
  exact ⟨hEb,hc5,hr5.2,hrow6,hVb,hrow7,hKb,T,hK,hT,hTzero,hTr,hrow8⟩

theorem returning_left_root_eight_fifth_six_eighteen_zero_relay
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hroot : Q 0=P++[18,6,0,8,6,2]) :
    ZeroTenRelay Q (eighteenthFifthPrefix P) := by
  let A := ClosingSixEighteenPrefix.openingPrefix P
  let B := aligned A 1 1
  let C := ClosingSixEighteenPrefix.phase2Prefix B
  let D := aligned C 1 0
  let E := phase4Prefix D
  have hp := returning_left_root_eight_fifth_six_eighteen_whole_prefix Q h P hroot
  dsimp only [SixEighteenWholePrefix] at hp
  obtain ⟨_,_,_,_,_,_,_,_,hrow4⟩ := hp
  change Q 4=D++[13,5,14,14] at hrow4
  have h4 := h 4 (by decide)
  change Accept (leftFrame (tableFrame 4) 1 5 10)
    (Q 4++[14,14]) (Q 5++[10,10]) at h4
  rw [hrow4] at h4
  have hrow5 : Q 5=E++[9,10,10] := phase4_thirteen_five_prefix D (Q 5)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h4)
  have hc5 : exitCarry E 1=1 := by
    have he := (returning_left_root_eight_fifth_six_eighteen_late_ports Q h P hroot).1
    change exitCarry (prefix3 (Q 5)) 1=1 at he
    rw [hrow5] at he
    simpa only [prefix3,List.dropLast_append_cons,List.dropLast_cons₂,
      List.dropLast_single,List.append_nil] using he
  have hw : 5≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  exact returning_phase5_nine_ten_zero_relay Q h hw E hrow5 hc5

theorem checked_left_root_eight_fifth_six_eighteen_zero_relay
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (hroot : rowFn rows 0=P++[18,6,0,8,6,2]) :
    ZeroTenRelay (rowFn rows) (eighteenthFifthPrefix P) :=
  returning_left_root_eight_fifth_six_eighteen_zero_relay (rowFn rows)
    (returning_left_of_checked 0 rows h) P hroot

#print axioms returning_phase5_nine_ten_zero_relay
#print axioms returning_left_root_eight_fifth_six_eighteen_zero_relay
#print axioms checked_left_root_eight_fifth_six_eighteen_zero_relay
end UniformCapLeftTailDynamics
