import P196.UniformCapLeftTailDynamics.RootEightClosingSeventeenEighteenRelay
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTenTen
import P196.UniformCapLeftTailDynamics.RootEightPhaseEightSixteenPrefix

/-! Continue the original fifteen/ten branch through the complete eighth
and ninth physical edges. Every prefix and port belongs to the same Q. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningSixthInternal OpeningThirdInternal OpeningSixthContinuationInternal
open RootEightPhaseFiveTenTenArithmetic ClosingSeventeenRelay
open PhaseEightSixteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ClosingSeventeenRelay
def FifteenTenLatePrefix (Q : Nat → List Nat) (E : List Nat) : Prop :=
  FifteenTenRelay Q E ∧
  thirdOutlet Q 7=0 ∧ thirdOutlet Q 8=0 ∧ thirdOutlet Q 9=1 ∧
  ∃ T : List Nat,
    elevenPrefix (N152CarrySeparation.NeutralRunInverse.aligned E 1 1)=8::T ∧
    bounded T ∧ exitCarry T.reverse 0=1 ∧ exitCarry T 0=0 ∧
    let W := N152CarrySeparation.NeutralRunInverse.aligned T 0 0
    let L := phase8Prefix W 8
    Q 8=W++[8,8,8] ∧ bounded W ∧ Q 9=L++[16,16] ∧ bounded L ∧
    exitCarry L 1=1 ∧ exitCarry L.reverse 1=1 ∧
    Q 10=N152CarrySeparation.NeutralRunInverse.aligned L 1 1++[14,14]
end ClosingSeventeenRelay

theorem returning_phase5_fifteen_ten_late_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length)
    (hz4 : tail1 (Q 4)=14) (hx4 : tail0 (Q 4)=14)
    (E : List Nat) (hrow5 : Q 5=E++[15,10,10])
    (hc5 : exitCarry E 1=0) : FifteenTenLatePrefix Q E := by
  have hrelay := returning_phase5_fifteen_ten_relay Q h E hrow5 hc5
  have hs5 : prefix3 (Q 5)=E ∧ tail2 (Q 5)=15 ∧
      tail1 (Q 5)=10 ∧ tail0 (Q 5)=10 := by
    rw [hrow5]
    exact opening_append_tails E 15 10 10
  have hc5actual : thirdInlet Q 5=0 := by
    change exitCarry (prefix3 (Q 5)) 1=0
    rw [hs5.1]
    exact hc5
  have hclass := returning_phase5_ten_ten_pins Q h hw hz4 hx4
    hs5.2.2.1 hs5.2.2.2
  have hports : tail2 (Q 6)=11 ∧ thirdOutlet Q 7=0 ∧
      thirdOutlet Q 8=0 ∧ thirdOutlet Q 9=1 := by
    simpa [TenTenState,hs5.2.1,hc5actual,Prod.mk.injEq] using hclass.1
  let V := N152CarrySeparation.NeutralRunInverse.aligned E 1 1
  let K := elevenPrefix V
  have hr := hrelay
  rcases hr with ⟨_,_,_,_,_,hrow7,_,T,B,hK,hTb,hTr,hrow8,_⟩
  change Q 7=K++[4,4] at hrow7
  change K=8::T at hK
  let W := N152CarrySeparation.NeutralRunInverse.aligned T 0 0
  let L := phase8Prefix W 8
  change Q 8=W++[8+exitCarry T 0,8,8] at hrow8
  have hcat7 : Q 7=(K++[4])++[4] :=
    hrow7.trans (List.append_assoc K [4] [4]).symm
  have hz7 : tail1 (Q 7)=4 := by
    rw [hcat7]
    simp only [tail1,List.dropLast_append_cons,List.dropLast_single,
      List.append_nil,List.getLastD_concat]
  have hx7 : tail0 (Q 7)=4 := by
    rw [hcat7]
    simp only [tail0,List.getLastD_concat]
  have h7 := phase7_values Q h hw (by omega)
  have hw8 := h7.next_third
  rw [hz7,hports.2.1] at hw8
  change tail2 (Q 8)=8 at hw8
  have hw8full : tail2 (Q 8)=8+exitCarry T 0 := by
    rw [hrow8]
    exact (opening_append_tails W (8+exitCarry T 0) 8 8).2.1
  have ht0 : exitCarry T 0=0 := by omega
  rw [ht0,Nat.add_zero] at hrow8
  have h8 := h 8 (by decide)
  change Accept (leftFrame (tableFrame 8) 0 8 16)
    (Q 8++[8,8]) (Q 9++[16,16]) at h8
  rw [hrow8] at h8
  have h8cap : Accept (leftFrame (tableFrame 8) 0 8 16)
      (W++[8,8,8,8,8]) (Q 9++[16,16]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h8
  have hWb : bounded W := by
    intro x hx
    exact h8cap.1 x (List.mem_append_left _ hx)
  have hrow9 := phase8_small_eight_prefix W (Q 9) 8 (by decide) h8cap
  change Q 9=L++[16,16] at hrow9
  have h9 := h 9 (by decide)
  change Accept (leftFrame (tableFrame 9) 1 7 14)
    (Q 9++[16,16]) (Q 10++[14,14]) at h9
  rw [hrow9] at h9
  have h9cap : Accept (leftFrame (tableFrame 9) 1 7 14)
      (L++[16,16,16,16]) (Q 10++[14,14]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h9
  have hLb : bounded L := by
    intro x hx
    exact h9cap.1 x (List.mem_append_left _ hx)
  have hcL : exitCarry L 1≤1 := exit_bound L 1 (by decide) hLb
  have hraw9 := phase9_large_sixteen_prefix L (Q 10) 16
    (by decide) (by decide) h9cap
  have hmodL : (16+exitCarry L 1)%10=6+exitCarry L 1 := by omega
  have hrow10 : Q 10=N152CarrySeparation.NeutralRunInverse.aligned L 1 1++
      [13+exitCarry L 1,14] := by
    have he := hraw9.1
    rw [hmodL] at he
    change Q 10=N152CarrySeparation.NeutralRunInverse.aligned L 1 1++
      [(6+exitCarry L 1)+7,14] at he
    have hadd : (6+exitCarry L 1)+7=13+exitCarry L 1 := by omega
    simpa only [hadd] using he
  have hcat9 : Q 9=(L++[16])++[16] :=
    hrow9.trans (List.append_assoc L [16] [16]).symm
  have hz9 : tail1 (Q 9)=16 := by
    rw [hcat9]
    simp only [tail1,List.dropLast_append_cons,List.dropLast_single,
      List.append_nil,List.getLastD_concat]
  have hx9 : tail0 (Q 9)=16 := by
    rw [hcat9]
    simp only [tail0,List.getLastD_concat]
  have hp9 := returning_left_two_tail 0 Q h (by omega) 9 (by decide)
  change TwoTailStep false false 16 (tail1 (Q 9)) (tail0 (Q 9))
    (tail2 (Q 9)) (thirdInlet Q 9)
    (tail1 (Q 10)) (tail0 (Q 10)) at hp9
  rw [hz9,hx9] at hp9
  dsimp only [TwoTailStep] at hp9
  rcases hp9 with ⟨_,_,_,_,_,_,_,_,_,hZ10⟩
  change tail1 (Q 10)=(16+thirdOutlet Q 9)%10+7 at hZ10
  rw [hports.2.2.2] at hZ10
  change tail1 (Q 10)=14 at hZ10
  have hcat10 : Q 10=
      (N152CarrySeparation.NeutralRunInverse.aligned L 1 1++
        [13+exitCarry L 1])++[14] :=
    hrow10.trans (List.append_assoc
      (N152CarrySeparation.NeutralRunInverse.aligned L 1 1)
      [13+exitCarry L 1] [14]).symm
  have hZ10raw : tail1 (Q 10)=13+exitCarry L 1 := by
    rw [hcat10]
    simp only [tail1,List.dropLast_append_cons,List.dropLast_single,
      List.append_nil,List.getLastD_concat]
  have hcL1 : exitCarry L 1=1 := by omega
  rw [hcL1] at hrow10
  change Q 10=N152CarrySeparation.NeutralRunInverse.aligned L 1 1++[14,14]
    at hrow10
  exact ⟨hrelay,hports.2.1,hports.2.2.1,hports.2.2.2,
    T,hK,hTb,hTr,ht0,hrow8,hWb,hrow9,hLb,hcL1,hraw9.2,hrow10⟩

theorem returning_left_root_eight_fifth_six_seventeen_eighteen_late_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hroot : Q 0=P++[18,17,6,0,8,6,2]) :
    FifteenTenLatePrefix Q (eighteenthFifthPrefix P) := by
  have ht := returning_left_root_eight_fifth_six_seventeen_eighteen_prefix
    Q h P hroot
  dsimp only [ClosingSeventeenEighteen.Trace] at ht
  rcases ht with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hrow4,_,_,_,
    hrow5,_,_,hc5,_,_,_,_,_⟩
  let R := ClosingSixSeventeenOpening.openingPrefix (P++[18])
  let B := N152CarrySeparation.NeutralRunInverse.aligned R 1 1
  let C := ClosingSixSeventeenOpening.phase2Prefix B
  let D := N152CarrySeparation.NeutralRunInverse.aligned C 1 0
  change Q 4=D++[9,5,14,14] at hrow4
  have hcat4 : Q 4=(D++[9])++[5,14,14] :=
    hrow4.trans (List.append_assoc D [9] [5,14,14]).symm
  have hs4 : prefix3 (Q 4)=D++[9] ∧ tail2 (Q 4)=5 ∧
      tail1 (Q 4)=14 ∧ tail0 (Q 4)=14 := by
    rw [hcat4]
    exact opening_append_tails (D++[9]) 5 14 14
  have hw : 5≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  exact returning_phase5_fifteen_ten_late_prefix Q h hw hs4.2.2.1 hs4.2.2.2
    (eighteenthFifthPrefix P) hrow5 hc5

theorem checked_left_root_eight_fifth_six_seventeen_eighteen_late_prefix
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (hroot : rowFn rows 0=P++[18,17,6,0,8,6,2]) :
    FifteenTenLatePrefix (rowFn rows) (eighteenthFifthPrefix P) :=
  returning_left_root_eight_fifth_six_seventeen_eighteen_late_prefix
    (rowFn rows) (returning_left_of_checked 0 rows h) P hroot

#print axioms returning_phase5_fifteen_ten_late_prefix
#print axioms returning_left_root_eight_fifth_six_seventeen_eighteen_late_prefix
#print axioms checked_left_root_eight_fifth_six_seventeen_eighteen_late_prefix
end UniformCapLeftTailDynamics
