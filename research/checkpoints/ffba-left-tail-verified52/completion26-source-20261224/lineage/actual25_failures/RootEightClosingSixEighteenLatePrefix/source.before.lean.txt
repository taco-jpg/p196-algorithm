import P196.UniformCapLeftTailDynamics.RootEightPhaseEightSixteenPrefix
import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenZeroRelay

/-! The actual sixth-eighteen zero relay reaches phase10 through one
shared prefix. The phase9 forward exit is zero; its reverse-one exit is
one. The generic physical edges are reused without a new edge proof. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningSixthInternal OpeningThirdInternal OpeningSixthContinuationInternal
open ClosingSixEighteenRelay PhaseEightSixteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ClosingSixEighteenRelay
def NineTenLatePrefix (Q : Nat → List Nat) (E : List Nat) : Prop :=
  let V := aligned E 1 1
  let K := zeroPrefix V
  ZeroTenRelay Q E ∧
  ∃ T : List Nat, K=8::T ∧ bounded T ∧ exitCarry T 0=0 ∧
    exitCarry T.reverse 0=1 ∧
    let W := aligned T 0 0
    let L := phase8Prefix W 4
    Q 8=W++[4,8,8] ∧ bounded W ∧ Q 9=L++[12,16] ∧ bounded L ∧
    exitCarry L 1=0 ∧ exitCarry L.reverse 1=1 ∧
    Q 10=aligned L 1 1++[5,14]
end ClosingSixEighteenRelay

theorem returning_left_root_eight_fifth_six_eighteen_late_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hroot : Q 0=P++[18,6,0,8,6,2]) :
    NineTenLatePrefix Q (eighteenthFifthPrefix P) := by
  let E := eighteenthFifthPrefix P
  let V := aligned E 1 1
  let K := zeroPrefix V
  have hrelay := returning_left_root_eight_fifth_six_eighteen_zero_relay Q h P hroot
  change ZeroTenRelay Q E at hrelay
  have hr := hrelay
  dsimp only [ZeroTenRelay] at hr
  obtain ⟨_,_,_,_,_,_,_,T,hK,hTb,hT0,hTr,hrow8⟩ := hr
  let W := aligned T 0 0
  let L := phase8Prefix W 4
  change K=8::T at hK
  change Q 8=W++[4,8,8] at hrow8
  have h8 := h 8 (by decide)
  change Accept (leftFrame (tableFrame 8) 0 8 16)
    (Q 8++[8,8]) (Q 9++[16,16]) at h8
  rw [hrow8] at h8
  have h8cap : Accept (leftFrame (tableFrame 8) 0 8 16)
      (W++[4,8,8,8,8]) (Q 9++[16,16]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h8
  have hWb : bounded W := by
    intro x hx
    exact h8cap.1 x (List.mem_append_left _ hx)
  have hrow9 := phase8_small_eight_prefix W (Q 9) 4 (by decide) h8cap
  change Q 9=L++[12,16] at hrow9
  have h9 := h 9 (by decide)
  change Accept (leftFrame (tableFrame 9) 1 7 14)
    (Q 9++[16,16]) (Q 10++[14,14]) at h9
  rw [hrow9] at h9
  have h9cap : Accept (leftFrame (tableFrame 9) 1 7 14)
      (L++[12,16,16,16]) (Q 10++[14,14]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h9
  have hLb : bounded L := by
    intro x hx
    exact h9cap.1 x (List.mem_append_left _ hx)
  have hcL : exitCarry L 1≤1 := exit_bound L 1 (by decide) hLb
  have hraw9 := phase9_large_sixteen_prefix L (Q 10) 12
    (by decide) (by decide) h9cap
  have hmodL : (12+exitCarry L 1)%10=2+exitCarry L 1 := by omega
  have hrow10 : Q 10=aligned L 1 1++[5+exitCarry L 1,14] := by
    have he := hraw9.1
    rw [hmodL] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.add_assoc,
      Nat.add_comm,Nat.add_left_comm] using he
  have hb0 := returning_left_root_eight_fifth_six_eighteen_phase3_inlet_zero
    Q h P hroot
  change fourthInlet Q 3=0 at hb0
  obtain ⟨_,_,_,_,_,_,_,hZ10,_,_,_⟩ :=
    returning_left_root_eight_fifth_six_eighteen_late_ports Q h P hroot
  rw [hb0] at hZ10
  change tail1 (Q 10)=5 at hZ10
  have hcat10 : Q 10=(aligned L 1 1++[5+exitCarry L 1])++[14] :=
    hrow10.trans (List.append_assoc (aligned L 1 1) [5+exitCarry L 1] [14]).symm
  have hZ10raw : tail1 (Q 10)=5+exitCarry L 1 := by
    rw [hcat10]
    simp only [tail1,List.dropLast_append_cons,List.dropLast_single,
      List.append_nil,List.getLastD_concat]
  have hcL0 : exitCarry L 1=0 := by omega
  rw [hcL0] at hrow10
  change Q 10=aligned L 1 1++[5,14] at hrow10
  exact ⟨hrelay,T,hK,hTb,hT0,hTr,hrow8,hWb,hrow9,hLb,hcL0,hraw9.2,hrow10⟩

theorem checked_left_root_eight_fifth_six_eighteen_late_prefix
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (hroot : rowFn rows 0=P++[18,6,0,8,6,2]) :
    NineTenLatePrefix (rowFn rows) (eighteenthFifthPrefix P) :=
  returning_left_root_eight_fifth_six_eighteen_late_prefix
    (rowFn rows) (returning_left_of_checked 0 rows h) P hroot

#print axioms returning_left_root_eight_fifth_six_eighteen_late_prefix
#print axioms checked_left_root_eight_fifth_six_eighteen_late_prefix
end UniformCapLeftTailDynamics
