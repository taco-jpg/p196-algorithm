import P196.NeutralNineCap.EightBulkNineTenCorridor
import P196.NeutralNineCap.EightBulkZeroPadEighteen

/-! Composition on the unchanged exceptional root: the actual prefix
has exit0, or its final coefficient is18. The free-cap formulation keeps
the complete bulk collar in the prefix conclusion. -/
namespace NeutralNineCap.EightBulkNineTenEighteen
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkNineTenCorridor
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem returning_full_nine_ten_prefix_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[9,10,1,4]) :
    exitCarry P 1=0 ∨ ∃ Q, P=Q++[18] := by
  have h0 := h 0 (by omega)
  have hP : bounded P := by
    intro a ha
    apply h0.1 a
    rw [hroot]
    exact List.mem_append_left [9,10,1,4] ha
  have hc : exitCarry P 1≤1 := N152CarrySeparation.NeutralRunInverse.exit_bound P 1 (by decide) hP
  by_cases hzero : exitCarry P 1=0
  · exact Or.inl hzero
  · have hone : exitCarry P 1=1 := by omega
    have hr := returning_full_nine_ten_corridor k R hk h P hroot
    have hB : bounded (firstPrefix P 1 9) := hr.first_bounded
    have hC : exitCarry (firstPrefix P 1 9) 0=1 := hr.first_carry
    have hB0 : bounded (window P 1 1 [0] [9] []) := by
      simpa only [firstPrefix,hone,Nat.reduceAdd,Nat.reduceMod] using hB
    have hC0 : exitCarry (window P 1 1 [0] [9] []) 0=1 := by
      simpa only [firstPrefix,hone,Nat.reduceAdd,Nat.reduceMod] using hC
    exact Or.inr (EightBulkZeroPadEighteen.zero_pad_exit_one_last_eighteen
      P 9 hP hone (by decide) hB0 hC0)

theorem returning_cap_nine_ten_prefix_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[9,10,1,4]) :
    exitCarry (word 0++P) 1=0 ∨ ∃ Q, word 0++P=Q++[18] := by
  apply returning_full_nine_ten_prefix_options k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_nine_ten_prefix_options
#print axioms returning_cap_nine_ten_prefix_options
end NeutralNineCap.EightBulkNineTenEighteen
