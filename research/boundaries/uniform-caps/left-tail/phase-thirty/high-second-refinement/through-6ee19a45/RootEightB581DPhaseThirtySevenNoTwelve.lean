import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyTwoThirtySixHeadCut
import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyHighSecondCut

/-! Complete earlier D maps exclude phase37 head12. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open B581DPhaseThirtyTwoThirtySixHeadCut B581DPhaseThirtyHighSecondCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DPhaseThirtySevenNoTwelve

private theorem padded_append_nonempty
    (X Y : List Nat) (l h i j p t q : Nat)
    (hX : X≠[])
    (hMap : paddedScan (aligned X l h) i j p t=Y++[q]) : Y≠[] := by
  intro hNil
  have hLength := congrArg List.length hMap
  rw [padded_scan_length,aligned_length] at hLength
  simp only [hNil,List.length_append,List.length_cons,List.length_nil] at hLength
  have hZero : X.length=0 := by omega
  exact hX (List.length_eq_zero.mp hZero)

theorem phase37_head_at_most_eleven
    (W V P Z : List Nat)
    (hData : DPhaseThirtySixHeadData W V P Z)
    (hLow : 15≤W.tail.headD 0) (hHigh : W.tail.headD 0≤17) :
    Z.headD 0≤11 ∧ (P.headD 0=12 → Z.headD 0=11) := by
  have hWNonempty : W.tail≠[] := by
    intro hNil
    have hx := hLow
    rw [hNil] at hx
    change 15≤0 at hx
    omega
  have hVNonempty : V.tail≠[] :=
    padded_append_nonempty W.tail V.tail 1 0 0 0
      (3+exitCarry (aligned W.tail 1 0).reverse 0) 8 16
      hWNonempty hData.phase32_tail_map
  have hPNonempty : P.tail≠[] :=
    padded_append_nonempty V.tail P.tail 0 1 1 1
      (5+exitCarry V.tail.reverse 1+
        exitCarry (aligned V.tail 0 1).reverse 1) 4 10
      hVNonempty hData.phase34_tail_map
  have hVHeads := phase32_high_tail_heads W.tail V.tail
    hData.tail31_bounded hData.image32_tail_bounded hVNonempty
    hLow hHigh hData.phase32_tail_map
  let t := exitCarry V.tail.reverse 1
  let r := exitCarry P.tail.reverse 1
  have ht : t≤1 := hData.tail33_reverse_bit
  have hr : r≤1 := hData.tail35_reverse_bit
  have hPHead : P.headD 0=11+t := by
    simpa only [List.headD_cons,t] using
      congrArg (fun L : List Nat => L.headD 0) hData.word35
  have hZHead : Z.headD 0=9+2*t+r := by
    simpa only [List.headD_cons,t,r] using
      congrArg (fun L : List Nat => L.headD 0) hData.word37
  have hPositive : t=1 → r=0 := by
    intro hOne
    have hMap := hData.phase34_tail_map
    change paddedScan (aligned V.tail 0 1) 1 1
      (5+t+exitCarry (aligned V.tail 0 1).reverse 1) 4=P.tail++[10]
      at hMap
    have hExactMap : paddedScan (aligned V.tail 0 1) 1 1
        (6+exitCarry (aligned V.tail 0 1).reverse 1) 4=P.tail++[10] := by
      simpa only [hOne,Nat.reduceAdd] using hMap
    have hZero := phase34_positive_low_tail_reverse_zero V.tail P.tail
      hData.tail33_bounded hData.tail35_bounded hData.image34_tail_bounded
      hVNonempty hPNonempty hVHeads.2 hOne hExactMap
    exact hZero.2
  have hCases : t=0 ∨ t=1 := by omega
  rcases hCases with hZero|hOne
  · refine ⟨by omega,?_⟩
    intro hTwelve
    omega
  · have hrZero : r=0 := hPositive hOne
    refine ⟨by omega,?_⟩
    intro hTwelve
    omega

end B581DPhaseThirtySevenNoTwelve
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581DPhaseThirtySevenNoTwelve.phase37_head_at_most_eleven
