import P196.NeutralNineCap.EightBulkLateTwentySixSevenResidual

/-! Uniform original-return phase25/26 terminal profile. SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkLateTwentyFiveUniversal

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkLateTwentyFiveBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingUniversalPositive25" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateTwentySixSevenResidual
    `NeutralNineCap.EightBulkLateTwentySixSevenResidual.positive_last_twenty_five_forced))

macro "existingUniversalPredecessor4" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateTwentySixResidual
    `NeutralNineCap.EightBulkLateTwentySixResidual.predecessor_penult_cases))


/-- Original odd25 and even26 laws, independent of the phase21 suffix. -/
private theorem actual_terminal_pair
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length) :
    tailLow k R 25 6=0 ∧
    2=(tailCell k R 26 5+tailLow k R 26 5)/10+
      (tailCell k R 26 5+1)%10 ∧
    tailCell k R 26 5=(tailCell k R 25 5+tailLow k R 25 5)%10+
      tailCell k R 25 5%10 := by
  have tr := actual_tail_trace k R hk h hw
  let Q := fun u => fullRow k R u
  let j := 2+(R 0).length
  have edge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+6 := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr]
    dsimp only [j]
    omega
  have lowEnd (u : Nat) :
      tailLow k R u 6=exitCarry (Q u) (rightFrameAt u).lowIn := by
    change exitCarry ((Q u).take (j+6)) (rightFrameAt u).lowIn=_
    rw [←hlen u,List.take_length]
  have lastCell (u : Nat) : (Q u).reverse.headD 0=tailCell k R u 5 :=
    existingPhaseNineRefinementReverseHead (Q u) (j+5) (by rw [hlen])
  have exit25 : tailLow k R 25 6=0 := by
    rw [lowEnd]
    exact existingPhaseNineRefinementOddExit (rightFrameAt 25) (Q 25) (Q 26) 5
      (low_in_le 25) (edge 25) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have terminal26 :
      2=(tailCell k R 26 5+tailLow k R 26 5)/10+
        (tailCell k R 26 5+1)%10 := by
    have ht := NeutralNineCap.EightBulkEvenTerminalBoundary.even_edge_last_output
      26 (periodicRow (304*k) R 26) (Q 27)
      (by rw [existingPhaseElevenWidth k R hk h 26]
          exact Nat.lt_of_lt_of_le (by decide : 0<6) hw)
      (edge 26) (by rfl) (by rfl)
      (by change (Q 26).length=(Q 27).length; rw [hlen,hlen])
    change 2=0+exitCarry (Q 26) (rightFrameAt 26).lowIn+
      ((Q 26).reverse.headD 0+1)%10 at ht
    have low := tr.low 26 5 (by decide)
    simp only [Nat.reduceAdd] at low
    simpa only [Nat.zero_add,←lowEnd 26,lastCell 26,low] using ht

  have h256 : tailHigh k R 25 6=0 := tr.high_end 25
  have step25 := existingLastSevenActualStep k R hk h 25 (by rfl)
  simp only [Nat.reduceAdd,Nat.reduceMod,Nat.one_ne_zero,ite_false,h256,Nat.add_zero] at step25
  exact ⟨exit25,terminal26,step25⟩


/-- Every original positive return in this width range has the forced late profile. -/
theorem returning_late_twenty_five_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length) :
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 1=5 ∧ NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 26 1=10 ∧
    tailLow k R 25 5=0 ∧
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 24 2=1 ∨ NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 24 2=10) := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have laws := actual_terminal_pair k R hk h hw
  rcases laws with ⟨exit25,terminal26,step25⟩
  have last24 : tailCell k R 24 5=4 ∨ tailCell k R 24 5=13 := by
    have cls := tail_terminal_classification (tailCell k R) (tailLow k R) (tailHigh k R) tr
    rcases cls with h0 | h2 | h5 | h7
    · exact Or.inl h0.2.2.2.2.2
    · exact Or.inr h2.2.2.2.2.2
    · exact Or.inl h5.2.2.2.2.2
    · exact Or.inr h7.2.2.2.2.2
  have h246 : tailHigh k R 24 6=1 := tr.high_end 24
  have step24 := existingLastSevenActualStep k R hk h 24 (by rfl)
  simp only [Nat.reduceAdd,Nat.reduceMod,ite_true] at step24
  have positive25 : 0<tailCell k R 25 5 := by
    rcases last24 with h4 | h13
    · have high : tailHigh k R 24 5=0 := by
        simpa only [h4,h246] using tr.high 24 5 (by decide)
      have lowerStep := step24
      simp only [h4,high,Nat.add_zero] at lowerStep
      have small : 4+tailLow k R 24 5<10 := by
        have bit := tr.low_bound 24 5
        omega
      rw [Nat.mod_eq_of_lt small] at lowerStep
      omega
    · have high : tailHigh k R 24 5=1 := by
        simpa only [h13,h246] using tr.high 24 5 (by decide)
      have lowerStep := step24
      simp only [h13,high] at lowerStep
      have lowMod : (13+tailLow k R 24 5)%10=3+tailLow k R 24 5 := by
        have bit := tr.low_bound 24 5
        omega
      rw [lowMod] at lowerStep
      omega
  have scan25 : (tailCell k R 25 5+tailLow k R 25 5)/10=0 :=
    (tr.low 25 5 (by decide)).symm.trans exit25
  have forced := existingUniversalPositive25
    (tailCell k R 25 5) (tailCell k R 26 5)
    (tailLow k R 25 5) (tailLow k R 26 5)
    positive25 (tr.low_bound 25 5) (tr.low_bound 26 5) scan25 step25 terminal26

  have dBound : tailCell k R 24 4≤18 := by
    have eqn := tr.odd 23 (by decide) 4 (by decide)
    simp only [Nat.reduceAdd] at eqn
    have first :
        (tailCell k R 23 4+tailLow k R 23 4)%10<10 := Nat.mod_lt _ (by decide)
    have second :
        (tailCell k R 23 4+tailHigh k R 23 5)%10<10 := Nat.mod_lt _ (by decide)
    omega
  have dCases : tailCell k R 24 4=1 ∨ tailCell k R 24 4=10 := by
    rcases last24 with h4 | h13
    · have high : tailHigh k R 24 5=0 := by
        simpa only [h4,h246] using tr.high 24 5 (by decide)
      exact existingUniversalPredecessor4
        (tailCell k R 24 4) (tailLow k R 24 4) (tailLow k R 24 5)
        dBound (tr.low_bound 24 4) (tr.low 24 4 (by decide))
        (by simpa only [forced.1,h4,high] using step24)
    · have high : tailHigh k R 24 5=1 := by
        simpa only [h13,h246] using tr.high 24 5 (by decide)
      have terminalD :
          2=(tailCell k R 24 4+tailLow k R 24 4)/10+
            (tailCell k R 24 4+1)%10 := by
        have scan24 := tr.low 24 4 (by decide)
        simp only [Nat.reduceAdd] at scan24
        have last25 :
            5=(13+tailLow k R 24 5)%10+(tailCell k R 24 4+1)%10 := by
          simpa only [forced.1,h13,high] using step24
        have lowMod : (13+tailLow k R 24 5)%10=3+tailLow k R 24 5 := by
          have bit := tr.low_bound 24 5
          omega
        rw [lowMod] at last25
        rw [←scan24]
        omega
      exact existingLastSevenTerminalCases
        (tailCell k R 24 4) (tailLow k R 24 4)
        dBound (tr.low_bound 24 4) terminalD
  refine ⟨(cap 25 5 (by decide)).symm.trans forced.1,
    (cap 26 5 (by decide)).symm.trans forced.2.2,forced.2.1,?_⟩
  rcases dCases with h1 | h10
  · exact Or.inl ((cap 24 4 (by decide)).symm.trans h1)
  · exact Or.inr ((cap 24 4 (by decide)).symm.trans h10)

#print axioms returning_late_twenty_five_profile
end NeutralNineCap.EightBulkLateTwentyFiveUniversal
