import P196.NeutralNineCap.EightBulkLateTwentySixResidual

/-! Original phase21 last-seven profile through phase26. SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkLateTwentySixSevenResidual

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

macro "existingLastSevenTerminalCases" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateTwentySixResidual
    `NeutralNineCap.EightBulkLateTwentySixResidual.terminal_two_cases))

macro "existingLastSevenActualStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateTwentySixResidual
    `NeutralNineCap.EightBulkLateTwentySixResidual.actual_tail_last_equation))

private theorem positive_last_twenty_five_forced (e f v r : Nat)
    (he : 0<e) (hv : v≤1) (hr : r≤1)
    (scan : (e+v)/10=0)
    (step : f=(e+v)%10+e%10)
    (terminal : 2=(f+r)/10+(f+1)%10) :
    e=5 ∧ v=0 ∧ f=10 := by
  have small : e+v<10 := by omega
  have cellSmall : e<10 := by omega
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt cellSmall] at step
  have bound : f≤18 := by omega
  have candidates := existingLastSevenTerminalCases f r bound hr terminal
  rcases candidates with h1 | h10 <;> omega

private theorem predecessor_seven_profile (c d z : Nat)
    (hc : c≤14) (hz : z≤1)
    (scan : (c+z)/10=1)
    (step : d=(c+z)%10+c%10)
    (target : d=1 ∨ d=10) : c=10 ∧ z=1 ∧ d=1 := by
  have lower : 9≤c := by omega
  have candidates : c=9 ∨ c=10 ∨ c=11 ∨ c=12 ∨ c=13 ∨ c=14 := by omega
  rcases candidates with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases existingCarry06BitCases z hz with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at scan step <;>
    rcases target with h1 | h10 <;> omega

private theorem crop_seven_predecessor_profile (b l y : Nat)
    (hb : b≤9) (hl : l≤1) (hy : y≤1)
    (small : b+l<10)
    (step : 10=4+(2*b+l+y)/10+(2*b+l+1)%10) :
    (b=2 ∧ l=1) ∨ (b=7 ∧ l=0) := by
  have candidates : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨
      b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 := by omega
  rcases candidates with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    rcases existingCarry06BitCases l hl with rfl | rfl <;>
    rcases existingCarry06BitCases y hy with rfl | rfl <;>
    simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at step <;> omega


private theorem trace_last_seven_support
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (last : A 21 5=7) :
    A 24 5=13 ∧ A 22 4=2*A 21 4+L 21 4 ∧
    A 23 4=4+(A 22 4+L 22 4)/10+(A 22 4+1)%10 ∧
    (A 23 4+L 23 4)/10=1 ∧
    A 24 4=(A 23 4+L 23 4)%10+A 23 4%10 ∧
    A 23 4≤14 ∧ A 24 4≤18 ∧ A 21 4+L 21 4<10 := by
  have terminal :
      L 21 5=0 ∧ A 22 5=14 ∧ A 23 5=6 ∧ L 23 5=1 ∧ A 24 5=13 := by
    have cls := tail_terminal_classification A L H tr
    rcases cls with h0 | h2 | h5 | h7
    · have bad : (7 : Nat)=0 := last.symm.trans h0.1
      cases bad
    · have bad : (7 : Nat)=2 := last.symm.trans h2.1
      cases bad
    · have bad : (7 : Nat)=5 := last.symm.trans h5.1
      cases bad
    · exact h7.2
  rcases terminal with ⟨l215,a225,a235,l235,a245⟩
  have scan21 : (A 21 4+L 21 4)/10=0 :=
    (tr.low 21 4 (by decide)).symm.trans l215
  have sum21 : A 21 4+L 21 4<10 := by omega
  have cell21 : A 21 4<10 := by omega
  have h216 : H 21 6=0 := tr.high_end 21
  have h215 : H 21 5=0 := by
    simpa only [last,h216] using tr.high 21 5 (by decide)
  have a224 : A 22 4=2*A 21 4+L 21 4 := by
    have eqn := tr.odd 21 (by decide) 4 (by decide)
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.zero_add,Nat.add_zero,
      Nat.reduceDiv,Nat.reduceMod,h215,
      Nat.mod_eq_of_lt sum21,Nat.mod_eq_of_lt cell21] at eqn
    omega
  have h226 : H 22 6=1 := tr.high_end 22
  have h225 : H 22 5=1 := by
    simpa only [a225,h226] using tr.high 22 5 (by decide)
  have l225 : L 22 5=(A 22 4+L 22 4)/10 := by
    simpa only [Nat.reduceAdd] using tr.low 22 4 (by decide)
  have lowMod : (14+L 22 5)%10=4+L 22 5 := by
    have hb := tr.low_bound 22 5
    omega
  have a234 : A 23 4=4+(A 22 4+L 22 4)/10+(A 22 4+1)%10 := by
    have eqn := tr.crop22 4 (by decide)
    simp only [Nat.reduceAdd,a225,h225] at eqn
    rw [lowMod] at eqn
    rw [l225] at eqn
    exact eqn
  have carryBound : (A 22 4+L 22 4)/10≤1 := by
    rw [←l225]
    exact tr.low_bound 22 5
  have remainderBound : (A 22 4+1)%10<10 := Nat.mod_lt _ (by decide)
  have bound23 : A 23 4≤14 := by omega
  have h236 : H 23 6=0 := tr.high_end 23
  have h235 : H 23 5=0 := by
    simpa only [a235,h236] using tr.high 23 5 (by decide)
  have scan23 : (A 23 4+L 23 4)/10=1 :=
    (tr.low 23 4 (by decide)).symm.trans l235
  have a244 : A 24 4=(A 23 4+L 23 4)%10+A 23 4%10 := by
    simpa only [Nat.reduceAdd,h235,Nat.add_zero] using tr.odd 23 (by decide) 4 (by decide)
  have bound24 : A 24 4≤18 := by
    have first : (A 23 4+L 23 4)%10<10 := Nat.mod_lt _ (by decide)
    have second : A 23 4%10<10 := Nat.mod_lt _ (by decide)
    omega
  exact ⟨a245,a224,a234,scan23,a244,bound23,bound24,sum21⟩


/-- The actual terminal7 branch retains its correlated predecessor carries. -/
theorem returning_phase_twenty_one_last_seven_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (last : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=7) :
    ((NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=2 ∧ tailLow k R 21 4=1) ∨
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=7 ∧ tailLow k R 21 4=0)) ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 23 2=10 ∧ tailLow k R 23 4=1 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 24 2=1 ∧ NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 1=5 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 26 1=10 ∧ tailLow k R 25 5=0 := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have lastTail : tailCell k R 21 5=7 := (cap 21 5 (by decide)).trans last
  have data := trace_last_seven_support
    (tailCell k R) (tailLow k R) (tailHigh k R) tr lastTail
  rcases data with ⟨a245,a224,a234,scan23,a244,bound23,bound24,sum21⟩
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

  have h246 : tailHigh k R 24 6=1 := tr.high_end 24
  have h245 : tailHigh k R 24 5=1 := by
    simpa only [a245,h246] using tr.high 24 5 (by decide)
  have h256 : tailHigh k R 25 6=0 := tr.high_end 25
  have step24 := existingLastSevenActualStep k R hk h 24 (by rfl)
  have step25 := existingLastSevenActualStep k R hk h 25 (by rfl)
  simp only [Nat.reduceAdd,Nat.reduceMod,ite_true,a245,h245] at step24
  simp only [Nat.reduceAdd,Nat.reduceMod,Nat.one_ne_zero,ite_false,h256,Nat.add_zero] at step25
  have lowMod24 : (13+tailLow k R 24 5)%10=3+tailLow k R 24 5 := by
    have hb := tr.low_bound 24 5
    omega
  have lower25 : 3≤tailCell k R 25 5 := by
    have lowerStep := step24
    rw [lowMod24] at lowerStep
    omega
  have scan25 : (tailCell k R 25 5+tailLow k R 25 5)/10=0 :=
    (tr.low 25 5 (by decide)).symm.trans exit25
  have forced := positive_last_twenty_five_forced
    (tailCell k R 25 5) (tailCell k R 26 5)
    (tailLow k R 25 5) (tailLow k R 26 5)
    (by omega) (tr.low_bound 25 5) (tr.low_bound 26 5) scan25 step25 terminal26
  have terminalD :
      2=(tailCell k R 24 4+tailLow k R 24 4)/10+
        (tailCell k R 24 4+1)%10 := by
    have scan24 := tr.low 24 4 (by decide)
    simp only [Nat.reduceAdd] at scan24
    have last25 :
        5=(13+tailLow k R 24 5)%10+(tailCell k R 24 4+1)%10 := by
      simpa only [forced.1] using step24
    rw [lowMod24] at last25
    rw [←scan24]
    omega
  have dCases : tailCell k R 24 4=1 ∨ tailCell k R 24 4=10 :=
    existingLastSevenTerminalCases (tailCell k R 24 4) (tailLow k R 24 4)
      bound24 (tr.low_bound 24 4) terminalD
  have cProfile := predecessor_seven_profile
    (tailCell k R 23 4) (tailCell k R 24 4) (tailLow k R 23 4)
    bound23 (tr.low_bound 23 4) scan23 a244 dCases
  have crop10 :
      10=4+(2*tailCell k R 21 4+tailLow k R 21 4+tailLow k R 22 4)/10+
        (2*tailCell k R 21 4+tailLow k R 21 4+1)%10 := by
    simpa only [a224,cProfile.1] using a234
  have bProfile := crop_seven_predecessor_profile
    (tailCell k R 21 4) (tailLow k R 21 4) (tailLow k R 22 4)
    (by omega) (tr.low_bound 21 4) (tr.low_bound 22 4) sum21 crop10
  refine ⟨?_,(cap 23 4 (by decide)).symm.trans cProfile.1,cProfile.2.1,
    (cap 24 4 (by decide)).symm.trans cProfile.2.2,
    (cap 25 5 (by decide)).symm.trans forced.1,
    (cap 26 5 (by decide)).symm.trans forced.2.2,forced.2.1⟩
  rcases bProfile with h2 | h7
  · exact Or.inl ⟨(cap 21 4 (by decide)).symm.trans h2.1,h2.2⟩
  · exact Or.inr ⟨(cap 21 4 (by decide)).symm.trans h7.1,h7.2⟩

/-- A concise actual-row consequence of the correlated terminal7 profile. -/
theorem returning_phase_twenty_one_last_seven_residual
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (last : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=7) :
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=2 ∨ NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=7) ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 1=5 ∧ NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 26 1=10 ∧ tailLow k R 25 5=0 := by
  have profile := returning_phase_twenty_one_last_seven_profile k R hk h hw last
  rcases profile with ⟨survivors,c23,l23,c24,last25,last26,low25⟩
  refine ⟨?_,last25,last26,low25⟩
  rcases survivors with h2 | h7
  · exact Or.inl h2.1
  · exact Or.inr h7.1

#print axioms returning_phase_twenty_one_last_seven_profile
#print axioms returning_phase_twenty_one_last_seven_residual
end NeutralNineCap.EightBulkLateTwentySixSevenResidual
